import Canon.Lemmas.FurtherTheory.OblomkovRozansky.CochainMaps
import Canon.Lemmas.OblomkovRozansky.ConfigurationSection
import Canon.Lemmas.OblomkovRozansky.FactorisationFiniteness
import Canon.Lemmas.OblomkovRozansky.TowerTransfer
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.FlagSpace
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.RightFrame

/-!
# Finiteness on one copy of `GL n × 𝔫`

Let the entries of the matrix of a factorization of `0` on `GL n × 𝔫` be null-homotopic.  Then the
homology of the differential without generators is a coherent sheaf on the flag variety, so the
invariant cycles of the total operator are boundaries up to a finite-dimensional space.

## Main results

* `FurtherNotions.OblomkovRozansky.exists_finite_invariant_cycles`.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky LocalizedCech
open LinearAlgebraicGroup (regularFunctions)
open FurtherTheory FurtherTheory.EquivariantSplitting

namespace FurtherNotions.OblomkovRozansky

variable {n ℓ : ℕ}

/-! ### The torus of the copies -/

/-- The torus of the copies, without scaling and parity. -/
def unscaledTorus (n ℓ : ℕ) : (Fin ℓ → Fin n → ℂˣ) →* ScaledTorus n ℓ × ℤˣ :=
  (MonoidHom.inl _ _).comp (MonoidHom.inl _ _)

/-- The torus of the copies with the weight of the differential as a counter. -/
def forgetScaling (n ℓ : ℕ) : FormsTorus n ℓ →* (Fin ℓ → Fin n → ℂˣ) × ℂˣ :=
  ((MonoidHom.fst _ _).comp ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _))).prod
    (formsDegree n ℓ)⁻¹

theorem formWeight_forgetScaling (T : Finset (Root n ℓ)) (x : FormsTorus n ℓ) :
    MatrixFactorization.formWeight T
      ((unscaledTorus n ℓ).prodMap (MonoidHom.id ℂˣ) (forgetScaling n ℓ x)) =
        MatrixFactorization.formWeight T x := by
  simp only [MatrixFactorization.formWeight, MonoidHom.finsetProd_apply]
  refine Finset.prod_congr rfl fun a _ => ?_
  have h : generatorWeight a ((unscaledTorus n ℓ).prodMap (MonoidHom.id ℂˣ) (forgetScaling n ℓ x)) =
      rootScale a x.1.1 / formsDegree n ℓ x := by
    simp [generatorWeight, forgetScaling, unscaledTorus, rootScale, div_eq_mul_inv]
  rw [h, ← rootScale_mul_inv_generatorWeight a x, ← div_eq_mul_inv, div_div_cancel]

theorem formsDegree_unscaledTorus (y : (Fin ℓ → Fin n → ℂˣ) × ℂˣ) :
    formsDegree n ℓ ((unscaledTorus n ℓ).prodMap (MonoidHom.id ℂˣ) y) = y.2⁻¹ := by
  simp [formsDegree, degreeCharacter, unscaledTorus]

theorem forgetScaling_unscaledTorus (y : (Fin ℓ → Fin n → ℂˣ) × ℂˣ) :
    forgetScaling n ℓ ((unscaledTorus n ℓ).prodMap (MonoidHom.id ℂˣ) y) = y :=
  Prod.ext rfl ((congrArg _ (formsDegree_unscaledTorus y)).trans (inv_inv _))

section Unscaled

variable {T : BorelSpace Unit unitFunctions n ℓ} (M : RootModule T)
  (hT : ∀ (x : ScaledTorus n ℓ) f, T.ringRep (torusIncl Unit n ℓ (x.1, 1)) f =
    T.ringRep (torusIncl Unit n ℓ x) f)

/-- The same module with trivial scaling and parity, when the scaling moves no function. -/
def unscaled : RootModule T where
  toRootOperators :=
    { M.toRootOperators with
      action := M.action.comp ((unscaledTorus n ℓ).comp
        ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _)))
      action_smul := fun x f _ => (M.action_smul _ f _).trans (congrArg (· • _) (hT x.1 f))
      iSup_weightVectors := iSup_weightVectors_comp M.iSup_weightVectors _
      operator_action := fun a _ m => M.operator_action a _ m }
  relations := M.relations
  nilpotent := M.nilpotent
  finite := M.finite

end Unscaled

/-! ### Functions on `GL n × 𝔫` -/

/-- The group element of a point. -/
def flagFrame (n : ℕ) : CopyMap (flagSpace n) (rightFrame n) where
  toFun (y : flagFibre n) := y.1.g 0
  copies := id
  groupPart := 1
  groupPart_regular a _ := Subalgebra.algebraMap_mem _ (a 1)
  regular _ ha := ⟨_, (coordinateSection (0 : Fin 1)).regular _ ha, rfl⟩
  map_smul _ _ := rfl

instance : IsNoetherianRing (flagSpace n).ring :=
  isNoetherianRing_of_fg ((fg_configRing n 1).map (restrictFlag n))

/-- **Finiteness on the flag variety.** When every function acts as one of the group element, the
homology of the forms is finite-dimensional in every weight of the torus of the copy. -/
theorem finiteDimensional_homology_flagSpace (M : RootModule (flagSpace n))
    (hsurj : ∀ f : (flagSpace n).ring, ∃ a : (rightFrame n).ring,
      ∀ m : M.carrier, f • m = (flagFrame n).comapRing a • m)
    (c : (Fin 1 → Fin n → ℂˣ) × ℂˣ →* ℂˣ) :
    FiniteDimensional ℂ (((M.formsModule (trivialCover (flagSpace n))).restrictWeights
      ((unscaledTorus n 1).prodMap (MonoidHom.id ℂˣ))).Homology Finset.univ c) := by
  let M₀ := unscaled (M.restrictAlong (flagFrame n) (fun _ _ => rfl) hsurj) fun _ _ => rfl
  have h := finiteDimensional_homology_rightFrame M₀ (c.comp (forgetScaling n 1))
  let f : (M₀.formsModule (trivialCover (rightFrame n))).carrier →ₗ[MvPolynomial Unit ℂ]
      ((M.formsModule (trivialCover (flagSpace n))).restrictWeights
        ((unscaledTorus n 1).prodMap (MonoidHom.id ℂˣ))).carrier :=
    { toFun := fun m => m
      map_add' := fun _ _ => rfl
      map_smul' := fun p m => funext fun T =>
        (evalRing_trivialCover_smul M₀.toRootOperators p (m T)).trans
          (evalRing_trivialCover_smul M.toRootOperators p (m T)).symm }
  refine LinearEquiv.finiteDimensional (WeightedModule.homologyEquiv (f := f)
    (c := c.comp (forgetScaling n 1)) (c' := c) (fun _ => rfl) fun j J _ k => ?_)
  let C := c * ((formsDegree n 1).comp ((unscaledTorus n 1).prodMap (MonoidHom.id ℂˣ))) ^ j *
    ((formsDegree n 1).comp ((unscaledTorus n 1).prodMap (MonoidHom.id ℂˣ))) ^ J.card
  have h₁ : ∀ x, (c.comp (forgetScaling n 1) * formsDegree n 1 ^ j * formsDegree n 1 ^ J.card *
      WeightedModule.weightProd (trivialCover (rightFrame n)).formsCharacter J ^ k) x =
        C (forgetScaling n 1 x) := fun x => by
    have hδ : formsDegree n 1 (unscaledTorus n 1 x.1.1.1, (formsDegree n 1 x)⁻¹) =
        formsDegree n 1 x :=
      (formsDegree_unscaledTorus (forgetScaling n 1 x)).trans (inv_inv _)
    simp [C, WeightedModule.weightProd, CoverFamily.formsCharacter, signedWeight_trivialCover, hδ,
      forgetScaling]
  have h₂ : ∀ y, (c * ((formsDegree n 1).comp ((unscaledTorus n 1).prodMap (MonoidHom.id ℂˣ))) ^ j *
      ((formsDegree n 1).comp ((unscaledTorus n 1).prodMap (MonoidHom.id ℂˣ))) ^ J.card *
        WeightedModule.weightProd (fun i => ((trivialCover (flagSpace n)).formsCharacter i).comp
          ((unscaledTorus n 1).prodMap (MonoidHom.id ℂˣ))) J ^ k) y = C y := fun y => by
    simp [C, WeightedModule.weightProd, CoverFamily.formsCharacter, signedWeight_trivialCover]
  have hact : ∀ x (m : Finset (Root n 1) → M.carrier), M₀.formsAction x m =
      M.formsAction ((unscaledTorus n 1).prodMap (MonoidHom.id ℂˣ) (forgetScaling n 1 x)) m :=
    fun x m => funext fun T => congrArg (fun u : ℂˣ => (u : ℂ) •
      M.action (unscaledTorus n 1 x.1.1.1) (m T)) (formWeight_forgetScaling T x).symm
  refine ⟨fun m hm => (WeightedModule.mem_weightSpace _).2 fun y => ?_, Function.injective_id.injOn,
    fun m hm => ⟨m, (WeightedModule.mem_weightSpace _).2 fun x => ?_, rfl⟩⟩
  · have h := (WeightedModule.mem_weightSpace _).1 hm
      ((unscaledTorus n 1).prodMap (MonoidHom.id ℂˣ) y)
    rw [h₁, forgetScaling_unscaledTorus, ← h₂ y] at h
    have h' := (hact _ m).symm.trans h
    rw [forgetScaling_unscaledTorus] at h'
    exact h'
  · rw [h₁]
    have h := (WeightedModule.mem_weightSpace _).1 hm (forgetScaling n 1 x)
    rw [h₂] at h
    exact (hact x m).trans h

/-- An entry of the matrix of a point. -/
def flagEntry (i j : Fin n) : (flagSpace n).ring :=
  ⟨fun y : flagFibre n => y.1.Y 0 i j, _, Y_mem_configRing 0 i j, rfl⟩

/-- On a module killed by the entries of the matrix every function is one of the group element. -/
theorem exists_comapRing_smul_eq_flag (M : RootModule (flagSpace n))
    (hY : ∀ (i j : Fin n) (m : M.carrier), flagEntry i j • m = 0) (f : (flagSpace n).ring) :
    ∃ a : (rightFrame n).ring, ∀ m : M.carrier, f • m = (flagFrame n).comapRing a • m := by
  let θ : (flagSpace n).ring →ₐ[ℂ] Module.End ℂ M.carrier := Algebra.lsmul ℂ ℂ M.carrier
  let B := (θ.comp (flagFrame n).comapRing).range
  suffices key : θ f ∈ B by
    obtain ⟨a, ha⟩ := key
    exact ⟨a, fun m => (LinearMap.congr_fun ha m).symm⟩
  let A : Subalgebra ℂ (flagFibre n → ℂ) := (B.comap θ).map (flagSpace n).ring.val
  have mk : ∀ e : (flagSpace n).ring, θ e ∈ B → e.1 ∈ A := fun e he => ⟨e, he, rfl⟩
  suffices hA : (configRing n 1).map (restrictFlag n) ≤ A by
    obtain ⟨f', hf', e⟩ := hA f.2
    exact Subtype.ext e ▸ hf'
  refine Subalgebra.map_le.2 (Algebra.adjoin_le ?_)
  rintro _ (((⟨p, rfl⟩ | ⟨⟨a, p, q⟩, rfl⟩) | ⟨a, rfl⟩) | ⟨⟨a, p, q⟩, rfl⟩)
  · have h₀ : restrictFlag n (fun z => z.X p.1 p.2) = 0 :=
      funext fun y => congrFun (congrFun y.2 p.1) p.2
    exact (h₀ ▸ A.zero_mem : restrictFlag n (fun z => z.X p.1 p.2) ∈ A)
  · obtain rfl := Subsingleton.elim a 0
    exact mk ((flagFrame n).comapRing ⟨_, LinearAlgebraicGroup.entry_mem_regularFunctions ℂ p q⟩)
      ⟨_, rfl⟩
  · obtain rfl := Subsingleton.elim a 0
    exact mk ((flagFrame n).comapRing ⟨_, LinearAlgebraicGroup.det_inv_mem_regularFunctions ℂ⟩)
      ⟨_, rfl⟩
  · obtain rfl := Subsingleton.elim a 0
    refine mk (flagEntry p q) ?_
    rw [show θ (flagEntry p q) = 0 from LinearMap.ext (hY p q)]
    exact zero_mem _

/-! ### Factorizations -/

/-- The index of the cover of a space by itself acts on the cochains by the identity. -/
theorem isTrivialCover_cechModule {S : BorelSpace Unit unitFunctions n ℓ} {F : S.Point → ℂ}
    (P : MixedFactorization S F) (m : S.fixedCochains P.rep) :
    P.fixedScalars (trivialCover S) (MvPolynomial.X ()) m = m := by
  refine Subtype.ext (funext fun T => funext fun z => ?_)
  show ((trivialCover S).eval (MvPolynomial.X ()) : S.Point → ℂ) z • m.1 T z = m.1 T z
  simp [CoverFamily.eval, trivialCover]

/-- The cochains of trivial weight for the torus of the copies are the invariant ones. -/
theorem mem_weightSpace_unscaledTorus {S : BorelSpace Unit unitFunctions n ℓ} {F : S.Point → ℂ}
    (P : MixedFactorization S F) {c : (Fin ℓ → Fin n → ℂˣ) →* ℂˣ} (hc : ∀ x, c x = 1)
    (m : S.fixedCochains P.rep) :
    m ∈ ((P.cechModule (trivialCover S)).restrictWeights (unscaledTorus n ℓ)).weightSpace c ↔
      ∀ x, weightC P.rep (1, x, 1) (⟨m.1, m.2.1⟩ : S.cochains P.carrier) = ⟨m.1, m.2.1⟩ := by
  refine forall_congr' fun x => ?_
  have h : ∀ T, (monomialWeight Unit T ((1, x, 1) : StrongGroup Unit n ℓ) : ℂ) =
      ∏ a ∈ T, (rootWeight Unit a ((1, x, 1) : StrongGroup Unit n ℓ) : ℂ) := fun T => by
    rw [monomialWeight, MonoidHom.finsetProd_apply, Units.coe_prod]
  have hact : (P.fixedAction (unscaledTorus n ℓ x) m).1 =
      (weightC P.rep (1, x, 1) (⟨m.1, m.2.1⟩ : S.cochains P.carrier)).1 :=
    (P.fixedAction_one_right (x, 1) m).trans (funext fun T => funext fun z => by
      rw [coe_weightC, ← h]
      rfl)
  have hm : (c x : ℂ) • m = m := by rw [hc, Units.val_one, one_smul]
  exact ⟨fun e => Subtype.ext (hact.symm.trans (congrArg Subtype.val (e.trans hm))),
    fun e => (Subtype.ext (hact.trans (congrArg Subtype.val e))).trans hm.symm⟩

/-- **Finiteness.** When the entries of the matrix are null-homotopic, the invariant cycles are
boundaries of invariant cochains up to a finite-dimensional space. -/
theorem exists_finite_invariant_cycles (P : MixedFactorization (flagSpace n) fun _ => 0)
    [FiniteDimensional ℂ P.carrier]
    (hY : ∀ i j, P.IsNullScalar fun y : flagFibre n => y.1.Y 0 i j) :
    ∃ E : Submodule ℂ ((flagSpace n).cochains P.carrier), FiniteDimensional ℂ E ∧
      ∀ m, (∀ c, weightC P.rep (1, c, 1) m = m) → cochainTotal P m = 0 →
        ∃ e ∈ E, ∃ m₁, (∀ c, weightC P.rep (1, c, 1) m₁ = m₁) ∧ m = e + cochainTotal P m₁ := by
  let M := P.homologyModule rfl
  have hM := finiteDimensional_homology_flagSpace M (exists_comapRing_smul_eq_flag M fun i j m =>
    P.smul_homologyModule_eq_zero rfl (g := flagEntry i j) (hY i j) m)
  let N := (P.cechModule (trivialCover (flagSpace n))).restrictWeights (unscaledTorus n 1)
  have hN : FiniteDimensional ℂ (N.Homology Finset.univ 1) :=
    ((P.isLeadingPart (trivialCover (flagSpace n)) rfl).restrictWeights
      (unscaledTorus n 1)).finiteDimensional_homology (LinearMap.ext fun m => Subtype.ext
        ((P.total_total m.1 m.2.1).trans (funext fun T => funext fun z => zero_smul ℂ _))) hM 1
  obtain ⟨V, hV, h⟩ := WeightedModule.exists_fg_of_homology (N := N) (isTrivialCover_cechModule P)
    (congrArg (MonoidHom.comp · (unscaledTorus n 1)) (signedWeight_trivialCover ())) hN
  have hδ : (degreeCharacter n 1 (-1)).comp (unscaledTorus n 1) = 1 :=
    MonoidHom.ext fun x => by simp [degreeCharacter, unscaledTorus]
  let j : N.carrier →ₗ[ℂ] (flagSpace n).cochains P.carrier :=
    Submodule.inclusion fun _ hm => hm.1
  refine ⟨V.map j, Module.Finite.iff_fg.2 (hV.map j), fun m hm h0 => ?_⟩
  have h0' : P.total m.1 = 0 := congrArg Subtype.val h0
  obtain ⟨v, hv, m₁, hm₁, e⟩ := h ⟨m.1, mem_fixedCochains_unit.2 m.2⟩
    ((mem_weightSpace_unscaledTorus P (fun x => by simp [hδ]) _).2 hm) (Subtype.ext h0')
  exact ⟨j v, Submodule.mem_map_of_mem hv, j m₁, (mem_weightSpace_unscaledTorus P
    (fun x => by simp [hδ]) m₁).1 hm₁, congrArg j e⟩

end FurtherNotions.OblomkovRozansky
