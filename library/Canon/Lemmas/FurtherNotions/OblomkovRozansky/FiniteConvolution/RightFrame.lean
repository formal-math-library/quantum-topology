import Canon.Lemmas.MatrixFactorization.WeightedCechLevels
import Canon.Lemmas.OblomkovRozansky.RootModuleFiniteness
import Canon.Lemmas.OblomkovRozansky.TowerStep
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.SingleCover

/-!
# Finiteness on `GL n` with one copy of the Borel subgroup on the right

A finite module over the regular functions on `GL n` with operators of the roots of the copy that
acts from the right is a coherent sheaf on the flag variety, so the homology of its forms is
finite-dimensional in every weight.

## Main definitions

* `FurtherNotions.OblomkovRozansky.rightFrame`: the space.

## Main results

* `FurtherNotions.OblomkovRozansky.finiteDimensional_homology_rightFrame`.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky LocalizedCech TensorProduct
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ}

set_option synthInstance.maxHeartbeats 100000

/-- `GL n` with the Borel subgroup acting from the right. -/
@[reducible] def rightFrame (n : ℕ) : BorelSpace Unit unitFunctions n 1 where
  Point := GL (Fin n) ℂ
  action := letI := translationAction (n := n) (0 : Fin 2) 1
    MulAction.compHom (GL (Fin n) ℂ) (extendHom Unit n 0)
  ring := (translationSpace n (0 : Fin 2) 1).ring
  regular_inv _ _ := Algebra.mem_top
  regular_smul _ hf := prodRing_comp_map (extendHom Unit n 0) id
    (fun _ => mem_equivGroupRing_comp_extendHom 0) (fun _ h => h)
    ((translationSpace n (0 : Fin 2) 1).regular_smul _ hf)

theorem ringRep_rightFrame (h : EquivGroup Unit n 1) (f : regularFunctions (Fin n) ℂ) :
    (rightFrame n).ringRep h f =
      (translationSpace n (0 : Fin 2) 1).ringRep (extendHom Unit n 0 h) f :=
  rfl

theorem ringRep_rightFrame_mem_levelPart {N : ℤ} {k : ℕ} (h : EquivGroup Unit n 1)
    {f : regularFunctions (Fin n) ℂ} (hf : f ∈ levelPart N k) :
    (rightFrame n).ringRep h f ∈ levelPart N k :=
  ringRep_rightFrame h f ▸ ringRep_mem_levelPart 0 1 (extendHom Unit n 0 h) hf

theorem ringRep_rightFrame_torus (x : ScaledTorus n 1) (f : regularFunctions (Fin n) ℂ)
    (z : GL (Fin n) ℂ) :
    ((rightFrame n).ringRep (torusIncl Unit n 1 x) f).1 z =
      f.1 (z * (borelDiag (x.1 0) : GL (Fin n) ℂ)) := by
  rw [ringRep_rightFrame]
  show f.1 (((extendHom Unit n 0 (torusIncl Unit n 1 x))⁻¹.2.1 0 : GL (Fin n) ℂ) * z *
    ((extendHom Unit n 0 (torusIncl Unit n 1 x))⁻¹.2.1 1 : GL (Fin n) ℂ)⁻¹) = _
  simp [torusIncl, strongIncl, extendHom]

theorem rootDerivation_rightFrame (r : Root n 1) (f : regularFunctions (Fin n) ℂ) :
    (rightFrame n).rootDerivation r f =
      (translationSpace n (0 : Fin 2) 1).rootDerivation (Root.outer 0 r) f := by
  rw [rootDerivation_eq_curveDeriv, rootDerivation_eq_curveDeriv]
  congr 1
  funext t
  rw [ringRep_rightFrame, extendHom_rootSubgroup]

/-- The matrix units of the right translation are those of the roots. -/
theorem isMatrixUnitAction_rightFrame :
    IsMatrixUnitAction (rightFrame n).rootDerivation 0 (flagUnit (n := n)) where
  operator_eq r _ := LinearMap.ext fun f => (rootDerivation_rightFrame r f).trans
    (LinearMap.congr_fun ((isMatrixUnitAction_flagUnit (n := n) (a := (0 : Fin 2)) (b := 1)
      (by decide)).operator_eq (Root.outer 0 r)
        (congrArg (Fin.succAbove 0) (Subsingleton.elim _ 0))) f)
  commute r hr := absurd (Subsingleton.elim _ _) hr
  commutator := flagUnit_commutator

/-- The torus rescales the matrix units. -/
theorem flagUnit_ringRep_rightFrame (i j : Fin n) (x : ScaledTorus n 1) (f : (rightFrame n).ring) :
    flagUnit i j ((rightFrame n).ringRep (torusIncl Unit n 1 x) f) =
      ((x.1 0 j * (x.1 0 i)⁻¹ : ℂˣ) : ℂ) •
        (rightFrame n).ringRep (torusIncl Unit n 1 x) (flagUnit i j f) := by
  have h := flagUnit_ringRep_torus (0 : Fin 2) 1 i j ((0 : Fin 2).insertNth 1 x.1, x.2) f
  have e : torusIncl Unit n 2 ((0 : Fin 2).insertNth 1 x.1, x.2) =
      extendHom Unit n 0 (torusIncl Unit n 1 x) := (extendHom_strongIncl 0 ((), x)).symm
  rw [e] at h
  exact h

section Cover

variable {ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} (S : BorelSpace G R₀ n ℓ)

/-- The cover of a space by itself. -/
def trivialCover : S.CoverFamily Unit where
  fn _ := 1
  weight _ := 1
  fn_smul _ _ _ := by simp

variable {S}

theorem signedWeight_trivialCover (i : Unit) : (trivialCover S).signedWeight i = 1 :=
  MonoidHom.ext fun _ => rfl

/-- The polynomials in the index act by scalars. -/
theorem evalRing_trivialCover_smul (M : RootOperators S) (p : MvPolynomial Unit ℂ) (m : M.carrier) :
    (trivialCover S).evalRing p • m = MvPolynomial.aeval (fun _ => (1 : ℂ)) p • m := by
  have h : (trivialCover S).evalRing =
      (Algebra.ofId ℂ S.ring).comp (MvPolynomial.aeval fun _ => (1 : ℂ)) :=
    MvPolynomial.algHom_ext fun i => Subtype.ext (funext fun z => by
      simp [CoverFamily.evalRing, CoverFamily.eval, trivialCover])
  rw [h]
  exact algebraMap_smul S.ring (MvPolynomial.aeval (fun _ => (1 : ℂ)) p) m

theorem isTrivialCover_formsModule (M : RootOperators S) :
    (M.formsModule (trivialCover S)).IsTrivialCover := fun m => funext fun T =>
  (evalRing_trivialCover_smul M _ _).trans (by rw [MvPolynomial.aeval_X, one_smul])

/-- **Finiteness through the Casimir operator, without a cover.** -/
theorem finiteDimensional_homology_of_stable (M : RootModule S) {b : Fin ℓ}
    {E : Fin n → Fin n → Module.End ℂ M.carrier}
    (hE : M.toRootOperators.IsTorusMatrixUnit (trivialCover S) b E) (c : FormsTorus n ℓ →* ℂˣ)
    (μ : Fin n → ℂ) (V : Submodule ℂ M.carrier) [FiniteDimensional ℂ V]
    (hact : ∀ x, ∀ v ∈ V, M.action x v ∈ V) (hop : ∀ a, ∀ v ∈ V, M.operator a v ∈ V)
    (P : (Finset (Root n ℓ) → M.carrier) → Prop)
    (hP : ∀ m, (∀ x T, formsDegree n ℓ x = 1 →
      (formWeight T x : ℂ) • M.action x.1 (m T) = (c x : ℂ) • m T) → P m)
    (hμ : ∀ m, P m → m ∈ weightForms E b μ)
    (hred : ∀ s : Finset (Finset (Root n ℓ) → M.carrier), (∀ m ∈ s, P m) →
      ∃ Q : Polynomial ℂ, casimirPolynomial b μ ∣ 1 - Q ∧
        ∀ m ∈ s, ∀ T, Polynomial.aeval (casimirOperator E) Q (m T) ∈ V) :
    FiniteDimensional ℂ ((M.formsModule (trivialCover S)).Homology Finset.univ c) := by
  let N := M.formsModule (trivialCover S)
  have hP' : ∀ (J : Finset Unit) (k : ℕ) (m : Finset (Root n ℓ) → M.carrier),
      m ∈ N.weightSpace (c * formsDegree n ℓ ^ J.card *
        WeightedModule.weightProd (trivialCover S).formsCharacter J ^ k) → P m :=
    fun J k m hm => hP m fun x T hx => RootOperators.formsAction_apply_eq_of_mem_weightSpace _ hm
      x hx (fun i => CoverFamily.formsCharacter_eq_one _ i rfl) T
  let V' : Submodule (MvPolynomial Unit ℂ) N.carrier :=
    { carrier := {m | ∀ T, m T ∈ V}
      add_mem' := fun h h' T => add_mem (h T) (h' T)
      zero_mem' := fun T => zero_mem _
      smul_mem' := fun p m hm T => by
        have := evalRing_trivialCover_smul M.toRootOperators p (m T)
        exact (this ▸ Submodule.smul_mem V _ (hm T) : (trivialCover S).evalRing p • m T ∈ V) }
  have hV'd : ∀ m ∈ V', N.differential m ∈ V' := fun m hm T => by
    have h := rootDifferential_map (L := fun a => (M.operator a).restrict (hop a))
      (L' := M.operator) V.subtype (fun _ _ => rfl) (fun T => ⟨m T, hm T⟩) T
    exact h ▸ Subtype.coe_prop _
  let K := N.subModule V' (fun x m hm T => Submodule.smul_mem V _ (hact x.1 _ (hm T))) hV'd
  let f : K.carrier →ₗ[ℂ] Finset (Root n ℓ) → V :=
    { toFun := fun (m : V') T => ⟨m.1 T, m.2 T⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : FiniteDimensional ℂ K.carrier := Module.Finite.of_injective f fun m m' h =>
    Subtype.ext (funext fun T => congrArg Subtype.val (congrFun h T))
  have hK : FiniteDimensional ℂ (K.Homology Finset.univ c) :=
    WeightedModule.finiteDimensional_homology_of_carrier (N := K) (fun m : V' => Subtype.ext
      (isTrivialCover_formsModule M.toRootOperators m.1)) _ c
  refine RootModule.finiteDimensional_homology_of_casimir M hE _ c μ
    (fun J _ k m hm => hμ m (hP' J k m hm)) (K := K) V'.subtype V'.injective_subtype
    (fun _ _ => rfl) (fun _ => rfl) hK fun s hs => ?_
  obtain ⟨Q, hQ, h⟩ := hred s fun m hm => by
    obtain ⟨J, _, k, hk⟩ := hs m hm
    exact hP' J k m hk
  exact ⟨Q, hQ, fun m hm => ⟨⟨_, h m hm⟩, rfl⟩⟩

end Cover

section Free

variable {ℓ : ℕ} {T : BorelSpace Unit unitFunctions n ℓ} {b : Fin ℓ}
  {F : Fin n → Fin n → Module.End ℂ T.ring} (C : RootCoefficients n ℓ)

/-- Matrix units on the functions are matrix units on a free module. -/
theorem isMatrixUnitAction_rTensor (hF : IsMatrixUnitAction T.rootDerivation b F)
    (hop : ∀ r, C.operator r = 0) :
    IsMatrixUnitAction (W := T.ring ⊗[ℂ] C.carrier) (C.freeOperator T) b
      fun i j => Module.End.rTensorAlgHom ℂ _ C.carrier (F i j) := by
  have hT : ∀ r, C.freeOperator T r = Module.End.rTensorAlgHom ℂ _ C.carrier (T.rootDerivation r) :=
    fun r => by
      rw [RootCoefficients.freeOperator, hop, LinearMap.lTensor_zero, add_zero]
      rfl
  exact ⟨fun r hr => by rw [hT, hF.operator_eq r hr],
    fun r hr i j => by rw [hT]; exact (hF.commute r hr i j).map _,
    commutator_map (W := T.ring) (W' := T.ring ⊗[ℂ] C.carrier)
      (Module.End.rTensorAlgHom ℂ _ C.carrier) hF.commutator⟩

theorem isTorusMatrixUnit_rTensor (hF : IsMatrixUnitAction T.rootDerivation b F)
    (hFt : ∀ i j x f, F i j (T.ringRep (torusIncl Unit n ℓ x) f) =
      ((x.1 b j * (x.1 b i)⁻¹ : ℂˣ) : ℂ) • T.ringRep (torusIncl Unit n ℓ x) (F i j f))
    (hop : ∀ r, C.operator r = 0) :
    (C.baseChange T).toRootOperators.IsTorusMatrixUnit (trivialCover T) b
      fun i j => Module.End.rTensorAlgHom ℂ _ C.carrier (F i j) where
  toIsMatrixUnitAction := isMatrixUnitAction_rTensor C hF hop
  map_smul i j p m := by
    rw [evalRing_trivialCover_smul, evalRing_trivialCover_smul]
    exact map_smul (Module.End.rTensorAlgHom ℂ _ C.carrier (F i j)) _ m
  map_action i j x m := by
    suffices h : ∀ m : T.ring ⊗[ℂ] C.carrier, (F i j).rTensor C.carrier (C.freeAction T x m) =
        ((x.1.1 b j * (x.1.1 b i)⁻¹ : ℂˣ) : ℂ) •
          C.freeAction T x ((F i j).rTensor C.carrier m) from h m
    intro m
    induction m with
    | zero => simp
    | tmul g v =>
      rw [C.freeAction_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, C.freeAction_tmul, hFt,
        smul_tmul']
    | add u u' hu hu' => simp only [map_add, hu, hu', smul_add]

/-- **Free modules of rank one.** The forms are functions, on which the torus acts through a
character. -/
theorem finiteDimensional_homology_free_of_stable (hF : IsMatrixUnitAction T.rootDerivation b F)
    (hFt : ∀ i j x f, F i j (T.ringRep (torusIncl Unit n ℓ x) f) =
      ((x.1 b j * (x.1 b i)⁻¹ : ℂˣ) : ℂ) • T.ringRep (torusIncl Unit n ℓ x) (F i j f))
    (hop : ∀ r, C.operator r = 0) (e : ℂ ≃ₗ[ℂ] C.carrier) {χ : ScaledTorus n ℓ × ℤˣ → ℂ}
    (hχ : ∀ y, C.action y (e 1) = χ y • e 1) (c : FormsTorus n ℓ →* ℂˣ) (μ : Fin n → ℂ)
    {U : Submodule ℂ T.ring} [FiniteDimensional ℂ U] (hU : ∀ h, ∀ f ∈ U, T.ringRep h f ∈ U)
    (P : Finset (Root n ℓ) → T.ring → Prop)
    (hP : ∀ R g, (∀ x, formsDegree n ℓ x = 1 → (formWeight R x * χ x.1 : ℂ) •
      T.ringRep (torusIncl Unit n ℓ x.1.1) g = (c x : ℂ) • g) → P R g)
    (hμ : ∀ R g, P R g → ∀ i, F i i g = OblomkovRozansky.formWeight b μ R i • g)
    (hred : ∀ s : Finset (Finset (Root n ℓ) × T.ring), (∀ g ∈ s, P g.1 g.2) →
      ∃ Q : Polynomial ℂ, casimirPolynomial b μ ∣ 1 - Q ∧
        ∀ g ∈ s, Polynomial.aeval (casimirOperator F) Q g.2 ∈ U) :
    FiniteDimensional ℂ
      (((C.baseChange T).formsModule (trivialCover T)).Homology Finset.univ c) := by
  let τ : T.ring ≃ₗ[ℂ] T.ring ⊗[ℂ] C.carrier :=
    (TensorProduct.rid ℂ _).symm ≪≫ₗ TensorProduct.congr (LinearEquiv.refl ℂ _) e
  have hτ : ∀ g, τ g = g ⊗ₜ e 1 := fun g => by simp [τ]
  have hact : ∀ x g, C.freeAction T x (τ g) =
      τ (χ x • T.ringRep (torusIncl Unit n ℓ x.1) g) := fun x g => by
    rw [hτ, hτ, C.freeAction_tmul, hχ, tmul_smul, smul_tmul']
  have hoper : ∀ r g, C.freeOperator T r (τ g) = τ (T.rootDerivation r g) :=
    fun r g => by
      rw [hτ, hτ, C.freeOperator_tmul, hop, LinearMap.zero_apply, tmul_zero, add_zero]
  have hunit : ∀ (F : Module.End ℂ T.ring) g,
      Module.End.rTensorAlgHom ℂ _ C.carrier F (τ g) = τ (F g) := fun F g => by
    rw [hτ, hτ]
    rfl
  let V : Submodule ℂ (C.baseChange T).carrier := U.map τ.toLinearMap
  have : FiniteDimensional ℂ V := Module.Finite.map U τ.toLinearMap
  refine finiteDimensional_homology_of_stable (C.baseChange T)
    (isTorusMatrixUnit_rTensor C hF hFt hop) c μ V ?_ ?_
    (fun m => ∀ R, ∃ g, m R = τ g ∧ P R g) (fun m hm R => ?_) (fun m hm R i => ?_) fun s hs => ?_
  · rintro x _ ⟨g, hg, rfl⟩
    exact ⟨_, Submodule.smul_mem _ _ (hU _ g hg), (hact x g).symm⟩
  · rintro r _ ⟨g, hg, rfl⟩
    exact ⟨_, rootDerivation_mem hU r hg, (hoper r g).symm⟩
  · obtain ⟨g, hg⟩ := τ.surjective (m R)
    refine ⟨g, hg.symm, hP R g fun x hx => τ.injective ?_⟩
    have h := hm x R hx
    rw [← hg] at h
    rw [mul_smul, map_smul, ← hact, map_smul]
    exact h
  · obtain ⟨g, hg, hPg⟩ := hm R
    rw [hg]
    exact (hunit _ g).trans ((congrArg τ (hμ R g hPg i)).trans (map_smul τ _ _))
  · classical
    obtain ⟨Q, hQ, h⟩ := hred (s.biUnion fun m => Finset.univ.image fun R => (R, τ.symm (m R)))
      fun g hg => by
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hg
        obtain ⟨m, hm, R, rfl⟩ := hg
        obtain ⟨g, hg, hPg⟩ := hs m hm R
        rw [hg, τ.symm_apply_apply]
        exact hPg
    refine ⟨Q, hQ, fun m hm R => ⟨_, h (R, τ.symm (m R)) (Finset.mem_biUnion.2
      ⟨m, hm, Finset.mem_image_of_mem _ (Finset.mem_univ R)⟩), ?_⟩⟩
    have key : ∀ g, Polynomial.aeval (casimirOperator fun i j =>
        Module.End.rTensorAlgHom ℂ _ C.carrier (F i j)) Q (τ g) =
          τ (Polynomial.aeval (casimirOperator F) Q g) := fun g => by
      rw [← hunit, ← Polynomial.aeval_algHom_apply]
      simp only [casimirOperator, map_sum, map_mul]
    exact (key _).symm.trans (congrArg _ (τ.apply_symm_apply (m R)))

end Free

/-- Free modules of rank one have finite-dimensional homology in every weight. -/
theorem finiteDimensional_homology_free (C : RootCoefficients n 1)
    (hC : Module.finrank ℂ C.carrier = 1) (hop : ∀ r, C.operator r = 0)
    (c : FormsTorus n 1 →* ℂˣ) :
    FiniteDimensional ℂ (((C.baseChange (rightFrame n)).formsModule
      (trivialCover (rightFrame n))).Homology Finset.univ c) := by
  let e : ℂ ≃ₗ[ℂ] C.carrier :=
    LinearEquiv.ofFinrankEq ℂ C.carrier (by rw [hC, Module.finrank_self])
  have hscalar : ∀ y : ScaledTorus n 1 × ℤˣ, ∃ r : ℂ, C.action y (e 1) = r • e 1 := fun y =>
    ⟨e.symm (C.action y (e 1)), e.symm.injective (by simp)⟩
  choose χ hχ using hscalar
  have hχ₀ : ∀ y, χ y ≠ 0 := fun y h₀ => by
    have h := congrArg (C.action y⁻¹) (hχ y)
    rw [h₀, zero_smul, map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply, LinearEquiv.map_eq_zero_iff] at h
    exact one_ne_zero h
  obtain ⟨ν, hν⟩ := exists_common_weight (0 : Fin 1) (θ := fun x => (c (copyFormsTorus 0 x) : ℂ))
    fun x => hχ₀ (copyFormsTorus (0 : Fin 1) x).1
  obtain ⟨k₀, hk₀⟩ := exists_flag_representatives (n := n) (∑ i, ν i)
    (casimirPolynomial_ne_zero (0 : Fin 1) fun j => (ν j : ℂ))
  have hN : ∀ R : Finset (Root n 1), ∑ i, (ν + copyShift 0 R) i = ∑ i, ν i := fun R => by
    simp [Finset.sum_add_distrib, sum_copyShift]
  refine finiteDimensional_homology_free_of_stable C isMatrixUnitAction_rightFrame
    flagUnit_ringRep_rightFrame hop e hχ c (fun j => (ν j : ℂ)) (U := levelPart (∑ i, ν i) k₀)
    (fun h f hf => ringRep_rightFrame_mem_levelPart h hf)
    (fun R g => ∀ x z, g.1 (z * (borelDiag x : GL (Fin n) ℂ)) =
      (∏ i, (x i : ℂ) ^ (ν + copyShift 0 R) i) * g.1 z)
    (fun R g hg => hν R g fun x z => ?_) (fun R g hg i => ?_) fun s hs => ?_
  · have h := congrArg (fun f : regularFunctions (Fin n) ℂ => f.1 z)
      (hg (copyFormsTorus 0 x) (by simp [formsDegree, degreeCharacter, copyFormsTorus]))
    have e₁ : ((rightFrame n).ringRep (torusIncl Unit n 1 (copyFormsTorus 0 x).1.1) g).1 z =
        g.1 (z * (borelDiag x : GL (Fin n) ℂ)) :=
      (ringRep_rightFrame_torus _ g z).trans (by simp [copyFormsTorus])
    rw [← e₁]
    exact h
  · rw [formWeight_intCast]
    exact (eventually_mem_levelPart hg).2 i
  · have hev : ∀ g ∈ s, ∀ᶠ K in Filter.atTop, g.2 ∈ levelPart (∑ i, ν i) K := fun g hg =>
      Filter.eventually_atTop.2 (hN g.1 ▸ (eventually_mem_levelPart (hs g hg)).1)
    obtain ⟨K, hK₀, hK⟩ := ((Filter.eventually_ge_atTop k₀).and (s.eventually_all.2 hev)).exists
    obtain ⟨Q, hQ, hQU⟩ := hk₀ K hK₀
    exact ⟨Q, hQ, fun g hg => hQU _ (hK g hg)⟩

/-- **Finiteness.** The homology of the forms of a finite module on `GL n` with operators of the
roots of the copy is finite-dimensional in every weight. -/
theorem finiteDimensional_homology_rightFrame (M : RootModule (rightFrame n))
    (c : FormsTorus n 1 →* ℂˣ) :
    FiniteDimensional ℂ
      ((M.formsModule (trivialCover (rightFrame n))).Homology Finset.univ c) := by
  have : IsNoetherianRing (rightFrame n).ring :=
    isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨_, Set.toFinite _, rfl⟩)
  exact RootModule.finiteDimensional_homology (trivialCover _) _ finiteDimensional_homology_free M c

end FurtherNotions.OblomkovRozansky
