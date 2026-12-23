import Canon.Lemmas.FurtherTheorems.TangleCobordism.OneMark.Exchange

/-!
# Marked tangle diagrams of which one mark is erased

When a mark of a marked tangle diagram is erased, it is identified with a neighbour, and the arc
between them disappears.  All other tensor factors of the complex are kept.

## Main definitions

* `FurtherTheorems.TangleCobordism.ErasedArc`: the ends of one arc are identified.
* `FurtherTheorems.TangleCobordism.ErasedArc.erase`: the map that identifies them and sends the odd
  generator of the arc to zero.
* `FurtherTheorems.TangleCobordism.ErasedArc.extend`: the map that puts `1` on the arc.

## Main results

* `FurtherTheorems.TangleCobordism.ErasedArc.erase_factorDifferential`,
  `FurtherTheorems.TangleCobordism.ErasedArc.erase_edgeDifferential`: the first is a map of complexes.
* `FurtherTheorems.TangleCobordism.ErasedArc.erase_extend`: the second is a section of it.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky LinkMarking FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

/-- The matrices of an exchange over two rings. -/
theorem map_unitMatrix {A B P : Type} [CommRing A] [CommRing B] [DecidableEq P] {G : P → Type}
    [∀ r, DecidableEq (G r)] (f : A →+* B) (r : P) (a b : G r) (s : P) (x y : G s) :
    f (unitMatrix r a b s x y) = unitMatrix r a b s x y := by
  by_cases h : s = r
  · subst h
    rw [unitMatrix, unitMatrix, Function.update_self, Function.update_self, apply_ite f, map_one,
      map_zero]
  · rw [unitMatrix, unitMatrix, Function.update_of_ne h, Function.update_of_ne h]
    exact map_zero f

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool}

/-- The marked tangle diagram `M` is `N` without the arc `arc`, whose two ends have become one mark.
All other marks and all other tensor factors are kept. -/
structure ErasedArc (N M : MarkedCode ε) where
  /-- The marks after the change. -/
  mark : N.Mark → M.Mark
  /-- The arc. -/
  arc : Fin N.arcs.length
  ends_ne : (N.arcs.get arc).1 ≠ (N.arcs.get arc).2
  mark_ends : mark (N.arcs.get arc).1 = mark (N.arcs.get arc).2
  eq_or_eq : ∀ x y, mark x = mark y → x ≠ y →
    (x, y) = N.arcs.get arc ∨ (y, x) = N.arcs.get arc
  mark_surjective : Function.Surjective mark
  mark_boundaryMark : ∀ p, mark (N.marking.boundaryMark _ p) = M.marking.boundaryMark _ p
  /-- The tensor factors: the arc and those that are kept. -/
  factor : N.Position ≃ Unit ⊕ M.Position
  factor_arc : factor (.inr (.inl arc)) = .inl ()
  kind_symm : ∀ r, N.kind (factor.symm (.inr r)) = M.kind r
  ends_eq : ∀ r, M.ends r = (N.ends (factor.symm (.inr r))).map mark

namespace ErasedArc

variable {N M : MarkedCode ε} (E : ErasedArc N M)

/-- The kinds of the factors: an arc, and the factors of `M`. -/
abbrev kind : Unit ⊕ M.Position → Bool ⊕ (Unit ⊕ Unit)
  | .inl _ => .inr (.inl ())
  | .inr r => M.kind r

/-- The factor that is dropped is the arc. -/
theorem factor_symm_inl : E.factor.symm (.inl ()) = .inr (.inl E.arc) :=
  E.factor.symm_apply_eq.2 E.factor_arc.symm

/-- The kinds of the factors, the arc first. -/
theorem kind_factor_symm : ∀ q, N.kind (E.factor.symm q) = kind (M := M) q
  | .inl _ => by rw [E.factor_symm_inl]
  | .inr r => E.kind_symm r

/-- The basis elements of a factor. -/
def genEquiv (n : ℕ) (q : Unit ⊕ M.Position) :
    FactorGen n (N.kind (E.factor.symm q)) ≃ FactorGen n (kind q) :=
  Equiv.cast (congrArg (FactorGen n) (E.kind_factor_symm q))

/-- The choice with `1` on the arc. -/
def index (γ : M.Index n) : N.Index n :=
  (matchIndex E.factor (E.genEquiv n)).symm
    (joinIndex (G := fun q => FactorGen n (kind (M := M) q)) (fun _ => (0 : Fin 2)) γ)

/-- The choice with `1` on the arc, at a factor that is kept. -/
theorem index_factor (γ : M.Index n) (r : M.Position) :
    E.index γ (E.factor.symm (.inr r)) = (E.genEquiv n (.inr r)).symm (γ r) :=
  matchIndex_symm_apply _ _ _ _

/-- The choice with `1` on the arc, at the arc. -/
theorem index_arc (γ : M.Index n) : E.index γ (.inr (.inl E.arc)) = (0 : Fin 2) := by
  have key : ∀ (r : N.Position) (_ : r = .inr (.inl E.arc)) (e : N.kind r = .inr (.inl ())),
      E.index γ r = (Equiv.cast (congrArg (FactorGen n) e)).symm (0 : Fin 2) →
        E.index γ (.inr (.inl E.arc)) = (0 : Fin 2) := by
    rintro _ rfl e h
    exact h
  exact key _ E.factor_symm_inl (E.kind_factor_symm (.inl ())) (matchIndex_symm_apply _ _ _ _)

/-- Changes of one choice in the factors that are kept, up to signs of the choices. -/
theorem exists_sign (γ₀ : M.Index n) :
    ∃ s : M.Index n → ℤ, s γ₀ = 1 ∧ (∀ γ, s γ * s γ = 1) ∧ ∀ (ρ : ZMod 2 × ZMod 2)
      (A : ∀ r, FactorGen n (N.kind r) → FactorGen n (N.kind r) → MvPolynomial N.Mark ℚ),
      (∀ r x y, A r x y ≠ 0 → bidegree n (N.kind r) x + bidegree n (N.kind r) y = ρ) →
      A (.inr (.inl E.arc)) = 0 → ∀ (v : N.Chain n) (γ : M.Index n),
        s γ • changeChain ρ A v (E.index γ) =
          changeOne (passingSign (placeOrder M.positionEquiv) (fun r => bidegree n (M.kind r)) ρ)
            (fun r x y => A (E.factor.symm (.inr r)) ((E.genEquiv n (.inr r)).symm x)
              ((E.genEquiv n (.inr r)).symm y)) (fun γ => s γ • v (E.index γ)) γ := by
  have ht : IsOrder (0 : Unit → Unit → ZMod 2) := ⟨fun _ => rfl, fun _ _ h => absurd rfl h⟩
  obtain ⟨ε, h₁, h₂⟩ := exists_reorder E.factor (E.genEquiv n)
    (isOrder_placeOrder N.positionEquiv) (ht.joint (isOrder_placeOrder M.positionEquiv))
    (p := fun r => bidegree n (N.kind r)) (p' := fun q => bidegree n (kind (M := M) q))
    fun q x => bidegree_cast n (E.kind_factor_symm q) x
  let j : M.Index n → ∀ q, FactorGen n (kind (M := M) q) :=
    joinIndex (G := fun q => FactorGen n (kind (M := M) q)) (fun _ => (0 : Fin 2))
  refine ⟨fun γ => ε (j γ₀) * ε (j γ), h₁ _, fun γ => ?_, fun ρ A hA ha v γ => ?_⟩
  · rw [mul_mul_mul_comm, h₁, h₁, one_mul]
  · have ha' : ∀ u, A (E.factor.symm (.inl u)) = 0 := fun u => by rwa [E.factor_symm_inl]
    have h₀ : ∀ (σ : Unit → (Unit → Fin 2) → ℤ) (F : (Unit → Fin 2) → MvPolynomial N.Mark ℚ) x,
        changeOne (G := fun _ => Fin 2) σ (fun u x y => A (E.factor.symm (.inl u))
          ((E.genEquiv n (.inl u)).symm x) ((E.genEquiv n (.inl u)).symm y)) F x = 0 :=
      fun σ F x => by simp [changeOne_apply, ha']
    have e := h₂ _ _ ρ A hA v (j γ)
    rw [changeOne_joinIndex, h₀, smul_zero, zero_add] at e
    refine (mul_smul _ _ _).trans ((congrArg (fun x => ε (j γ₀) • x) e).trans ?_)
    rw [← Pi.smul_apply, ← map_zsmul]
    refine congrArg (fun F => changeOne _ _ F γ) (funext fun γ => ?_)
    exact (mul_smul (ε (j γ₀)) (ε (j γ)) (v (E.index γ))).symm

/-- A choice with `1` on the arc is one in the other factors. -/
theorem exists_index_eq {δ : N.Index n} (h : δ (.inr (.inl E.arc)) = (0 : Fin 2)) :
    ∃ γ, E.index γ = δ := by
  have key : ∀ (r : N.Position) (_ : r = .inr (.inl E.arc)) (e : N.kind r = .inr (.inl ())),
      Equiv.cast (congrArg (FactorGen n) e) (δ r) = (0 : Fin 2) := by
    rintro _ rfl e
    exact h
  refine ⟨fun r => matchIndex E.factor (E.genEquiv n) δ (.inr r),
    (Equiv.symm_apply_eq _).2 (funext fun q => ?_)⟩
  rcases q with _ | r
  · exact (key _ E.factor_symm_inl (E.kind_factor_symm (.inl ()))).symm
  · rfl

/-- The choices with `1` on the arc are different for different choices of the rest. -/
theorem index_injective : Function.Injective (E.index (n := n)) := fun γ γ' h =>
  funext fun r => (E.genEquiv n (.inr r)).symm.injective
    ((E.index_factor γ r).symm.trans ((congrFun h _).trans (E.index_factor γ' r)))

/-- The signs of the choices. -/
def sign (γ₀ : M.Index n) : M.Index n → ℤ := (E.exists_sign γ₀).choose

/-- The sign of the choice `γ₀` is `1`. -/
theorem sign_self (γ₀ : M.Index n) : E.sign γ₀ γ₀ = 1 := (E.exists_sign γ₀).choose_spec.1

/-- The signs are `1` or `-1`. -/
theorem sign_mul_self (γ₀ γ : M.Index n) : E.sign γ₀ γ * E.sign γ₀ γ = 1 :=
  (E.exists_sign γ₀).choose_spec.2.1 γ

/-- The map that identifies the ends of the arc and sends its odd generator to zero. -/
def erase (γ₀ : M.Index n) : N.Chain n →ₗ[ℚ] M.Chain n :=
  (Finsupp.linearEquivFunOnFinite ℚ _ _).symm.toLinearMap ∘ₗ LinearMap.pi fun γ =>
    E.sign γ₀ γ • (MvPolynomial.rename E.mark).toLinearMap ∘ₗ Finsupp.lapply (E.index γ)

/-- The coefficients after the erasing map. -/
theorem erase_apply (γ₀ : M.Index n) (v : N.Chain n) (γ : M.Index n) :
    E.erase γ₀ v γ = E.sign γ₀ γ • MvPolynomial.rename E.mark (v (E.index γ)) := rfl

/-- Changes in the factors that are kept, before and after the erasing map. -/
theorem erase_changeChain (γ₀ : M.Index n) {ρ : ZMod 2 × ZMod 2}
    {A : ∀ r, FactorGen n (N.kind r) → FactorGen n (N.kind r) → MvPolynomial N.Mark ℚ}
    (hA : ∀ r x y, A r x y ≠ 0 → bidegree n (N.kind r) x + bidegree n (N.kind r) y = ρ)
    (ha : A (.inr (.inl E.arc)) = 0)
    {B : ∀ r, FactorGen n (M.kind r) → FactorGen n (M.kind r) → MvPolynomial M.Mark ℚ}
    (hB : ∀ r x y, MvPolynomial.rename E.mark (A (E.factor.symm (.inr r))
      ((E.genEquiv n (.inr r)).symm x) ((E.genEquiv n (.inr r)).symm y)) = B r x y)
    (v : N.Chain n) : E.erase γ₀ (changeChain ρ A v) = changeChain ρ B (E.erase γ₀ v) := by
  refine Finsupp.ext fun γ => ?_
  rw [erase_apply, ← map_zsmul, sign, (E.exists_sign γ₀).choose_spec.2.2 ρ A hA ha, changeOne_apply,
    changeChain_apply, changeOne_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun h _ => ?_)
  rw [smul_eq_mul, map_mul, hB, map_zsmul]
  rfl

/-- The map that puts `1` on the arc, with the variables given by `σ`. -/
def extend (σ : M.Mark → N.Mark) (γ₀ : M.Index n) : M.Chain n →ₗ[ℚ] N.Chain n :=
  (Finsupp.linearEquivFunOnFinite ℚ _ _).symm.toLinearMap ∘ₗ
    (Function.ExtendByZero.linearMap (MvPolynomial N.Mark ℚ) E.index).restrictScalars ℚ ∘ₗ
      LinearMap.pi fun γ =>
        E.sign γ₀ γ • (MvPolynomial.rename σ).toLinearMap ∘ₗ Finsupp.lapply γ

/-- The coefficients of the choices with `1` on the arc. -/
theorem extend_index (σ : M.Mark → N.Mark) (γ₀ : M.Index n) (w : M.Chain n) (γ : M.Index n) :
    E.extend σ γ₀ w (E.index γ) = E.sign γ₀ γ • MvPolynomial.rename σ (w γ) :=
  E.index_injective.extend_apply _ _ γ

/-- The coefficients of the choices with the odd generator of the arc are zero. -/
theorem extend_of_ne (σ : M.Mark → N.Mark) (γ₀ : M.Index n) (w : M.Chain n) {δ : N.Index n}
    (h : δ (.inr (.inl E.arc)) ≠ (0 : Fin 2)) : E.extend σ γ₀ w δ = 0 :=
  Function.extend_apply' _ _ _ fun ⟨γ, hγ⟩ => h (hγ ▸ E.index_arc γ)

/-- Changes in the factors that are kept, before and after `1` is put on the arc. -/
theorem extend_changeChain (σ : M.Mark → N.Mark) (γ₀ : M.Index n) {ρ : ZMod 2 × ZMod 2}
    {A : ∀ r, FactorGen n (N.kind r) → FactorGen n (N.kind r) → MvPolynomial N.Mark ℚ}
    (hA : ∀ r x y, A r x y ≠ 0 → bidegree n (N.kind r) x + bidegree n (N.kind r) y = ρ)
    (ha : A (.inr (.inl E.arc)) = 0)
    {B : ∀ r, FactorGen n (M.kind r) → FactorGen n (M.kind r) → MvPolynomial M.Mark ℚ}
    (hB : ∀ r x y, A (E.factor.symm (.inr r)) ((E.genEquiv n (.inr r)).symm x)
      ((E.genEquiv n (.inr r)).symm y) = MvPolynomial.rename σ (B r x y))
    (w : M.Chain n) : E.extend σ γ₀ (changeChain ρ B w) = changeChain ρ A (E.extend σ γ₀ w) := by
  refine Finsupp.ext fun δ => ?_
  by_cases h : δ (.inr (.inl E.arc)) = (0 : Fin 2)
  · obtain ⟨γ, rfl⟩ := E.exists_index_eq h
    have e := congrArg (fun x => E.sign γ₀ γ • x)
      ((E.exists_sign γ₀).choose_spec.2.2 ρ A hA ha (E.extend σ γ₀ w) γ)
    rw [smul_smul, ← sign, sign_mul_self, one_smul] at e
    refine (E.extend_index σ γ₀ _ γ).trans ((congrArg (fun x => E.sign γ₀ γ • x) ?_).trans e.symm)
    rw [changeChain_apply, changeOne_apply, changeOne_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_zsmul, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun h _ => ?_)
    rw [smul_eq_mul, map_mul, hB, extend_index, smul_smul, sign_mul_self, one_smul, smul_eq_mul]
  · rw [extend_of_ne _ _ _ _ h, changeChain_apply, changeOne_apply]
    refine (Finset.sum_eq_zero fun r _ =>
      smul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ => ?_)).symm
    rcases eq_or_ne r (.inr (.inl E.arc)) with rfl | hr
    · rw [ha, Pi.zero_apply, Pi.zero_apply, zero_smul]
    · rw [extend_of_ne _ _ _ _ (by rwa [Function.update_of_ne hr.symm]), smul_zero]

/-- The erasing map is linear over the map of the marks. -/
theorem erase_smul (γ₀ : M.Index n) (q : MvPolynomial N.Mark ℚ) (v : N.Chain n) :
    E.erase γ₀ (q • v) = MvPolynomial.rename E.mark q • E.erase γ₀ v := by
  refine Finsupp.ext fun γ => ?_
  rw [erase_apply, Finsupp.smul_apply, smul_eq_mul, map_mul, Finsupp.smul_apply, erase_apply,
    smul_comm, smul_eq_mul]

/-- Putting `1` on the arc is linear over the map of the marks. -/
theorem extend_smul (σ : M.Mark → N.Mark) (γ₀ : M.Index n) (q : MvPolynomial M.Mark ℚ)
    (w : M.Chain n) : E.extend σ γ₀ (q • w) = MvPolynomial.rename σ q • E.extend σ γ₀ w := by
  refine Finsupp.ext fun δ => ?_
  rw [Finsupp.smul_apply]
  by_cases h : δ (.inr (.inl E.arc)) = (0 : Fin 2)
  · obtain ⟨γ, rfl⟩ := E.exists_index_eq h
    rw [extend_index, Finsupp.smul_apply, smul_eq_mul, map_mul, extend_index, smul_comm,
      smul_eq_mul]
  · rw [extend_of_ne _ _ _ _ h, extend_of_ne _ _ _ _ h, smul_zero]

/-- The erasing map after `1` is put on the arc. -/
theorem erase_extend {σ : M.Mark → N.Mark} (hσ : ∀ x, E.mark (σ x) = x) (γ₀ : M.Index n)
    (w : M.Chain n) : E.erase γ₀ (E.extend σ γ₀ w) = w := by
  refine Finsupp.ext fun γ => ?_
  rw [erase_apply, extend_index, map_zsmul, smul_smul, sign_mul_self, one_smul,
    MvPolynomial.rename_rename, show E.mark ∘ σ = id from funext hσ]
  exact MvPolynomial.rename_id_apply _

/-- The erasing map sends the odd generator of the arc to zero. -/
theorem erase_arcUp (γ₀ : M.Index n) (v : N.Chain n) : E.erase γ₀ (N.arcUp n E.arc v) = 0 := by
  refine Finsupp.ext fun γ => ?_
  rw [erase_apply, MarkedCode.arcUp, replaceGen_apply_tangle, if_neg, map_zero, smul_zero,
    Finsupp.zero_apply]
  rw [index_arc]
  exact Fin.zero_ne_one

/-- No odd generator is on the arc after `1` is put there. -/
theorem replaceGen_extend (σ : M.Mark → N.Mark) (γ₀ : M.Index n) (w : M.Chain n) :
    N.replaceGen n (.inr (.inl E.arc)) (1 : Fin 2) (0 : Fin 2) (E.extend σ γ₀ w) = 0 := by
  refine Finsupp.ext fun γ => ?_
  rw [replaceGen_apply_tangle, extend_of_ne, smul_zero, ite_self, Finsupp.zero_apply]
  rw [Function.update_self]
  exact Fin.zero_ne_one.symm

/-- The differentials of the factors that are kept. -/
theorem rename_factorMatrices (r : M.Position) (x y : FactorGen n (M.kind r)) :
    MvPolynomial.rename E.mark (ClosureDatum.factorMatrices n N (E.factor.symm (.inr r))
      ((E.genEquiv n (.inr r)).symm x) ((E.genEquiv n (.inr r)).symm y)) =
        ClosureDatum.factorMatrices n M r x y := by
  rw [ClosureDatum.factorMatrices, genEquiv, factorMatrix_cast n (E.kind_factor_symm (.inr r)),
    ClosureDatum.factorMatrices, E.ends_eq, endValues_map]
  exact (ClosureDatum.factorMatrix_map (MvPolynomial.rename E.mark : _ →ₐ[ℚ] _).toRingHom n _ _ x
    y).symm

/-- The edge maps of the factors that are kept. -/
theorem rename_edgeMatrices (r : M.Position) (x y : FactorGen n (M.kind r)) :
    MvPolynomial.rename E.mark (ClosureDatum.edgeMatrices n N (E.factor.symm (.inr r))
      ((E.genEquiv n (.inr r)).symm x) ((E.genEquiv n (.inr r)).symm y)) =
        ClosureDatum.edgeMatrices n M r x y := by
  rw [ClosureDatum.edgeMatrices, genEquiv, edgeMatrix_cast n (E.kind_factor_symm (.inr r)),
    ClosureDatum.edgeMatrices, E.ends_eq, endValues_map]
  exact (ClosureDatum.edgeMatrix_map (MvPolynomial.rename E.mark : _ →ₐ[ℚ] _).toRingHom n _ _ x
    y).symm

/-- A sum over a choice with `1` on the arc. -/
theorem sum_index {A : Type} [AddCommMonoid A] (F : ∀ k, FactorGen n k → A)
    (hF : F (.inr (.inl ())) (0 : Fin 2) = 0) (γ : M.Index n) :
    ∑ r, F (N.kind r) (E.index γ r) = ∑ r, F (M.kind r) (γ r) := by
  have key : ∀ {k k' : Bool ⊕ (Unit ⊕ Unit)} (e : k = k') (x : FactorGen n k'),
      F k ((Equiv.cast (congrArg (FactorGen n) e)).symm x) = F k' x := by
    rintro k _ rfl x
    rfl
  rw [← E.factor.symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_unique]
  refine (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun r _ => ?_)).trans (zero_add _)
  · show F (N.kind (E.factor.symm (.inl ()))) (E.index γ (E.factor.symm (.inl ()))) = 0
    rw [E.factor_symm_inl]
    exact (congrArg (F (.inr (.inl ()))) (E.index_arc γ)).trans hF
  · rw [index_factor]
    exact key (E.kind_factor_symm (.inr r)) (γ r)

/-- A monomial in a renamed polynomial comes from one of the same degree. -/
theorem exists_mem_support_of_rename {ι κ : Type} {f : ι → κ} {s : ℤ} {P : MvPolynomial ι ℚ}
    {u : κ →₀ ℕ} (hu : u ∈ (s • MvPolynomial.rename f P).support) :
    ∃ w ∈ P.support, w.degree = u.degree := by
  obtain ⟨w, rfl, hw⟩ := MvPolynomial.coeff_rename_ne_zero f P u
    (MvPolynomial.mem_support_iff.1 (Finsupp.support_smul hu))
  exact ⟨w, MvPolynomial.mem_support_iff.2 hw, (Finsupp.degree_mapDomain _ _).symm⟩

/-- The erasing map keeps all degrees. -/
theorem isHomogeneous_erase (γ₀ : M.Index n) : IsHomogeneous n 0 0 0 (E.erase γ₀) := by
  intro e i j v hv
  rw [add_zero, add_zero, add_zero]
  refine hasTridegree_iff.2 fun γ u hu => ?_
  obtain ⟨w, hw, hwu⟩ := exists_mem_support_of_rename hu
  obtain ⟨h₁, h₂, h₃⟩ := hasTridegree_iff.1 hv _ w hw
  rw [E.sum_index (genParity n) rfl] at h₁
  rw [E.sum_index (genHeight n) rfl] at h₂
  rw [E.sum_index (genDeg n) rfl, hwu] at h₃
  exact ⟨h₁, h₂, h₃⟩

/-- Putting `1` on the arc keeps all degrees. -/
theorem isHomogeneous_extend (σ : M.Mark → N.Mark) (γ₀ : M.Index n) :
    IsHomogeneous n 0 0 0 (E.extend σ γ₀) := by
  intro e i j v hv
  rw [add_zero, add_zero, add_zero]
  refine hasTridegree_iff.2 fun δ u hu => ?_
  by_cases h : δ (.inr (.inl E.arc)) = (0 : Fin 2)
  · obtain ⟨γ, rfl⟩ := E.exists_index_eq h
    rw [extend_index] at hu
    obtain ⟨w, hw, hwu⟩ := exists_mem_support_of_rename hu
    obtain ⟨h₁, h₂, h₃⟩ := hasTridegree_iff.1 hv γ w hw
    rw [E.sum_index (genParity n) rfl, E.sum_index (genHeight n) rfl, E.sum_index (genDeg n) rfl,
      ← hwu]
    exact ⟨h₁, h₂, h₃⟩
  · rw [extend_of_ne _ _ _ _ h] at hu
    simp at hu

/-- A factor that is kept is not the arc. -/
theorem factor_symm_inr_ne (r : M.Position) : E.factor.symm (.inr r) ≠ .inr (.inl E.arc) := by
  rw [← E.factor_symm_inl]
  exact fun h => Sum.inr_ne_inl (E.factor.symm.injective h)

/-- The erasing map is a map of factorizations. -/
theorem erase_factorDifferential (γ₀ : M.Index n) (v : N.Chain n) :
    E.erase γ₀ (N.factorDifferential n v) = M.factorDifferential n (E.erase γ₀ v) := by
  rw [factorDifferential_eq_arc E.arc, map_add, map_add, erase_smul, erase_smul, erase_arcUp,
    map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X, E.mark_ends, sub_self, zero_smul,
    smul_zero, add_zero, add_zero, factorDifferential_eq_changeChain]
  refine E.erase_changeChain γ₀ (bidegree_of_update_ne_zero _) (Function.update_self ..)
    (fun r x y => ?_) v
  rw [Function.update_of_ne (E.factor_symm_inr_ne r), rename_factorMatrices]

/-- The erasing map is a map of complexes. -/
theorem erase_edgeDifferential (γ₀ : M.Index n) (v : N.Chain n) :
    E.erase γ₀ (N.edgeDifferential n v) = M.edgeDifferential n (E.erase γ₀ v) := by
  rw [edgeDifferential_eq_changeChain, edgeDifferential_eq_changeChain]
  exact E.erase_changeChain γ₀ (A := ClosureDatum.edgeMatrices n N)
    (B := ClosureDatum.edgeMatrices n M) (fun r x y h => edgeMatrix_ne_zero n _ _ x y h) rfl
    E.rename_edgeMatrices v

/-- The exchanges of basis elements in a factor that is kept. -/
theorem unitMatrix_genEquiv {A : Type} [CommRing A] (r : M.Position) (x y : FactorGen n (M.kind r))
    (s : M.Position) (u w : FactorGen n (M.kind s)) :
    unitMatrix (A := A) (G := fun r => FactorGen n (N.kind r)) (E.factor.symm (.inr r))
        ((E.genEquiv n (.inr r)).symm x) ((E.genEquiv n (.inr r)).symm y) (E.factor.symm (.inr s))
        ((E.genEquiv n (.inr s)).symm u) ((E.genEquiv n (.inr s)).symm w) =
      unitMatrix (G := fun r : M.Position => FactorGen n (M.kind r)) r x y s u w := by
  by_cases h : s = r
  · subst h
    rw [unitMatrix, unitMatrix, Function.update_self, Function.update_self]
    exact if_congr (and_congr (E.genEquiv n (.inr s)).symm.injective.eq_iff
      (E.genEquiv n (.inr s)).symm.injective.eq_iff) rfl rfl
  · rw [unitMatrix, unitMatrix, Function.update_of_ne h, Function.update_of_ne fun e =>
      h (Sum.inr_injective (E.factor.symm.injective e))]
    rfl

/-- The parities of the basis elements of a factor that is kept. -/
theorem bidegree_genEquiv_symm (r : M.Position) (x : FactorGen n (M.kind r)) :
    bidegree n (N.kind (E.factor.symm (.inr r))) ((E.genEquiv n (.inr r)).symm x) =
      bidegree n (M.kind r) x := by
  rw [← bidegree_cast n (E.kind_factor_symm (.inr r))]
  exact congrArg _ ((E.genEquiv n (.inr r)).apply_symm_apply x)

/-- An exchange in a factor that is kept changes only this factor. -/
theorem unitMatrix_arc {A : Type} [CommRing A] (r : M.Position)
    (x y : FactorGen n (N.kind (E.factor.symm (.inr r)))) :
    unitMatrix (A := A) (G := fun r => FactorGen n (N.kind r)) (E.factor.symm (.inr r)) x y
      (.inr (.inl E.arc)) = 0 :=
  Function.update_of_ne (E.factor_symm_inr_ne r).symm _ _

/-- The erasing map is the identity of the factors that are kept. -/
theorem erase_replaceGen (γ₀ : M.Index n) (r : M.Position) (x y : FactorGen n (M.kind r))
    (v : N.Chain n) :
    E.erase γ₀ (N.replaceGen n (E.factor.symm (.inr r)) ((E.genEquiv n (.inr r)).symm x)
      ((E.genEquiv n (.inr r)).symm y) v) = M.replaceGen n r x y (E.erase γ₀ v) := by
  rw [replaceGen_eq_changeChain, replaceGen_eq_changeChain, bidegree_genEquiv_symm,
    bidegree_genEquiv_symm]
  refine E.erase_changeChain γ₀ (fun s u w h => ?_) (E.unitMatrix_arc r _ _) (fun s u w => ?_) v
  · rw [unitMatrix_ne_zero (fun r => bidegree n (N.kind r)) _ _ _ s u w h, bidegree_genEquiv_symm,
      bidegree_genEquiv_symm]
  · rw [unitMatrix_genEquiv]
    exact map_unitMatrix (G := fun r : M.Position => FactorGen n (M.kind r))
      (MvPolynomial.rename E.mark : _ →ₐ[ℚ] _).toRingHom r x y s u w

/-- Putting `1` on the arc is the identity of the factors that are kept. -/
theorem extend_replaceGen (σ : M.Mark → N.Mark) (γ₀ : M.Index n) (r : M.Position)
    (x y : FactorGen n (M.kind r)) (w : M.Chain n) :
    E.extend σ γ₀ (M.replaceGen n r x y w) =
      N.replaceGen n (E.factor.symm (.inr r)) ((E.genEquiv n (.inr r)).symm x)
        ((E.genEquiv n (.inr r)).symm y) (E.extend σ γ₀ w) := by
  rw [replaceGen_eq_changeChain, replaceGen_eq_changeChain, bidegree_genEquiv_symm,
    bidegree_genEquiv_symm]
  refine E.extend_changeChain σ γ₀ (fun s u w h => ?_) (E.unitMatrix_arc r _ _) (fun s u w => ?_) w
  · rw [unitMatrix_ne_zero (fun r => bidegree n (N.kind r)) _ _ _ s u w h, bidegree_genEquiv_symm,
      bidegree_genEquiv_symm]
  · rw [unitMatrix_genEquiv]
    exact (map_unitMatrix (G := fun r : M.Position => FactorGen n (M.kind r))
      (MvPolynomial.rename σ : _ →ₐ[ℚ] _).toRingHom r x y s u w).symm

end ErasedArc

end FurtherTheorems.TangleCobordism
