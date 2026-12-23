/-
Framings of a linear map: the relative sign does not depend on the level at which two framings
are compared, it is not zero, and it is multiplicative.
-/
import Canon.Lemmas.InstantonFloer.RelSignNegRow
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The relative sign is a cocycle

Let `U0` and `T0` be linear subspaces and let `D` be linear on `U0`.  For two bordered extensions
`F` and `G` of one level that are bijective, the square matrix of `Border.compMatrix` is the
matrix of `1 + B A`, where `F G⁻¹ = 1 + A B` and `A` has a finite dimensional range.  So its
determinant is that of the restriction of `F G⁻¹` to any finite dimensional subspace that
contains this range, and hence it is multiplicative and not zero.  Adding unknowns and equations
at the end does not change it.  Consequently the relative sign of two framings of one index can be
computed at any common level, and it takes the values `1` and `-1` and multiplies along three
framings.

## Main results

* `SingularInstanton.det_restrict_one_add_comp`: the determinant of `1 + A B` on a finite
  dimensional subspace that contains the range of `A` is the determinant of `1 + B A`.
* `SingularInstanton.relSign_eq`: the relative sign at any common level.
* `SingularInstanton.relSign_mul`, `SingularInstanton.relSign_ne_zero`: the cocycle law and the
  non-vanishing.
-/

noncomputable section

namespace SingularInstanton

universe u v

/-- The determinant of `1 + A B` on a finite dimensional subspace that contains the range of `A`
is the determinant of `1 + B A`. -/
theorem det_restrict_one_add_comp {X Z : Type*} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] [AddCommGroup Z] [Module ℝ Z] (A : X →ₗ[ℝ] Z) (B : Z →ₗ[ℝ] X)
    (R : Submodule ℝ Z) [FiniteDimensional ℝ R] (hA : ∀ x, A x ∈ R) {E : Z →ₗ[ℝ] Z}
    (hE : E = LinearMap.id + A ∘ₗ B) (h : ∀ z ∈ R, E z ∈ R) :
    LinearMap.det (E.restrict h) = LinearMap.det (LinearMap.id + B ∘ₗ A) := by
  classical
  have h1 : E.restrict h = LinearMap.id + (A.codRestrict R hA) ∘ₗ (B ∘ₗ R.subtype) := by
    ext z
    simp [hE]
  have h2 : B ∘ₗ A = (B ∘ₗ R.subtype) ∘ₗ (A.codRestrict R hA) := by
    ext x
    simp
  rw [h1, h2]
  set A' := A.codRestrict R hA
  set B' := B ∘ₗ R.subtype
  rw [← LinearMap.det_toMatrix (Module.finBasis ℝ R),
    ← LinearMap.det_toMatrix (Module.finBasis ℝ X), map_add, map_add, LinearMap.toMatrix_id,
    LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp (Module.finBasis ℝ R) (Module.finBasis ℝ X) (Module.finBasis ℝ R),
    LinearMap.toMatrix_comp (Module.finBasis ℝ X) (Module.finBasis ℝ R) (Module.finBasis ℝ X),
    Matrix.det_one_add_mul_comm]

variable {U : Type u} {T : Type v} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

namespace Border

section Level

variable (hD : IsLinearMap ℝ fun u : U0 => D u) {μ ν : ℕ}

/-- The unknowns in `U0` whose image under `D` lies in `T0`, as a subspace of `U0`. -/
private def domain (T0 : Submodule ℝ T) : Submodule ℝ U0 :=
  T0.comap (IsLinearMap.mk' _ hD)

/-- The bordered map, as a linear map. -/
private def extendLinear {ψ : Fin μ → T} {Q : U → Fin ν → ℝ} (M : Matrix (Fin ν) (Fin μ) ℝ)
    (hψ : ∀ j, ψ j ∈ T0) (hQ : IsLinearMap ℝ fun u : U0 => Q u) :
    domain hD T0 × (Fin μ → ℝ) →ₗ[ℝ] T0 × (Fin ν → ℝ) :=
  LinearMap.prod
    (LinearMap.codRestrict T0
      (LinearMap.coprod (IsLinearMap.mk' _ hD ∘ₗ (domain hD T0).subtype)
        (Fintype.linearCombination ℝ ψ))
      fun x => T0.add_mem x.1.2
        (show ∑ j, x.2 j • ψ j ∈ T0 from T0.sum_mem fun j _ => T0.smul_mem _ (hψ j)))
    (LinearMap.coprod (IsLinearMap.mk' _ hQ ∘ₗ (domain hD T0).subtype) M.mulVecLin)

private theorem coe_extendLinear {ψ : Fin μ → T} {Q : U → Fin ν → ℝ}
    (M : Matrix (Fin ν) (Fin μ) ℝ) (hψ : ∀ j, ψ j ∈ T0) (hQ : IsLinearMap ℝ fun u : U0 => Q u)
    (x : domain hD T0 × (Fin μ → ℝ)) :
    (((extendLinear hD M hψ hQ x).1 : T), (extendLinear hD M hψ hQ x).2) =
      extend D ψ Q M (((x.1 : U0) : U), x.2) :=
  rfl

/-- A bordered map with exactly one admitted solution for each admitted right-hand side. -/
structure IsUniquelySolvable (D : U → T) (U0 : Submodule ℝ U) (T0 : Submodule ℝ T)
    (ψ : Fin μ → T) (Q : U → Fin ν → ℝ) (M : Matrix (Fin ν) (Fin μ) ℝ) : Prop where
  mem : ∀ j, ψ j ∈ T0
  isLinearMap : IsLinearMap ℝ fun u : U0 => Q u
  existsUnique : ∀ f ∈ T0, ∀ y, ∃! x : U × (Fin μ → ℝ), x.1 ∈ U0 ∧ extend D ψ Q M x = (f, y)

variable {ψ ψ' ψ'' : Fin μ → T} {Q Q' Q'' : U → Fin ν → ℝ} {M M' M'' : Matrix (Fin ν) (Fin μ) ℝ}

include hD in
private theorem extendLinear_bijective (h : IsUniquelySolvable D U0 T0 ψ Q M) :
    Function.Bijective (extendLinear hD M h.mem h.isLinearMap) := by
  refine ⟨fun x y hxy => ?_, fun w => ?_⟩
  · have e := (h.existsUnique _ (extendLinear hD M h.mem h.isLinearMap x).1.2
      (extendLinear hD M h.mem h.isLinearMap x).2).unique
      (y₁ := (((x.1 : U0) : U), x.2)) (y₂ := (((y.1 : U0) : U), y.2))
      ⟨x.1.1.2, (coe_extendLinear hD M h.mem h.isLinearMap x).symm⟩
      ⟨y.1.1.2, by rw [hxy]; exact (coe_extendLinear hD M h.mem h.isLinearMap y).symm⟩
    obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ e
    exact Prod.ext (Subtype.ext (Subtype.ext e1)) e2
  · obtain ⟨⟨u, p⟩, ⟨hu, hx⟩, -⟩ := h.existsUnique _ w.1.2 w.2
    have h1 : D u + ∑ j, p j • ψ j = (w.1 : T) := congrArg Prod.fst hx
    have hDu : D u ∈ T0 := by
      rw [eq_sub_of_add_eq h1]
      exact T0.sub_mem w.1.2 (T0.sum_mem fun j _ => T0.smul_mem _ (h.mem j))
    refine ⟨(⟨⟨u, hu⟩, hDu⟩, p), ?_⟩
    have e : (((extendLinear hD M h.mem h.isLinearMap (⟨⟨u, hu⟩, hDu⟩, p)).1 : T),
        (extendLinear hD M h.mem h.isLinearMap (⟨⟨u, hu⟩, hDu⟩, p)).2) = ((w.1 : T), w.2) :=
      (coe_extendLinear hD M h.mem h.isLinearMap _).trans hx
    exact Prod.ext (Subtype.ext (Prod.mk.injEq .. ▸ e).1) (Prod.mk.injEq .. ▸ e).2

/-- The bordered map as an equivalence. -/
private def extendEquiv (h : IsUniquelySolvable D U0 T0 ψ Q M) :
    (domain hD T0 × (Fin μ → ℝ)) ≃ₗ[ℝ] T0 × (Fin ν → ℝ) :=
  LinearEquiv.ofBijective _ (extendLinear_bijective hD h)

private theorem solve_eq_extendEquiv_symm (h : IsUniquelySolvable D U0 T0 ψ Q M)
    (w : T0 × (Fin ν → ℝ)) :
    solve D (U0 : Set U) ψ Q M ((w.1 : T), w.2) =
      (((((extendEquiv hD h).symm w).1 : U0) : U), ((extendEquiv hD h).symm w).2) := by
  refine solve_eq (h.existsUnique _ w.1.2 w.2) ⟨((extendEquiv hD h).symm w).1.1.2, ?_⟩
  rw [← coe_extendLinear hD M h.mem h.isLinearMap ((extendEquiv hD h).symm w),
    show extendLinear hD M h.mem h.isLinearMap ((extendEquiv hD h).symm w) = w from
      (extendEquiv hD h).apply_symm_apply w]

/-- The finite rank part `W` of the difference of two bordered maps. -/
private def differenceIn (h : IsUniquelySolvable D U0 T0 ψ Q M)
    (h' : IsUniquelySolvable D U0 T0 ψ' Q' M') :
    (Fin μ ⊕ Fin ν → ℝ) →ₗ[ℝ] T0 × (Fin ν → ℝ) :=
  LinearMap.prod
    (Fintype.linearCombination ℝ (fun j => (⟨ψ j - ψ' j, T0.sub_mem (h.mem j) (h'.mem j)⟩ : T0))
      ∘ₗ LinearMap.funLeft ℝ ℝ Sum.inl)
    (LinearMap.funLeft ℝ ℝ Sum.inr)

/-- The part `V` of the difference of two bordered maps. -/
private def differenceOut (h : IsUniquelySolvable D U0 T0 ψ Q M)
    (h' : IsUniquelySolvable D U0 T0 ψ' Q' M') :
    domain hD T0 × (Fin μ → ℝ) →ₗ[ℝ] (Fin μ ⊕ Fin ν → ℝ) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin μ) (Fin ν) ℝ ℝ).symm.toLinearMap ∘ₗ
    LinearMap.prod (LinearMap.snd ℝ _ _)
      (LinearMap.coprod ((IsLinearMap.mk' _ h.isLinearMap - IsLinearMap.mk' _ h'.isLinearMap) ∘ₗ
        (domain hD T0).subtype) (M - M').mulVecLin)

/-- The composite `F G⁻¹` of two bordered maps. -/
private def quotientMap (h : IsUniquelySolvable D U0 T0 ψ Q M)
    (h' : IsUniquelySolvable D U0 T0 ψ' Q' M') : T0 × (Fin ν → ℝ) →ₗ[ℝ] T0 × (Fin ν → ℝ) :=
  (extendEquiv hD h).toLinearMap ∘ₗ (extendEquiv hD h').symm.toLinearMap

private theorem quotientMap_eq (h : IsUniquelySolvable D U0 T0 ψ Q M)
    (h' : IsUniquelySolvable D U0 T0 ψ' Q' M') :
    quotientMap hD h h' = LinearMap.id + differenceIn h h' ∘ₗ
      (differenceOut hD h h' ∘ₗ (extendEquiv hD h').symm.toLinearMap) := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨x, rfl⟩ := (extendEquiv hD h').surjective w
  have e : quotientMap hD h h' (extendEquiv hD h' x) = extendLinear hD M h.mem h.isLinearMap x := by
    simp [quotientMap, extendEquiv]
  rw [e, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  change extendLinear hD M h.mem h.isLinearMap x =
    extendLinear hD M' h'.mem h'.isLinearMap x + differenceIn h h' (differenceOut hD h h' x)
  refine Prod.ext (Subtype.ext ?_) (funext fun i => ?_)
  · simp [differenceIn, differenceOut, extendLinear, Fintype.linearCombination_apply,
      LinearMap.funLeft, smul_sub, Finset.sum_sub_distrib,
      LinearEquiv.sumArrowLequivProdArrow, Equiv.sumArrowEquivProdArrow,
      LinearMap.codRestrict]
  · simp [differenceIn, differenceOut, extendLinear, LinearMap.funLeft,
      LinearEquiv.sumArrowLequivProdArrow, Equiv.sumArrowEquivProdArrow]
    ring

private theorem compMatrix_eq_toMatrix' (h : IsUniquelySolvable D U0 T0 ψ Q M)
    (h' : IsUniquelySolvable D U0 T0 ψ' Q' M') :
    compMatrix D (U0 : Set U) ψ ψ' Q Q' M M' = LinearMap.toMatrix' (LinearMap.id +
      (differenceOut hD h h' ∘ₗ (extendEquiv hD h').symm.toLinearMap) ∘ₗ differenceIn h h') := by
  ext l k
  rw [LinearMap.toMatrix'_apply]
  have hk : ((((differenceIn h h' (Pi.single k 1)).1 : T0) : T),
      (differenceIn h h' (Pi.single k 1)).2) =
      Sum.elim (fun j => (ψ j - ψ' j, (0 : Fin ν → ℝ)))
        (fun i => ((0 : T), Pi.single i (1 : ℝ))) k := by
    rcases k with j | i <;> refine Prod.ext ?_ (funext fun r => ?_) <;>
      simp [differenceIn, Fintype.linearCombination_apply, LinearMap.funLeft, Pi.single_apply,
        eq_comm]
  rw [compMatrix, Matrix.of_apply, ← hk, solve_eq_extendEquiv_symm hD h']
  rcases l with j | i <;>
    simp [differenceOut, LinearEquiv.sumArrowLequivProdArrow, Equiv.sumArrowEquivProdArrow,
      Matrix.one_apply, Pi.single_apply, Matrix.sub_mulVec]

include hD in
/-- At one level the determinants of the comparison matrices multiply. -/
theorem IsUniquelySolvable.det_compMatrix_mul (h : IsUniquelySolvable D U0 T0 ψ Q M)
    (h' : IsUniquelySolvable D U0 T0 ψ' Q' M') (h'' : IsUniquelySolvable D U0 T0 ψ'' Q'' M'') :
    (compMatrix D (U0 : Set U) ψ ψ' Q Q' M M').det *
        (compMatrix D (U0 : Set U) ψ' ψ'' Q' Q'' M' M'').det =
      (compMatrix D (U0 : Set U) ψ ψ'' Q Q'' M M'').det := by
  rw [compMatrix_eq_toMatrix' hD h h', compMatrix_eq_toMatrix' hD h' h'',
    compMatrix_eq_toMatrix' hD h h'', LinearMap.det_toMatrix', LinearMap.det_toMatrix',
    LinearMap.det_toMatrix']
  let R : Submodule ℝ (T0 × (Fin ν → ℝ)) := LinearMap.range (differenceIn h h') ⊔
    LinearMap.range (differenceIn h' h'') ⊔ LinearMap.range (differenceIn h h'')
  have m1 : ∀ x, differenceIn h h' x ∈ R := fun x =>
    (le_sup_left.trans le_sup_left : LinearMap.range (differenceIn h h') ≤ R) ⟨x, rfl⟩
  have m2 : ∀ x, differenceIn h' h'' x ∈ R := fun x =>
    (le_sup_right.trans le_sup_left : LinearMap.range (differenceIn h' h'') ≤ R) ⟨x, rfl⟩
  have m3 : ∀ x, differenceIn h h'' x ∈ R := fun x =>
    (le_sup_right : LinearMap.range (differenceIn h h'') ≤ R) ⟨x, rfl⟩
  have k1 : ∀ z ∈ R, quotientMap hD h h' z ∈ R := fun z hz => by
    rw [quotientMap_eq]; exact R.add_mem hz (m1 _)
  have k2 : ∀ z ∈ R, quotientMap hD h' h'' z ∈ R := fun z hz => by
    rw [quotientMap_eq]; exact R.add_mem hz (m2 _)
  have k3 : ∀ z ∈ R, quotientMap hD h h'' z ∈ R := fun z hz => by
    rw [quotientMap_eq]; exact R.add_mem hz (m3 _)
  rw [← det_restrict_one_add_comp _ _ R m1 (quotientMap_eq hD h h') k1,
    ← det_restrict_one_add_comp _ _ R m2 (quotientMap_eq hD h' h'') k2,
    ← det_restrict_one_add_comp _ _ R m3 (quotientMap_eq hD h h'') k3, ← LinearMap.det_comp]
  congr 1
  ext z <;> simp [quotientMap]

include hD in
/-- The comparison matrix of a uniquely solvable border with itself has determinant `1`. -/
theorem IsUniquelySolvable.det_compMatrix_self (h : IsUniquelySolvable D U0 T0 ψ Q M) :
    (compMatrix D (U0 : Set U) ψ ψ Q Q M M).det = 1 := by
  have h0 : solve D (U0 : Set U) ψ Q M (0, 0) = 0 := by
    refine solve_eq (h.existsUnique _ T0.zero_mem 0) ⟨U0.zero_mem, ?_⟩
    have hQ : Q 0 = 0 := h.isLinearMap.map_zero
    have hD0 : D 0 = 0 := hD.map_zero
    simp [extend, hQ, hD0]
  rw [compMatrix_self ψ Q M h0, Matrix.det_fromBlocks_zero₂₁]
  simp

include hD in
/-- The comparison matrix of two uniquely solvable borders of one level is invertible. -/
theorem IsUniquelySolvable.det_compMatrix_ne_zero (h : IsUniquelySolvable D U0 T0 ψ Q M)
    (h' : IsUniquelySolvable D U0 T0 ψ' Q' M') :
    (compMatrix D (U0 : Set U) ψ ψ' Q Q' M M').det ≠ 0 := fun e => by
  have := h.det_compMatrix_mul hD h' h
  rw [e, zero_mul, h.det_compMatrix_self hD] at this
  exact zero_ne_one this

end Level

omit [AddCommGroup U] [Module ℝ U] [Module ℝ T] in
/-- The vectors of a border brought to `μ + r` unknowns, in the first `μ`, are those of the
border brought to `μ` unknowns. -/
theorem padψ_add_castAdd (b : Border U T) {μ : ℕ} (r : ℕ) (j : Fin μ) :
    b.padψ (μ + r) (Fin.castAdd r j) = b.padψ μ j :=
  rfl

omit [AddCommGroup U] [Module ℝ U] [Module ℝ T] in
/-- The vectors of a border brought to `μ + r` unknowns are zero beyond `μ`, for `μ` at least the
number of unknowns of the border. -/
theorem padψ_add_natAdd (b : Border U T) {μ : ℕ} (hμ : b.m ≤ μ) (r : ℕ) (j : Fin r) :
    b.padψ (μ + r) (Fin.natAdd μ j) = 0 := by
  simp only [padψ, Fin.val_natAdd]
  exact dif_neg (by omega)

omit [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] in
/-- The functions of a border brought to `ν + r` equations, in the first `ν`, are those of the
border brought to `ν` equations. -/
theorem padQ_add_castAdd (b : Border U T) {ν : ℕ} (r : ℕ) (u : U) (i : Fin ν) :
    b.padQ (ν + r) u (Fin.castAdd r i) = b.padQ ν u i :=
  rfl

omit [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] in
/-- The functions of a border brought to `ν + r` equations are zero beyond `ν`, for `ν` at least
the number of equations of the border. -/
theorem padQ_add_natAdd (b : Border U T) {ν : ℕ} (hν : b.n ≤ ν) (r : ℕ) (u : U) (i : Fin r) :
    b.padQ (ν + r) u (Fin.natAdd ν i) = 0 := by
  simp only [padQ, Fin.val_natAdd]
  exact dif_neg (by omega)

omit [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] in
/-- The matrix of a border brought to the level `(μ + r, ν + r)` from the level `(μ, ν)` is
block diagonal, with an identity in the new rows and columns. -/
theorem padM_add (b : Border U T) {μ ν a : ℕ} (hμ : μ = b.m + a) (hν : ν = b.n + a) (r : ℕ) :
    (∀ i j, b.padM (μ + r) (ν + r) (Fin.castAdd r i) (Fin.castAdd r j) = b.padM μ ν i j) ∧
      (∀ i j, b.padM (μ + r) (ν + r) (Fin.castAdd r i) (Fin.natAdd μ j) = 0) ∧
      (∀ i j, b.padM (μ + r) (ν + r) (Fin.natAdd ν i) (Fin.castAdd r j) = 0) ∧
      ∀ i j, b.padM (μ + r) (ν + r) (Fin.natAdd ν i) (Fin.natAdd μ j) =
        (if i = j then 1 else 0 : ℝ) := by
  refine ⟨fun i j => rfl, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · have := i.isLt
    simp only [padM, Matrix.of_apply, Fin.val_castAdd, Fin.val_natAdd]
    split_ifs <;> first | rfl | omega
  · have := j.isLt
    simp only [padM, Matrix.of_apply, Fin.val_castAdd, Fin.val_natAdd]
    split_ifs <;> first | rfl | omega
  · simp only [padM, Matrix.of_apply, Fin.val_natAdd, Fin.ext_iff]
    split_ifs <;> first | rfl | omega

/-- A framing brought to a level with the same number of added unknowns and equations is
uniquely solvable. -/
theorem IsFraming.isUniquelySolvable_pad {b : Border U T} (hb : b.IsFraming D U0 T0 Q0)
    {μ ν : ℕ} (r : ℕ) (hμ : μ = b.m + r) (hν : ν = b.n + r) :
    IsUniquelySolvable D U0 T0 (b.padψ μ) (b.padQ ν) (b.padM μ ν) where
  mem := hb.padψ_mem T0.zero_mem μ
  isLinearMap := by
    constructor
    · intro u v
      funext i
      simp only [padQ, Pi.add_apply, Submodule.coe_add]
      split
      · exact congrFun (hb.2.2.1 u u.2 v v.2) _
      · simp
    · intro c u
      funext i
      simp only [padQ, Pi.smul_apply, Submodule.coe_smul]
      split
      · exact congrFun (hb.2.2.2.1 c u u.2) _
      · simp
  existsUnique := fun _ hf y => hb.existsUnique_pad_of_eq r hμ hν hf y

omit [AddCommGroup U] [Module ℝ U] in
/-- The extended map of a border brought to the level `(μ + r, ν + r)` from the level `(μ, ν)`. -/
theorem extend_pad_add (D : U → T) (b : Border U T) {μ ν a : ℕ} (hμ : μ = b.m + a)
    (hν : ν = b.n + a) (r : ℕ) (u : U) (p : Fin μ → ℝ) (z : Fin r → ℝ) :
    extend D (b.padψ (μ + r)) (b.padQ (ν + r)) (b.padM (μ + r) (ν + r)) (u, Fin.append p z) =
      ((extend D (b.padψ μ) (b.padQ ν) (b.padM μ ν) (u, p)).1,
        Fin.append (extend D (b.padψ μ) (b.padQ ν) (b.padM μ ν) (u, p)).2 z) := by
  obtain ⟨h1, h2, h3, h4⟩ := padM_add b hμ hν r
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp [extend, Fin.sum_univ_add, padψ_add_castAdd, padψ_add_natAdd b (by omega : b.m ≤ μ)]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [extend, Matrix.mulVec, dotProduct, Fin.sum_univ_add, h1, h2, padQ_add_castAdd]
    · simp [extend, Matrix.mulVec, dotProduct, Fin.sum_univ_add, h3, h4,
        padQ_add_natAdd b (by omega : b.n ≤ ν)]

/-- Adding unknowns and equations at the end of two framings of one level does not change the
determinant of their comparison matrix. -/
theorem det_compMatrix_pad_add (hD : IsLinearMap ℝ fun u : U0 => D u) {f g : Border U T}
    (hg : g.IsFraming D U0 T0 Q0) (hf : f.IsFraming D U0 T0 Q0) {μ ν a b : ℕ}
    (hfμ : μ = f.m + a) (hfν : ν = f.n + a) (hgμ : μ = g.m + b) (hgν : ν = g.n + b) (r : ℕ) :
    (compMatrix D (U0 : Set U) (f.padψ (μ + r)) (g.padψ (μ + r)) (f.padQ (ν + r))
        (g.padQ (ν + r)) (f.padM (μ + r) (ν + r)) (g.padM (μ + r) (ν + r))).det =
      (compMatrix D (U0 : Set U) (f.padψ μ) (g.padψ μ) (f.padQ ν) (g.padQ ν) (f.padM μ ν)
        (g.padM μ ν)).det := by
  have H := hg.isUniquelySolvable_pad b hgμ hgν
  obtain ⟨f1, f2, f3, f4⟩ := padM_add f hfμ hfν r
  obtain ⟨g1, g2, g3, g4⟩ := padM_add g hgμ hgν r
  have hsolve : ∀ (t : T), t ∈ T0 → ∀ (y : Fin ν → ℝ) (z : Fin r → ℝ),
      solve D (U0 : Set U) (g.padψ (μ + r)) (g.padQ (ν + r)) (g.padM (μ + r) (ν + r))
          (t, Fin.append y z) =
        ((solve D (U0 : Set U) (g.padψ μ) (g.padQ ν) (g.padM μ ν) (t, y)).1,
          Fin.append (solve D (U0 : Set U) (g.padψ μ) (g.padQ ν) (g.padM μ ν) (t, y)).2 z) := by
    intro t ht y z
    obtain ⟨hu, hx⟩ := solve_spec (H.existsUnique t ht y).exists
    refine solve_eq ((hg.isUniquelySolvable_pad (b + r) (by omega) (by omega)).existsUnique t ht _)
      ⟨hu, ?_⟩
    rw [extend_pad_add D g hgμ hgν r, hx]
  have hzero : solve D (U0 : Set U) (g.padψ μ) (g.padQ ν) (g.padM μ ν) (0, 0) = 0 := by
    refine solve_eq (H.existsUnique 0 T0.zero_mem 0) ⟨U0.zero_mem, ?_⟩
    have hQ : g.padQ ν 0 = 0 := H.isLinearMap.map_zero
    have hD0 : D 0 = 0 := hD.map_zero
    simp [extend, hQ, hD0]
  have happ : (0 : Fin (ν + r) → ℝ) = Fin.append 0 0 := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have hi : ∀ i : Fin ν, (Pi.single (Fin.castAdd r i) 1 : Fin (ν + r) → ℝ) =
      Fin.append (Pi.single i 1) 0 := fun i => by
    funext k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp [Pi.single_apply, Fin.ext_iff]
    omega
  have hi' : ∀ i : Fin r, (Pi.single (Fin.natAdd ν i) 1 : Fin (ν + r) → ℝ) =
      Fin.append 0 (Pi.single i 1) := fun i => by
    funext k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp [Pi.single_apply, Fin.ext_iff]
    omega
  let e : (Fin μ ⊕ Fin ν) ⊕ (Fin r ⊕ Fin r) ≃ Fin (μ + r) ⊕ Fin (ν + r) :=
    (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)
  rw [← Matrix.det_submatrix_equiv_self e]
  have hblock : (compMatrix D (U0 : Set U) (f.padψ (μ + r)) (g.padψ (μ + r)) (f.padQ (ν + r))
        (g.padQ (ν + r)) (f.padM (μ + r) (ν + r)) (g.padM (μ + r) (ν + r))).submatrix e e =
      Matrix.fromBlocks (compMatrix D (U0 : Set U) (f.padψ μ) (g.padψ μ) (f.padQ ν) (g.padQ ν)
          (f.padM μ ν) (g.padM μ ν)) 0 0
        (Matrix.fromBlocks 1 (1 : Matrix (Fin r) (Fin r) ℝ) 0 1) := by
    have hf0 : ∀ j, f.padψ μ j - g.padψ μ j ∈ T0 := fun j =>
      T0.sub_mem ((hf.isUniquelySolvable_pad a hfμ hfν).mem j) (H.mem j)
    have hQf : f.padQ ν 0 = 0 := (hf.isUniquelySolvable_pad a hfμ hfν).isLinearMap.map_zero
    have hQg : g.padQ ν 0 = 0 := H.isLinearMap.map_zero
    ext l k
    rcases k with (j | i) | (j | i)
    · rcases l with (j' | i') | (j' | i') <;>
        simp [e, compMatrix, padψ_add_castAdd, happ, hsolve _ (hf0 j), Matrix.one_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_add, f1, f2, f3, f4, g1, g2, g3, g4,
          padQ_add_castAdd, padQ_add_natAdd f (by omega : f.n ≤ ν),
          padQ_add_natAdd g (by omega : g.n ≤ ν), Fin.ext_iff]
      all_goals omega
    · rcases l with (j' | i') | (j' | i') <;>
        simp [e, compMatrix, hi, hsolve _ T0.zero_mem, Matrix.one_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_add, f1, f2, f3, f4, g1, g2, g3, g4,
          padQ_add_castAdd, padQ_add_natAdd f (by omega : f.n ≤ ν),
          padQ_add_natAdd g (by omega : g.n ≤ ν), Fin.ext_iff]
      all_goals omega
    · rcases l with (j' | i') | (j' | i') <;>
        simp [e, compMatrix, padψ_add_natAdd f (by omega : f.m ≤ μ),
          padψ_add_natAdd g (by omega : g.m ≤ μ), happ, hsolve _ T0.zero_mem, hzero,
          Matrix.one_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add, f1, f2, f3, f4, g1, g2,
          g3, g4, padQ_add_castAdd, padQ_add_natAdd f (by omega : f.n ≤ ν),
          padQ_add_natAdd g (by omega : g.n ≤ ν), hQf, hQg, Fin.ext_iff]
      all_goals omega
    · rcases l with (j' | i') | (j' | i') <;>
        simp [e, compMatrix, hi', hsolve _ T0.zero_mem, hzero, Matrix.one_apply, Pi.single_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_add, f1, f2, f3, f4, g1, g2, g3, g4,
          padQ_add_castAdd, padQ_add_natAdd f (by omega : f.n ≤ ν),
          padQ_add_natAdd g (by omega : g.n ≤ ν), hQf, hQg, Fin.ext_iff]
      all_goals omega
  rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁]
  simp

end Border

/-- The relative sign of two framings of one index is the sign of the determinant of their
comparison matrix at any common level. -/
theorem relSign_eq (hD : IsLinearMap ℝ fun u : U0 => D u) {f g : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0) {μ ν a b : ℕ}
    (hfμ : μ = f.m + a) (hfν : ν = f.n + a) (hgμ : μ = g.m + b) (hgν : ν = g.n + b) :
    relSign D (U0 : Set U) T0 Q0 f g =
      (SignType.sign (Border.compMatrix D (U0 : Set U) (f.padψ μ) (g.padψ μ) (f.padQ ν)
        (g.padQ ν) (f.padM μ ν) (g.padM μ ν)).det : ℤ) := by
  have hidx : f.n + g.m = g.n + f.m := by omega
  rw [relSign, if_pos ⟨hf, hg, hidx⟩]
  have h1 := Border.det_compMatrix_pad_add hD hg hf (a := g.m) (b := f.m) (μ := f.m + g.m)
    (ν := f.n + g.m) rfl rfl (by omega) hidx μ
  have h2 := Border.det_compMatrix_pad_add hD hg hf hfμ hfν hgμ hgν (f.m + g.m)
  obtain ⟨μ', hμ', hμ''⟩ : ∃ k, f.m + g.m + μ = k ∧ μ + (f.m + g.m) = k := ⟨_, rfl, by omega⟩
  obtain ⟨ν', hν', hν''⟩ : ∃ k, f.n + g.m + μ = k ∧ ν + (f.m + g.m) = k := ⟨_, rfl, by omega⟩
  rw [hμ', hν'] at h1
  rw [hμ'', hν''] at h2
  rw [← h1, h2]

/-- The relative sign of two framings of one index is not zero. -/
theorem relSign_ne_zero (hD : IsLinearMap ℝ fun u : U0 => D u) {f g : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0) (h : f.n + g.m = g.n + f.m) :
    relSign D (U0 : Set U) T0 Q0 f g ≠ 0 := by
  rw [relSign_eq hD hf hg (a := g.m) (b := f.m) rfl rfl (by omega) h]
  have h0 := Border.IsUniquelySolvable.det_compMatrix_ne_zero hD
    (hf.isUniquelySolvable_pad g.m rfl rfl) (hg.isUniquelySolvable_pad f.m (by omega) h)
  rcases lt_or_gt_of_ne h0 with h' | h' <;> simp [h']

/-- The relative signs of three framings of one index multiply. -/
theorem relSign_mul (hD : IsLinearMap ℝ fun u : U0 => D u) {f g k : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0) (hk : k.IsFraming D U0 T0 Q0)
    (h : f.n + g.m = g.n + f.m) (h' : g.n + k.m = k.n + g.m) :
    relSign D (U0 : Set U) T0 Q0 f g * relSign D (U0 : Set U) T0 Q0 g k =
      relSign D (U0 : Set U) T0 Q0 f k := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = f.m + g.m + k.m := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = f.n + (g.m + k.m) := ⟨_, rfl⟩
  have a1 : μ = f.m + (g.m + k.m) := by omega
  have b1 : μ = g.m + (f.m + k.m) := by omega
  have b2 : ν = g.n + (f.m + k.m) := by omega
  have c1 : μ = k.m + (f.m + g.m) := by omega
  have c2 : ν = k.n + (f.m + g.m) := by omega
  rw [relSign_eq hD hf hg a1 hν b1 b2, relSign_eq hD hg hk b1 b2 c1 c2,
    relSign_eq hD hf hk a1 hν c1 c2, ← Border.IsUniquelySolvable.det_compMatrix_mul hD
      (hf.isUniquelySolvable_pad _ a1 hν) (hg.isUniquelySolvable_pad _ b1 b2)
      (hk.isUniquelySolvable_pad _ c1 c2), sign_mul]
  push_cast
  rfl

end SingularInstanton
