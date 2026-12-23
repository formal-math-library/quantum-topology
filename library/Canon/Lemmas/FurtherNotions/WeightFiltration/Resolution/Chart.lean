/-
Local coordinates at the points of an affine variety.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Span

/-!
# Local coordinates at a point of an affine variety

Let `A` be a commutative algebra over `ℂ`.  A homomorphism `φ : A →ₐ[ℂ] ℂ` is a point of the affine
variety with the ring of functions `A`.  Local coordinates at this point are functions `x i` that
generate its maximal ideal locally and have independent differentials there, as is seen from
derivations of `A`.  So a point with local coordinates is a smooth point.

## Main definitions

* `FurtherNotions.WeightFiltration.IsChart φ x`: the functions `x i` are local coordinates at `φ`.
* `FurtherNotions.WeightFiltration.IsIndependentAt φ y`: the functions `y i` have independent
  differentials at `φ`.

## Main statements

* `FurtherNotions.WeightFiltration.IsChart.of_det_ne_zero`: as many functions as there are local
  coordinates, with independent differentials, are local coordinates.
* `FurtherNotions.WeightFiltration.IsChart.exists_extend`: functions with independent differentials are
  a part of a system of local coordinates.
-/

open Matrix

namespace FurtherNotions.WeightFiltration

variable {A : Type*} [CommRing A] [Algebra ℂ A] {κ ι : Type*} {φ : A →ₐ[ℂ] ℂ} {x : κ → A}

/-- The functions `x i` are **local coordinates** at the point `φ`: they vanish there, they have
dual derivations up to a function that is not zero there, and they generate the maximal ideal of the
point locally. -/
def IsChart (φ : A →ₐ[ℂ] ℂ) (x : κ → A) : Prop :=
  (∀ i, φ (x i) = 0) ∧
    (∃ (u : A) (D : κ → Derivation ℂ A A), φ u ≠ 0 ∧ (∀ i, D i (x i) = u) ∧
      ∀ i j, i ≠ j → D i (x j) = 0) ∧
    ∀ a, φ a = 0 → ∃ v, φ v ≠ 0 ∧ v * a ∈ Ideal.span (Set.range x)

/-- A linear combination of derivations acts as one expects. -/
theorem sum_smul_derivation_apply (s : Finset κ) (a : κ → A) (D : κ → Derivation ℂ A A) (b : A) :
    (∑ k ∈ s, a k • D k) b = ∑ k ∈ s, a k * D k b := by
  have h := congr_fun (map_sum (Derivation.coeFnAddMonoidHom (R := ℂ) (A := A) (M := A))
    (fun k => a k • D k) s) b
  rw [Finset.sum_apply] at h
  exact h

/-- The value at `φ` of a derivative of `v * a` when `a` vanishes at `φ`. -/
theorem eval_derivation_mul (D : Derivation ℂ A A) (v : A) {a : A} (ha : φ a = 0) :
    φ (D (v * a)) = φ v * φ (D a) := by
  rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, ha, zero_mul,
    add_zero]

/-- Functions with independent differentials that generate the maximal ideal of a point locally are
local coordinates. -/
theorem isChart_of_det_ne_zero [Fintype κ] [DecidableEq κ] (hx : ∀ i, φ (x i) = 0)
    (D : κ → Derivation ℂ A A) (hD : (Matrix.of fun i j => φ (D i (x j))).det ≠ 0)
    (h : ∀ a, φ a = 0 → ∃ v, φ v ≠ 0 ∧ v * a ∈ Ideal.span (Set.range x)) : IsChart φ x := by
  set J : Matrix κ κ A := Matrix.of fun i j => D i (x j) with hJ
  have key : ∀ i j, (∑ k, J.adjugate i k • D k) (x j) = J.det * (1 : Matrix κ κ A) i j := by
    intro i j
    have : (J.adjugate * J) i j = (J.det • (1 : Matrix κ κ A)) i j := by rw [adjugate_mul]
    rw [Matrix.mul_apply, Matrix.smul_apply] at this
    rw [sum_smul_derivation_apply]
    exact this
  refine ⟨hx, ⟨J.det, fun i => ∑ k, J.adjugate i k • D k, ?_, fun i => ?_, fun i j hij => ?_⟩, h⟩
  · have : φ J.det = (Matrix.of fun i j => φ (D i (x j))).det := by
      rw [← AlgHom.coe_toRingHom, RingHom.map_det]
      rfl
    rwa [this]
  · rw [key, Matrix.one_apply_eq, mul_one]
  · rw [key, Matrix.one_apply_ne hij, mul_zero]

/-- **Change of coordinates**: as many functions as there are local coordinates, with independent
differentials, are local coordinates. -/
theorem IsChart.of_det_ne_zero [Fintype κ] [DecidableEq κ] (h : IsChart φ x) {y : κ → A}
    (hy : ∀ i, φ (y i) = 0) (D : κ → Derivation ℂ A A)
    (hD : (Matrix.of fun i j => φ (D i (y j))).det ≠ 0) : IsChart φ y := by
  refine isChart_of_det_ne_zero hy D hD ?_
  choose v hv hvy using fun j => h.2.2 (y j) (hy j)
  simp only [Ideal.mem_span_range_iff_exists_fun] at hvy
  choose c hc using hvy
  set C : Matrix κ κ A := Matrix.of fun j i => c j i with hC
  -- the determinant of the transition matrix is not zero at the point
  have hdet : φ C.det ≠ 0 := by
    have h1 : (Matrix.of fun i j => φ (D i (y j))) * Matrix.diagonal (fun j => φ (v j)) =
        (Matrix.of fun k i => φ (D k (x i))) * (Matrix.of fun i j => φ (c j i)) := by
      ext k j
      rw [Matrix.mul_diagonal, Matrix.mul_apply, Matrix.of_apply, mul_comm,
        ← eval_derivation_mul (D k) (v j) (hy j), ← hc j, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval_derivation_mul _ _ (h.1 i), Matrix.of_apply, Matrix.of_apply, mul_comm]
    have h2 := congr_arg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h2
    have h3 : (Matrix.of fun i j => φ (c j i)).det = φ C.det := by
      rw [← AlgHom.coe_toRingHom, RingHom.map_det, ← Matrix.det_transpose]
      rfl
    intro h0
    rw [h3, h0, mul_zero] at h2
    exact (mul_ne_zero hD (Finset.prod_ne_zero_iff.2 fun j _ => hv j)) h2
  have hx : ∀ i, C.det * x i ∈ Ideal.span (Set.range y) := by
    intro i
    have h1 : C.det * x i = ∑ j, C.adjugate i j * (v j * y j) := by
      have h2 : (C.adjugate *ᵥ (C *ᵥ x)) i = ((C.det • (1 : Matrix κ κ A)) *ᵥ x) i := by
        rw [Matrix.mulVec_mulVec, adjugate_mul]
      rw [Matrix.smul_mulVec, Matrix.one_mulVec] at h2
      rw [← smul_eq_mul, ← Pi.smul_apply, ← h2, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hc j]
      rfl
    rw [h1]
    refine sum_mem fun j _ => ?_
    rw [← mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  intro a ha
  obtain ⟨w, hw, hwa⟩ := h.2.2 a ha
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.1 hwa
  refine ⟨C.det * w, by rw [map_mul]; exact mul_ne_zero hdet hw, ?_⟩
  rw [mul_assoc, ← hb, Finset.mul_sum]
  refine sum_mem fun i _ => ?_
  rw [mul_left_comm]
  exact Ideal.mul_mem_left _ _ (hx i)

/-- The names of local coordinates can be changed. -/
theorem IsChart.comp_equiv {κ' : Type*} (h : IsChart φ x) (e : κ' ≃ κ) :
    IsChart φ fun i => x (e i) := by
  obtain ⟨hx, ⟨u, D, hu, hD, hD'⟩, hspan⟩ := h
  refine ⟨fun i => hx _, ⟨u, fun i => D (e i), hu, fun i => hD _, fun i j hij => hD' _ _ fun h =>
    hij (e.injective h)⟩, ?_⟩
  have : (Set.range fun i => x (e i)) = Set.range x := e.surjective.range_comp x
  rwa [this]

/-- Local coordinates can be numbered. -/
theorem IsChart.exists_fin [Finite κ] (h : IsChart φ x) : ∃ z : Fin (Nat.card κ) → A, IsChart φ z :=
  ⟨_, h.comp_equiv (Finite.equivFin κ).symm⟩

/-- **Differentials in local coordinates**: there are derivations that are dual to the coordinates
at the point, and the values of the others there are combinations of theirs. -/
theorem IsChart.exists_dual [Fintype κ] [DecidableEq κ] (h : IsChart φ x) :
    ∃ D : κ → Derivation ℂ A A, (∀ i j, φ (D i (x j)) = if i = j then 1 else 0) ∧
      ∀ (F : Derivation ℂ A A) (a : A), φ a = 0 → φ (F a) = ∑ i, φ (F (x i)) * φ (D i a) := by
  obtain ⟨hx, ⟨u, D, hu, hD, hD'⟩, hspan⟩ := h
  obtain ⟨D, hDx⟩ : ∃ D : κ → Derivation ℂ A A,
      ∀ i j, φ (D i (x j)) = if i = j then 1 else 0 := ⟨fun i => (φ u)⁻¹ • D i, fun i j => by
    rw [Derivation.smul_apply, map_smul, smul_eq_mul]
    split_ifs with hij
    · rw [← hij, hD, inv_mul_cancel₀ hu]
    · rw [hD' i j hij, map_zero, mul_zero]⟩
  refine ⟨D, hDx, fun F a ha => ?_⟩
  obtain ⟨v, hv, hva⟩ := hspan a ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hva
  have h1 : ∀ G : Derivation ℂ A A, φ v * φ (G a) = ∑ i, φ (c i) * φ (G (x i)) := fun G => by
    rw [← eval_derivation_mul G v ha, ← hc, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => eval_derivation_mul _ _ (hx i)
  refine mul_left_cancel₀ hv ?_
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, h1]
  simp [hDx, mul_comm]

/-- The differentials at the point `φ` of the functions `y i` are **independent**. -/
def IsIndependentAt (φ : A →ₐ[ℂ] ℂ) (y : ι → A) : Prop :=
  LinearIndependent ℂ fun i (D : Derivation ℂ A A) => φ (D (y i))

/-- The differentials of local coordinates are independent. -/
theorem IsChart.isIndependentAt [Finite κ] (h : IsChart φ x) : IsIndependentAt φ x := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨D, hD, -⟩ := h.exists_dual
  refine LinearIndependent.of_comp (LinearMap.funLeft ℂ ℂ D) ?_
  convert Pi.linearIndependent_single_one κ ℂ using 1
  ext i j
  simp [LinearMap.funLeft, hD, Pi.single_apply]

/-- Functions with independent differentials have independent derivatives along the coordinates. -/
theorem IsIndependentAt.linearIndependent [Fintype κ] {D : κ → Derivation ℂ A A}
    (hD : ∀ (F : Derivation ℂ A A) (a : A), φ a = 0 → φ (F a) = ∑ i, φ (F (x i)) * φ (D i a))
    {y : ι → A} (hy : ∀ i, φ (y i) = 0) (h : IsIndependentAt φ y) :
    LinearIndependent ℂ fun j i => φ (D i (y j)) := by
  let L : (κ → ℂ) →ₗ[ℂ] Derivation ℂ A A → ℂ :=
    LinearMap.pi fun F => ∑ i, φ (F (x i)) • LinearMap.proj i
  have hL : (L ∘ fun j i => φ (D i (y j))) = fun j F => φ (F (y j)) := by
    ext j F
    simp [L, hD F _ (hy j)]
  exact LinearIndependent.of_comp L (hL ▸ h)

/-- The number of local coordinates at a point does not depend on them. -/
theorem IsChart.card_le [Fintype κ] [Fintype ι] (h : IsChart φ x) {y : ι → A} (hy : IsChart φ y) :
    Fintype.card ι ≤ Fintype.card κ := by
  classical
  obtain ⟨D, -, hD⟩ := h.exists_dual
  simpa using (hy.isIndependentAt.linearIndependent hD hy.1).fintype_card_le_finrank

/-- Functions with independent differentials are a part of a system of local coordinates. -/
theorem IsChart.exists_extend [Finite κ] (h : IsChart φ x) {y : ι → A} (hy : ∀ i, φ (y i) = 0)
    (hy' : IsIndependentAt φ y) : ∃ S : Set κ, IsChart φ (Sum.elim y fun i : S => x i) := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨D, hDx, hD⟩ := h.exists_dual
  -- the differentials of functions, written in the coordinates
  set grad : A → κ → ℂ := fun a i => φ (D i a) with hgrad
  have hgx : ∀ i, grad (x i) = Pi.single i 1 := by
    intro i
    ext j
    simp [hgrad, hDx, Pi.single_apply]
  have hind : LinearIndependent ℂ fun j => grad (y j) := hy'.linearIndependent hD hy
  -- complete the gradients by unit vectors
  set z : ι ⊕ κ → A := Sum.elim y x with hz
  have hz0 : ∀ p, φ (z p) = 0 := Sum.rec hy h.1
  obtain ⟨b, -, hb, hspan, hbind⟩ := exists_linearIndepOn_extension
    (K := ℂ) (v := fun p => grad (z p)) (s := Set.range Sum.inl) (t := Set.univ)
    ((linearIndepOn_range_iff Sum.inl_injective _).2 hind) (Set.subset_univ _)
  have htop : ⊤ ≤ Submodule.span ℂ (Set.range fun p : b => grad (z p)) := by
    rw [← (Pi.basisFun ℂ κ).span_eq, Submodule.span_le, Set.range_subset_iff]
    intro i
    have h1 : grad (x i) ∈ Submodule.span ℂ ((fun p => grad (z p)) '' b) :=
      hspan ⟨Sum.inr i, trivial, rfl⟩
    rw [Set.image_eq_range] at h1
    rwa [hgx] at h1
  have hbind' : LinearIndependent ℂ fun p : b => grad (z p) := hbind
  have := hbind'.finite
  have := Fintype.ofFinite b
  have hcard : Fintype.card κ = Fintype.card b := by
    have h1 := Module.finrank_eq_card_basis (Module.Basis.mk hbind' htop)
    rwa [Module.finrank_fintype_fun_eq_card] at h1
  obtain ⟨e⟩ := Fintype.card_eq.1 hcard
  have hchart : IsChart φ fun i => z (e i) := by
    refine h.of_det_ne_zero (fun i => hz0 _) D ?_
    have h1 : LinearIndependent ℂ (Matrix.of fun i j => φ (D i (z (e j)))).col :=
      hbind'.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 h1)).ne_zero
  let f : ι ⊕ {i | Sum.inr i ∈ b} → b :=
    Sum.elim (fun j => ⟨Sum.inl j, hb ⟨j, rfl⟩⟩) fun i => ⟨Sum.inr i, i.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro (i | i) (j | j) hij
      · exact congr_arg _ (Sum.inl_injective (congr_arg Subtype.val hij))
      · exact absurd (congr_arg Subtype.val hij) (by simp [f])
      · exact absurd (congr_arg Subtype.val hij) (by simp [f])
      · exact congr_arg _ (Subtype.ext (Sum.inr_injective (congr_arg Subtype.val hij)))
    · rintro ⟨i | i, hi⟩
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr ⟨i, hi⟩, rfl⟩
  refine ⟨{i | Sum.inr i ∈ b}, ?_⟩
  convert hchart.comp_equiv ((Equiv.ofBijective f hf).trans e.symm) using 1
  ext (i | i) <;> simp [f, hz]

end FurtherNotions.WeightFiltration
