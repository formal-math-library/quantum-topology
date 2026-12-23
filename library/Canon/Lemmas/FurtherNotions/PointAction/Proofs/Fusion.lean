/-
Fusion of parallel strands by rings round all of them.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.BentArcs
import Canon.Bridge.Proofs.GilmerMasbaum.BoxRelation

/-!
# Fusion of parallel strands

A row of `N` parallel strands runs through coordinates of an oriented 3-manifold, with rings round
all of them, weighted by a polynomial `q` that `rootPoly A N` divides.  The class of this
combination of links is the sum of the classes of the links in which the strands are cut at the
middle level and the ends joined, below by a planar matching `m` and above by a planar matching
`m'`, with a coefficient which only depends on the two matchings: the value of `q` at the loop
value times an entry of the inverse matrix of the closed matchings.

## Main results

* `FurtherNotions.PointAction.sum_rings_eq`: fusion.
-/

noncomputable section

open Module
open scoped Manifold ContDiff
open Canon (FramedLink ManifoldOrientation SkeinModule PlanarMatching)
open Canon.Skein (IsPositiveEmbedding)
open Canon.Skein.BoxAlgebra
open Canon.Skein.Encircling
open Canon.Skein.LineKink (Space)
open Canon.TL

namespace FurtherNotions.PointAction

variable {K : Type*} [Field K] {A : Kˣ} {r N : ℕ}

/-- The value of a loop round `k` strands differs from that of a loop round none, unless a small
power of the parameter is one. -/
theorem loopEigen_ne {k : ℕ} (h : A ^ (2 * k) ≠ 1) (h' : A ^ (2 * k + 4) ≠ 1) :
    loopEigen A k ≠ -((A : K) ^ 2 + ((A⁻¹ : Kˣ) : K) ^ 2) := by
  intro e
  have h2 : ((A : K) ^ (2 * k) - 1) * ((A : K) ^ (2 * k + 4) - 1) ≠ 0 :=
    mul_ne_zero (fun e => h (Units.ext (by simpa using sub_eq_zero.1 e)))
      fun e => h' (Units.ext (by simpa using sub_eq_zero.1 e))
  have h3 : (A : K) ^ (2 * k + 2) * ((A⁻¹ : Kˣ) : K) ^ (2 * k + 2) = 1 := by
    rw [← mul_pow, A.mul_inv, one_pow]
  have h4 : (A : K) ^ 2 * ((A⁻¹ : Kˣ) : K) ^ 2 = 1 := by rw [← mul_pow, A.mul_inv, one_pow]
  have h5 : (A : K) ^ (2 * k) = (A : K) ^ (2 * k + 2) * ((A⁻¹ : Kˣ) : K) ^ 2 := by
    rw [pow_add, mul_assoc, h4, mul_one]
  refine h2 ?_
  rw [h5, show 2 * k + 4 = 2 * k + 2 + 2 by ring, pow_add]
  rw [loopEigen] at e
  linear_combination -(A : K) ^ (2 * k + 2) * e - h3 + ((A : K) ^ (2 * k + 2)) ^ 2 * h4

variable [CharZero K]

/-- The matrix of the closed matchings of fewer than `2 (r - 1)` points is invertible. -/
theorem isUnit_det_gramMatrix (hA : orderOf (A ^ 4) = r) (hr : 2 ≤ r) (hN : N < 2 * (r - 1)) :
    IsUnit (gramMatrix (-((A : K) ^ 2 + ((A⁻¹ : Kˣ) : K) ^ 2)) N).det := by
  refine isUnit_det_gramMatrix_of_isPrimitiveRoot_sq (q := -A ^ 2) (m := r) hr ?_ ?_ hN
  · have h := (IsPrimitiveRoot.orderOf (A ^ 4)).map_of_injective (f := Units.coeHom K)
      Units.val_injective
    rw [hA] at h
    convert h using 1
    simp only [Units.val_neg, Units.val_pow_eq_pow_val, neg_sq, Units.coeHom_apply]
    ring
  · simp
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

omit [CharZero K] in
/-- **Fusion.** Rings round a row of strands, weighted by a polynomial, are a sum of links in which
the strands turn back below and above the middle level. -/
theorem sum_rings_eq (hE : finrank ℝ E = 3)
    (hdet : IsUnit (gramMatrix (-((A : K) ^ 2 + ((A⁻¹ : Kˣ) : K) ^ 2)) N).det)
    {q : Polynomial K} (hq : rootPoly A N ∣ q) {x : Fin N → ℝ} (hx : StrictMono x)
    (hxs : ∀ i, |x i| < 1 / 16) {φ : Space → M} (hφ : IsPositiveEmbedding o φ)
    {L₀ : FramedLink I M} (h₀ : IsPlanarOver φ L₀ (rowLines x))
    {τ : ℕ → Finset ℝ} {X : ℕ → FramedLink I M}
    (hX : ∀ j ≤ q.natDegree, (τ j).card = j ∧ (∀ t ∈ τ j, |t| < 3 / 4) ∧
      HoldsInBox φ (offBox φ L₀) (loopedRow x (τ j)) (X j))
    {L : PlanarMatching 0 N → PlanarMatching 0 N → FramedLink I M}
    (hL : ∀ m m', CarriesMatching φ L₀ x (m.reflect.comp m') 0 (L m m')) :
    ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j • SkeinModule.mk o K A (X j) =
      ∑ m, ∑ m', (q.eval (-((A : K) ^ 2 + ((A⁻¹ : Kˣ) : K) ^ 2)) *
        (gramMatrix (-((A : K) ^ 2 + ((A⁻¹ : Kˣ) : K) ^ 2)) N)⁻¹ m m') •
          SkeinModule.mk o K A (L m m') := by
  classical
  by_cases hzero : ∀ L₀ : FramedLink I M, SkeinModule.mk o K A L₀ = 0
  · simp [hzero]
  obtain ⟨Z, hZ⟩ := not_forall.1 hzero
  have hx1 : ∀ i, |x i| < 1 := fun i => (hxs i).trans (by norm_num)
  obtain ⟨ι, _, coef, T, hred⟩ := exists_reduces_of_dvd (o := o) (A := A) N x hx hxs q hq
  have hsum := hred.sum_coef_eq_of_mk_ne_zero hE hφ hx hxs hdet hZ
  obtain ⟨L', hL', he⟩ := hred φ hφ _ X τ hX
  have hterm : ∀ i, SkeinModule.mk o K A (L' i) =
      (-((A : K) ^ 2 + ((A⁻¹ : Kˣ) : K) ^ 2)) ^ (T i).circles •
        SkeinModule.mk o K A (L (T i).lowerMatching (T i).upperMatching) := by
    intro i
    have hT := (T i).isPlanarTangle_lower.stack (by norm_num) (by norm_num)
      (fun a => a.elim0) (T i).isPlanarTangle_upper
    rw [PlanarMatching.loopCount_eq_zero fun j => j.elim0, add_zero] at hT
    obtain ⟨T₁, hT₁, hT₁1, hL₁, hout₁⟩ := carriesMatching_of_holdsInBox hφ.1.injective h₀ hT
      (fun z hz => ((T i).abs_fst_le z hz).trans_lt (by norm_num)) hx1 (hL' i)
    obtain ⟨T₂, hT₂, hT₂1, hL₂, hout₂⟩ := hL (T i).lowerMatching (T i).upperMatching
    rw [← TailEnds.stripTails_self] at hL₁ hL₂
    have e := IsPlanarOver.pow_smul_mk (R := K) (A := A) hE hφ hx1 hx1 hx.injective hx.injective
      hT₁ hT₁1 hT₂ hT₂1 hL₁ hL₂ (hout₁.trans hout₂.symm)
    rwa [pow_zero, one_smul] at e
  rw [he, ← Finset.sum_fiberwise Finset.univ fun i => (T i).lowerMatching]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_fiberwise (Finset.univ.filter _) fun i => (T i).upperMatching]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [← hsum, Finset.sum_smul, Finset.filter_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hi).2
  rw [hterm, smul_smul, h1, h2]

end FurtherNotions.PointAction

end
