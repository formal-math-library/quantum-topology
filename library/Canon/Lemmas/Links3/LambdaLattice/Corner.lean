import Canon.Lemmas.LambdaLattice.MultiStep
import Canon.Lemmas.LambdaLattice.VertexLevels
import Canon.Published3.LambdaLattice.TwoShift

/-!
# Dimensions of corners of a λ-lattice

Lemmas on the spaces `p * A 0 k * q` for the projections that represent products of vertices of the
principal graph.

* `Published3.Links.finrank_corner_congr`: the dimension depends on the classes of `p` and `q` only.
* `Published3.Links.finrank_corner_levelRep`: it is `1` or `0` for minimal projections.
* `Published3.Links.projectionEquiv_mul_iterate_twoShift`: the class of a product depends on the
  classes of its factors only.
* `Published3.Links.tr_mul_iterate_twoShift`: the trace of a product is the product of the traces.
-/

open Module

namespace Published3.Links

open LambdaLattice TracialLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-- The dimension of `p * A 0 k * r` does not grow when `p` is replaced by an equivalent
projection. -/
private theorem finrank_corner_le (k : ℕ) {p q : 𝔄} (r : 𝔄) (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : ProjectionEquiv (L.alg 0 k) p q) :
    finrank ℂ (L.corner k p r) ≤ finrank ℂ (L.corner k q r) := by
  obtain ⟨v, hv, h₁, h₂⟩ := h
  have := L.finiteDimensional_corner k q r
  have hvp := L.mul_eq_self_of_star_mul_self hp h₁
  have hqv := L.mul_eq_self_of_mul_star_self hq h₂
  have hmap : ∀ y ∈ L.corner k p r, LinearMap.mulLeft ℂ v y ∈ L.corner k q r := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (L.mem_corner k).1 hy
    refine (L.mem_corner k).2 ⟨v * x, mul_mem hv hx, ?_⟩
    show v * (p * x * r) = q * (v * x) * r
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hvp, hqv]
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (LinearMap.mulLeft ℂ v).restrict hmap)
    ((injective_iff_map_eq_zero _).2 fun ⟨y, hy⟩ h => Subtype.ext ?_)
  obtain ⟨x, -, hx⟩ := (L.mem_corner k).1 hy
  have h0 : v * y = 0 := congrArg Subtype.val h
  calc y = p * y := by rw [hx, ← mul_assoc, ← mul_assoc, hp.isIdempotentElem.eq]
    _ = 0 := by rw [← h₁, mul_assoc, h0, mul_zero]

/-- The dimension of `p * A 0 k * q` depends on the classes of the projections `p` and `q` only. -/
theorem finrank_corner_congr (k : ℕ) {p p' q q' : 𝔄} (hp : IsStarProjection p)
    (hp' : IsStarProjection p') (hq : IsStarProjection q) (hq' : IsStarProjection q')
    (h : ProjectionEquiv (L.alg 0 k) p p') (h' : ProjectionEquiv (L.alg 0 k) q q') :
    finrank ℂ (L.corner k p q) = finrank ℂ (L.corner k p' q') := by
  have key : ∀ {a b : 𝔄} (c : 𝔄), IsStarProjection a → IsStarProjection b →
      ProjectionEquiv (L.alg 0 k) a b → finrank ℂ (L.corner k a c) = finrank ℂ (L.corner k b c) :=
    fun c ha hb hab =>
      le_antisymm (finrank_corner_le L k c ha hb hab) (finrank_corner_le L k c hb ha hab.symm)
  have hs : ∀ {a : 𝔄}, IsStarProjection a → star a = a := fun ha => ha.isSelfAdjoint.star_eq
  rw [key q hp hp' h, L.finrank_corner_comm k (hs hp') (hs hq), key p' hq hq' h',
    L.finrank_corner_comm k (hs hq') (hs hp')]

open Classical in
/-- The representatives of two vertices on a level span a space of dimension `1` if the vertices are
equal, and of dimension `0` otherwise. -/
theorem finrank_corner_levelRep {v w : L.PrincipalVertex} {s t k : ℕ} (hv : v.1 + 2 * s = k)
    (hw : w.1 + 2 * t = k) :
    finrank ℂ (L.corner k (L.levelRep v s) (L.levelRep w t)) = if v = w then 1 else 0 := by
  have hv' := L.isMinimalProjection_levelRep' v hv
  have hw' := L.isMinimalProjection_levelRep' w hw
  split_ifs with h
  · subst h
    obtain rfl : s = t := by omega
    exact L.finrank_corner_of_projectionEquiv k hv' hv'.2.1 (.refl _ hv'.1 hv'.2.1)
  · rw [L.corner_eq_bot_of_not_projectionEquiv k hv' hw' fun he =>
      h (L.eq_of_levelRep_projectionEquiv hv hw he), finrank_bot]

/-- A minimal projection of the scalars is the unit. -/
theorem eq_one_of_isMinimalProjection {B : StarSubalgebra ℂ 𝔄} (hB : B = ⊥) {p : 𝔄}
    (hp : IsMinimalProjection B p) : p = 1 := by
  obtain ⟨hpB, hpp, h0, -⟩ := hp
  rw [hB, StarSubalgebra.mem_bot] at hpB
  obtain ⟨c, rfl⟩ := hpB
  have h := hpp.isIdempotentElem.eq
  rw [← Algebra.smul_def, ← sub_eq_zero] at h
  have h1 : (c - 1) • algebraMap ℂ 𝔄 c = 0 := by rw [sub_smul, one_smul, h]
  rw [sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right h0), map_one]

/-- The iterated 2-shift carries `A 0 n` into `A (2 * m) (2 * m + n)`. -/
theorem iterate_twoShift_mem (m : ℕ) {n : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 n) :
    (twoShift L)^[m] x ∈ L.alg (2 * m) (2 * m + n) := by
  have h := (L.iterate_shift_mem_iff m).2 hx
  rwa [Nat.zero_add, Nat.add_comm] at h

/-- The iterated 2-shift respects the star. -/
theorem iterate_twoShift_star (m : ℕ) (x : 𝔄) :
    (twoShift L)^[m] (star x) = star ((twoShift L)^[m] x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, map_star, ih, Function.iterate_succ_apply]

/-- The iterated 2-shift carries projections to projections. -/
theorem isStarProjection_iterate_twoShift (m : ℕ) {q : 𝔄} (hq : IsStarProjection q) :
    IsStarProjection ((twoShift L)^[m] q) := by
  refine ⟨?_, ?_⟩
  · show (twoShift L)^[m] q * (twoShift L)^[m] q = _
    rw [← iterate_map_mul, hq.isIdempotentElem.eq]
  · show star ((twoShift L)^[m] q) = _
    rw [← iterate_twoShift_star, hq.isSelfAdjoint.star_eq]

/-- The trace of a product `p * S^m q` is the product of the traces. -/
theorem tr_mul_iterate_twoShift {m n : ℕ} {p q : 𝔄} (hp : p ∈ L.alg 0 (2 * m))
    (hq : q ∈ L.alg 0 n) : L.tr (p * (twoShift L)^[m] q) = L.tr p * L.tr q := by
  have hS := iterate_twoShift_mem L m hq
  have h1 : L.cond 0 (2 * m) ((twoShift L)^[m] q) = algebraMap ℂ 𝔄 (L.tr q) := by
    rw [← L.tr_iterate_shift m q, ← L.cond_eq_algebraMap_tr (le_refl (2 * m)),
      ← L.cond_cond 0 (2 * m) (2 * m) (2 * m + n) (Nat.zero_le _) le_rfl (by omega)]
    exact congrArg _ (L.cond_of_mem hS).symm
  rw [← L.tr_cond 0 (2 * m), L.cond_mul_of_mem_left hp, h1, Algebra.algebraMap_eq_smul_one,
    mul_smul_comm, mul_one, map_smul, smul_eq_mul, mul_comm]

variable {L}

/-- In a standard λ-lattice `A 0 (2 * m)` commutes with the `m`-fold 2-shift of `A 0 n`. -/
theorem mul_iterate_twoShift_comm (hL : L.IsStandard) {m n : ℕ} {x y : 𝔄}
    (hx : x ∈ L.alg 0 (2 * m)) (hy : y ∈ L.alg 0 n) :
    x * (twoShift L)^[m] y = (twoShift L)^[m] y * x :=
  hL 0 (2 * m) (2 * m) (2 * m + n) le_rfl (Nat.zero_le _) (by omega) x hx _
    (iterate_twoShift_mem L m hy)

/-- In a standard λ-lattice the product `p * S^m q` of two projections is a projection. -/
theorem isStarProjection_mul_iterate_twoShift (hL : L.IsStandard) {m n : ℕ} {p q : 𝔄}
    (hp : p ∈ L.alg 0 (2 * m)) (hq : q ∈ L.alg 0 n) (hpp : IsStarProjection p)
    (hqq : IsStarProjection q) : IsStarProjection (p * (twoShift L)^[m] q) :=
  hpp.mul (isStarProjection_iterate_twoShift L m hqq)
    (mul_iterate_twoShift_comm hL hp hq)

/-- In a standard λ-lattice the class of a product `p * S^m q` depends on the classes of `p` and `q`
only. -/
theorem projectionEquiv_mul_iterate_twoShift (hL : L.IsStandard) {m n : ℕ} {p p' q q' : 𝔄}
    (h : ProjectionEquiv (L.alg 0 (2 * m)) p p') (h' : ProjectionEquiv (L.alg 0 n) q q') :
    ProjectionEquiv (L.alg 0 (2 * m + n)) (p * (twoShift L)^[m] q)
      (p' * (twoShift L)^[m] q') := by
  obtain ⟨v, hv, rfl, rfl⟩ := h
  obtain ⟨u, hu, rfl, rfl⟩ := h'
  refine ⟨v * (twoShift L)^[m] u, mul_mem (L.alg_mono _ _ _ _ le_rfl (by omega) hv)
    (L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl (iterate_twoShift_mem L m hu)), ?_, ?_⟩
  · rw [star_mul, ← iterate_twoShift_star, iterate_map_mul, ← mul_assoc (star v * v),
      mul_iterate_twoShift_comm hL (mul_mem (star_mem hv) hv) (star_mem hu)]
    simp only [mul_assoc]
  · rw [star_mul, ← iterate_twoShift_star, mul_assoc v (star v),
      mul_iterate_twoShift_comm hL (star_mem hv) (mul_mem hu (star_mem hu)), iterate_map_mul]
    simp only [mul_assoc]

end Published3.Links
