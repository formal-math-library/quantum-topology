/-
Broken lines off a set of codimension at least two, and equations of first order off such a set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.ThinSet

/-!
# Broken lines off a set of codimension two

Two points off a subset of codimension at least two of a Euclidean space are the ends of a broken
line with two edges which does not meet the set, and which is as close to a segment as one likes.
So solutions of a linear equation of first order with smooth coefficients off a closed set of this
kind are smooth everywhere.

## Main results

* `FurtherProofs.Orbifold.exists_segment_subset_compl`: broken lines.
* `FurtherProofs.Orbifold.exists_contDiffOn_of_hasFDerivAt`: solutions extend.
-/

open Set Filter Module Metric
open scoped ContDiff

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E}

/-- The shadow of a set on a hyperplane, seen from a point off the hyperplane, has at most the
dimension of the set: it is the image under a central projection. -/
private theorem dimH_shadow_le (l : E →L[ℝ] ℝ) {x m : E} (h : l (m - x) ≠ 0) :
    dimH {w : LinearMap.ker l.toLinearMap | ∃ t ∈ Ioc (0 : ℝ) 1, x + t • (m + w - x) ∈ S} ≤
      dimH S := by
  have hc : Convex ℝ {s | 0 < l (m - x) * l (s - x)} := by
    simp only [map_sub l _ x, mul_sub, sub_pos]
    exact convex_halfSpace_gt ((l m - l x) • l.toLinearMap).isLinear _
  have hp : ContDiffOn ℝ 1 (fun s => (l (m - x) / l (s - x)) • (s - x) - (m - x))
      {s | 0 < l (m - x) * l (s - x)} := by
    refine ContDiffOn.sub (ContDiffOn.smul (contDiffOn_const.div (by fun_prop) fun s hs => ?_)
      (by fun_prop)) contDiffOn_const
    exact right_ne_zero_of_mul (ne_of_gt hs)
  rw [← isometry_subtype_coe.dimH_image]
  refine (dimH_mono ?_).trans ((hp.dimH_image_le hc (t := S ∩ _) inter_subset_right).trans
    (dimH_mono inter_subset_left))
  rintro _ ⟨w, ⟨t, ht, hs⟩, rfl⟩
  have hw : l (m + w - x) = l (m - x) := by
    rw [add_sub_right_comm, map_add, show l (w : E) = 0 from w.2, add_zero]
  refine ⟨_, ⟨hs, ?_⟩, ?_⟩
  · rw [mem_ofPred_eq, add_sub_cancel_left, map_smul, hw, smul_eq_mul, mul_left_comm]
    exact mul_pos ht.1 (mul_self_pos.2 h)
  · beta_reduce
    rw [add_sub_cancel_left, map_smul, hw, smul_eq_mul, smul_smul, div_mul_eq_mul_div,
      mul_comm t, div_self (mul_ne_zero h ht.1.ne'), one_smul, add_sub_right_comm,
      add_sub_cancel_left]

/-- From two points off a hyperplane almost all points of the hyperplane are seen. -/
private theorem exists_mem_ball (hS : dimH S + 2 ≤ finrank ℝ E) (l : E →L[ℝ] ℝ) {x y m : E}
    (hx : l (m - x) ≠ 0) (hy : l (m - y) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ ball m ε, ∀ t ∈ Ioc (0 : ℝ) 1, x + t • (z - x) ∉ S ∧ y + t • (z - y) ∉ S := by
  have hl : l.toLinearMap ≠ 0 := fun h => hx (LinearMap.congr_fun h (m - x))
  have hd : dimH S < finrank ℝ (LinearMap.ker l.toLinearMap) := by
    rw [← Module.Dual.finrank_ker_add_one_of_ne_zero hl, Nat.cast_add, Nat.cast_one,
      ← one_add_one_eq_two, ← add_assoc, ENNReal.add_le_add_iff_right ENNReal.one_ne_top] at hS
    exact (ENNReal.lt_add_right (fun h => by simp [h] at hS) one_ne_zero).trans_le hS
  have hxy := (dimH_union _ _).trans_lt
    (max_lt ((dimH_shadow_le l hx).trans_lt hd) ((dimH_shadow_le l hy).trans_lt hd))
  obtain ⟨w, hw, hz⟩ := (dense_compl_of_dimH_lt_finrank hxy).exists_dist_lt 0 hε
  exact ⟨m + w, by simpa [dist_comm] using hz, fun t ht => ⟨fun h => hw (.inl ⟨t, ht, h⟩),
    fun h => hw (.inr ⟨t, ht, h⟩)⟩⟩

/-- **Broken lines** off a set of codimension two. -/
theorem exists_segment_subset_compl (hS : dimH S + 2 ≤ finrank ℝ E) {x y : E} (hx : x ∉ S)
    (hy : y ∉ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ ball (midpoint ℝ x y) ε, segment ℝ x z ⊆ Sᶜ ∧ segment ℝ z y ⊆ Sᶜ := by
  rcases eq_or_ne x y with rfl | hxy
  · exact ⟨x, by simpa using hε, by simpa using hx, by simpa using hx⟩
  obtain ⟨l, hl⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (sub_ne_zero.2 hxy)
  obtain ⟨z, hz, h⟩ := exists_mem_ball (m := midpoint ℝ x y) (x := x) (y := y) hS l
    (by simpa [← neg_sub x] using hl) (by simpa using hl) hε
  have h' : ∀ w ∉ S, (∀ t ∈ Ioc (0 : ℝ) 1, w + t • (z - w) ∉ S) → segment ℝ w z ⊆ Sᶜ := by
    intro w hw h
    rw [segment_eq_image']
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h0
    · simpa using hw
    · exact h t ⟨h0, ht.2⟩
  exact ⟨z, hz, h' x hx fun t ht => (h t ht).1,
    segment_symm ℝ y z ▸ h' y hy fun t ht => (h t ht).2⟩

/-- From each point almost all points are seen. -/
private theorem dense_setOf_notMem (hS : dimH S + 2 ≤ finrank ℝ E) (y : E) :
    Dense {z | ∀ t ∈ Ioc (0 : ℝ) 1, y + t • (z - y) ∉ S} := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by
    have h : ((2 : ℕ) : ENNReal) ≤ finrank ℝ E := le_add_self.trans hS
    have := Nat.cast_le.1 h
    omega)
  refine dense_closure.1 ((dense_compl_singleton y).mono fun m hm => Metric.mem_closure_iff.2
    fun ε hε => ?_)
  obtain ⟨l, hl⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (sub_ne_zero.2 hm)
  obtain ⟨z, hz, h⟩ := exists_mem_ball hS l hl hl hε
  exact ⟨z, fun t ht => (h t ht).1, mem_ball'.1 hz⟩

set_option maxSynthPendingDepth 3 in
/-- **Solutions of equations of first order** off a set of codimension two extend. -/
theorem exists_contDiffOn_of_hasFDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hS : dimH S + 2 ≤ finrank ℝ E) {B : Set E} (hB : IsOpen B)
    (hBS : IsOpen (B \ S)) {L : E → V →L[ℝ] E →L[ℝ] V} (hL : ContDiffOn ℝ ∞ L B)
    {b : E → E →L[ℝ] V} (hb : ContDiffOn ℝ ∞ b B) {f : E → V}
    (hf : ∀ x ∈ B \ S, HasFDerivAt f (L x (f x) + b x) x) :
    ∃ g, ContDiffOn ℝ ∞ g B ∧ EqOn g f (B \ S) := by
  let e := toEuclidean (E := E)
  let e' := toEuclidean (E := V)
  have hK : InstantonKnot.IsThinIn (e.symm ⁻¹' S) (e.symm ⁻¹' B) := fun _ _ => ⟨univ, univ_mem,
    fun y => by simpa using dense_setOf_notMem (S := e.symm ⁻¹' S) (by simpa using hS) y⟩
  let T := e.arrowCongr e'
  let T' := e'.arrowCongr T
  obtain ⟨g, hg, hgf, -⟩ := hK.exists_extension (f := e' ∘ f ∘ e.symm)
    (Λ := fun x => (T' (L (e.symm x))).flip) (b := fun x => T (b (e.symm x)))
    (hB.preimage e.symm.continuous) (hBS.preimage e.symm.continuous)
    ((ContinuousLinearMap.flipₗᵢ ℝ (EuclideanSpace ℝ (Fin (finrank ℝ V)))
      (EuclideanSpace ℝ (Fin (finrank ℝ E)))
      (EuclideanSpace ℝ (Fin (finrank ℝ V)))).contDiff.comp_contDiffOn
      (T'.contDiff.comp_contDiffOn (hL.comp e.symm.contDiff.contDiffOn fun _ h => h)))
    (T.contDiff.comp_contDiffOn (hb.comp e.symm.contDiff.contDiffOn fun _ h => h)) fun x hx => by
      refine (e'.hasFDerivAt.comp x ((hf _ hx).comp x e.symm.hasFDerivAt)).congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)
      change e' (L _ (f _) (e.symm v) + b _ (e.symm v)) =
        e' (b _ (e.symm v)) + e' (L _ (e'.symm (e' (f _))) (e.symm v))
      rw [map_add, add_comm, e'.symm_apply_apply]
  refine ⟨e'.symm ∘ g ∘ e, e'.symm.contDiff.comp_contDiffOn (hg.comp e.contDiff.contDiffOn
    fun x hx => by simpa using hx), fun x hx => ?_⟩
  have := @hgf (e x) (by simpa using hx)
  simp [this]

end FurtherProofs.Orbifold
