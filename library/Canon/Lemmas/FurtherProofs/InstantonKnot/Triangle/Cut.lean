/-
The closed four-manifold of a triangle of surgeries, cut along a level.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Level

/-!
# The closed four-manifold of a triangle of surgeries, cut along a level

The closed four-manifold of a tube in a 3-manifold is cut along the level in the middle of the arc
of a line.  The part of the projective plane which is left is the complement of a solid torus.  Off
the core over the arcs of the two other lines the cut manifold is the product of a line and the
level.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.imbalance_ne_zero_and_angle_ne_iff`: the solid torus.
* `FurtherProofs.InstantonKnot.Circuit.exists_planeMap`: the inclusion of its complement.
* `FurtherProofs.InstantonKnot.Circuit.exists_levels`: the product.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Topology Manifold
open Kirby (ProjectivePlane)

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

variable {k : Fin 3} {p : ProjectivePlane}

theorem imbalance_of_share_eq (h : share (k + 1) p = share (k + 2) p) :
    imbalance p = ((1 - share k p) ^ 2 - (1 - share (k + 1) p) ^ 2 : ℝ) * (root k : ℂ) := by
  have h1 (f : Fin 3 → ℂ) : ∑ j, f j = f k + f (k + 1) + f (k + 2) := by
    rw [Fin.sum_univ_three]
    fin_cases k <;> simp <;> ring
  have h2 := sum_root
  rw [h1] at h2
  rw [imbalance, h1, ← h]
  push_cast
  linear_combination (1 - share (k + 1) p : ℂ) ^ 2 * h2

/-- On the torus the three parts are equal. -/
theorem share_eq_of_imbalance_eq_zero (hp : imbalance p = 0) (i j : Fin 3) :
    share i p = share j p := by
  have h (i : Fin 3) : 3 * (1 - share i p) ^ 2 = ∑ j, (1 - share j p) ^ 2 := by
    have h1 := re_sum_mul_conj_root (fun j => (1 - share j p) ^ 2) i
    rw [← imbalance, hp, zero_mul, Complex.zero_re] at h1
    linarith
  have h1 : (1 - share i p) ^ 2 = (1 - share j p) ^ 2 := by linarith [h i, h j]
  have h2 := (sq_eq_sq₀ (sub_nonneg.2 (share_le_one i p)) (sub_nonneg.2 (share_le_one j p))).1 h1
  linarith

/-- The level in the middle of the arc of a line. -/
theorem angle_eq_neg_root_iff (hp : imbalance p ≠ 0) : angle p = -root k ↔
    share (k + 1) p = share (k + 2) p ∧ share k p < share (k + 1) p := by
  have hN := norm_pos_iff.2 hp
  have h0 (j) := sub_nonneg.2 (share_le_one j p)
  constructor
  · intro h
    have h1 := coe_angle p
    rw [h, Circle.coe_neg, mul_neg, neg_inj] at h1
    have h2 (i : Fin 3) := re_sum_mul_conj_root (fun j => (1 - share j p) ^ 2) i
    have h3 (i : Fin 3) : ‖imbalance p‖ * ((root k : ℂ) * conj (root i : ℂ)).re =
        (3 * (1 - share i p) ^ 2 - ∑ j, (1 - share j p) ^ 2) / 2 := by
      rw [← h2 i, ← imbalance, ← h1, mul_assoc, Complex.re_ofReal_mul, h1]
    have h4 : ((root k : ℂ) * conj (root (k + 1) : ℂ)).re = -1 / 2 ∧
        ((root k : ℂ) * conj (root (k + 2) : ℂ)).re = -1 / 2 ∧
          ((root k : ℂ) * conj (root k : ℂ)).re = 1 := by
      have h5 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      fin_cases k <;> simp [coe_root] <;> refine ⟨?_, ?_⟩ <;> nlinarith
    have h5 := h3 (k + 1)
    have h6 := h3 (k + 2)
    have h7 := h3 k
    rw [h4.1] at h5
    rw [h4.2.1] at h6
    rw [h4.2.2] at h7
    refine ⟨?_, ?_⟩
    · have h8 : (1 - share (k + 1) p) ^ 2 = (1 - share (k + 2) p) ^ 2 := by linarith
      have h9 := (sq_eq_sq₀ (h0 _) (h0 _)).1 h8
      linarith
    · have h8 : (1 - share (k + 1) p) ^ 2 < (1 - share k p) ^ 2 := by linarith
      have h9 := lt_of_pow_lt_pow_left₀ 2 (h0 _) h8
      linarith
  · rintro ⟨h1, h2⟩
    have h3 := imbalance_of_share_eq h1
    have h4 : 0 < (1 - share k p) ^ 2 - (1 - share (k + 1) p) ^ 2 := by
      have := h0 (k + 1)
      nlinarith [h0 k]
    rw [angle, h3, ← mul_neg, ← Circle.coe_neg]
    exact direction_real_mul h4 _

/-- The points that stay in the closed manifold if it is cut along the level in the middle of the
arc of a line: the others form a solid torus. -/
theorem imbalance_ne_zero_and_angle_ne_iff : imbalance p ≠ 0 ∧ angle p ≠ -root k ↔
    ¬(share (k + 1) p = share (k + 2) p ∧ share k p ≤ share (k + 1) p) := by
  by_cases hp : imbalance p = 0
  · exact iff_of_false (fun h => h.1 hp) fun h =>
      h ⟨share_eq_of_imbalance_eq_zero hp _ _, (share_eq_of_imbalance_eq_zero hp _ _).le⟩
  · rw [Ne, Ne, angle_eq_neg_root_iff hp, and_iff_right hp, not_iff_not]
    refine and_congr_right fun h => ⟨le_of_lt, fun h1 => h1.lt_of_ne fun h2 => hp ?_⟩
    rw [imbalance_of_share_eq h, h2, sub_self, Complex.ofReal_zero, zero_mul]

theorem isOpen_ne_angle (k : Fin 3) :
    IsOpen {p : ProjectivePlane | imbalance p ≠ 0 ∧ angle p ≠ -root k} := by
  simp only [imbalance_ne_zero_and_angle_ne_iff]
  exact ((isClosed_eq (continuous_share _) (continuous_share _)).inter
    (isClosed_le (continuous_share _) (continuous_share _))).isOpen_compl

variable {Y Y' : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  {τ : Circle × ℂ → Y} {ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y' ∞} {τ' : Circle × ℂ → Y'}
  [T2Space Y] [IsManifold (𝓡 3) ∞ Y] (hτ : IsTube τ)

/-- The inclusion of the plane less the torus and less a level. -/
theorem exists_planeMap (k : Fin 3) :
    ∃ j : PartialDiffeomorph (𝓡 4) (𝓡 4) ProjectivePlane (Circuit hτ) ∞,
      j.source = {p | imbalance p ≠ 0 ∧ angle p ≠ -root k} ∧
        ∀ p : planePart, j p = plane hτ p := by
  have : Nonempty (Circuit hτ) := ⟨plane hτ (toPlane (Classical.arbitrary _))⟩
  have : Nonempty ProjectivePlane := ⟨(toPlane (Classical.arbitrary _) : ProjectivePlane)⟩
  let f : ProjectivePlane → Circuit hτ :=
    Function.extend Subtype.val (plane hτ) fun _ => Classical.arbitrary _
  have hf (p : planePart) : f p = plane hτ p := Subtype.val_injective.extend_apply _ _ p
  have hl (p : ProjectivePlane) (hp : p ∈ {p | imbalance p ≠ 0 ∧ angle p ≠ -root k}) :
      IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ f p :=
    isLocalDiffeomorphAt_of_eventually_comp_eq
      (isLocalDiffeomorph_subtype_val planePart ⟨p, hp.1⟩)
      (isLocalDiffeomorph_plane hτ ⟨p, hp.1⟩) (Eventually.of_forall hf)
  have hi : InjOn f {p | imbalance p ≠ 0 ∧ angle p ≠ -root k} := fun p hp p' hp' h =>
    congrArg Subtype.val (injective_plane hτ ((hf ⟨p, hp.1⟩).symm.trans (h.trans (hf ⟨p', hp'.1⟩))))
  obtain ⟨Φ, h1, h2, h3⟩ := exists_partialDiffeomorph_of_injOn (I := 𝓡 4) (J := 𝓡 4) (n := ∞) hl hi
    (isOpen_ne_angle k)
  exact ⟨Φ, h1, fun p => (congrFun h3 _).trans (hf p)⟩

variable (h : IsFilling k τ ψ τ')
include h

/-- **The coordinates over the whole circle** less the core over the arcs of the other lines. -/
theorem exists_levels : ∃ L : PartialDiffeomorph (𝓡 4) ((𝓡 1).prod (𝓡 3)) (Circuit hτ)
    (Circle × Y') ∞, (∀ x, L x = levelMap hτ ψ τ' k x) ∧
      L.source = range (outer hτ) ∪ height hτ ⁻¹' arc k ∧
      L.target = {q | q.2 ∈ ψ.target ∨ q.1 ∈ arc k} := by
  obtain ⟨Φ, h1, h2, h3⟩ := exists_level hτ h
  have hψ (y : hτ.exterior) : (y : Y) ∈ ψ.source := h.source_eq ▸ y.2
  have hr := (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph
  have hΦ : levelMap hτ ψ τ' k = Φ := funext fun x => (h1 x).symm
  have hl (x : Circuit hτ) (hx : x ∈ range (outer hτ) ∪ height hτ ⁻¹' arc k) :
      IsLocalDiffeomorphAt (𝓡 4) ((𝓡 1).prod (𝓡 3)) ∞ (levelMap hτ ψ τ' k) x := by
    obtain ⟨y, rfl⟩ | hx := hx
    · have h1 := ((hr.prodMap (isLocalDiffeomorph_subtype_val hτ.exterior)) y).comp _ _
        ((hr y.1).prodMap (ψ.isLocalDiffeomorphAt _ _ _ (hψ y.2)))
      exact isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorph_outer hτ y) h1
        (Eventually.of_forall fun y => levelMap_outer hτ h y)
    · rw [hΦ]
      exact Φ.isLocalDiffeomorphAt _ _ _ (h2 ▸ hx)
  have hi : InjOn (levelMap hτ ψ τ' k) (range (outer hτ) ∪ height hτ ⁻¹' arc k) := by
    have h4 (x x' : Circuit hτ) (hx : x ∈ height hτ ⁻¹' arc k)
        (hxx' : levelMap hτ ψ τ' k x = levelMap hτ ψ τ' k x') : x = x' := by
      have h5 := congrArg Prod.fst hxx'
      rw [levelMap_fst hτ h, levelMap_fst hτ h] at h5
      rw [hΦ] at hxx'
      exact Φ.injOn (h2 ▸ hx) (h2 ▸ (by rwa [mem_preimage, ← h5])) hxx'
    rintro _ (⟨y, rfl⟩ | hx) _ (⟨y', rfl⟩ | hx') hxx'
    · rw [levelMap_outer hτ h, levelMap_outer hτ h] at hxx'
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxx'
      exact congrArg _ (Prod.ext h1 (Subtype.ext (ψ.injOn (hψ y.2) (hψ y'.2) h2)))
    · exact (h4 _ _ hx' hxx'.symm).symm
    · exact h4 _ _ hx hxx'
    · exact h4 _ _ hx hxx'
  have : Nonempty (Circuit hτ) := ⟨plane hτ (toPlane (Classical.arbitrary _))⟩
  obtain ⟨L, h4, h5, h6⟩ := exists_partialDiffeomorph_of_injOn (I := 𝓡 4)
    (J := (𝓡 1).prod (𝓡 3)) (n := ∞) hl hi ((isLocalDiffeomorph_outer hτ).isOpen_range.union
      ((isOpen_arc k).preimage (contMDiff_height hτ).continuous))
  refine ⟨L, fun x => congrFun h6 x, h4, h5.trans (Subset.antisymm ?_ ?_)⟩
  · rintro _ ⟨_, ⟨y, rfl⟩ | hx, rfl⟩
    · rw [levelMap_outer hτ h]
      exact Or.inl (ψ.map_source (hψ y.2))
    · exact Or.inr ((levelMap_fst hτ h _).symm ▸ hx)
  · rintro ⟨z, y'⟩ (hy' | hz)
    · have h7 := ψ.map_target hy'
      refine ⟨outer hτ (z, ⟨ψ.symm y', (h.source_eq ▸ h7 :)⟩), Or.inl (mem_range_self _), ?_⟩
      rw [levelMap_outer hτ h]
      exact Prod.ext rfl (ψ.right_inv hy')
    · have h7 : (z, y') ∈ Φ.target := h3 ▸ ⟨hz, trivial⟩
      exact ⟨Φ.symm (z, y'), Or.inr (h2 ▸ Φ.map_target h7), (h1 _).symm.trans (Φ.right_inv h7)⟩

end FurtherProofs.InstantonKnot.Circuit
