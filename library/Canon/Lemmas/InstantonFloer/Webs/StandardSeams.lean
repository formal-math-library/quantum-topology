/-
Foams whose branches meet at equal angles along the seams.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Canon.Lemmas.InstantonFloer.Webs.ChartMetrics
import Canon.Lemmas.InstantonFloer.Webs.ConeHomeomorph
import Canon.Lemmas.InstantonFloer.Webs.EqualAngles
import Canon.Lemmas.InstantonFloer.Webs.StandardPosition

/-!
# Seams at equal angles

Kronheimer and Mrowka first bring a foam into a position in which the three branches at each point
of a seam meet at equal angles, for a Riemannian metric.  Then its tetrahedral points are regular:
near each of them the foam is the cone on the edges of a regular tetrahedron.  Conversely the
branches meet at equal angles near regular tetrahedral points, for some metric.

## Main definitions

* `InstantonWeb.HasEqualAngles`: three branches meet at equal angles.
* `InstantonWeb.Foam.seams`: the seams of a foam.

## Main results

* `InstantonWeb.Foam.mem_regularTetrahedralPoints_iff_hasEqualAngles`: a tetrahedral point is
  regular if and only if the branches meet at equal angles near it, for some metric.
* `InstantonWeb.Foam.tetrahedralPoints_subset_of_hasEqualAngles`: a foam whose branches meet at
  equal angles along all seams has regular tetrahedral points only.
-/

open Set Filter InstantonWeb InstantonWeb.Tetrahedron FurtherNotions.FoamSeams
open Supplements.FoamVertices
open scoped Topology ContDiff

noncomputable section

namespace InstantonWeb

/-- Three branches of the set `X` meet at the point `p` at **equal angles** for the Riemannian
metric `g`: their tangent half-planes at `p` are bounded by one line, with the unit vector `e`, lie
in one 3-dimensional subspace, and the unit vectors `u i` in them across this line make angles of
`2 π / 3`.

See more: kronheimer-mrowka-tait-colorings-instanton p.5 -/
def HasEqualAngles (g : SpaceTimeMetric) (X : Set SpaceTime) (p : SpaceTime) : Prop :=
  ∃ (e : SpaceTime) (u : Fin 3 → SpaceTime), g.inner p e e = 1 ∧ (∀ i, g.inner p e (u i) = 0) ∧
    (∀ i j : Fin 3, g.inner p (u i) (u j) = if i = j then 1 else Real.cos (2 * Real.pi / 3)) ∧
      posTangentConeAt X p = {w | ∃ i, ∃ a b : ℝ, 0 ≤ b ∧ w = a • e + b • u i}

/-- The cosine of the outer angle of an equilateral triangle. -/
private theorem cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

/-! ### Tangent cones -/

section Cones

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X S : Set E} {p : E}

/-- The derivative of a map carries the tangent vectors of a set to tangent vectors of any set into
which the map carries it near the point. -/
theorem mapsTo_posTangentConeAt {f : E → E} {f' : E →L[ℝ] E} (hf : HasFDerivAt f f' p)
    (h : ∀ᶠ x in 𝓝 p, x ∈ X → f x ∈ S) :
    MapsTo f' (posTangentConeAt X p) (posTangentConeAt S (f p)) := fun y hy => by
  obtain ⟨ι, l, hl, c, d, hd, hX, hc⟩ := exists_fun_of_mem_tangentConeAt hy
  have h1 : Tendsto (fun n => p + d n) l (𝓝 p) := by simpa using tendsto_const_nhds.add hd
  refine mem_tangentConeAt_of_seq l c (fun n => f (p + d n) - f p) ?_ ?_ ?_
  · exact tendsto_sub_nhds_zero_iff.2 (hf.continuousAt.tendsto.comp h1)
  · filter_upwards [hX, h1.eventually h] with n h2 h3
    simpa using h3 h2
  · exact (hf.hasFDerivWithinAt (s := univ)).lim (c := fun n => (c n : ℝ)) hd (by simp) hc

/-- A closed cone that is kept by the translation by one of its points is its own tangent cone
there. -/
theorem posTangentConeAt_eq_self (hS : IsClosed S) (h0 : ∀ r : ℝ, 0 ≤ r → ∀ x ∈ S, r • x ∈ S)
    (hp : ∀ x, p + x ∈ S ↔ x ∈ S) : posTangentConeAt S p = S := by
  refine Subset.antisymm (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨ι, l, hl, c, d, hd, hX, hc⟩ := exists_fun_of_mem_tangentConeAt hy
    exact hS.mem_of_tendsto hc (hX.mono fun n hn => h0 _ (c n).2 _ ((hp _).1 hn))
  · refine mem_posTangentConeAt_of_frequently_mem (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hp _).2 (h0 t (le_of_lt ht) _ hy)

/-- The tangent cone in a chart. -/
theorem exists_posTangentConeAt_eq {φ : OpenPartialHomeomorph E E} (hφ : ContDiffOn ℝ ∞ φ φ.source)
    (hφ' : ContDiffOn ℝ ∞ φ.symm φ.target) (hX : ∀ x ∈ φ.source, x ∈ X ↔ φ x ∈ S)
    (hp : p ∈ φ.source) : ∃ A : E ≃L[ℝ] E, fderiv ℝ φ p = A ∧
      posTangentConeAt X p = A ⁻¹' posTangentConeAt S (φ p) := by
  obtain ⟨A, h1, h2⟩ := exists_fderiv_eq_equiv hφ hφ' hp
  refine ⟨A, h1.fderiv, Subset.antisymm ?_ fun v hv => ?_⟩
  · exact mapsTo_posTangentConeAt h1
      (by filter_upwards [φ.open_source.mem_nhds hp] with x hx using (hX x hx).1)
  · have h3 := mapsTo_posTangentConeAt (S := X) h2 (by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hp)] with x hx h
      exact (hX _ (φ.map_target hx)).2 (by rwa [φ.right_inv hx])) hv
    simpa [φ.left_inv hp] using h3

end Cones

/-- **Half-planes at equal angles:** let the half-planes spanned by the line of `e` and the vectors
`u i` be those spanned by the line of `v` and the vectors `m l`.  If the `u i` are unit vectors
across the line at angles of `2 π / 3`, then a combination of the `m l` with positive coefficients
lies in the line of `v`. -/
theorem exists_relation_of_halfPlanes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ x, B x x = 0 → x = 0) {e v : E} {u m : Fin 3 → E}
    (he : B e e = 1) (heu : ∀ i, B e (u i) = 0)
    (hu : ∀ i j, B (u i) (u j) = if i = j then 1 else -1 / 2) (hv : v ≠ 0)
    (h : {w | ∃ i, ∃ a b : ℝ, 0 ≤ b ∧ w = a • e + b • u i} =
      {w | ∃ l, ∃ s t : ℝ, 0 ≤ t ∧ w = s • v + t • m l}) :
    ∃ (c : Fin 3 → ℝ) (t : ℝ), (∀ l, 0 < c l) ∧ ∑ l, c l • m l = t • v := by
  -- a positive combination of two of the half-planes
  have key {i j : Fin 3} {b b' a : ℝ} (hb : 0 ≤ b) (hb' : 0 ≤ b')
      (h0 : a • e + (b • u i + b' • u j) = 0) : a = 0 ∧ b = 0 ∧ b' = 0 := by
    have h1 := congrArg (B e) h0
    have h2 := congrArg (B (u i)) h0
    have h3 := congrArg (B (u j)) h0
    simp only [map_add, map_smul, he, heu, hu, smul_eq_mul, map_zero, mul_zero, mul_one, add_zero,
      if_true] at h1 h2 h3
    subst h1
    rw [zero_mul, zero_add] at h2 h3
    split_ifs at h2 h3 with h4 h5 h5
    · exact ⟨rfl, by linarith, by linarith⟩
    · exact (h5 h4.symm).elim
    · exact (h4 h5.symm).elim
    · exact ⟨rfl, by linarith, by linarith⟩
  -- the lines agree
  obtain ⟨a, ha⟩ : ∃ a : ℝ, v = a • e := by
    obtain ⟨i, a, b, hb, h1⟩ : v ∈ {w | ∃ i, ∃ a b : ℝ, 0 ≤ b ∧ w = a • e + b • u i} :=
      h ▸ ⟨0, 1, 0, le_rfl, by simp⟩
    obtain ⟨j, a', b', hb', h2⟩ : -v ∈ {w | ∃ i, ∃ a b : ℝ, 0 ≤ b ∧ w = a • e + b • u i} :=
      h ▸ ⟨0, -1, 0, le_rfl, by simp⟩
    have h3 : (a + a') • e + (b • u i + b' • u j) = 0 := by
      rw [← add_neg_cancel v, h2, h1]
      module
    exact ⟨a, by rw [h1, (key hb hb' h3).2.1, zero_smul, add_zero]⟩
  have ha0 : a ≠ 0 := fun h0 => hv (by rw [ha, h0, zero_smul])
  have h1 (i) : ∃ l, ∃ s t : ℝ, 0 ≤ t ∧ u i = s • v + t • m l := by
    have : u i ∈ {w | ∃ i, ∃ a b : ℝ, 0 ≤ b ∧ w = a • e + b • u i} :=
      ⟨i, 0, 1, zero_le_one, by simp⟩
    rwa [h] at this
  choose σ s t ht hs using h1
  have ht0 (i) : t i ≠ 0 := fun h0 => by
    have h2 : (-(s i * a)) • e + ((1 : ℝ) • u i + (0 : ℝ) • u i) = 0 := by
      rw [hs i, h0, ha]
      module
    exact one_ne_zero (key zero_le_one le_rfl h2).2.1
  have hσ : Function.Injective σ := fun i j hij => by
    by_contra hne
    have h2 : t j • u i - t i • u j = ((t j * s i - t i * s j) * a) • e := by
      rw [hs i, hs j, hij, ha]
      module
    have h3 := congrArg (B e) h2
    simp only [map_sub, map_smul, he, heu, smul_eq_mul, mul_zero, mul_one, sub_zero] at h3
    rw [← h3, zero_smul] at h2
    have h4 := congrArg (B (u i)) h2
    simp only [map_sub, map_smul, hu, smul_eq_mul, if_true, if_neg hne, map_zero] at h4
    linarith [(ht i).lt_of_ne' (ht0 i), (ht j).lt_of_ne' (ht0 j)]
  have h0 : ∑ i, u i = 0 := hB _ (by
    simp [hu, Fin.sum_univ_three, Fin.ext_iff]
    norm_num)
  let τ : Fin 3 ≃ Fin 3 := .ofBijective σ (Finite.injective_iff_bijective.1 hσ)
  refine ⟨fun l => t (τ.symm l), -∑ i, s i, fun l => (ht _).lt_of_ne' (ht0 _), ?_⟩
  rw [← τ.sum_comp, neg_smul, eq_neg_iff_add_eq_zero, Finset.sum_smul, ← Finset.sum_add_distrib,
    ← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hs i, add_comm]
  exact congrArg (fun j => s i • v + t j • m (σ i)) (τ.symm_apply_apply i)

section Tetrahedral

variable {v : Fin 4 → Space} {mid : Fin 4 → Fin 4 → Space} (h : IsTetrahedralData v mid)
include h

/-- Along the ray of each of the four points the tangent cone consists of three half-planes. -/
theorem posTangentConeAt_tetrahedralModel (i : Fin 4) {r : ℝ} (hr : 0 < r) :
    posTangentConeAt (tetrahedralModel v mid) ((0 : ℝ), r • v i) =
      {w | ∃ l, ∃ s t : ℝ, 0 ≤ t ∧
        w = s • ((0 : ℝ), v i) + t • ((0 : ℝ), middle mid i (i.succAbove l))} := by
  set H : Set SpaceTime := {w | ∃ l, ∃ s t : ℝ, 0 ≤ t ∧
    w = s • ((0 : ℝ), v i) + t • ((0 : ℝ), middle mid i (i.succAbove l))} with hH
  have h1 : H = Prod.fst ⁻¹' {0} ∩ Prod.snd ⁻¹' ⋃ l,
      (isArc h (Fin.succAbove_ne i l).symm).plane '' {p | 0 ≤ p.2} := by
    ext w
    simp only [hH, mem_ofPred_eq, Prod.ext_iff, mem_inter_iff, mem_preimage, mem_iUnion, mem_image,
      Prod.exists, IsArc.plane, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply]
    constructor
    · rintro ⟨l, s, t, ht, h1, h2⟩
      exact ⟨by simpa using h1, l, s, t, ht, by simpa using h2.symm⟩
    · rintro ⟨h1, l, s, t, ht, h2⟩
      exact ⟨l, s, t, ht, by simpa using h1, by simpa using h2.symm⟩
  have h2 : IsClosed H := by
    rw [h1]
    refine (isClosed_singleton.preimage continuous_fst).inter
      ((isClosed_iUnion_of_finite fun l => ?_).preimage continuous_snd)
    exact (isArc h (Fin.succAbove_ne i l).symm).isClosedEmbedding_plane.isClosedMap _
      (isClosed_le continuous_const continuous_snd)
  have h3 : ∀ᶠ x in 𝓝 ((0 : ℝ), r • v i), x ∈ tetrahedralModel v mid ↔ x ∈ H := by
    filter_upwards [eventually_mem_iff_ray h hr] with q hq
    rw [hq]
    constructor
    · rintro ⟨h4, k, hk, s, t, h5, ht⟩
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk.symm
      exact ⟨l, s, t, ht, Prod.ext (by simp [h4]) (by simp [h5])⟩
    · rintro ⟨l, s, t, ht, rfl⟩
      exact ⟨by simp, _, (Fin.succAbove_ne i l).symm, s, t, by simp, ht⟩
  refine (tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 (h3.mono fun _ => propext))).trans
    (posTangentConeAt_eq_self h2 ?_ fun x => ?_)
  · rintro c hc _ ⟨l, s, t, ht, rfl⟩
    exact ⟨l, c * s, c * t, mul_nonneg hc ht, by module⟩
  · rw [show ((0 : ℝ), r • v i) = r • ((0 : ℝ), v i) from Prod.ext (by simp) rfl]
    constructor
    · rintro ⟨l, s, t, ht, h5⟩
      exact ⟨l, s - r, t, ht, by rw [sub_smul, sub_add_eq_add_sub, ← h5, add_sub_cancel_left]⟩
    · rintro ⟨l, s, t, ht, rfl⟩
      exact ⟨l, r + s, t, ht, by module⟩

/-- Equal angles at one point of a seam give a relation. -/
theorem HasEqualAngles.exists_relation {X : Set SpaceTime} {p : SpaceTime} {g : SpaceTimeMetric}
    (hg : HasEqualAngles g X p) {φ : OpenPartialHomeomorph SpaceTime SpaceTime}
    (hφ : ContDiffOn ℝ ∞ φ φ.source) (hφ' : ContDiffOn ℝ ∞ φ.symm φ.target)
    (hX : ∀ x ∈ φ.source, x ∈ X ↔ φ x ∈ tetrahedralModel v mid) (hp : p ∈ φ.source) {i : Fin 4}
    {r : ℝ} (hr : 0 < r) (hpr : φ p = (0, r • v i)) : ∃ (c : Fin 3 → ℝ) (t : ℝ), (∀ l, 0 < c l) ∧
      ∑ l, c l • middle mid i (i.succAbove l) = t • v i := by
  obtain ⟨e, u, h1, h2, h3, h4⟩ := hg
  obtain ⟨A, -, hA⟩ := exists_posTangentConeAt_eq hφ hφ' hX hp
  rw [hpr, posTangentConeAt_tetrahedralModel h i hr] at hA
  have hv : A.symm (0, v i) ≠ 0 := fun h0 => by
    simpa [show v i = 0 from congrArg Prod.snd (A.symm.map_eq_zero_iff.1 h0)] using h.1 i
  have h5 : {w | ∃ i, ∃ a b : ℝ, 0 ≤ b ∧ w = a • e + b • u i} = {w | ∃ l, ∃ s t : ℝ, 0 ≤ t ∧
      w = s • A.symm (0, v i) + t • A.symm (0, middle mid i (i.succAbove l))} := by
    rw [← h4, hA]
    ext w
    simp only [mem_preimage, mem_ofPred_eq, ← map_smul, ← map_add,
      ContinuousLinearEquiv.eq_symm_apply]
  obtain ⟨c, t, hc, h6⟩ := exists_relation_of_halfPlanes (E := SpaceTime) (g.inner p)
    (fun x hx => by_contra fun h0 => (g.pos p x h0).ne' hx) h1 h2
    (fun i j => (h3 i j).trans (by rw [cos_two_pi_div_three])) hv h5
  exact ⟨c, t, hc, by simpa [Prod.snd_sum] using congrArg (fun w => (A w).2) h6⟩

end Tetrahedral

/-! ### Foams -/

variable {K₀ K₁ : Web}

/-- The seams of a foam: the points between its ends near which it is three half-planes along a
line. -/
def Foam.seams (F : Foam K₀ K₁) : Set SpaceTime :=
  {p ∈ F.carrier | p.1 ∈ Ioo 0 1 ∧ ∃ d : Fin 3 → Space, (∀ i, d i ≠ 0) ∧
    (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧ HasLocalModel F.carrier p (seamModel d)}

variable {F : Foam K₀ K₁} {q : SpaceTime}

theorem Foam.mem_regularTetrahedralPoints_of_hasEqualAngles (hq : q ∈ F.tetrahedralPoints)
    {g : SpaceTimeMetric} (hg : ∀ᶠ p in 𝓝 q, p ∈ F.seams → HasEqualAngles g F.carrier p) :
    q ∈ F.regularTetrahedralPoints := by
  obtain ⟨h1, h2, v, mid, h, hm⟩ := hq
  refine ⟨h1, h2, (hasLocalModel_tetrahedralCone_iff_zero_mem h hm).2
    (zero_mem_interior_of_relations h fun i => ?_)⟩
  obtain ⟨φ, hp, h0, hφ, hφ', hX⟩ := hm
  -- a point of the seam near `q`
  have ht : (0 : SpaceTime) ∈ φ.target := h0 ▸ φ.map_source hp
  have h3 : Tendsto (fun r : ℝ => ((0 : ℝ), r • v i)) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Continuous fun r : ℝ => ((0 : ℝ), r • v i) := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (h3.tendsto' 0 0 (by simp))
  have h4 : Tendsto φ.symm (𝓝 0) (𝓝 q) := by
    have h4 := φ.symm.continuousAt ht
    rwa [ContinuousAt, ← h0, φ.left_inv hp, h0] at h4
  obtain ⟨r, ⟨h5, h6, h7⟩, hr⟩ := ((h3.eventually ((φ.open_target.eventually_mem ht).and
    (h4.eventually (hg.and ((isOpen_Ioo.preimage continuous_fst).eventually_mem h2))))).and
      self_mem_nhdsWithin).exists
  have hs := φ.map_target h5
  have hr' := φ.right_inv h5
  refine HasEqualAngles.exists_relation h (h6 ⟨(hX _ hs).2 ?_, h7, ?_⟩) hφ hφ' hX hs hr hr'
  · rw [hr']
    exact mem_tetrahedralModel.2 ⟨rfl, i, i.succAbove 0, (Fin.succAbove_ne i 0).symm, r, 0, 0,
      hr.le, le_rfl, le_rfl, by simp⟩
  · obtain ⟨d, hd, hne, h8⟩ := hasLocalModel_seam_tetrahedral h i hr
    exact ⟨d, hd, hne, hasLocalModel_of_chart hφ hφ' hX hs (hr'.symm ▸ h8)⟩

/-- The half-planes of the regular cone at its edges. -/
theorem exists_equal_angles_corner (i : Fin 4) : ∃ u : Fin 3 → Space,
    (∀ l, inner ℝ (corner i) (u l) = 0) ∧
    (∀ l l', inner ℝ (u l) (u l') = if l = l' then 1 else Real.cos (2 * Real.pi / 3)) ∧
    ∀ l, ∃ a b : ℝ, 0 < a ∧
      u l = a • middle (shortMiddle corner) i (i.succAbove l) + b • corner i := by
  have hκ : √(9 / 8 : ℝ) * √(9 / 8) = 9 / 8 := Real.mul_self_sqrt (by norm_num)
  have hi (l : Fin 3) : i ≠ i.succAbove l := (Fin.succAbove_ne i l).symm
  refine ⟨fun l => √(9 / 8) • (corner (i.succAbove l) + (1 / 3 : ℝ) • corner i), fun l => ?_,
    fun l l' => ?_, fun l => ?_⟩
  · rw [inner_smul_right, inner_add_right, inner_smul_right, inner_corner, inner_corner,
      if_neg (hi l), if_pos rfl]
    norm_num
  · rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left, ← mul_assoc]
    simp only [inner_corner, if_neg (hi _), if_neg (hi _).symm, if_true, Fin.succAbove_right_inj,
      cos_two_pi_div_three, conj_trivial, hκ]
    split_ifs <;> norm_num
  · have h1 := (isArc isTetrahedralData_corner (hi l)).eq_sub
    have h2 : 0 < ‖corner i + corner (i.succAbove l)‖ := norm_pos_iff.2 fun h0 => by
      have := congrArg (inner ℝ (corner i)) h0
      rw [inner_add_right, inner_corner, inner_corner, if_pos rfl, if_neg (hi l),
        inner_zero_right] at this
      norm_num at this
    refine ⟨√(9 / 8) * ‖corner i + corner (i.succAbove l)‖, √(9 / 8) * (-2 / 3), by positivity, ?_⟩
    calc _ = √(9 / 8) • ((2 * (‖corner i + corner (i.succAbove l)‖ / 2)) •
          middle (shortMiddle corner) i (i.succAbove l) - corner i + (1 / 3 : ℝ) • corner i) := by
          rw [← h1]
      _ = _ := by module

theorem exists_hasEqualAngles {T : Set SpaceTime} (hT : T.Finite)
    (h : T ⊆ F.regularTetrahedralPoints) : ∃ g : SpaceTimeMetric, ∀ q ∈ T, ∀ᶠ p in 𝓝 q,
      p ∈ F.seams → HasEqualAngles g F.carrier p := by
  have hd := isTetrahedralData_corner
  have h1 : ∀ q ∈ T, HasLocalModel F.carrier q (tetrahedralModel corner (shortMiddle corner)) :=
    fun q hq => by
      rw [StandardPosition.tetrahedralModel_corner]
      exact (h hq).2.2
  have h1' := h1
  have : Nonempty (OpenPartialHomeomorph SpaceTime SpaceTime) := ⟨.refl _⟩
  choose! φ hp h0 hφ hφ' hX using h1'
  obtain ⟨g, hg⟩ := exists_metric_of_charts hT φ hp hφ hφ'
  refine ⟨g, fun q hq => ?_⟩
  filter_upwards [hg q hq, (φ q).open_source.mem_nhds (hp q hq)] with p hgp hpq
  rintro ⟨-, -, d, hd1, hd2, hd3⟩
  -- the point lies on one of the four rays
  have h2 : p ∈ offFacets F.carrier := by
    refine (mem_iff_of_hasLocalModel (hasLocalModel_offFacets hd3)).2 ?_
    rw [offFacets_seamModel hd1 hd2]
    rfl
  have h3 : φ q p ∈ offFacets (tetrahedralModel corner (shortMiddle corner)) :=
    ⟨(hX q hq p hpq).1 h2.1,
      fun h4 => h2.2 (hasLocalModel_of_chart (hφ q hq) (hφ' q hq) (hX q hq) hpq h4)⟩
  rw [offFacets_tetrahedralModel hd] at h3
  obtain ⟨h4, i, r, hr, h5⟩ := h3
  have h6 : φ q p = (0, r • corner i) := Prod.ext h4 h5
  have hr' : 0 < r := hr.lt_of_ne' fun h7 => by
    have h8 : p = q := (φ q).injOn hpq (hp q hq) (by rw [h0 q hq, h6, h7, zero_smul]; rfl)
    exact not_hasSeamModel_of_data hd (h1 q hq) (.inr ⟨d, hd1, hd2, h8 ▸ hd3⟩)
  obtain ⟨A, hA, h7⟩ := exists_posTangentConeAt_eq (hφ q hq) (hφ' q hq) (hX q hq) hpq
  rw [h6, posTangentConeAt_tetrahedralModel hd i hr'] at h7
  obtain ⟨u, h8, h9, h10⟩ := exists_equal_angles_corner i
  simp only [hA, ContinuousLinearEquiv.coe_coe] at hgp
  refine ⟨A.symm (0, corner i), fun l => A.symm (0, u l), ?_, fun l => ?_, fun l l' => ?_, ?_⟩
  · rw [hgp]
    simp [hd.1 i]
  · rw [hgp]
    simp [h8]
  · rw [hgp]
    simp [h9]
  · rw [h7]
    ext w
    simp only [mem_preimage, mem_ofPred_eq, ← map_smul, ← map_add,
      ContinuousLinearEquiv.eq_symm_apply]
    refine exists_congr fun l => ?_
    obtain ⟨a, b, ha, h11⟩ := h10 l
    constructor
    · rintro ⟨s, t, ht, h12⟩
      refine ⟨s - t / a * b, t / a, by positivity, ?_⟩
      rw [h12, h11]
      refine Prod.ext (by simp) ?_
      simp only [Prod.snd_add, Prod.smul_snd]
      match_scalars <;> field_simp
      ring
    · rintro ⟨s, t, ht, h12⟩
      refine ⟨s + t * b, t * a, by positivity, ?_⟩
      rw [h12, h11]
      refine Prod.ext (by simp) ?_
      simp only [Prod.snd_add, Prod.smul_snd]
      module

/-- **Standard position:** a tetrahedral point of a foam is regular if and only if, for some
Riemannian metric, the three branches at every point near it of a seam meet at equal angles.

The metric may be chosen instead of moving the foam, as a diffeomorphism of space-time carries the
one to the other. -/
theorem Foam.mem_regularTetrahedralPoints_iff_hasEqualAngles (hq : q ∈ F.tetrahedralPoints) :
    q ∈ F.regularTetrahedralPoints ↔ ∃ g : SpaceTimeMetric,
      ∀ᶠ p in 𝓝 q, p ∈ F.seams → HasEqualAngles g F.carrier p := by
  refine ⟨fun h => ?_, fun ⟨g, hg⟩ => mem_regularTetrahedralPoints_of_hasEqualAngles hq hg⟩
  obtain ⟨g, hg⟩ := exists_hasEqualAngles (finite_singleton q) (singleton_subset_iff.2 h)
  exact ⟨g, hg q rfl⟩

/-- **Foams in standard position have regular tetrahedral points:** it is enough that the three
branches meet at equal angles at every point of a seam, for one Riemannian metric. -/
theorem Foam.tetrahedralPoints_subset_of_hasEqualAngles {g : SpaceTimeMetric}
    (h : ∀ p ∈ F.seams, HasEqualAngles g F.carrier p) :
    F.tetrahedralPoints ⊆ F.regularTetrahedralPoints := fun _ hq =>
  mem_regularTetrahedralPoints_of_hasEqualAngles hq (.of_forall h)

/-- All tetrahedral points of a foam are regular if and only if there is one Riemannian metric for
which the branches meet at equal angles along the seams near all of them. -/
theorem Foam.tetrahedralPoints_subset_iff_hasEqualAngles :
    F.tetrahedralPoints ⊆ F.regularTetrahedralPoints ↔ ∃ g : SpaceTimeMetric,
      ∀ q ∈ F.tetrahedralPoints, ∀ᶠ p in 𝓝 q, p ∈ F.seams → HasEqualAngles g F.carrier p :=
  ⟨exists_hasEqualAngles (StandardPosition.finite_tetrahedralPoints F), fun ⟨_, hg⟩ _ hq =>
    mem_regularTetrahedralPoints_of_hasEqualAngles hq (hg _ hq)⟩

end InstantonWeb
