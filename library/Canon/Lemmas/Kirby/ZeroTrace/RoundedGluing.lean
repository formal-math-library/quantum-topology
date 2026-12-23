/-
A ball with rounded handles, glued from smooth domains.
-/
import Canon.Lemmas.Kirby.ZeroTrace.CollarMap
import Canon.Lemmas.Kirby.ZeroTrace.HandleRounding
import Canon.Lemmas.Manifold.DiscreteCopies
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.RegularSublevelChart
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The ball with rounded handles

For a tube `T` of a link with at least one component, the rounded region of the handle coordinates
and the closed ball without compact neighbourhoods of the attaching regions are smooth domains.
The collar maps glue open parts of one copy of the first for each component to open parts of the
second; the result is a Hausdorff smooth manifold with boundary.

## Main definitions

* `Kirby.ballRegion T`: the part of the ball.
* `Kirby.roundedGluing T`: the gluing data.

## Main results

* `Kirby.roundedGluing_isSmooth`, `Kirby.t2Space_roundedGluing`.
* `Kirby.isManifold_roundedGluing`: the glued space is a smooth manifold.
-/

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Kirby

open HandleRounding

/-- The handle coordinates with `1 ≤ ‖a‖ ≤ 11/10` and `‖b‖ ≤ 11/10`, near the attaching
region. -/
def attachingBox : Set (ℂ × ℂ) := {q | 1 ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ 11 / 10 ∧ ‖q.2‖ ≤ 11 / 10}

/-- The box lies in the shell. -/
theorem attachingBox_subset_shell : attachingBox ⊆ shell := fun q hq =>
  ⟨by linarith [hq.1], by linarith [hq.2.1]⟩

/-- The box is compact. -/
theorem isCompact_attachingBox : IsCompact attachingBox := by
  refine ((isCompact_closedBall (0 : ℂ) (11 / 10)).prod
    (isCompact_closedBall (0 : ℂ) (11 / 10))).of_isClosed_subset ?_
    fun q hq => ⟨mem_closedBall_zero_iff.2 hq.2.1, mem_closedBall_zero_iff.2 hq.2.2⟩
  exact (isClosed_le continuous_const continuous_fst.norm).inter
    ((isClosed_le continuous_fst.norm continuous_const).inter
      (isClosed_le continuous_snd.norm continuous_const))

variable {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  (T : Knot.Tube K)

/-- The images of the boxes around the attaching regions. -/
def boxes : Set (EuclideanSpace ℝ (Fin 4)) := ⋃ i, collarMap T i '' attachingBox

/-- The closed ball without the images of the boxes around the attaching regions. -/
def ballRegion : Set (EuclideanSpace ℝ (Fin 4)) := closedBall 0 1 \ boxes T

/-- The images of the boxes under the collar maps make a closed set. -/
theorem isClosed_boxes : IsClosed (boxes T) :=
  isClosed_iUnion_of_finite fun i => (isCompact_attachingBox.image_of_continuousOn fun _ hq =>
    (contDiffAt_collarMap T i (ne_zero_of_mem_shell (attachingBox_subset_shell hq))).continuousAt
      |>.continuousWithinAt).isClosed

/-- The collar maps of different components have disjoint images, and each is injective on the
shell. -/
theorem eq_of_collarMap_eq {i j : Fin n} {q q' : ℂ × ℂ} (hq : q ∈ shell) (hq' : q' ∈ shell)
    (h : collarMap T i q = collarMap T j q') : i = j ∧ q = q' := by
  have hij : i = j := by
    have hx : ‖q.1‖ = ‖q'.1‖ := by
      have := congrArg norm h
      rw [norm_collarMap T i (by linarith [hq.2]), norm_collarMap T j (by linarith [hq'.2])] at this
      linarith
    unfold collarMap at h
    rw [← hx] at h
    exact (T.injective (Subtype.ext (smul_right_injective _ (by linarith [hq.2]) h))).1
  subst hij
  exact ⟨rfl, injOn_collarMap_shell T i hq hq' h⟩

/-- Every point of the part of the ball lies in a chart of a smooth domain. -/
theorem exists_domainChart_ballRegion (p : ballRegion T) :
    ∃ c : Manifold.DomainChart (𝓡∂ 4) (ballRegion T),
      (p : EuclideanSpace ℝ (Fin 4)) ∈ c.source := by
  obtain ⟨p, hp, hpZ⟩ := p
  rcases (mem_closedBall_zero_iff.1 hp).lt_or_eq with h | h
  · refine Manifold.DomainChart.exists_of_mem_interior finrank_euclideanSpace_fin
      (mem_interior.2 ⟨ball 0 1 ∩ (boxes T)ᶜ,
        fun x hx => ⟨ball_subset_closedBall hx.1, hx.2⟩,
        isOpen_ball.inter (isClosed_boxes T).isOpen_compl,
        mem_ball_zero_iff.2 h, hpZ⟩)
  · refine Manifold.DomainChart.exists_of_regular finrank_euclideanSpace_fin
      (isClosed_boxes T).isOpen_compl hpZ (F := fun x => 1 - ‖x‖ ^ 2)
      (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn ?_ fun x hx => ?_
    · intro h0
      have h1 := (hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_sub 1
      rw [h1.fderiv] at h0
      have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ => L p) h0
      simp [h] at h2
    · rw [ballRegion, Set.mem_sdiff, mem_closedBall_zero_iff, sub_nonneg,
        sq_le_one_iff₀ (norm_nonneg _)]
      exact and_iff_left hx

instance : ChartedSpace (EuclideanHalfSpace 4) (ballRegion T) :=
  Manifold.DomainChart.chartedSpace (exists_domainChart_ballRegion T)

instance : IsManifold (𝓡∂ 4) ∞ (ballRegion T) :=
  Manifold.DomainChart.isManifold (exists_domainChart_ballRegion T)

instance : IsManifold (𝓡∂ 4) 1 (ballRegion T) := IsManifold.of_le (n := ∞) (by simp)

instance : ChartedSpace (EuclideanHalfSpace 4) region :=
  Manifold.DomainChart.chartedSpace exists_domainChart

instance : IsManifold (𝓡∂ 4) ∞ region := Manifold.DomainChart.isManifold exists_domainChart

instance : IsManifold (𝓡∂ 4) 1 region := IsManifold.of_le (n := ∞) (by simp)

instance : ChartedSpace (EuclideanHalfSpace 4) (Fin n × region) :=
  Manifold.copiesChartedSpace _ _ _

instance : IsManifold (𝓡∂ 4) ∞ (Fin n × region) := Manifold.isManifold_copies

instance : IsManifold (𝓡∂ 4) 1 (Fin n × region) := IsManifold.of_le (n := ∞) (by simp)

/-- The centre of the handle coordinates lies in the rounded region. -/
theorem zero_mem_region : ((0 : ℂ), (0 : ℂ)) ∈ region := by
  rw [mem_region_iff_of_push_eq_zero (push_eq_zero (Or.inl (by norm_num)))]
  norm_num

/-- The centre of the ball lies in its glued part. -/
theorem zero_mem_ballRegion : (0 : EuclideanSpace ℝ (Fin 4)) ∈ ballRegion T := by
  refine ⟨mem_closedBall_self zero_le_one, ?_⟩
  intro hb
  obtain ⟨i, q, hq, h⟩ := mem_iUnion.1 hb
  have h1 := norm_collarMap T i (q := q) (by linarith [hq.2.1])
  rw [h, norm_zero] at h1
  linarith [hq.2.1]

instance : Nonempty region := ⟨⟨_, zero_mem_region⟩⟩

instance : Nonempty (ballRegion T) := ⟨⟨_, zero_mem_ballRegion T⟩⟩

/-- The part of the rounded region that is glued to the ball. -/
def handleOverlap : TopologicalSpace.Opens region :=
  ⟨{q | 3 / 4 < ‖(q : ℂ × ℂ).1‖ ∧ (11 / 10 < ‖(q : ℂ × ℂ).1‖ ∨ 11 / 10 < ‖(q : ℂ × ℂ).2‖)},
    (isOpen_lt continuous_const continuous_subtype_val.fst.norm).inter
      ((isOpen_lt continuous_const continuous_subtype_val.fst.norm).union
        (isOpen_lt continuous_const continuous_subtype_val.snd.norm))⟩

/-- The overlap on the handle lies in the shell, at `‖a‖ ≥ 1`. -/
theorem mem_shell_of_mem_handleOverlap {q : region} (hq : q ∈ handleOverlap) :
    (q : ℂ × ℂ) ∈ shell ∧ 1 ≤ ‖(q : ℂ × ℂ).1‖ := by
  obtain ⟨h1, h2⟩ := hq
  have hk : push (q : ℂ × ℂ) = 0 := by
    rcases h2 with h | h
    · exact push_eq_zero (Or.inr (Or.inl (by linarith)))
    · exact push_eq_zero (Or.inr (Or.inr (Or.inr (by linarith))))
  obtain ⟨h3, h4⟩ := (mem_region_iff_of_push_eq_zero hk).1 q.2
  refine ⟨⟨h1, h3⟩, ?_⟩
  rcases h4 with h | h
  · exact h
  · rcases h2 with h' | h' <;> linarith

/-- Shell points with `‖a‖ ≥ 1` outside the box go to the part of the ball. -/
theorem collarMap_mem_ballRegion (i : Fin n) {q : ℂ × ℂ} (hq : q ∈ shell) (h1 : 1 ≤ ‖q.1‖)
    (h2 : 11 / 10 < ‖q.1‖ ∨ 11 / 10 < ‖q.2‖) : collarMap T i q ∈ ballRegion T := by
  refine ⟨mem_closedBall_zero_iff.2
    (by rw [norm_collarMap T i (by linarith [hq.2])]; linarith), ?_⟩
  intro hb
  obtain ⟨j, q', hq', h⟩ := mem_iUnion.1 hb
  rw [(eq_of_collarMap_eq T (attachingBox_subset_shell hq') hq h).2] at hq'
  rcases h2 with h2 | h2 <;> linarith [hq'.2.1, hq'.2.2]

/-- The part of the ball that is glued to the rounded regions. -/
def ballOverlap : TopologicalSpace.Opens (ballRegion T) :=
  ⟨{p | (p : EuclideanSpace ℝ (Fin 4)) ∈ ⋃ i, collarMap T i '' shell},
    (isOpen_iUnion fun i => isOpen_image_collarMap T i).preimage continuous_subtype_val⟩

/-- The part of the rounded regions that is glued to the ball. -/
def handlesOverlap : TopologicalSpace.Opens (Fin n × region) :=
  ⟨{x | x.2 ∈ handleOverlap}, handleOverlap.isOpen.preimage continuous_snd⟩

/-- Shell points sent into the part of the ball lie in the overlap on the handle. -/
theorem mem_handleOverlap_of_collarMap_mem (i : Fin n) {q : ℂ × ℂ} (hq : q ∈ shell)
    (hp : collarMap T i q ∈ ballRegion T) :
    ∃ h : q ∈ region, (⟨q, h⟩ : region) ∈ handleOverlap := by
  have h1 : 1 ≤ ‖q.1‖ := by
    have := mem_closedBall_zero_iff.1 hp.1
    rw [norm_collarMap T i (by linarith [hq.2])] at this
    linarith
  have h2 : 11 / 10 < ‖q.1‖ ∨ 11 / 10 < ‖q.2‖ := by
    by_contra h
    push Not at h
    exact hp.2 (mem_iUnion.2 ⟨i, q, ⟨h1, h.1, h.2⟩, rfl⟩)
  refine ⟨(mem_region_iff_of_push_eq_zero ?_).2 ⟨hq.2, Or.inl h1⟩, hq.1, h2⟩
  rcases h2 with h | h
  · exact push_eq_zero (Or.inr (Or.inl (by linarith)))
  · exact push_eq_zero (Or.inr (Or.inr (Or.inr (by linarith))))

open Classical in
/-- The gluing map, with a default value off the overlap. -/
def gluingMap (x : Fin n × region) : ballRegion T :=
  if h : collarMap T x.1 x.2 ∈ ballRegion T then ⟨_, h⟩ else ⟨0, zero_mem_ballRegion T⟩

open Classical in
/-- The inverse of the gluing map, with a default value off the overlap. -/
def gluingInv [NeZero n] (p : ballRegion T) : Fin n × region :=
  if h : ∃ x : Fin n × region, x ∈ handlesOverlap ∧
      collarMap T x.1 x.2 = (p : EuclideanSpace ℝ (Fin 4)) then h.choose
  else (0, ⟨_, zero_mem_region⟩)

/-- On the overlap the gluing map is the collar map. -/
theorem val_gluingMap {x : Fin n × region} (hx : x ∈ handlesOverlap) :
    (gluingMap T x : EuclideanSpace ℝ (Fin 4)) = collarMap T x.1 x.2 := by
  obtain ⟨h1, h2⟩ := mem_shell_of_mem_handleOverlap hx
  rw [gluingMap, dif_pos (collarMap_mem_ballRegion T x.1 h1 h2 hx.2)]

/-- The gluing map lands in the overlap on the ball. -/
theorem gluingMap_mem {x : Fin n × region} (hx : x ∈ handlesOverlap) :
    gluingMap T x ∈ ballOverlap T :=
  mem_iUnion.2 ⟨x.1, x.2, (mem_shell_of_mem_handleOverlap hx).1, (val_gluingMap T hx).symm⟩

/-- Every point of the overlap on the ball comes from the overlap on the handles. -/
theorem exists_mem_handlesOverlap {p : ballRegion T} (hp : p ∈ ballOverlap T) :
    ∃ x : Fin n × region, x ∈ handlesOverlap ∧
      collarMap T x.1 x.2 = (p : EuclideanSpace ℝ (Fin 4)) := by
  obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 hp
  obtain ⟨h, h'⟩ := mem_handleOverlap_of_collarMap_mem T i hq (he ▸ p.2)
  exact ⟨(i, ⟨q, h⟩), h', he⟩

/-- The inverse gluing map lands in the overlap on the handles and inverts the collar maps. -/
theorem gluingInv_spec [NeZero n] {p : ballRegion T} (hp : p ∈ ballOverlap T) :
    gluingInv T p ∈ handlesOverlap ∧
      collarMap T (gluingInv T p).1 (gluingInv T p).2 = (p : EuclideanSpace ℝ (Fin 4)) := by
  have h := exists_mem_handlesOverlap T hp
  rw [gluingInv, dif_pos h]
  exact h.choose_spec

/-- The inverse gluing map at a value of a collar map. -/
theorem gluingInv_eq [NeZero n] {x : Fin n × region} (hx : x ∈ handlesOverlap) {p : ballRegion T}
    (h : (p : EuclideanSpace ℝ (Fin 4)) = collarMap T x.1 x.2) : gluingInv T p = x := by
  obtain ⟨h1, h2⟩ := gluingInv_spec T (p := p)
    (mem_iUnion.2 ⟨x.1, x.2, (mem_shell_of_mem_handleOverlap hx).1, h.symm⟩)
  obtain ⟨h3, h4⟩ := eq_of_collarMap_eq T (mem_shell_of_mem_handleOverlap h1).1
    (mem_shell_of_mem_handleOverlap hx).1 (h2.trans h)
  exact Prod.ext h3 (Subtype.ext h4)

/-- The gluing map is smooth on the overlap. -/
theorem contMDiffAt_gluingMap {x : Fin n × region} (hx : x ∈ handlesOverlap) :
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (gluingMap T) x := by
  obtain ⟨i, q⟩ := x
  refine (Manifold.isLocalDiffeomorphAt_copy i q).contMDiffAt_comp_iff.1 ?_
  refine Manifold.DomainChart.contMDiffAt_of_comp_val (exists_domainChart_ballRegion T) _ _ _ ?_
  refine (((contDiffAt_collarMap T i
    (ne_zero_of_mem_shell (mem_shell_of_mem_handleOverlap hx).1)).contMDiffAt.comp q
    (Manifold.DomainChart.contMDiff_val exists_domainChart q))).congr_of_eventuallyEq ?_
  filter_upwards [handleOverlap.isOpen.mem_nhds hx] with z hz
  exact val_gluingMap T (x := (i, z)) hz

open Classical in
/-- The inverse gluing map is smooth on the overlap. -/
theorem contMDiffAt_gluingInv [NeZero n] {p : ballRegion T} (hp : p ∈ ballOverlap T) :
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (gluingInv T) p := by
  obtain ⟨hx, hxp⟩ := gluingInv_spec T hp
  set i := (gluingInv T p).1
  have himg : (p : EuclideanSpace ℝ (Fin 4)) ∈ collarMap T i '' shell :=
    ⟨_, (mem_shell_of_mem_handleOverlap hx).1, hxp⟩
  let g : ballRegion T → region := fun z =>
    if h : invFunOn (collarMap T i) shell z ∈ region then ⟨_, h⟩ else ⟨_, zero_mem_region⟩
  have hev : ∀ᶠ z in 𝓝 p, gluingInv T z = (i, g z) ∧
      (g z : ℂ × ℂ) = invFunOn (collarMap T i) shell z := by
    filter_upwards [((isOpen_image_collarMap T i).preimage continuous_subtype_val).mem_nhds himg]
      with z ⟨q, hq, he⟩
    obtain ⟨h, h'⟩ := mem_handleOverlap_of_collarMap_mem T i hq (he ▸ z.2)
    have hinv : invFunOn (collarMap T i) shell z = q := by rw [← he, invFunOn_collarMap T i hq]
    have hg : g z = ⟨q, h⟩ := by
      simp only [g]
      rw [dif_pos (hinv.symm ▸ h)]
      exact Subtype.ext hinv
    exact ⟨by rw [hg]; exact gluingInv_eq T (x := (i, ⟨q, h⟩)) h' he.symm, by rw [hg, hinv]⟩
  have hg : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ g p := by
    refine Manifold.DomainChart.contMDiffAt_of_comp_val exists_domainChart _ _ _ ?_
    exact ((contDiffAt_invFunOn_collarMap T i himg).contMDiffAt.comp p
      (Manifold.DomainChart.contMDiff_val (exists_domainChart_ballRegion T) p)).congr_of_eventuallyEq
        (hev.mono fun z hz => hz.2)
  exact ((Manifold.contMDiff_copy i (g p)).comp p hg).congr_of_eventuallyEq
    (hev.mono fun z hz => hz.1)

variable [NeZero n]

/-- The data gluing the rounded regions to the ball. -/
def roundedGluing : Manifold.OpenGluing (Fin n × region) (ballRegion T) where
  U := handlesOverlap
  V := ballOverlap T
  σ := gluingMap T
  τ := gluingInv T
  σ_mem _ hx := gluingMap_mem T hx
  τ_mem _ hp := (gluingInv_spec T hp).1
  τ_σ _ hx := gluingInv_eq T hx (val_gluingMap T hx)
  σ_τ p hp := Subtype.ext <| by
    rw [val_gluingMap T (gluingInv_spec T hp).1, (gluingInv_spec T hp).2]
  continuousOn_σ _ hx := (contMDiffAt_gluingMap T hx).continuousAt.continuousWithinAt
  continuousOn_τ _ hp := (contMDiffAt_gluingInv T hp).continuousAt.continuousWithinAt

/-- The gluing data are smooth. -/
theorem roundedGluing_isSmooth : (roundedGluing T).IsSmooth (𝓡∂ 4) ∞ :=
  ⟨fun _ hq => contMDiffAt_gluingMap T hq, fun _ hp => contMDiffAt_gluingInv T hp⟩

/-- The glued space is a smooth manifold. -/
instance isManifold_roundedGluing : IsManifold (𝓡∂ 4) ∞ (roundedGluing T).Space :=
  Manifold.OpenGluing.isManifold (roundedGluing_isSmooth T)

instance : IsManifold (𝓡∂ 4) 1 (roundedGluing T).Space := IsManifold.of_le (n := ∞) (by simp)

/-- The glued space is Hausdorff. -/
theorem t2Space_roundedGluing : T2Space (roundedGluing T).Space := by
  refine (roundedGluing T).t2Space fun x p hx hp => ?_
  obtain ⟨i, q⟩ := x
  have hsl : ∀ U : Set region, IsOpen U → IsOpen (({i} : Set (Fin n)) ×ˢ U) := fun U hU =>
    (isOpen_discrete _).prod hU
  rcases lt_or_ge ‖(q : ℂ × ℂ).1‖ 1 with h1 | h1
  · refine ⟨{i} ×ˢ {z : region | ‖(z : ℂ × ℂ).1‖ < 1}, univ,
      hsl _ (isOpen_lt continuous_subtype_val.fst.norm continuous_const), isOpen_univ,
      ⟨rfl, h1⟩, mem_univ _, fun z hz hzU => ?_⟩
    exact absurd (mem_shell_of_mem_handleOverlap hzU).2 (not_le.2 hz.2)
  · have hne : (q : ℂ × ℂ).1 ≠ 0 := norm_ne_zero_iff.1 (by linarith)
    have hbox : (q : ℂ × ℂ) ∈ attachingBox := by
      have : ¬(11 / 10 < ‖(q : ℂ × ℂ).1‖ ∨ 11 / 10 < ‖(q : ℂ × ℂ).2‖) := fun h =>
        hx ⟨by linarith, h⟩
      push Not at this
      exact ⟨h1, this.1, this.2⟩
    have hpq : collarMap T i q ≠ (p : EuclideanSpace ℝ (Fin 4)) := fun h =>
      p.2.2 (mem_iUnion.2 ⟨i, q, hbox, h⟩)
    obtain ⟨A, B, hA, hB, hqA, hpB, hAB⟩ := t2_separation hpq
    obtain ⟨A', hA'sub, hA', hqA'⟩ := _root_.mem_nhds_iff.1
      (((contDiffAt_collarMap T i hne).continuousAt.comp
        continuous_subtype_val.continuousAt).preimage_mem_nhds (hA.mem_nhds hqA))
    refine ⟨{i} ×ˢ A', Subtype.val ⁻¹' B, hsl _ hA', hB.preimage continuous_subtype_val,
      ⟨rfl, hqA'⟩, hpB, fun z hz hzU hzB => Set.disjoint_left.1 hAB (hA'sub hz.2) ?_⟩
    show collarMap T i z.2 ∈ B
    rw [← show z.1 = i from hz.1, ← val_gluingMap T hzU]
    exact hzB

end Kirby

end
