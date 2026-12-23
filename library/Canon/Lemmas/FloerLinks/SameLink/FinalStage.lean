/-
The last stage of a tracked motion.
-/
import Canon.Lemmas.FloerLinks.SameLink.Lines
import Canon.Lemmas.FloerLinks.SameLink.RepairedPosition

/-!
# The last stage

At the last stage of a straightening motion the image of every segment of the first diagram is
that segment, so the crossings are back and the repaired segments of the second diagram lie on
segments of the first.

## Main definitions

* `FloerLinks.SameLink.IsFinalStage`: the data of the last stage.

## Main results

* `FloerLinks.SameLink.IsFinalStage.exists_over`, `exists_under`: the germs at the end.
* `FloerLinks.SameLink.IsFinalStage.exists_parent`: each piece lies on one segment.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.SameLink

variable {D D' : DrawnDiagram}

/-- The point of a crossing lies on both its segments. -/
theorem crossPt_mem (c : Fin D.numCrossings) :
    crossPt D c ∈ segment ℝ (D.tail (D.overEdge c)) (D.head (D.overEdge c)) ∧
      crossPt D c ∈ segment ℝ (D.tail (D.underEdge c)) (D.head (D.underEdge c)) :=
  ⟨mem_segment_iff.2 ⟨_, Ioo_subset_Icc_self (overParam_mem c), rfl⟩,
    mem_segment_iff.2 ⟨_, Ioo_subset_Icc_self (underParam_mem c), (point_overParam c).symm⟩⟩

/-- The common point of the two segments of a crossing. -/
theorem eq_crossPt {c : Fin D.numCrossings} {z : ℝ × ℝ}
    (ho : z ∈ segment ℝ (D.tail (D.overEdge c)) (D.head (D.overEdge c)))
    (hu : z ∈ segment ℝ (D.tail (D.underEdge c)) (D.head (D.underEdge c))) : z = crossPt D c := by
  obtain ⟨s, -, rfl⟩ := mem_segment_iff.1 ho
  obtain ⟨s', -, hs'⟩ := mem_segment_iff.1 hu
  rw [(eq_params_of_crossesAt (c := c) hs'.symm).1]
  rfl

/-- The point of a crossing is no corner. -/
theorem crossPt_ne_tail (c : Fin D.numCrossings) (e : Fin D.numEdges) :
    crossPt D c ≠ D.tail e := fun h => by
  have ho := overParam_mem (D := D) c
  rcases eq_or_ne (D.overEdge c) e with rfl | hne
  · linarith [ho.1, point_injective _ (h.trans (point_zero _).symm)]
  rcases point_eq_cases hne (Ioo_subset_Icc_self ho) (left_mem_Icc.2 zero_le_one)
    (h.trans (point_zero e).symm) with ⟨g | g, -⟩ | ⟨d, ⟨-, -, -, g⟩ | ⟨-, -, -, g⟩⟩
  · linarith [ho.1]
  · linarith [ho.2]
  · linarith [(underParam_mem (D := D) d).1]
  · linarith [(overParam_mem (D := D) d).1]

/-- A segment through the point of a crossing is one of its two. -/
theorem eq_over_or_under {c : Fin D.numCrossings} {a : Fin D.numEdges}
    (h : crossPt D c ∈ segment ℝ (D.tail a) (D.head a)) :
    a = D.overEdge c ∨ a = D.underEdge c := by
  refine or_iff_not_imp_left.2 fun hne => ?_
  obtain ⟨s, hs, e⟩ := mem_segment_iff.1 h
  rcases point_eq_cases hne hs (Ioo_subset_Icc_self (overParam_mem c)) e with
    ⟨-, g | g⟩ | ⟨d, ⟨-, e₂, -, -⟩ | ⟨e₁, e₂, -, -⟩⟩
  · linarith [(overParam_mem (D := D) c).1]
  · linarith [(overParam_mem (D := D) c).2]
  · exact absurd (D.crossing_injective (a₁ := .inl c) (a₂ := .inr d) e₂) (by simp)
  · obtain rfl := Sum.inl_injective (D.crossing_injective (a₁ := .inl c) (a₂ := .inl d) e₂)
    exact e₁

/-- Two points of a segment differ by a multiple of its direction. -/
theorem exists_smul_of_mem {a : Fin D.numEdges} {x w : ℝ × ℝ}
    (hx : x ∈ segment ℝ (D.tail a) (D.head a)) (hw : x + w ∈ segment ℝ (D.tail a) (D.head a)) :
    ∃ κ : ℝ, w = κ • (D.head a - D.tail a) := by
  obtain ⟨s, -, rfl⟩ := mem_segment_iff.1 hx
  obtain ⟨t, -, ht⟩ := mem_segment_iff.1 hw
  refine ⟨t - s, ?_⟩
  rw [point_eq, point_eq, add_assoc, add_right_inj] at ht
  linear_combination (norm := module) -ht

/-- A segment through the point of a crossing and a further point along one of the two. -/
theorem eq_edge_of_mem {c : Fin D.numCrossings} {a : Fin D.numEdges} {κ : ℝ} (hκ : κ ≠ 0)
    (h : crossPt D c ∈ segment ℝ (D.tail a) (D.head a)) :
    (crossPt D c + κ • (D.head (D.overEdge c) - D.tail (D.overEdge c)) ∈
      segment ℝ (D.tail a) (D.head a) → a = D.overEdge c) ∧
    (crossPt D c + κ • (D.head (D.underEdge c) - D.tail (D.underEdge c)) ∈
      segment ℝ (D.tail a) (D.head a) → a = D.underEdge c) := by
  have hd := (D.crosses c).1
  constructor <;> intro hw <;> obtain ⟨t, ht⟩ := exists_smul_of_mem h hw <;>
    rcases eq_over_or_under h with rfl | rfl
  · rfl
  · have := congrArg (fun w => det2 w (D.head (D.underEdge c) - D.tail (D.underEdge c))) ht
    simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this hd
    exact absurd (mul_left_cancel₀ hκ (by linear_combination this)) hd
  · have := congrArg (fun w => det2 (D.head (D.overEdge c) - D.tail (D.overEdge c)) w) ht
    simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this hd
    exact absurd (mul_left_cancel₀ hκ (by linear_combination this)) hd
  · rfl

/-- The data of the last stage: a repair of a map that, after `g`, fixes the corners of `D` and
carries each of its segments onto itself, and cuts at all images of the corners. -/
structure IsFinalStage (D D' : DrawnDiagram) (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (σ : Fin D.numCrossings ≃ Fin D'.numCrossings) (S : Fin D'.numEdges → Finset ℝ)
    (F : ℝ × ℝ → ℝ × ℝ) (r R ρ η : ℝ) (v p m : Fin D'.numCrossings → ℝ × ℝ) : Prop where
  /-- The repair. -/
  repair : RepairData D' S F r R ρ η v p m
  /-- Corners are fixed. -/
  fixed : ∀ e, F (g (D.tail e)) = D.tail e
  /-- Segments are kept. -/
  keeps : ∀ e, (F ∘ g) '' segment ℝ (D.tail e) (D.head e) = segment ℝ (D.tail e) (D.head e)
  /-- The first diagram goes onto the second. -/
  onto : g '' diagramSupport D = diagramSupport D'
  /-- Crossings and over branches match. -/
  matched : MatchesCrossings D D' g σ
  /-- The images of corners are cuts off the crossings. -/
  marks : ∀ a e, ∀ y ∈ Icc (0 : ℝ) 1, point D' e y = g (D.tail a) → y ∈ S e ∧
    (∀ c, e = D'.overEdge c → ρ < |y - overParam D' c|) ∧
    ∀ c, e = D'.underEdge c → ρ < |y - underParam D' c|

namespace IsFinalStage

variable {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}
  {S : Fin D'.numEdges → Finset ℝ} {F : ℝ × ℝ → ℝ × ℝ} {r R ρ η : ℝ}
  {v p m : Fin D'.numCrossings → ℝ × ℝ} (H : IsFinalStage D D' g σ S F r R ρ η v p m)
include H

/-- The point of a segment goes to the second diagram. -/
theorem map_mem {z : ℝ × ℝ} {e : Fin D.numEdges} (hz : z ∈ segment ℝ (D.tail e) (D.head e)) :
    g z ∈ diagramSupport D' :=
  H.onto ▸ mem_image_of_mem g (mem_iUnion.2 ⟨e, hz⟩)

/-- The image of the second diagram lies on the first. -/
theorem image_mem {e : Fin D'.numEdges} {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    F (point D' e a) ∈ diagramSupport D := by
  obtain ⟨z, hz, hgz⟩ := H.onto.symm.subset (point_mem_diagramSupport (e := e) ha)
  obtain ⟨b, hb⟩ := mem_iUnion.1 hz
  exact mem_iUnion.2 ⟨b, (H.keeps b).subset ⟨z, hb, congrArg F hgz⟩⟩

/-- Crossings go to crossings. -/
theorem map_crossPt (c : Fin D.numCrossings) : g (crossPt D c) = crossPt D' (σ c) := by
  obtain ⟨hu, ho⟩ := H.matched c _ _ (point_overParam c)
  exact eq_crossPt ho.self_of_nhds hu

/-- Crossings come back. -/
theorem apply_crossPt (c : Fin D.numCrossings) : F (crossPt D' (σ c)) = crossPt D c := by
  rw [← H.map_crossPt]
  exact eq_crossPt ((H.keeps _).subset (mem_image_of_mem (F ∘ g) (crossPt_mem c).1))
    ((H.keeps _).subset (mem_image_of_mem (F ∘ g) (crossPt_mem c).2))

/-- The over germ at the end runs along the over segment. -/
theorem exists_over (c : Fin D.numCrossings) :
    ∃ γ : ℝ, γ ≠ 0 ∧ v (σ c) = γ • (D.head (D.overEdge c) - D.tail (D.overEdge c)) := by
  obtain ⟨-, ho⟩ := H.matched c _ _ (point_overParam c)
  have hs := overParam_mem (D := D) c
  set s' := overParam D' (σ c) with hs'
  have hclosed : IsClosed (point D' (D'.overEdge (σ c)) ''
      (Icc (0 : ℝ) 1 ∩ {y | r ≤ |y - s'|})) := by
    refine ((isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))).image ?_
      ).isClosed
    simp only [funext (point_eq (D := D') (D'.overEdge (σ c)))]
    fun_prop
  have hnot : crossPt D' (σ c) ∉ point D' (D'.overEdge (σ c)) ''
      (Icc (0 : ℝ) 1 ∩ {y | r ≤ |y - s'|}) := by
    rintro ⟨y, ⟨-, hy⟩, he⟩
    rw [mem_ofPred_eq, point_injective _ he, sub_self, abs_zero] at hy
    exact not_lt.2 hy H.repair.germs.r_pos
  have hcont : ContinuousAt (fun y => g (point D (D.overEdge c) y)) (overParam D c) := by
    simp only [funext (point_eq (D := D) (D.overEdge c))]
    fun_prop
  have hnear := hcont.eventually_mem (hclosed.isOpen_compl.mem_nhds
    (show g (point D (D.overEdge c) (overParam D c)) ∈ _ by
      rw [mem_compl_iff]
      exact fun h => hnot (H.map_crossPt c ▸ h)))
  obtain ⟨x, ⟨⟨hx, hxI⟩, hoff⟩, hne⟩ :=
    ((((ho.and (Icc_mem_nhds hs.1 hs.2)).and hnear).filter_mono
      (nhdsWithin_le_nhds (s := {overParam D c}ᶜ))).and self_mem_nhdsWithin).exists
  obtain ⟨y, hy, he⟩ := mem_segment_iff.1 hx
  have hyr : |y - s'| ≤ r := not_lt.1 fun h => hoff ⟨y, ⟨hy, h.le⟩, he⟩
  have hys : y - s' ≠ 0 := sub_ne_zero.2 fun h => by
    refine hne (point_injective _ (g.injective (he.symm.trans ?_)))
    rw [h]
    exact (H.map_crossPt c).symm
  have hw : crossPt D c + (y - s') • v (σ c) ∈
      segment ℝ (D.tail (D.overEdge c)) (D.head (D.overEdge c)) := by
    rw [← H.apply_crossPt, ← H.repair.germs.over_eq _ _ hyr, he]
    exact (H.keeps _).subset (mem_image_of_mem (F ∘ g) (mem_segment_iff.2 ⟨x, hxI, rfl⟩))
  obtain ⟨κ, hκ⟩ := exists_smul_of_mem (crossPt_mem c).1 hw
  have hv : v (σ c) = (κ / (y - s')) • (D.head (D.overEdge c) - D.tail (D.overEdge c)) := by
    rw [div_eq_inv_mul, ← smul_smul, ← hκ, smul_smul, inv_mul_cancel₀ hys, one_smul]
  refine ⟨_, fun h0 => H.repair.germs.det_mid_ne (σ c) ?_, hv⟩
  rw [hv, h0, zero_smul]
  simp [det2]

/-- An outer part of the under segment at the end lies on the under segment. -/
theorem under_ray (c : Fin D.numCrossings) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {w : ℝ × ℝ}
    (hw : det2 (v (σ c)) w ≠ 0)
    (hI : ∀ x ∈ Icc 0 ρ, underParam D' (σ c) + ε * x ∈ Icc (0 : ℝ) 1)
    (hF : ∀ x ∈ Icc 0 ρ, F (point D' (D'.underEdge (σ c)) (underParam D' (σ c) + ε * x)) =
      crossPt D c + (ε * x) • w) :
    ∀ x ∈ Icc 0 ρ, crossPt D c + (ε * x) • w ∈
      segment ℝ (D.tail (D.underEdge c)) (D.head (D.underEdge c)) := by
  have hρ := H.repair.ρ_pos
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hline : ∀ u : ℝ, lineMap (crossPt D c) (crossPt D c + (ε * ρ) • w) u =
      crossPt D c + (ε * (u * ρ)) • w := fun u => by
    rw [lineMap_apply_module]
    module
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, u * ρ ∈ Icc 0 ρ := fun u hu =>
    ⟨mul_nonneg hu.1 hρ.le, mul_le_of_le_one_left hρ.le hu.2⟩
  have hne : crossPt D c ≠ crossPt D c + (ε * ρ) • w := fun h => by
    rw [left_eq_add, smul_eq_zero] at h
    rcases h with h | h
    · exact mul_ne_zero hε0 hρ.ne' h
    · exact hw (by simp [h, det2])
  obtain ⟨a, ha⟩ := exists_segment_subset D hne (fun z hz => by
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    rw [hline, ← hF _ (hmem u hu)]
    exact H.image_mem (hI _ (hmem u hu))) fun b hb => by
    rw [openSegment_eq_image_lineMap] at hb
    obtain ⟨u, hu, hub⟩ := hb
    have hu' := hmem u (Ioo_subset_Icc_self hu)
    rw [hline, ← hF _ hu', ← H.fixed b] at hub
    have he := H.repair.germs.injective (point_mem_diagramSupport (hI _ hu'))
      (H.map_mem (left_mem_segment ℝ _ _)) hub
    have h := (H.marks b _ _ (hI _ hu') he).2.2 (σ c) rfl
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hu'.1] at h
    rcases hε with rfl | rfl <;> norm_num at h <;> linarith [hu'.2]
  have hX := ha (left_mem_segment ℝ _ _)
  intro x hx
  rcases eq_over_or_under hX with rfl | rfl
  · exfalso
    obtain ⟨κ, hκ⟩ := exists_smul_of_mem hX (ha (right_mem_segment ℝ _ _))
    obtain ⟨γ, hγ, hv⟩ := H.exists_over c
    refine hw ?_
    rw [show w = (κ / (ε * ρ)) • (D.head (D.overEdge c) - D.tail (D.overEdge c)) by
      rw [div_eq_inv_mul, ← smul_smul, ← hκ, smul_smul,
        inv_mul_cancel₀ (mul_ne_zero hε0 hρ.ne'), one_smul], hv]
    simp [det2]
    ring
  · refine ha ?_
    rw [segment_eq_image_lineMap]
    refine ⟨x / ρ, ⟨div_nonneg hx.1 hρ.le, (div_le_one hρ).2 hx.2⟩, ?_⟩
    rw [hline, div_mul_cancel₀ _ hρ.ne']

/-- The radius fits into the segments. -/
theorem radius_bounds (c : Fin D'.numCrossings) :
    Icc (overParam D' c - ρ) (overParam D' c + ρ) ⊆ Icc 0 1 ∧
      Icc (underParam D' c - ρ) (underParam D' c + ρ) ⊆ Icc 0 1 := by
  obtain ⟨k₁, k₂⟩ := H.repair.cuts.over_marks c
  obtain ⟨k₃, k₄⟩ := H.repair.cuts.under_marks c
  have hS := H.repair.cuts.subset
  exact ⟨Icc_subset_Icc (hS _ _ k₁).1 (hS _ _ k₂).2, Icc_subset_Icc (hS _ _ k₃).1 (hS _ _ k₄).2⟩

/-- The under germs at the end run along the under segment, and the new under segment ends
inside it. -/
theorem exists_under (c : Fin D.numCrossings) :
    ∃ α β : ℝ, p (σ c) = α • (D.head (D.underEdge c) - D.tail (D.underEdge c)) ∧
      m (σ c) = β • (D.head (D.underEdge c) - D.tail (D.underEdge c)) ∧ 0 < α * β ∧
      underParam D c + ρ * α ∈ Icc (0 : ℝ) 1 ∧ underParam D c - ρ * β ∈ Icc (0 : ℝ) 1 ∧
      underParam D c + η * ((α + β) / 2) ∈ Ioo (0 : ℝ) 1 ∧
      underParam D c - η * ((α + β) / 2) ∈ Ioo (0 : ℝ) 1 := by
  have hρ := H.repair.ρ_pos
  have hs := H.repair.germs.sides (σ c)
  have hr := H.repair.radii.ρ_le
  obtain ⟨-, hI⟩ := H.radius_bounds (σ c)
  have mp : ∀ x ∈ Icc (0 : ℝ) ρ, crossPt D c + x • p (σ c) ∈
      segment ℝ (D.tail (D.underEdge c)) (D.head (D.underEdge c)) := fun x hx => by
    have := H.under_ray c (Or.inl rfl) (w := p (σ c)) (left_ne_zero_of_mul hs.ne')
      (fun x hx => hI ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (fun x hx => by
        rw [H.repair.germs.under_pos _ _ (by linarith [hx.1]) (by linarith [hx.2]),
          H.apply_crossPt, add_sub_cancel_left]) x hx
    rwa [one_mul] at this
  have mm : ∀ x ∈ Icc (0 : ℝ) ρ, crossPt D c + (-x) • m (σ c) ∈
      segment ℝ (D.tail (D.underEdge c)) (D.head (D.underEdge c)) := fun x hx => by
    have := H.under_ray c (Or.inr rfl) (w := m (σ c)) (right_ne_zero_of_mul hs.ne')
      (fun x hx => hI ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (fun x hx => by
        rw [H.repair.germs.under_neg _ _ (by linarith [hx.2]) (by linarith [hx.1]),
          H.apply_crossPt, add_sub_cancel_left]) x hx
    rwa [neg_one_mul] at this
  obtain ⟨a, ha⟩ := exists_smul_of_mem (crossPt_mem c).2 (mp ρ ⟨hρ.le, le_rfl⟩)
  obtain ⟨b, hb⟩ := exists_smul_of_mem (crossPt_mem c).2 (mm ρ ⟨hρ.le, le_rfl⟩)
  set dir := D.head (D.underEdge c) - D.tail (D.underEdge c) with hdir
  have hp : p (σ c) = (a / ρ) • dir := by
    rw [div_eq_inv_mul, ← smul_smul, ← ha, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  have hm : m (σ c) = (-b / ρ) • dir := by
    rw [neg_div, neg_smul, div_eq_inv_mul, ← smul_smul, ← hb, smul_smul, mul_neg,
      inv_mul_cancel₀ hρ.ne', neg_smul, one_smul, neg_neg]
  set α := a / ρ with hα
  set β := -b / ρ with hβ
  have hd : det2 (v (σ c)) dir ≠ 0 := fun h => hs.ne' (by
    simp only [hp, det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h ⊢
    linear_combination α * (((v (σ c)).1 * (m (σ c)).2 - (v (σ c)).2 * (m (σ c)).1)) * h)
  have hαβ : 0 < α * β := by
    have e : det2 (v (σ c)) (p (σ c)) * det2 (v (σ c)) (m (σ c)) =
        α * β * (det2 (v (σ c)) dir * det2 (v (σ c)) dir) := by
      simp only [hp, hm, det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e] at hs
    exact pos_of_mul_pos_left hs (mul_self_nonneg _)
  have hparam : ∀ {z : ℝ}, crossPt D c + z • dir ∈
      segment ℝ (D.tail (D.underEdge c)) (D.head (D.underEdge c)) →
      underParam D c + z ∈ Icc (0 : ℝ) 1 := fun {z} hz => by
    obtain ⟨t, ht, he⟩ := mem_segment_iff.1 hz
    have hX : crossPt D c = point D (D.underEdge c) (underParam D c) := point_overParam c
    rw [hX, point_eq (D.underEdge c) (underParam D c), add_assoc, ← add_smul, ← point_eq] at he
    rwa [← point_injective _ he]
  have hA : underParam D c + ρ * α ∈ Icc (0 : ℝ) 1 :=
    hparam (by rw [mul_smul, ← hp]; exact mp ρ ⟨hρ.le, le_rfl⟩)
  have hB : underParam D c - ρ * β ∈ Icc (0 : ℝ) 1 := by
    rw [sub_eq_add_neg]
    exact hparam (by rw [← neg_mul, mul_smul, ← hm]; exact mm ρ ⟨hρ.le, le_rfl⟩)
  obtain ⟨hlp, hlm⟩ := H.repair.η_lt_side (σ c)
  have hmid : det2 (v (σ c)) (mid p m (σ c)) = (α + β) / 2 * det2 (v (σ c)) dir := by
    rw [det2_mid, hp, hm]
    simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hq : ∀ z : ℝ, det2 (v (σ c)) (z • dir) = z * det2 (v (σ c)) dir := fun z => by
    simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [hmid, hp, hq, mul_div_mul_right _ _ hd] at hlp
  rw [hmid, hm, hq, mul_div_mul_right _ _ hd] at hlm
  obtain ⟨hu₀, hu₁⟩ := underParam_mem (D := D) c
  have η0 := H.repair.radii.η_pos
  refine ⟨α, β, hp, hm, hαβ, hA, hB, ?_⟩
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hαβ with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
  · have hω : 0 < (α + β) / 2 := by linarith
    rw [mul_div_assoc', lt_div_iff₀ hω] at hlp hlm
    have := mul_pos η0 hω
    exact ⟨⟨by linarith, by linarith [hA.2]⟩, ⟨by linarith [hB.1], by linarith⟩⟩
  · have hω : (α + β) / 2 < 0 := by linarith
    rw [mul_div_assoc', lt_div_iff_of_neg hω] at hlp hlm
    have := mul_neg_of_pos_of_neg η0 hω
    exact ⟨⟨by linarith [hA.1], by linarith⟩, ⟨by linarith, by linarith [hB.2]⟩⟩

/-- Cuts inside a piece are no images of corners. -/
theorem ne_corner (q : Fin (cutPieces D' S).card) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (a : Fin D.numEdges) :
    point D' (parent q) (lineMap (start q) (stop q) u) ≠ g (D.tail a) := fun h => by
  have hS := H.repair.cuts.toIsCuts
  obtain ⟨-, -, -, -, hl, -, hb⟩ := hS.piece_spec q
  have hm := hS.lineMap_mem q (Ioo_subset_Icc_self hu)
  obtain ⟨hy, -, -⟩ := H.marks a _ _ (hS.Icc_subset q hm) h
  have e : lineMap (start q) (stop q) u = start q + u * (stop q - start q) := by
    rw [lineMap_apply_module', smul_eq_mul, add_comm]
  rw [e] at hy
  rcases hb _ hy with h | h
  · linarith [mul_pos hu.1 (sub_pos.2 hl)]
  · linarith [mul_lt_mul_of_pos_right hu.2 (sub_pos.2 hl)]

/-- **One segment for each piece.**  The new segment of a piece and the image of the piece lie on
one segment of the first diagram. -/
theorem exists_parent (q : Fin (cutPieces D' S).card) :
    ∃ a, segment ℝ (movedPoint D' F p m η (parent q) (start q))
        (movedPoint D' F p m η (parent q) (stop q)) ⊆ segment ℝ (D.tail a) (D.head a) ∧
      ∀ y ∈ Icc (start q) (stop q), F (point D' (parent q) y) ∈
        segment ℝ (D.tail a) (D.head a) := by
  have hS := H.repair.cuts.toIsCuts
  have hl := (hS.piece_spec q).2.2.2.2.1
  rcases H.repair.clear_or_zone q with hq | ⟨c', hc', hcase⟩
  · have h₁ := movedPoint_outer (F := F) (p := p) (m := m) fun c hc =>
      (H.repair.lt_abs_of_clear hq (left_mem_Icc.2 hl.le) hc).1
    have h₂ := movedPoint_outer (F := F) (p := p) (m := m) fun c hc =>
      (H.repair.lt_abs_of_clear hq (right_mem_Icc.2 hl.le) hc).1
    rw [h₁, h₂]
    have hne : F (point D' (parent q) (start q)) ≠ F (point D' (parent q) (stop q)) := fun h =>
      hl.ne (point_injective _ (H.repair.germs.injective
        (point_mem_diagramSupport (hS.Icc_subset q (left_mem_Icc.2 hl.le)))
        (point_mem_diagramSupport (hS.Icc_subset q (right_mem_Icc.2 hl.le))) h))
    obtain ⟨a, ha⟩ := exists_segment_subset D hne (fun z hz => by
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      rw [← H.repair.affine q hq u hu]
      exact H.image_mem (hS.Icc_subset q (hS.lineMap_mem q hu))) fun b hb => by
      rw [openSegment_eq_image_lineMap] at hb
      obtain ⟨u, hu, hub⟩ := hb
      rw [← H.repair.affine q hq u (Ioo_subset_Icc_self hu), ← H.fixed b] at hub
      exact H.ne_corner q hu b (H.repair.germs.injective
        (point_mem_diagramSupport (hS.Icc_subset q (hS.lineMap_mem q (Ioo_subset_Icc_self hu))))
        (H.map_mem (left_mem_segment ℝ _ _)) hub)
    refine ⟨a, ha, fun y hy => ?_⟩
    rw [← segment_eq_Icc hl.le, segment_eq_image_lineMap] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    rw [H.repair.affine q hq u hu]
    refine ha ?_
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ hu
  obtain ⟨c, rfl⟩ := σ.surjective c'
  obtain ⟨α, β, hp, hm, -, hA, hB, hI, hI'⟩ := H.exists_under c
  refine ⟨D.underEdge c, ?_⟩
  have hρ := H.repair.ρ_pos
  have η0 := H.repair.radii.η_pos
  have ηρ := H.repair.radii.η_lt
  have hr := H.repair.radii.ρ_le
  have hu := underParam_mem (D := D) c
  have hpoint : ∀ z : ℝ, underParam D c + z ∈ Icc (0 : ℝ) 1 →
      crossPt D c + z • (D.head (D.underEdge c) - D.tail (D.underEdge c)) ∈
        segment ℝ (D.tail (D.underEdge c)) (D.head (D.underEdge c)) := fun z hz => by
    refine mem_segment_iff.2 ⟨_, hz, ?_⟩
    have hX : crossPt D c = point D (D.underEdge c) (underParam D c) := point_overParam c
    rw [hX, point_eq, point_eq, add_smul, add_assoc]
  have hgerm : ∀ x, |x| ≤ ρ → F (point D' (D'.underEdge (σ c)) (underParam D' (σ c) + x)) ∈
      segment ℝ (D.tail (D.underEdge c)) (D.head (D.underEdge c)) := fun x hx => by
    rw [abs_le] at hx
    rcases le_total 0 x with h0 | h0
    · rw [H.repair.germs.under_pos _ _ (by linarith) (by linarith), H.apply_crossPt, hp,
        smul_smul, add_sub_cancel_left]
      refine hpoint _ ?_
      have := hA
      constructor <;> rcases le_total 0 α with hα | hα <;> nlinarith [hu.1, hu.2, hA.1, hA.2]
    · rw [H.repair.germs.under_neg _ _ (by linarith) (by linarith), H.apply_crossPt, hm,
        smul_smul, add_sub_cancel_left]
      refine hpoint _ ?_
      constructor <;> rcases le_total 0 β with hβ | hβ <;> nlinarith [hu.1, hu.2, hB.1, hB.2]
  have houter : ∀ x, |x| = ρ →
      movedPoint D' F p m η (parent q) (underParam D' (σ c) + x) ∈
        segment ℝ (D.tail (D.underEdge c)) (D.head (D.underEdge c)) := fun x hx => by
    rw [hc', movedPoint_outer fun d hd => ?_]
    · exact hgerm x hx.le
    · obtain rfl := Sum.inr_injective (D'.crossing_injective (a₁ := .inr d) (a₂ := .inr (σ c))
        hd.symm)
      rwa [add_sub_cancel_left, hx]
  have hinner : ∀ x, |x| = η →
      movedPoint D' F p m η (parent q) (underParam D' (σ c) + x) ∈
        segment ℝ (D.tail (D.underEdge c)) (D.head (D.underEdge c)) := fun x hx => by
    rw [hc', movedPoint_inner (by rw [add_sub_cancel_left, hx]), H.apply_crossPt,
      add_sub_cancel_left, mid, hp, hm, ← add_smul, smul_smul, smul_smul]
    refine hpoint _ ?_
    rcases abs_eq η0.le |>.1 hx with e | e <;> rw [e]
    · rw [show η * (1 / 2) * (α + β) = η * ((α + β) / 2) by ring]
      exact Ioo_subset_Icc_self hI
    · rw [show -η * (1 / 2) * (α + β) = -(η * ((α + β) / 2)) by ring, ← sub_eq_add_neg]
      exact Ioo_subset_Icc_self hI'
  have hy : Icc (start q) (stop q) ⊆
      Icc (underParam D' (σ c) - ρ) (underParam D' (σ c) + ρ) := by
    rcases hcase with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁, e₂] <;>
      exact Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨(convex_segment _ _).segment_subset ?_ ?_, fun y hy' => ?_⟩
  · rcases hcase with ⟨e₁, -⟩ | ⟨e₁, -⟩ | ⟨e₁, -⟩ <;> rw [e₁]
    · exact sub_eq_add_neg (underParam D' (σ c)) ρ ▸ houter _ (by rw [abs_neg, abs_of_pos hρ])
    · exact sub_eq_add_neg (underParam D' (σ c)) η ▸ hinner _ (by rw [abs_neg, abs_of_pos η0])
    · exact hinner _ (abs_of_pos η0)
  · rcases hcase with ⟨-, e₂⟩ | ⟨-, e₂⟩ | ⟨-, e₂⟩ <;> rw [e₂]
    · exact sub_eq_add_neg (underParam D' (σ c)) η ▸ hinner _ (by rw [abs_neg, abs_of_pos η0])
    · exact hinner _ (abs_of_pos η0)
    · exact houter _ (abs_of_pos hρ)
  · have h := hgerm (y - underParam D' (σ c))
      (abs_le.2 ⟨by linarith [(hy hy').1], by linarith [(hy hy').2]⟩)
    rwa [add_sub_cancel, ← hc'] at h

end IsFinalStage

end FloerLinks.SameLink
