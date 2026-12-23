/-
The surfaces of a graph clasper and of the Y-graphs into which it splits.
-/
import Canon.Lemmas.FurtherTheory.ClasperFission.Balls
import Canon.Lemmas.FurtherTheory.ClasperFusion.FusedClasper

/-!
# Outside the balls fission changes nothing

## Main results

* `FurtherTheory.ClasperFission.fissionArm_false_circle`, `fissionArm_true_circle`: the circles of
  the Hopf link in the ball.
* `FurtherTheory.ClasperFission.carrier_diff_eq`: the surfaces agree outside the balls.
* `FurtherTheory.ClasperFission.mem_fissionLoop_of_mem`: in a ball the new surface lies in the
  pieces `fissionLoop`.
-/

open Set Filter Topology Clasper FiniteTypeFoundations FurtherTheory.ClasperFusion
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.ClasperFission

variable {M : Type*} {nl nd nn ne : ℕ} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- The first leaf in the ball. -/
theorem fissionArm_false_circle {x y : Fin nn × Fin 3} (hy : partner ends x = .inr (.inr y))
    (hx : (ends (.inr (.inr x))).2 = false) {r : ℝ} (hr : r ∈ Icc (1 : ℝ) (3 / 2)) (t : ℝ) :
    fissionArm ends twist χ x (0, (r : ℂ) * Complex.exp (t * Complex.I)) =
      slotBall ends twist χ x (hopfCircle false (4 / 5 + r / 5) t) := by
  rw [fissionArm_of_partner hy, Function.comp_apply, hx, leafChart_false_circle hr, slotBall]

/-- Every edge has an end at a node; the edge of a leaf has the other one there. -/
theorem exists_slot [IsEmpty (Fin nd)]
    (hl : ∀ l l', (ends (.inl l)).1 = (ends (.inl l')).1 → l = l')
    (z : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) : ∃ x : Fin nn × Fin 3,
    (ends (.inr (.inr x))).1 = (ends z).1 ∧ ∀ l, z = .inl l → partner ends x = .inl l := by
  rcases z with l | d | x
  · let y := ends.symm ((ends (.inl l)).1, !(ends (.inl l)).2)
    have h1 : (ends y).1 = (ends (.inl l)).1 := by simp [y]
    have h2 : y ≠ .inl l := fun e => by
      have := congrArg (fun z => (ends z).2) e
      simp [y] at this
    rcases hz : y with l' | d | x
    · rw [hz] at h1 h2
      exact absurd (congrArg _ (hl _ _ h1)) h2
    · exact isEmptyElim d
    · rw [hz] at h1
      exact ⟨x, h1, fun l' e => by rw [← Sum.inl_injective e, partner_eq Sum.inl_ne_inr h1.symm]⟩
  · exact isEmptyElim d
  · exact ⟨x, rfl, fun l e => absurd e Sum.inr_ne_inl⟩

/-- The boxes of the bands lie in the charts of the clasper. -/
theorem slotBox_mem_charts {x : Fin nn × Fin 3} {q : ℝ × ℂ} (hq : q ∈ stdOverlap) :
    slotBox ends twist χ x q ∈ ⋃ c, χ c '' chartDomain c :=
  mem_iUnion.2 ⟨.inr (.inr x.1), _, slotRot_mem_nodeDomain (turn_mem_stdOverlap _ hq) x.2, rfl⟩

/-- The leaves after fission lie in the charts of the clasper. -/
theorem image_fissionArm_subset_charts [IsEmpty (Fin nd)] (x : Fin nn × Fin 3) :
    fissionArm ends twist χ x '' (stdAnnulus ∪ stdBand) ⊆ ⋃ c, χ c '' chartDomain c := by
  rcases partner_cases (ends := ends) x with ⟨l, hx⟩ | ⟨y, hx⟩
  · rw [fissionArm_of_leaf hx]
    exact (image_mono (union_subset stdAnnulus_subset_leafDomain (stdBand_subset_stdOverlap.trans
      Clasper.stdOverlap_subset_leafDomain))).trans
        (subset_iUnion (fun c => χ c '' chartDomain c) (.inl l))
  · rw [fissionArm_of_partner hx]
    rintro _ ⟨q, hq, rfl⟩
    exact slotBox_mem_charts (leafPlace_subset (leafChart_mem_leafPlace _ hq)).1

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
  (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
include h

/-- The ball seen from the other end of the edge. -/
theorem slotBall_eq {x y : Fin nn × Fin 3} (hy : partner ends x = .inr (.inr y)) (p : ℝ × ℂ) :
    slotBall ends twist χ x (modelToEuclidean p) =
      slotBall ends twist χ y (modelToEuclidean (ballTurn p)) := by
  rw [slotBall, slotBall, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply, edgeBall_ballTurn]
  exact slotBox_eq h (edgeBall_mem_stdOverlap p) hy

/-- The second leaf in the ball. -/
theorem fissionArm_true_circle {x y : Fin nn × Fin 3} (hy : partner ends x = .inr (.inr y))
    (hx : (ends (.inr (.inr y))).2 = true) {r : ℝ} (hr : r ∈ Icc (1 : ℝ) (3 / 2)) (t : ℝ) :
    fissionArm ends twist χ y (0, (r : ℂ) * Complex.exp (t * Complex.I)) =
      slotBall ends twist χ x (hopfCircle true (4 / 5 + r / 5) t) := by
  have hy' := partner_symm hy
  rw [fissionArm_of_partner hy', Function.comp_apply, hx, slotBall, ← leafChart_true_circle hr]
  refine slotBox_eq h (leafPlace_subset (leafChart_mem_leafPlace true (.inl ?_))).1 hy'
  exact mem_stdAnnulus hr t

/-- The annulus of a new leaf lies in the ball. -/
theorem fissionArm_mem_range {x y : Fin nn × Fin 3} (hy : partner ends x = .inr (.inr y))
    {z : Fin nn × Fin 3} (hz : z = x ∨ z = y) {q : ℝ × ℂ} (hq : q ∈ stdAnnulus) :
    fissionArm ends twist χ z q ∈ range (slotBall ends twist χ x) := by
  obtain ⟨p, hp, -⟩ := exists_leafChart_eq (ends (.inr (.inr z))).2 hq.1.1
    (norm_loopPoint_mem (ends (.inr (.inr z))).2 hq)
  have e : ∀ w, partner ends z = .inr (.inr w) →
      fissionArm ends twist χ z q = slotBall ends twist χ z (modelToEuclidean p) := fun w hw => by
    rw [fissionArm_of_partner hw, Function.comp_apply, hp, slotBall,
      ContinuousLinearEquiv.symm_apply_apply]
  rcases hz with rfl | rfl
  · exact ⟨_, (e _ hy).symm⟩
  · exact ⟨_, ((e _ (partner_symm hy)).trans (slotBall_eq h (partner_symm hy) p)).symm⟩

variable [IsEmpty (Fin nd)]

/-- **In a ball the new surface lies in the pieces `fissionLoop`.** -/
theorem mem_fissionLoop_of_mem {x y : Fin nn × Fin 3} (hy : partner ends x = .inr (.inr y))
    {p : Space} (hp : slotBall ends twist χ x p ∈ (⋃ v, χ (.inr (.inr v)) '' stdDisc) ∪
      ⋃ z, fissionArm ends twist χ z '' (stdAnnulus ∪ stdBand)) : ∃ b, p ∈ fissionLoop b := by
  rcases hp with hp | hp
  · obtain ⟨v, q, hq, e⟩ := mem_iUnion.1 hp
    exact absurd e.symm (slotBall_notMem_node h p v hq)
  · obtain ⟨z, q, hq, e⟩ := mem_iUnion.1 hp
    rcases eq_or_of_slotBall_eq h hy p hq e.symm with ⟨-, e1⟩ | ⟨-, e1⟩
    · refine ⟨false, ?_⟩
      have := mem_fissionLoop_false (p := modelToEuclidean.symm p)
        (e1 ▸ leafChart_mem_leafPlace _ hq)
      rwa [ContinuousLinearEquiv.apply_symm_apply] at this
    · refine ⟨true, ?_⟩
      have := mem_fissionLoop_true (p := modelToEuclidean.symm p)
        (e1 ▸ leafChart_mem_leafPlace _ hq)
      rwa [ContinuousLinearEquiv.apply_symm_apply] at this

/-- **Outside the balls fission changes nothing.** -/
theorem carrier_diff_eq (hl : ∀ l l', (ends (.inl l)).1 = (ends (.inl l')).1 → l = l') {B : Set M}
    (hB : ∀ x y, partner ends x = .inr (.inr y) → (ends (.inr (.inr x))).2 = false →
      range (slotBall ends twist χ x) ⊆ B) :
    ((⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e) \ B =
      ((⋃ v, χ (.inr (.inr v)) '' stdDisc) ∪
        ⋃ z, fissionArm ends twist χ z '' (stdAnnulus ∪ stdBand)) \ B := by
  have hs : ∀ {x y}, partner ends x = .inr (.inr y) →
      (ends (.inr (.inr y))).2 = !(ends (.inr (.inr x))).2 := fun hx =>
    congrArg Prod.snd (ends_of_partner hx)
  ext m
  refine and_congr_left fun hm => ⟨?_, ?_⟩
  · -- the part of a band next to a node
    have key : ∀ {x y}, partner ends x = .inr (.inr y) → ∀ q ∈ stdBand, q.2.re ≤ 41 / 20 →
        slotBox ends twist χ x q ∈ ⋃ z, fissionArm ends twist χ z '' (stdAnnulus ∪ stdBand) :=
      fun {x y} hy q hq hre => by
        refine mem_iUnion.2 ⟨x, stdFlip false q, .inr (stdFlip_mem_stdBand false hq), ?_⟩
        rw [fissionArm_of_partner hy, Function.comp_apply,
          leafChart_of_ge _ (by rw [stdFlip_re]; linarith), stdFlip_stdFlip]
    -- the band between two nodes
    have key' : ∀ {x y}, partner ends x = .inr (.inr y) → (ends (.inr (.inr x))).2 = false →
        ∀ q ∈ stdBand, slotBox ends twist χ x q ∉ B → slotBox ends twist χ x q ∈
          ⋃ z, fissionArm ends twist χ z '' (stdAnnulus ∪ stdBand) := fun {x y} hy hx q hq hm => by
      rcases le_or_gt q.2.re (41 / 20) with h1 | h1
      · exact key hy q hq h1
      · rcases lt_or_ge q.2.re (63 / 20) with h2 | h2
        · obtain ⟨p, rfl⟩ := exists_edgeBall_eq hq h1 h2
          exact absurd (hB x y hy hx ⟨_, by
            rw [slotBall, ContinuousLinearEquiv.symm_apply_apply]⟩) hm
        · rw [slotBox_eq h (stdBand_subset_stdOverlap hq) hy]
          exact key (partner_symm hy) _ (stdFlip_mem_stdBand false hq)
            (by rw [stdFlip_re]; linarith)
    rintro (((hm' | hm') | hm') | hm')
    · obtain ⟨l, hm'⟩ := mem_iUnion.1 hm'
      rw [h.2.2.1] at hm'
      obtain ⟨q, hq, rfl⟩ := hm'
      obtain ⟨x, -, hx⟩ := exists_slot hl (.inl l)
      exact .inr (mem_iUnion.2 ⟨x, q, .inl hq, by rw [fissionArm_of_leaf (hx l rfl)]⟩)
    · obtain ⟨d, -⟩ := mem_iUnion.1 hm'
      exact isEmptyElim d
    · obtain ⟨v, hm'⟩ := mem_iUnion.1 hm'
      rw [h.2.2.2.2.1] at hm'
      exact .inl (mem_iUnion.2 ⟨v, hm'⟩)
    · refine .inr ?_
      obtain ⟨e, hm'⟩ := mem_iUnion.1 hm'
      obtain ⟨x, hx, -⟩ := exists_slot hl (ends.symm (e, false))
      rw [Equiv.apply_symm_apply] at hx
      subst hx
      rw [h.2.2.2.2.2.1] at hm'
      obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hm'
      rw [← turn_turn (slotTwist ends twist x) q] at hm ⊢
      replace hq := turn_mem_stdBand (slotTwist ends twist x) hq
      generalize turn (slotTwist ends twist x) q = q at hm hq
      have hm : slotBox ends twist χ x q ∉ B := hm
      show slotBox ends twist χ x q ∈ _
      have hq' := stdBand_subset_stdOverlap hq
      rcases partner_cases (ends := ends) x with ⟨l, hp⟩ | ⟨y, hp⟩
      · refine mem_iUnion.2 ⟨x, stdFlip false q, .inr (stdFlip_mem_stdBand false hq), ?_⟩
        rw [fissionArm_of_leaf hp, slotBox_eq_leaf h hq' hp]
      · rcases hx : (ends (.inr (.inr x))).2
        · exact key' hp hx q hq hm
        · rw [slotBox_eq h hq' hp] at hm ⊢
          exact key' (partner_symm hp) (by rw [hs hp, hx]; rfl) _ (stdFlip_mem_stdBand false hq) hm
  · rintro (hm' | hm')
    · obtain ⟨v, hm'⟩ := mem_iUnion.1 hm'
      exact .inl (.inr (mem_iUnion.2 ⟨v, by rwa [h.2.2.2.2.1]⟩))
    · obtain ⟨x, q, hq, rfl⟩ := mem_iUnion.1 hm'
      rcases partner_cases (ends := ends) x with ⟨l, hp⟩ | ⟨y, hp⟩
      · rw [fissionArm_of_leaf hp]
        rcases hq with hq | hq
        · exact .inl (.inl (.inl (mem_iUnion.2 ⟨l, by rw [h.2.2.1]; exact ⟨q, hq, rfl⟩⟩)))
        · refine .inr (mem_iUnion.2 ⟨(ends (.inl l)).1, ?_⟩)
          rw [h.2.2.2.2.2.1]
          exact ⟨_, ⟨q, hq, rfl⟩, congrArg _ (slotRot_zero q)⟩
      · rw [fissionArm_of_partner hp] at hm ⊢
        rcases leafChart_mem_leafPlace (ends (.inr (.inr x))).2 hq with ⟨p, -, h2⟩ | ⟨h1, -⟩
        · refine absurd ?_ hm
          have h3 : slotBox ends twist χ x (leafChart (ends (.inr (.inr x))).2 q) =
              slotBall ends twist χ x (modelToEuclidean p) := by
            rw [← h2, slotBall, ContinuousLinearEquiv.symm_apply_apply]
          rcases Bool.eq_false_or_eq_true (ends (.inr (.inr x))).2 with hx | hx
          · exact hB y x (partner_symm hp) (by rw [hs hp, hx]; rfl)
              ⟨_, (h3.trans (slotBall_eq h hp p)).symm⟩
          · exact hB x y hp hx ⟨_, h3.symm⟩
        · refine .inr (mem_iUnion.2 ⟨(ends (.inr (.inr x))).1, ?_⟩)
          rw [h.2.2.2.2.2.1]
          exact ⟨_, ⟨_, turn_mem_stdBand _ h1, rfl⟩, rfl⟩

end FurtherTheory.ClasperFission

end
