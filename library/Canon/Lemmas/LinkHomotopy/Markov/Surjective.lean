/-
Every ordered link in the 3-sphere is link-homotopic to a closure.
-/
import Canon.Lemmas.LinkHomotopy.Markov.Classes
import Canon.Lemmas.LinkHomotopy.Markov.Sphere

/-!
# Every link is a closure up to link homotopy

A family of disjoint closed curves in the 3-sphere is carried into the small cylinder of a star,
approximated there by polygons and joined to the base points by edges.  The string link of the
class so obtained has a closure link-homotopic to the family.

## Main result

* `LinkHomotopy.exists_closure_linkHomotopic`: closure is onto up to link homotopy.
-/

open Set Function Real Filter
open scoped unitInterval Topology
open DiscStringLink (openDisc centres toSphere)

noncomputable section

namespace LinkHomotopy

/-- Disjoint closed curves in the small cylinder are link-homotopic in the 3-sphere to the curves
of a system. -/
theorem Star.exists_system_linkHomotopic {n : ℕ} {p : Fin n ↪ openDisc} (S : Star p)
    {f : Fin n → ℝ → ℂ × ℝ} (hc : ∀ j, Continuous (f j)) (hp : ∀ j, Periodic (f j) (2 * π))
    (hm : ∀ j θ, f j θ ∈ S.small) (hd : ∀ j k, j ≠ k → ∀ s t, f j s ≠ f k t) :
    ∃ (L : Fin n → ℝ → ℂ × ℝ) (e : ∀ j, Path (Star.base p j) (L j 0)),
      S.IsSystem L e ∧ Knot.LinkHomotopic (fun j θ => toSphere (f j θ).1 (f j θ).2)
        fun j θ => toSphere (L j θ).1 (L j θ).2 := by
  have hev : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ j k, j ≠ k →
      Disjoint (Metric.thickening η (range (f j))) (Metric.thickening η (range (f k))) := by
    simp only [eventually_all]
    intro j k hjk
    have hjk' : Disjoint (range (f j)) (range (f k)) :=
      disjoint_left.2 fun x ⟨s, hs⟩ ⟨t, ht⟩ => hd j k hjk s t (hs.trans ht.symm)
    obtain ⟨δ, hδ, hdis⟩ := hjk'.exists_thickenings
      ((hp j).compact_of_continuous (by positivity) (hc j))
      ((hp k).compact_of_continuous (by positivity) (hc k)).isClosed
    filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds hδ)] with η hη
    exact hdis.mono (Metric.thickening_mono hη _) (Metric.thickening_mono hη _)
  obtain ⟨η, hdis, hη : 0 < η⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨M, hM, hnear⟩ := exists_closedPoly_near (F := fun j (w : ℝ × ℝ) => f j w.2)
    (fun j => (hc j).comp continuous_snd) (fun j _ => hp j) (half_pos hη)
  obtain ⟨L, hL⟩ : ∃ L : Fin n → ℝ → ℂ × ℝ,
      ∀ j, L j = closedPoly M fun k => f j (k / M * (2 * π)) := ⟨_, fun _ => rfl⟩
  have hLm : ∀ j θ, L j θ ∈ S.small := fun j =>
    hL j ▸ closedPoly_mem _ S.convex_small hM fun k _ => hm j _
  let T : Fin n → Set (ℂ × ℝ) := fun j => Metric.thickening η (range (f j)) ∩ S.small
  have hLT : ∀ j θ, L j θ ∈ T j := fun j θ => ⟨Metric.mem_thickening_iff.2 ⟨f j θ, mem_range_self θ,
    (hL j ▸ hnear j 0 (left_mem_Icc.2 zero_le_one) θ).trans_lt (by linarith)⟩, hLm j θ⟩
  have hTd : ∀ j k, j ≠ k → Disjoint (T j) (T k) := fun j k h =>
    (hdis j k h).mono inter_subset_left inter_subset_left
  have hLc : ∀ j, Continuous (L j) := fun j => hL j ▸ continuous_closedPoly _
  have hLp : ∀ j, Periodic (L j) (2 * π) := fun j => hL j ▸ closedPoly_add_two_pi _
  obtain ⟨e, he, -⟩ := Star.exists_edges (S := S) hLc hLp hLm
    (fun j k h => (hTd j k h).mono (range_subset_iff.2 (hLT j)) (range_subset_iff.2 (hLT k)))
    fun j => hL j ▸ isSegmental_closedPoly hM _
  obtain ⟨g, hg⟩ : ∃ g : ℂ × ℝ → ThreeSphere, ∀ x, g x = toSphere x.1 x.2 := ⟨_, fun _ => rfl⟩
  have hgc : Continuous g := by
    simp only [funext hg]
    exact continuous_toSphere
  suffices key : Knot.LinkHomotopic (fun j θ => g (f j θ)) fun j θ => g (L j θ) by
    refine ⟨L, e, he, ?_⟩
    simpa only [hg] using key
  refine LoopHomotopic.linkHomotopic (fun j => g '' T j) (fun j k h => ?_) fun j => ?_
  · rw [funext hg]
    exact Star.disjoint_image_toSphere (inter_subset_right.trans S.small_subset)
      (inter_subset_right.trans S.small_subset) (hTd j k h)
  let u : ℝ → I := projIcc 0 1 zero_le_one
  let F : ℝ × ℝ → ℂ × ℝ := fun w => (1 - (u w.1 : ℝ)) • f j w.2 + (u w.1 : ℝ) • L j w.2
  have hF : ∀ w, F w ∈ T j := fun w => by
    have hball : F w ∈ Metric.ball (f j w.2) η := convex_ball (f j w.2) η (Metric.mem_ball_self hη)
      (Metric.mem_ball.2 ((hL j ▸ hnear j 0 (left_mem_Icc.2 zero_le_one) w.2).trans_lt
        (by linarith)))
      (sub_nonneg.2 (u w.1).2.2) (u w.1).2.1 (sub_add_cancel 1 _)
    exact ⟨Metric.mem_thickening_iff.2 ⟨f j w.2, mem_range_self _, Metric.mem_ball.1 hball⟩,
      S.convex_small (hm j w.2) (hLm j w.2) (sub_nonneg.2 (u w.1).2.2) (u w.1).2.1
        (sub_add_cancel 1 _)⟩
  have hFc : Continuous F := by
    have := hc j; have := hLc j
    fun_prop
  refine ⟨fun w => g (F w), hgc.comp hFc, fun v θ => ?_, fun w => ?_, fun θ => ?_, fun θ => ?_⟩
  · simp only [F, hp j θ, hLp j θ]
  · exact ⟨F w, hF w, rfl⟩
  · simp [F, u]
  · simp [F, u]

/-- **Every ordered link in the 3-sphere is link-homotopic to the closure of a string link.** -/
theorem exists_closure_linkHomotopic {n : ℕ} (p : Fin (n + 1) ↪ openDisc)
    (c : Fin (n + 1) → ℝ → Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (hc : ∀ i, Continuous (c i)) (hp : ∀ i, Periodic (c i) (2 * π))
    (hd : ∀ i j, i ≠ j → ∀ s t, c i s ≠ c j t) :
    ∃ γ : DiscStringLink p, Knot.LinkHomotopic c γ.closure := by
  obtain ⟨S⟩ := exists_star p
  obtain ⟨f, hfc, hfp, hfm, hfd, hcf⟩ := S.exists_small_linkHomotopic hc hp hd
  obtain ⟨L, e, he, hfL⟩ := S.exists_system_linkHomotopic hfc hfp hfm hfd
  obtain ⟨γ, hγ⟩ := exists_discStringLink_homotopic (Star.baseConfig _ he.isBased_loops)
  refine ⟨γ, ?_⟩
  rw [← Config.closure_ofDisc]
  exact ((hcf.trans hfL).trans (Star.linkHomotopic_closure_system he).symm).trans
    (Config.linkHomotopic_closure hγ)

end LinkHomotopy

end
