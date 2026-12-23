/-
Sites of slides inside round pants.
-/
import Canon.Bridge.Proofs.Sutured.Nice.BandSum.Site
import Canon.Lemmas.FloerAnalysis.BP.DiscTheorem
import Canon.Lemmas.FloerAnalysis.HS.SlideBase
import Canon.Lemmas.FurtherProofs.BorderedSlides.RoundPants

/-!
# Sites inside pants

The pants of a slide are carried to a surface.  At a site whose bridge runs inside the pants and
whose band at the second circle misses the outer circle of the pants, the slid circle runs in the
pants off the outer circle, and the bridge joins the two holes of the pants off the slid circle.

## Main results

* `FurtherProofs.BorderedSlides.subset_image_openPants`: open sets in the carried pants.
* `FurtherProofs.BorderedSlides.exists_bridge`: the slid circle and the bridge.
-/

open Set Function Metric Topology FloerAnalysis
open scoped Manifold ContDiff
open FloerAnalysis.HS (PantsShape roundCircle roundForm)
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Slide

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X]
  {f : ℂ → X} {O : Set ℂ} (hf : BP.IsDisc f O) {p : PantsShape} (hpO : p.pants ⊆ O)
include hf hpO

omit [IsManifold 𝓘(ℝ, ℂ) ∞ X] in
/-- Open sets in the carried pants are in their inside. -/
theorem subset_image_openPants {W : Set X} (hW : IsOpen W) (h : W ⊆ f '' p.pants) :
    W ⊆ f '' openPants p := by
  intro w hw
  obtain ⟨z, hz, rfl⟩ := h hw
  refine ⟨z, interior_pants_subset p (mem_interior.2 ⟨O ∩ f ⁻¹' W, ?_,
    hf.contMDiffOn.continuousOn.isOpen_inter_preimage hf.isOpen hW, hpO hz, hw⟩), rfl⟩
  rintro u ⟨huO, hu⟩
  obtain ⟨v, hv, he⟩ := h hu
  exact hf.injOn (hpO hv) huO he ▸ hv

variable [T2Space X]

/-- **The slid circle and the bridge in the pants.** -/
theorem exists_bridge {m : ℝ × ℝ → X} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 8)
    (hm : ContinuousOn m (bridgeDomain r))
    (ho : ∀ V ⊆ bridgeDomain r, IsOpen V → IsOpen (m '' V))
    (hper : ∀ x y (n : ℤ), m (x + n, y) = m (x, y))
    (hinj : ∀ q ∈ bridgeDomain r, ∀ q' ∈ bridgeDomain r, m q = m q' →
      q.2 = q'.2 ∧ ∃ n : ℤ, q'.1 = q.1 + n)
    (hold : ∀ x, m (x, 0) ∈ f '' roundCircle p.oldLeft p.oldRight)
    (hkept : ∀ x, m (x, 3) ∈ f '' roundCircle p.keptLeft p.keptRight)
    (hrim : ∀ q ∈ bridgeDomain r, m q ∈ f '' roundCircle p.oldLeft p.oldRight ∪
      f '' roundCircle p.keptLeft p.keptRight → q.2 = 0 ∨ q.2 = 3)
    (hbridge : ∀ x y, |x| < r → 0 < y → y < 3 → m (x, y) ∈ f '' p.pants)
    (hout : ∀ q ∈ bridgeDomain r, 2 ≤ q.2 → m q ∉ f '' roundCircle p.outLeft p.outRight) :
    (∀ s, m (loop r s) ∈ f '' (p.pants \ roundCircle p.outLeft p.outRight)) ∧
      ∃ L : Set X, IsPreconnected L ∧ (∀ s, m (loop r s) ∉ L) ∧
        L ⊆ f '' {z ∈ O | roundForm p.outLeft p.outRight z < 0} ∧
        (L ∩ f '' {z ∈ O | roundForm p.oldLeft p.oldRight z < 0}).Nonempty ∧
        (L ∩ f '' {z ∈ O | roundForm p.keptLeft p.keptRight z < 0}).Nonempty := by
  have hopen : f '' openPants p ⊆ f '' (p.pants \ roundCircle p.outLeft p.outRight) :=
    image_mono fun z hz => ⟨openPants_subset p hz, fun h => hz.1.ne h⟩
  have hc : ∀ a b, Continuous (roundForm a b) := fun a b => by
    unfold HS.roundForm; fun_prop
  -- the bridge
  set S : Set (ℝ × ℝ) := {q | |q.1| < r ∧ 0 < q.2 ∧ q.2 < 3} with hS
  have hSo : IsOpen S := (isOpen_lt continuous_fst.abs continuous_const).inter
    ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
  have hSd : S ⊆ bridgeDomain r := fun q hq => .inr (.inr ⟨0, by simpa using hq.1⟩)
  have hSp : m '' S ⊆ f '' openPants p := subset_image_openPants hf hpO (ho S hSd hSo) (by
    rintro _ ⟨q, hq, rfl⟩
    exact hbridge q.1 q.2 hq.1 hq.2.1 hq.2.2)
  -- the band at the second circle
  set B : Set (ℝ × ℝ) := univ ×ˢ Ioo (2 : ℝ) 3 with hB
  have hBd : B ⊆ bridgeDomain r := fun q hq => .inr (.inl hq.2.1)
  have hKc : IsClosed (f '' p.pants) :=
    (p.isCompact_pants.image_of_continuousOn (hf.contMDiffOn.continuousOn.mono hpO)).isClosed
  have hBp : m '' B ⊆ f '' openPants p := by
    refine IsPreconnected.subset_left_of_subset_union (hf.isOpen_image (isOpen_openPants p)
      ((openPants_subset p).trans hpO)) hKc.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono (openPants_subset p))) ?_
      ⟨m (0, 5 / 2), ⟨_, ⟨trivial, by norm_num⟩, rfl⟩, hSp ⟨(0, 5 / 2), ⟨by simpa using hr,
        by norm_num⟩, rfl⟩⟩ ((isPreconnected_univ.prod isPreconnected_Ioo).image m (hm.mono hBd))
    rintro _ ⟨q, hq, rfl⟩
    refine (em (m q ∈ f '' p.pants)).imp (fun ⟨z, hz, he⟩ => ⟨z, ?_, he⟩) id
    have hq' : ∀ h : q.2 = 0 ∨ q.2 = 3, False := fun h => by
      rcases h with h | h <;> linarith [hq.2.1, hq.2.2]
    refine ⟨hz.1.lt_of_ne fun h => hout q (hBd hq) hq.2.1.le ⟨z, h, he⟩,
      hz.2.1.lt_of_ne fun h => hq' (hrim q (hBd hq) (.inl ⟨z, h.symm, he⟩)),
      hz.2.2.lt_of_ne fun h => hq' (hrim q (hBd hq) (.inr ⟨z, h.symm, he⟩))⟩
  refine ⟨fun s => ?_, ?_⟩
  · by_cases h0 : loopY r s = 0
    · obtain ⟨z, hz, he⟩ := hold (loopX r s)
      rw [show loop r s = (loopX r s, 0) from Prod.ext rfl h0]
      have h := mem_pants_of_mem_old hz
      exact ⟨z, ⟨h.1, fun h' => h.2.ne h'⟩, he⟩
    · by_cases h1 : loopY r s = 5 / 2
      · exact hopen (hBp ⟨_, ⟨trivial, by show loopY r s ∈ _; rw [h1]; norm_num⟩, rfl⟩)
      · obtain ⟨n, hn⟩ := exists_abs_loopX_sub_lt hr hr' h0 h1
        have hy := loopY_mem_Icc r s
        refine hopen (hSp ⟨(loopX r s - n, loopY r s), ⟨by show |loopX r s - n| < r; linarith,
          hy.1.lt_of_ne' h0, by show loopY r s < 3; linarith [hy.2]⟩, ?_⟩)
        have := hper (loopX r s - n) (loopY r s) n
        rw [sub_add_cancel] at this
        exact this.symm
  -- small discs at the ends of the bridge
  set G : Set X := f '' {z ∈ O | roundForm p.outLeft p.outRight z < 0} with hG
  have hGo : IsOpen G := hf.isOpen_image (hf.isOpen.inter (isOpen_lt (hc _ _) continuous_const))
    inter_subset_left
  have hend : ∀ y : ℝ, (0, y) ∈ bridgeDomain r → m (0, y) ∈ G → ∃ δ > 0, δ ≤ r / 4 ∧
      ball ((0 : ℝ), y) δ ⊆ bridgeDomain r ∧ m '' ball ((0 : ℝ), y) δ ⊆ G := fun y hy hyG => by
    obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1
      (hm.isOpen_inter_preimage (isOpen_bridgeDomain r) hGo) _ ⟨hy, hyG⟩
    refine ⟨min ε (r / 4), by positivity, min_le_right _ _, fun q hq => ?_, ?_⟩
    · exact (hεs (ball_subset_ball (min_le_left _ _) hq)).1
    · rintro _ ⟨q, hq, rfl⟩
      exact (hεs (ball_subset_ball (min_le_left _ _) hq)).2
  obtain ⟨z₀, hz₀, he₀⟩ := hold 0
  obtain ⟨z₁, hz₁, he₁⟩ := hkept 0
  have hz₀' := mem_pants_of_mem_old hz₀
  have hz₁' := mem_pants_of_mem_kept hz₁
  obtain ⟨δ, hδ, hδr, hδd, hδG⟩ := hend 0 (.inl one_pos) ⟨z₀, ⟨hpO hz₀'.1, hz₀'.2⟩, he₀⟩
  obtain ⟨ε, hε, hεr, hεd, hεG⟩ := hend 3 (.inr (.inl (by norm_num)))
    ⟨z₁, ⟨hpO hz₁'.1, hz₁'.2⟩, he₁⟩
  set T : Set (ℝ × ℝ) := {0} ×ˢ Ioo (0 : ℝ) 3 with hT
  have hTS : T ⊆ S := fun q hq => ⟨by rw [show q.1 = 0 from hq.1, abs_zero]; exact hr, hq.2⟩
  set P : Set (ℝ × ℝ) := ball (0, 0) δ ∪ T ∪ ball (0, 3) ε with hP
  have hPd : P ⊆ bridgeDomain r := union_subset (union_subset hδd (hTS.trans hSd)) hεd
  have hPc : IsPreconnected P := by
    refine IsPreconnected.union (0, 3 - ε / 2) (.inr ?_) ?_ (IsPreconnected.union (0, δ / 2) ?_ ?_
      (convex_ball _ _).isPreconnected (isPreconnected_singleton.prod isPreconnected_Ioo))
      (convex_ball _ _).isPreconnected
    · exact ⟨rfl, by linarith, by linarith⟩
    · rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, max_lt_iff]
      exact ⟨hε, by rw [show 3 - ε / 2 - 3 = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
                    linarith⟩
    · rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, max_lt_iff]
      exact ⟨hδ, by rw [sub_zero, abs_of_pos (by linarith)]; linarith⟩
    · exact ⟨rfl, by linarith, by linarith⟩
  have hPx : ∀ q ∈ P, |q.1| < r / 4 := by
    rintro q ((hq | hq) | hq)
    · rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] at hq
      linarith [hq.1]
    · rw [show q.1 = 0 from hq.1, abs_zero]
      linarith
    · rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] at hq
      linarith [hq.1]
  have hreach : ∀ {a b : ℝ} {z : ℂ} {V : Set (ℝ × ℝ)}, a < b → z ∈ roundCircle a b → z ∈ O →
      V ⊆ P → IsOpen V → f z ∈ m '' V → (m '' P ∩ f '' {z ∈ O | roundForm a b z < 0}).Nonempty := by
    intro a b z V hab hz hzO hV hVo hzV
    obtain ⟨u, hu, hun⟩ := mem_closure_iff.1 (mem_closure_sides hab hz).1 _
      (hf.contMDiffOn.continuousOn.isOpen_inter_preimage hf.isOpen (ho V (hV.trans hPd) hVo))
      ⟨hzO, hzV⟩
    exact ⟨f u, image_mono hV hu.2, u, ⟨hu.1, hun⟩, rfl⟩
  refine ⟨m '' P, hPc.image m (hm.mono hPd), ?_, ?_,
    hreach p.old_lt hz₀ (hpO hz₀'.1) (V := ball (0, 0) δ) (fun q hq => .inl (.inl hq)) isOpen_ball
      ⟨_, mem_ball_self hδ, he₀.symm⟩,
    hreach p.kept_lt hz₁ (hpO hz₁'.1) (V := ball (0, 3) ε) (fun q hq => .inr hq) isOpen_ball
      ⟨_, mem_ball_self hε, he₁.symm⟩⟩
  · rintro s ⟨q, hq, he⟩
    obtain ⟨-, n, hn⟩ := hinj q (hPd hq) _ (loop_mem_bridgeDomain hr hr' s) he
    have hq' := abs_lt.1 (hPx q hq)
    have hX := loopX_mem_Icc hr' s
    rw [← show (loop r s).1 = loopX r s from rfl, hn] at hX
    have h1 : (0 : ℝ) < n := by linarith [hX.1]
    have h2 : (n : ℝ) < 1 := by linarith [hX.2]
    have h1' : (0 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < (1 : ℤ) := by exact_mod_cast h2
    omega
  · rw [hP, image_union, image_union]
    refine union_subset (union_subset hδG (((image_mono hTS).trans hSp).trans ?_)) hεG
    exact image_mono fun z hz => ⟨hpO (openPants_subset p hz), hz.1⟩

end FurtherProofs.BorderedSlides

end
