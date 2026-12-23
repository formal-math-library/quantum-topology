/-
The arcs of a link through the neck of a three-manifold.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Successor
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Proofs.NeckShadow

/-!
# The arcs of a link through a neck

Each arc of a link on one side of a surface, away from the two balls of a neck, is an arc of the
link with two components joined.  The arc which ends at the centre of one ball and the arc which
starts at the centre of the other make one arc.  All have shadows on the surface with the tube.

## Main results

* `FurtherNotions.KnotFloer.exists_isNeckSurfacePair`: the surfaces off the circles of one side.
* `FurtherNotions.KnotFloer.IsNeckSide.exists_hasArc`, `.exists_hasArc_join`: the arcs.
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace FurtherNotions.KnotFloer

open Canon FloerAnalysis FloerAnalysis.Link FloerAnalysis.BP FurtherProofs.RibbonDiagrams

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {M N : Canon.ClosedOrientedManifold 3} {l : ℕ}
  {i : N.carrier → M.carrier} {G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N.carrier}
  {b : Bool → EuclideanSpace ℝ (Fin 3) → M.carrier} {a : Bool → Fin (l + 1)}
  {L : Knot.Link (𝓡 3) M.carrier (l + 1)} {L' : Knot.Link (𝓡 3) N.carrier l}
  {n : ℕ} {P : LinkPointed n} {comp : Fin n → Fin (l + 1)} {m : Bool → Fin n} {U : Set M.carrier}
  {e : P.D.Surface → M.carrier} {E : PointedDiagram}
  {f : OpenPartialHomeomorph P.D.Surface E.Surface}
  {d : Bool → ℂ → P.D.Surface} {ν : ℝ × Circle → E.Surface} {V : Set N.carrier}
  {e' : E.Surface → N.carrier} {k : M.carrier → N.carrier}

/-- The inverse of the map of the neck carries the surface to the surface with the tube. -/
theorem IsNeckSurface.apply_inverse (hS : IsNeckSurface i G f ν U e V e')
    (hk : ∀ y ∉ G '' ({0} ×ˢ univ), i y ∉ (range fun c => b c 0) ∧ k (i y) = y) {x : P.D.Surface}
    (hx : x ∈ f.source) : k (e x) = e' (f x) := by
  rw [← (hS.apply_source x hx).2, (hk _ (hS.apply_source x hx).1).2]

/-- **The surfaces off the circles of one side** in the two manifolds. -/
theorem exists_isNeckSurfacePair (h : IsLinkNeck i G b a L L') (hP : P.IsPlacedFor L comp U e)
    (hflat : HasFlatFeet P U e b m) (hf : IsTube f d ν)
    (hd : d true 0 = P.w (m true) ∧ d false 0 = P.z (m false))
    (hS : IsNeckSurface i G f ν U e V e') (hE : range e' ⊆ frontier V)
    (hk : (∀ x ∉ range fun c => b c 0, ContMDiffAt (𝓡 3) (𝓡 3) ∞ k x ∧
      k x ∉ G '' ({0} ×ˢ univ) ∧ i (k x) = x) ∧
      ∀ y ∉ G '' ({0} ×ˢ univ), i y ∉ (range fun c => b c 0) ∧ k (i y) = y)
    {C : Set P.D.Surface} (hC : IsClosed C) (hC0 : ∀ c, d c 0 ∉ C) :
    ∃ ρ, IsNeckSurfacePair i G b k (e '' Cᶜ) (e' '' (f '' C)ᶜ) ρ := by
  have hd0 : ∀ c, e (d c 0) = b c 0 := fun c => by
    cases c
    exacts [hd.2 ▸ hflat.apply_z, hd.1 ▸ hflat.apply_w]
  have hCs : C ⊆ f.source := fun x hx => by
    rw [hf.source_eq]
    rintro ⟨c, rfl⟩
    exact hC0 c hx
  have h1 : ∀ᶠ y in 𝓝 (0 : ℂ), ∀ c, d c y ∉ C := eventually_all.2 fun c =>
    ((hf.contMDiffOn_disc c).continuousOn.continuousAt (ball_mem_nhds _ one_pos)).eventually
      (hC.isOpen_compl.mem_nhds (hC0 c))
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h3 := min_le_left ε (1 / 2)
  have h4 := min_le_right ε (1 / 2)
  refine ⟨min ε (1 / 2), fun x hx => (hk.1 x hx).1.continuousAt, fun x hx => (hk.1 x hx).2.1,
    fun x hx => (hk.1 x hx).2.2, fun y hy => (hk.2 y hy).2, ?_, ?_,
    ⟨by positivity, by linarith⟩, fun t ht v hv => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ hxb
    have hxs : x ∈ f.source := by
      rw [hf.source_eq]
      rintro ⟨c, rfl⟩
      exact hxb ⟨c, (hd0 c).symm⟩
    refine ⟨f x, ?_, (hS.apply_inverse hk.2 hxs).symm⟩
    rintro ⟨y, hy, hyx⟩
    exact hx (f.injOn (hCs hy) hxs hyx ▸ hy)
  · rintro j y hy ⟨x, -, hx⟩
    have h5 := (hS.isNeckSide_lower h.toIsNeck hflat hE).nonneg j y hy
      (hx ▸ (hP.mark_mem_closure_sdiff x).1)
    have h6 : ¬y 0 < 0 := fun h6 => (hP.mark_mem_closure_sdiff x).2
      (hx ▸ (hflat.ball_mem j y hy).2 h6)
    linarith
  · obtain ⟨u, hu⟩ := hS.exists_tube (t := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ hv
    refine ⟨_, ?_, hu⟩
    rintro ⟨x, hx, hxu⟩
    -- a point of the tube off the middle circle is in a small disc
    have h5 : ∀ c, ∀ r ∈ Ioo (0 : ℝ) (min ε (1 / 2)), f (d c (r * u)) ≠ f x := fun c r hr h5 => by
      have h6 : ‖(r * u : ℂ)‖ = r := by
        rw [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg hr.1.le, mul_one]
      refine h2 (r * u) (mem_ball_zero_iff.2 (by linarith [hr.2])) c ?_
      have h7 : (r * u : ℂ) ≠ 0 := norm_pos_iff.1 (h6.symm ▸ hr.1)
      rwa [f.injOn (hf.disc_mem_source c (mem_ball_zero_iff.2 (by linarith [hr.2])) h7) (hCs hx) h5]
    rcases lt_trichotomy t 0 with h0 | rfl | h0
    · refine h5 false (-t) ⟨by linarith, by linarith [ht.1]⟩ ?_
      rw [(hf.apply_disc (-t) ⟨by linarith, by linarith [ht.1]⟩ u).2, neg_neg, hxu]
    · have h6 := f.map_source (hCs hx)
      rw [hf.target_eq] at h6
      exact h6 ⟨u, hxu.symm⟩
    · refine h5 true t ⟨h0, ht.2⟩ ?_
      rw [(hf.apply_disc t ⟨h0, by linarith [ht.2]⟩ u).1, hxu]

/-- The centres of the balls are on the two components. -/
theorem IsLinkNeck.centre_mem (h : IsLinkNeck i G b a L L') (j : Bool) :
    b j 0 ∈ range (L.toCircle (a j)) := by
  obtain ⟨s, hs, -⟩ := h.centre j
  exact L.range_toCircle _ ▸ ⟨s, hs⟩

/-- The last point of an arc is not on the rest of its shadow. -/
theorem IsShadow.eq_one {X : Type*} [TopologicalSpace X] {K A W B : Set X} {F : ℝ × ℝ → X}
    (hF : IsShadow K A W B F) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : F (s, t) = F (1, 1)) : s = 1 := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rcases hs.2.eq_or_lt with hs1 | hs1
  · exact hs1
  rcases hs.1.eq_or_lt with rfl | hs0
  · exact hF.injOn hs h1 ((hF.left_eq t ht).symm.trans h)
  rcases ht.2.eq_or_lt with rfl | ht1
  · exact hF.injOn hs h1 h
  · exact (hF.notMem s ⟨hs0, hs1⟩ t ⟨ht.1, ht1⟩ (h ▸ hF.stop_mem 1 h1)).elim

namespace IsNeckSide

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {g : S → M.carrier}
  {g' : S' → N.carrier} {C : Set S} {C' : Set S'} {σ ρ : ℝ} {A W : Set M.carrier}
  {A' W' : Set N.carrier}

/-- **An arc which misses the centres of the balls** stays. -/
theorem exists_hasArc (hs : IsNeckSide i G b σ A W A' W') (h : IsLinkNeck i G b a L L')
    (hk : IsNeckSurfacePair i G b k (g '' Cᶜ) (g' '' C'ᶜ) ρ) (hg' : IsEmbedding g')
    {c : Fin (l + 1)} {x y : M.carrier} (harc : HasArc L A W g C c x y) (hx : x ∉ W) (hxy : x ≠ y)
    (hb : ∀ j, b j 0 ∉ W ∧ x ≠ b j 0 ∧ y ≠ b j 0) :
    ∃ m, HasArc L' A' W' g' C' m (k x) (k y) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨F, θ, θ', hF, hθ, rfl, rfl, hα, -⟩ := harc.exists_isShadow hx hxy
  have hoff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, F (s, t) ∉ range fun c => b c 0 := by
    rintro s hs t ht ⟨j, hj : b j 0 = F (s, t)⟩
    rcases hs.1.eq_or_lt with rfl | hs0
    · exact (hb j).2.1 ((hj.trans (hF.left_eq t ht)).symm)
    rcases hs.2.eq_or_lt with rfl | hs1
    · exact (hb j).2.2 ((hj.trans (hF.right_eq t ht)).symm)
    rcases ht.2.eq_or_lt with rfl | ht1
    · exact (hb j).1 (hj ▸ hF.stop_mem_interior s ⟨hs0, hs1⟩)
    · refine hF.notMem s ⟨hs0, hs1⟩ t ⟨ht.1, ht1⟩ (hj ▸ ?_)
      exact (h.ball_mem_link j 0 (mem_ball_self one_pos)).2 ⟨rfl, rfl⟩
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  refine (hs.isShadow_comp h hk hF hoff).exists_hasArc (i := i) (L := L) hg' h2 (c := c)
    (α := fun s => (1 - s) * θ + s * θ') (by fun_prop) ?_ ?_ fun m t ht => h.direction m t ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    nlinarith [mem_Ioi.1 hs]
  · filter_upwards [Icc_mem_nhds h2.1 h2.2] with s hs
    rw [comp_apply, hk.apply_inverse _ (hoff s hs 1 h1), hα s hs]
  · exact ht ▸ hk.notMem_middle _ (hoff _ (Ioo_subset_Icc_self h2) 1 h1)

/-- **The arc to the centre of a ball and that from the centre of the other** make one arc. -/
theorem exists_hasArc_join (hs : IsNeckSide i G b σ A W A' W') (h : IsLinkNeck i G b a L L')
    (hk : IsNeckSurfacePair i G b k (g '' Cᶜ) (g' '' C'ᶜ) ρ) (hg' : IsEmbedding g') {j : Bool}
    {x y : M.carrier} (harc : HasArc L A W g C (a j) x (b j 0))
    (harc' : HasArc L A W g C (a !j) (b (!j) 0) y) (hx : x ∉ W) (hxy : x ≠ b j 0)
    (hx' : b (!j) 0 ∉ W) (hxy' : b (!j) 0 ≠ y) : ∃ m, HasArc L' A' W' g' C' m (k x) (k y) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨F₁, θ, θ', hF₁, hθ, rfl, hy₁, hα, hoth₁⟩ := harc.exists_isShadow hx hxy
  obtain ⟨F₂, θ₂, θ₂', hF₂, -, hx₂, rfl, hα₂, hoth₂⟩ := harc'.exists_isShadow hx' hxy'
  have hj : a (!j) ≠ a j := h.injective_component.ne (by simp)
  have hcen : ∀ j' : Bool, j' ≠ j → j' = !j := by simp
  have hoff₁ : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, F₁ (s, t) ∉ range fun c => b c 0 := by
    rintro s hs t ht ⟨j', hj'⟩
    by_cases hjj : j' = j
    · subst hjj
      exact hs.2.ne (hF₁.eq_one (Ico_subset_Icc_self hs) ht (hj'.symm.trans hy₁.symm))
    · obtain rfl := hcen j' hjj
      exact hoth₁ s (Ico_subset_Icc_self hs) t ht _ hj (hj' ▸ h.centre_mem _)
  have hoff₂ : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, F₂ (s, t) ∉ range fun c => b c 0 := by
    rintro s hs t ht ⟨j', hj'⟩
    by_cases hjj : j' = j
    · subst hjj
      exact hoth₂ s (Ioc_subset_Icc_self hs) t ht _ hj.symm (hj' ▸ h.centre_mem _)
    · obtain rfl := hcen j' hjj
      have h3 := hF₂.reverse.eq_one (s := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ ht
        (by simpa using hj'.symm.trans hx₂.symm)
      linarith [hs.1]
  obtain ⟨F, hF, hl, hr⟩ := hs.exists_join h hk hF₁ hF₂ hy₁ hx₂ hoff₁ hoff₂ fun s hs t ht e => by
    rw [hα s hs, hα₂ t ht] at e
    exact hj (L.injective e).1.symm
  have hl0 : F (0, 1) = k (F₁ (0, 1)) := by simpa using hl 0 ⟨le_rfl, one_pos⟩
  have h2 : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hF' : ∀ s ∈ Ico (0 : ℝ) (1 / 2), F (s, 1) = k (F₁ (2 * s, 1)) := fun s hs => by
    have h3 := hl (2 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rwa [mul_div_cancel_left₀ s two_ne_zero] at h3
  rw [← hl0, ← hr]
  refine hF.exists_hasArc (i := i) (L := L) hg' h2 (c := a j)
    (α := fun s => (1 - 2 * s) * θ + 2 * s * θ') (by fun_prop) ?_ ?_
    fun m t ht => h.direction m t ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    nlinarith [mem_Ioi.1 hs]
  · filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)
      (show (1 / 4 : ℝ) < 1 / 2 by norm_num)] with s hs
    have h3 : 2 * s ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [hF' s ⟨hs.1.le, hs.2⟩, hk.apply_inverse _ (hoff₁ _ h3 1 h1), hα _ (Ico_subset_Icc_self h3)]
  · rw [ht, hF' (1 / 4) (by norm_num)]
    exact hk.notMem_middle _ (hoff₁ _ (by norm_num) 1 h1)

end IsNeckSide

end FurtherNotions.KnotFloer
