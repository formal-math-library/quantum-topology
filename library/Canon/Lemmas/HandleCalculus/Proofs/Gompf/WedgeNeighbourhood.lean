/-
Neighbourhoods of the two circles of a handle of a surface.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.HandleCircles
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.HandleSlide
import Canon.Lemmas.Manifold.CircleExp

/-!
# Neighbourhoods of the two circles of a handle

A handle of a surface is a positive embedding of a thickened wedge.  The thickened wedge less the
wedge is connected, so the circles of disjoint handles do not disconnect a connected surface.

## Main results

* `HandleCalculus.Gompf.isPreconnected_diff_of_inter`: a closed set that does not disconnect a
  neighbourhood does not disconnect the space.
* `HandleCalculus.Gompf.IsHandleSystem.exists_thickWedge`: a handle near its two circles.
* `HandleCalculus.Gompf.IsHandleSystem.isPreconnected_diff`: the circles of a handle do not
  disconnect the surface.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Gompf

/-- **A closed set with a neighbourhood which it does not disconnect** does not disconnect a
connected set. -/
theorem isPreconnected_diff_of_inter {X : Type*} [TopologicalSpace X] {A U K : Set X}
    (hA : IsPreconnected A) (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (h : IsPreconnected ((A ∩ U) \ K)) : IsPreconnected (A \ K) := by
  -- one of two open sets contains the part near `K`
  have key : ∀ V W : Set X, IsOpen V → IsOpen W → A \ K ⊆ V ∪ W → ((A \ K) ∩ W).Nonempty →
      ((A \ K) ∩ (V ∩ W)) = ∅ → (A ∩ U) \ K ⊆ V → ((A \ K) ∩ V).Nonempty → False := by
    intro V W hV hW hVW ⟨w, hw, hwW⟩ hd hs ⟨v, hv, hvV⟩
    obtain ⟨x, hxA, hx, hxW, hxK⟩ := hA (V ∪ U) (W \ K) (hV.union hU) (hW.sdiff hK)
      (fun x hx => by
        by_cases hxK : x ∈ K
        · exact .inl (.inr (hKU hxK))
        · exact (hVW ⟨hx, hxK⟩).imp .inl fun h => ⟨h, hxK⟩)
      ⟨v, hv.1, .inl hvV⟩ ⟨w, hw.1, hwW, hw.2⟩
    have hxV : x ∈ V := hx.elim id fun hxU => hs ⟨⟨hxA, hxU⟩, hxK⟩
    exact hd.subset (⟨⟨hxA, hxK⟩, hxV, hxW⟩ : x ∈ (A \ K) ∩ (V ∩ W))
  intro V W hV hW hVW hv hw
  by_contra he
  rw [not_nonempty_iff_eq_empty] at he
  have hs : (A ∩ U) \ K ⊆ A \ K := fun x hx => ⟨hx.1.1, hx.2⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 h V W hV hW (hs.trans hVW)
    (subset_empty_iff.1 ((inter_subset_inter_left _ hs).trans he.subset)) with h1 | h1
  · exact key V W hV hW hVW hw he h1 hv
  · exact key W V hW hV (by rwa [union_comm]) hv (by rwa [inter_comm W V]) h1 hw

/-- The thickened wedge. -/
def thickWedge (δ : ℝ) : Set (Circle × Circle) :=
  {p | ∃ s ∈ Ioo (-δ) δ, p.1 = Circle.exp s ∨ p.2 = Circle.exp s}

/-- The thickened wedge contains the wedge. -/
theorem wedge_subset_thickWedge {δ : ℝ} (hδ : 0 < δ) : wedge ⊆ thickWedge δ := fun p hp =>
  ⟨0, ⟨by linarith, hδ⟩, by rwa [Circle.exp_zero]⟩

/-- The thickened wedge is open. -/
theorem isOpen_thickWedge (δ : ℝ) : IsOpen (thickWedge δ) := by
  have h1 : thickWedge δ = Prod.fst ⁻¹' (Circle.exp '' Ioo (-δ) δ) ∪
      Prod.snd ⁻¹' (Circle.exp '' Ioo (-δ) δ) := by
    ext p
    constructor
    · rintro ⟨s, hs, hp⟩
      exact hp.imp (fun h => ⟨s, hs, h.symm⟩) fun h => ⟨s, hs, h.symm⟩
    · rintro (⟨s, hs, hp⟩ | ⟨s, hs, hp⟩)
      exacts [⟨s, hs, .inl hp.symm⟩, ⟨s, hs, .inr hp.symm⟩]
  have h2 : IsOpen (Circle.exp '' Ioo (-δ) δ) :=
    (Manifold.isLocalDiffeomorph_circleExp (n := 1)).isLocalHomeomorph.isOpenMap _ isOpen_Ioo
  rw [h1]
  exact (h2.preimage continuous_fst).union (h2.preimage continuous_snd)

/-- Neighbourhoods of the wedge contain thickened wedges. -/
theorem exists_thickWedge_subset {U : Set (Circle × Circle)} (hU : U ∈ 𝓝ˢ wedge) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, thickWedge δ ⊆ U := by
  have hU' := mem_nhdsSet_iff_forall.1 hU
  have h1 : ∀ᶠ s : ℝ in 𝓝 0, ∀ θ ∈ (univ : Set Circle), (Circle.exp s, θ) ∈ U ∧
      (θ, Circle.exp s) ∈ U := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun θ _ => ?_
    have hc : Continuous fun z : ℝ × Circle => (Circle.exp z.1, z.2) :=
      (Circle.exp.continuous.comp continuous_fst).prodMk continuous_snd
    have hc' : Continuous fun z : ℝ × Circle => (z.2, Circle.exp z.1) :=
      continuous_snd.prodMk (Circle.exp.continuous.comp continuous_fst)
    exact Eventually.and
      (hc.continuousAt (x := (0, θ)) (hU' (Circle.exp 0, θ) (.inl Circle.exp_zero)))
      (hc'.continuousAt (x := (0, θ)) (hU' (θ, Circle.exp 0) (.inr Circle.exp_zero)))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min δ (1 / 2), ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩, ?_⟩
  rintro ⟨z, w⟩ ⟨s, hs, hp⟩
  have hs' := h (y := s) (by
    rw [dist_zero_right, Real.norm_eq_abs]
    exact (abs_lt.2 hs).trans_le (min_le_left _ _))
  rcases hp with rfl | rfl
  · exact (hs' w trivial).1
  · exact (hs' z trivial).2

/-- The thickened wedge less the wedge is the image of a frame. -/
theorem isPreconnected_thickWedge_diff {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    IsPreconnected (thickWedge δ \ wedge) := by
  have hπ := Real.pi_gt_three
  have hc : ∀ {a b c d : ℝ}, IsPreconnected (Ioo a b ×ˢ Ioo c d : Set (ℝ × ℝ)) := fun {a b c d} =>
    ((convex_Ioo a b).prod (convex_Ioo c d)).isPreconnected
  have h1 : IsPreconnected ((Ioo 0 δ ×ˢ Ioo 0 (2 * π) ∪ Ioo 0 (2 * π) ×ˢ Ioo 0 δ) ∪
      (Ioo (2 * π - δ) (2 * π) ×ˢ Ioo 0 (2 * π) ∪ Ioo 0 (2 * π) ×ˢ Ioo (2 * π - δ) (2 * π)) :
      Set (ℝ × ℝ)) := by
    refine IsPreconnected.union (2 * π - δ / 2, δ / 2) (.inr ⟨?_, ?_⟩) (.inl ⟨?_, ?_⟩)
      (hc.union (δ / 2, δ / 2) ⟨?_, ?_⟩ ⟨?_, ?_⟩ hc)
      (hc.union (2 * π - δ / 2, 2 * π - δ / 2) ⟨?_, ?_⟩ ⟨?_, ?_⟩ hc) <;>
    constructor <;> dsimp only <;> linarith
  have hone : ∀ {z : Circle}, z ≠ 1 → ∃ x ∈ Ioo 0 (2 * π), Circle.exp x = z := fun {z} hz => by
    obtain ⟨x, hx, he⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos (Complex.arg z)
    rw [Circle.exp_arg] at he
    refine ⟨x, ⟨hx.1.lt_of_ne fun h => hz ?_, hx.2⟩, he.symm⟩
    rw [he, ← h, Circle.exp_zero]
  have hnear : ∀ {z : Circle} {s : ℝ}, z ≠ 1 → s ∈ Ioo (-δ) δ → z = Circle.exp s →
      ∃ x, (x ∈ Ioo 0 δ ∨ x ∈ Ioo (2 * π - δ) (2 * π)) ∧ Circle.exp x = z := by
    intro z s hz hs he
    rcases lt_trichotomy s 0 with h | rfl | h
    · exact ⟨s + 2 * π, .inr ⟨by linarith [hs.1], by linarith⟩, by rw [he, Circle.periodic_exp]⟩
    · exact absurd (he.trans Circle.exp_zero) hz
    · exact ⟨s, .inl ⟨h, hs.2⟩, he.symm⟩
  convert h1.image (Prod.map Circle.exp Circle.exp)
    (Circle.exp.continuous.prodMap Circle.exp.continuous).continuousOn
  have hne : ∀ {x : ℝ}, x ∈ Ioo 0 (2 * π) → Circle.exp x ≠ 1 := fun {x} hx h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
    have h0 := hx.1
    have h2 := hx.2
    rw [hm] at h0 h2
    have h3 : (0 : ℝ) < m := pos_of_mul_pos_left h0 Real.two_pi_pos.le
    have h4 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith) Real.two_pi_pos.le
    have h5 : 0 < m := by exact_mod_cast h3
    have h6 : m < 1 := by exact_mod_cast h4
    omega
  ext ⟨z, w⟩
  constructor
  · rintro ⟨⟨s, hs, hp⟩, hw⟩
    obtain ⟨h1 : z ≠ 1, h2 : w ≠ 1⟩ := not_or.1 hw
    rcases hp with hp | hp
    · obtain ⟨x, hx, rfl⟩ := hnear h1 hs hp
      obtain ⟨y, hy, rfl⟩ := hone h2
      exact ⟨(x, y), hx.elim (fun h => .inl (.inl ⟨h, hy⟩)) fun h => .inr (.inl ⟨h, hy⟩), rfl⟩
    · obtain ⟨y, hy, rfl⟩ := hnear h2 hs hp
      obtain ⟨x, hx, rfl⟩ := hone h1
      exact ⟨(x, y), hy.elim (fun h => .inl (.inr ⟨hx, h⟩)) fun h => .inr (.inr ⟨hx, h⟩), rfl⟩
  · have hs : ∀ {x : ℝ}, x ∈ Ioo (2 * π - δ) (2 * π) →
        x - 2 * π ∈ Ioo (-δ) δ ∧ Circle.exp x = Circle.exp (x - 2 * π) := fun {x} hx =>
      ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, (Circle.periodic_exp.sub_eq x).symm⟩
    have hp : ∀ {x : ℝ}, x ∈ Ioo 0 δ → x ∈ Ioo (-δ) δ := fun {x} hx => ⟨by linarith [hx.1], hx.2⟩
    have hb : ∀ {x : ℝ}, x ∈ Ioo 0 δ ∨ x ∈ Ioo (2 * π - δ) (2 * π) → x ∈ Ioo 0 (2 * π) :=
      fun {x} hx => hx.elim (fun h => ⟨h.1, by linarith [h.2]⟩) fun h => ⟨by linarith [h.1], h.2⟩
    rintro ⟨⟨x, y⟩, (⟨hx, hy⟩ | ⟨hx, hy⟩) | ⟨hx, hy⟩ | ⟨hx, hy⟩, he⟩ <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    · exact ⟨⟨x, hp hx, .inl rfl⟩, not_or.2 ⟨hne (hb (.inl hx)), hne hy⟩⟩
    · exact ⟨⟨y, hp hy, .inr rfl⟩, not_or.2 ⟨hne hx, hne (hb (.inl hy))⟩⟩
    · exact ⟨⟨_, (hs hx).1, .inl (hs hx).2⟩, not_or.2 ⟨hne (hb (.inr hx)), hne hy⟩⟩
    · exact ⟨⟨_, (hs hy).1, .inr (hs hy).2⟩, not_or.2 ⟨hne hx, hne (hb (.inr hy))⟩⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S} {ι : Type*}
  {ε : ι → Circle × Circle → S}

/-- **A handle near the wedge**: it is a positive embedding of a thickened wedge, off a given closed
set. -/
theorem IsHandleSystem.exists_thickWedge [T2Space S] (h : IsHandleSystem o ε) (i : ι) {C : Set S}
    (hC : IsClosed C) (hd : ∀ p ∈ wedge, ε i p ∉ C) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, InjOn (ε i) (thickWedge δ) ∧ ∀ p ∈ thickWedge δ,
      IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ (ε i) p ∧
      (Surface.circleOrientation.prod Surface.circleOrientation).PreservesAt o (ε i) p ∧
      ε i p ∉ C := by
  have h1 : ∀ᶠ p in 𝓝ˢ wedge, IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ (ε i) p ∧
      (Surface.circleOrientation.prod Surface.circleOrientation).PreservesAt o (ε i) p ∧
      ε i p ∉ C := by
    refine eventually_nhdsSet_iff_forall.2 fun p hp => ?_
    have hdp := h.isLocalDiffeomorphAt i p hp
    obtain ⟨Φ, hΦ, hΦe⟩ := id hdp
    exact ((Φ.open_source.eventually_mem hΦ).mono fun q hq => ⟨Φ, hq, hΦe⟩).and
      (((h.preservesAt i p hp).eventually (hdp.contMDiffAt.of_le (by simp))).and
        (hdp.contMDiffAt.continuousAt.preimage_mem_nhds (hC.isOpen_compl.mem_nhds (hd p hp))))
  obtain ⟨O, hO, hOi⟩ := InjOn.exists_mem_nhdsSet (h.injOn i) isCompact_wedge
    (fun p hp => (h.isLocalDiffeomorphAt i p hp).contMDiffAt.continuousAt) fun p hp => by
      obtain ⟨Φ, hΦ, hΦe⟩ := id (h.isLocalDiffeomorphAt i p hp)
      exact ⟨Φ.source, Φ.open_source.mem_nhds hΦ, fun a ha b hb he =>
        Φ.injOn ha hb ((hΦe ha).symm.trans (he.trans (hΦe hb)))⟩
  obtain ⟨δ, hδ, hs⟩ := exists_thickWedge_subset (inter_mem hO h1)
  exact ⟨δ, hδ, hOi.mono fun p hp => (hs hp).1, fun p hp => (hs hp).2⟩

/-- **The two circles of a handle do not disconnect** an open connected set about them. -/
theorem IsHandleSystem.isPreconnected_diff [T2Space S] (h : IsHandleSystem o ε) (i : ι) {A : Set S}
    (hA : IsOpen A) (hAc : IsPreconnected A) (hi : ε i '' wedge ⊆ A) :
    IsPreconnected (A \ ε i '' wedge) := by
  obtain ⟨δ, hδ, hinj, hε⟩ := h.exists_thickWedge i hA.isClosed_compl fun p hp hpA =>
    hpA (hi ⟨p, hp, rfl⟩)
  have hw : wedge ⊆ thickWedge δ := wedge_subset_thickWedge hδ.1
  have hcont : ContinuousOn (ε i) (thickWedge δ) := fun p hp =>
    (hε p hp).1.contMDiffAt.continuousAt.continuousWithinAt
  have hK : IsClosed (ε i '' wedge) := (isCompact_wedge.image_of_continuousOn
    (hcont.mono hw)).isClosed
  have hU : IsOpen (ε i '' thickWedge δ) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨Φ, hΦ, hΦe⟩ := id (hε p hp).1
    have h1 : Φ '' (Φ.source ∩ thickWedge δ) ∈ 𝓝 (Φ p) :=
      Φ.toOpenPartialHomeomorph.image_mem_nhds hΦ
        ((Φ.open_source.inter (isOpen_thickWedge δ)).mem_nhds ⟨hΦ, hp⟩)
    rw [← hΦe hΦ] at h1
    refine mem_of_superset h1 ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, hq.2, hΦe hq.1⟩
  refine isPreconnected_diff_of_inter hAc hU hK (image_mono hw) ?_
  have h1 : (A ∩ ε i '' thickWedge δ) \ ε i '' wedge = ε i '' (thickWedge δ \ wedge) := by
    rw [hinj.image_sdiff_subset hw, inter_eq_right.2]
    rintro _ ⟨p, hp, rfl⟩
    exact not_not.1 (hε p hp).2.2
  rw [h1]
  exact (isPreconnected_thickWedge_diff hδ.1 hδ.2).image _ (hcont.mono sdiff_subset)

end HandleCalculus.Gompf
