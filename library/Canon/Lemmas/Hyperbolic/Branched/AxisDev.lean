/-
The developing map and the meridian near an axis of the completion.
-/
import Canon.Lemmas.Hyperbolic.Branched.AxisBall
import Canon.Lemmas.Hyperbolic.Branched.Deck
import Canon.Lemmas.Hyperbolic.InfiniteCone.Folding

/-!
# Developing map and meridian near an axis

In a ball about a point over the singular set the developing map is the folding map followed by an
isometry, and the deck transformation of the meridian is the rotation through the cone angle.

## Main results

* `Hyperbolic.Branched.IsAxisBall.deckIsometry_eq`.
* `Hyperbolic.Branched.IsAxisBall.exists_extend_eq`.
-/

open Set Metric Filter Topology
open UniformSpace (Completion)

noncomputable section

namespace Hyperbolic.Branched

open InfiniteCone LiftedSpace

variable {E Y : Type*} [TopologicalSpace E] [MetricSpace Y] {Sing : Set Y} {y : Y}
  {C : AxisChart Y Sing y} {π : E → Y} {s : InfiniteCone → E}

/-- A sheet followed by a map over the identity is a sheet. -/
theorem IsAxisSheet.map (hs : IsAxisSheet C π s) {m : E → E} (hm : Continuous m)
    (hπm : ∀ e, π (m e) = π e) : IsAxisSheet C π (m ∘ s) where
  continuousOn := hm.comp_continuousOn hs.continuousOn
  proj_eq p hp := (hπm _).trans (hs.proj_eq p hp)

/-- A map over the identity that turns one point of a sheet by a multiple of the angle turns all
of them. -/
theorem IsAxisSheet.eqOn_shift (h : IsLiftCover π) (hrange : range π = Singᶜ)
    (hs : IsAxisSheet C π s) {m : E → E} (hm : Continuous m) (hπm : ∀ e, π (m e) = π e)
    {k : ℤ} {v₀ : InfiniteCone} (hv₀ : v₀ ∈ punctured C.radius)
    (h₀ : m (s v₀) = s (shift (k * C.angle) v₀)) :
    EqOn (m ∘ s) (fun p => s (shift (k * C.angle) p)) (punctured C.radius) :=
  (hs.map hm hπm).eqOn h hrange (hs.comp_shift k) hv₀ h₀

/-- A developing map on a sheet is the folding map followed by one isometry. -/
theorem IsAxisSheet.exists_dev_eq (hs : IsAxisSheet C π s)
    {dev : E → UpperHalfSpace}
    (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, dist (dev q) (dev q') = dist (π q) (π q')) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      ∀ p ∈ punctured C.radius, dev (s p) = g (toHalfSpace p) := by
  set U := punctured C.radius
  let P : (UpperHalfSpace ≃ᵢ UpperHalfSpace) → Set InfiniteCone :=
    fun g => {p | p ∈ U ∧ ∀ᶠ q in 𝓝 p, dev (s q) = g (toHalfSpace q)}
  have hPo : ∀ g, IsOpen (P g) := fun g => isOpen_iff_mem_nhds.2 fun p hp => by
    filter_upwards [(isOpen_punctured _).mem_nhds hp.1, hp.2.eventually_nhds] with q h1 h2
    exact ⟨h1, h2⟩
  have huniq : ∀ {g g'}, (P g ∩ P g').Nonempty → g = g' := fun {g g'} ⟨p, hp, hp'⟩ => by
    obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hp.2 hp'.2)
    refine UpperHalfSpace.isometryEquiv_eq_of_eqOn isOpen_ball
      ⟨_, mem_ball_self hη (x := toHalfSpace p)⟩ fun u hu => ?_
    obtain ⟨q, hq, rfl⟩ := (image_toHalfSpace_ball p η).symm.subset hu
    exact (hsub hq).1.symm.trans (hsub hq).2
  have hex : ∀ p ∈ U, ∃ g, p ∈ P g := fun p hp => by
    obtain ⟨W, hW, hd⟩ := hdev (s p)
    obtain ⟨η₁, hη₁, hsub, hiso⟩ := C.exists_ball_dist_fold hp
    obtain ⟨η₂, hη₂, hW'⟩ := Metric.mem_nhds_iff.1
      ((hs.continuousOn.continuousAt ((isOpen_punctured _).mem_nhds hp)).preimage_mem_nhds hW)
    set η := min (min η₁ η₂) p.rad
    have hη : 0 < η := lt_min (lt_min hη₁ hη₂) hp.2
    have hb₁ : ball p η ⊆ ball p η₁ := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
    have hb₂ : ball p η ⊆ ball p η₂ := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
    have hdd : ∀ a ∈ ball p η, ∀ b ∈ ball p η,
        dist (dev (s a)) (dev (s b)) = dist (toHalfSpace a) (toHalfSpace b) := fun a ha b hb => by
      rw [hd _ (hW' (hb₂ ha)) _ (hW' (hb₂ hb)), hs.proj_eq _ (hsub (hb₁ ha)),
        hs.proj_eq _ (hsub (hb₁ hb)), hiso _ (hb₁ ha) _ (hb₁ hb),
        dist_toHalfSpace_of_mem_ball (min_le_right _ _) ha hb]
    have hne : Nonempty InfiniteCone := ⟨p⟩
    choose! w hw hwu using fun (u : UpperHalfSpace) (hu : u ∈ ball (toHalfSpace p) η) =>
      (image_toHalfSpace_ball p η).symm.subset hu
    obtain ⟨g, hg⟩ := UpperHalfSpace.exists_isometryEquiv_eqOn isOpen_ball
      ⟨_, mem_ball_self hη (x := toHalfSpace p)⟩ (φ := fun u => dev (s (w u)))
      fun a ha b hb => by rw [hdd _ (hw a ha) _ (hw b hb), hwu a ha, hwu b hb]
    refine ⟨g, hp, ?_⟩
    filter_upwards [ball_mem_nhds p hη] with q hq
    have hu : toHalfSpace q ∈ ball (toHalfSpace p) η := (dist_toHalfSpace_le q p).trans_lt hq
    rw [← hg _ hu]
    refine dist_eq_zero.1 ?_
    rw [hdd q hq _ (hw _ hu), hwu _ hu, dist_self]
  rcases U.eq_empty_or_nonempty with hU | ⟨p₀, hp₀⟩
  · exact ⟨1, fun p hp => absurd hp (hU ▸ notMem_empty p)⟩
  obtain ⟨g₀, hg₀⟩ := hex p₀ hp₀
  set V := ⋃ g ∈ {g | g ≠ g₀}, P g
  have key : U ⊆ P g₀ := (isPreconnected_punctured C.radius_pos).subset_left_of_subset_union
    (hPo g₀) (isOpen_biUnion fun g _ => hPo g : IsOpen V)
    (disjoint_left.2 fun p hp hpV => by
      obtain ⟨g, hg, hpg⟩ := mem_iUnion₂.1 hpV
      exact hg (huniq ⟨p, hp, hpg⟩).symm)
    (fun p hp => by
      obtain ⟨g, hg⟩ := hex p hp
      rcases eq_or_ne g g₀ with rfl | hne
      · exact Or.inl hg
      · exact Or.inr (mem_iUnion₂.2 ⟨g, hne, hg⟩))
    ⟨p₀, hp₀, hg₀⟩
  exact ⟨g₀, fun p hp => (key hp).2.self_of_nhds⟩

variable [CompleteSpace Y] {h : IsLiftCover π} {x : Completion (LiftedSpace h)}
  {Φ : InfiniteCone → Completion (LiftedSpace h)}

namespace IsAxisBall

/-- A map that is Lipschitz on the completion and agrees on the punctured ball with a Lipschitz map
of the cone agrees with it on the axis too. -/
theorem eqOn_ball (hb : IsAxisBall C x Φ s) {Z : Type*} [MetricSpace Z]
    {F : Completion (LiftedSpace h) → Z} {G : InfiniteCone → Z}
    (hF : ∀ a b, dist (F a) (F b) ≤ dist a b) (hG : ∀ a b, dist (G a) (G b) ≤ dist a b)
    (heq : ∀ p ∈ punctured (C.radius / 8), F (Φ p) = G p) {p : InfiniteCone}
    (hp : p ∈ ball (axisPt 0) (C.radius / 8)) : F (Φ p) = G p := by
  refine eq_of_forall_dist_le fun δ hδ => ?_
  obtain ⟨q, hq, hpq⟩ := Metric.mem_closure_iff.1 (mem_closure_punctured hp) (δ / 2) (half_pos hδ)
  have h1 := hF (Φ p) (Φ q)
  rw [hb.dist_eq p hp q hq.1, heq q hq] at h1
  linarith [dist_triangle (F (Φ p)) (G q) (G p), hG q p, dist_comm p q]

/-- **The meridian near the axis.** The deck transformation of the meridian is the rotation through
the cone angle. -/
theorem deckIsometry_eq (hb : IsAxisBall C x Φ s) (hrange : range π = Singᶜ) (γ : E ≃ₜ E)
    (hγ : ∀ e, π (γ e) = π e) {k : ℤ} {v₀ : InfiniteCone} (hv₀ : v₀ ∈ punctured C.radius)
    (h₀ : γ (s v₀) = s (shift (k * C.angle) v₀)) {p : InfiniteCone}
    (hp : p ∈ ball (axisPt 0) (C.radius / 8)) :
    deckIsometry γ hγ (Φ p) = Φ (shift (k * C.angle) p) := by
  have hshift : ∀ q, q ∈ ball (axisPt 0) (C.radius / 8) →
      shift (k * C.angle) q ∈ ball (axisPt 0) (C.radius / 8) := fun q hq => by
    rw [mem_ball, dist_shift_axisPt]
    exact hq
  refine eq_of_forall_dist_le fun δ hδ => ?_
  obtain ⟨q, hq, hpq⟩ := Metric.mem_closure_iff.1 (mem_closure_punctured hp) (δ / 2) (half_pos hδ)
  have hq' : shift (k * C.angle) q ∈ punctured (C.radius / 8) :=
    ⟨hshift q hq.1, hq.2.trans_eq (rad_shift _ q).symm⟩
  have hqq : deckIsometry γ hγ (Φ q) = Φ (shift (k * C.angle) q) := by
    rw [hb.eq_coe q hq, hb.eq_coe _ hq']
    exact (deckIsometry_coe (h := h) γ hγ (s q)).trans
      (congrArg ((↑) : LiftedSpace h → Completion (LiftedSpace h)) (hb.isAxisSheet.eqOn_shift h hrange γ.continuous hγ hv₀ h₀
      ⟨ball_subset_ball (by linarith [C.radius_pos]) hq.1, hq.2⟩))
  refine (dist_triangle _ (deckIsometry γ hγ (Φ q)) _).trans ?_
  rw [IsometryEquiv.dist_eq, hb.dist_eq p hp q hq.1, hqq,
    hb.dist_eq _ hq'.1 _ (hshift p hp), IsometryEquiv.dist_eq]
  linarith [dist_comm p q]

/-- **The developing map near the axis** is the folding map followed by an isometry. -/
theorem exists_extend_eq (hb : IsAxisBall C x Φ s) {dev : E → UpperHalfSpace}
    (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, dist (dev q) (dev q') = dist (π q) (π q')) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ p ∈ ball (axisPt 0) (C.radius / 8),
      extend dev (Φ p) = g (toHalfSpace p) := by
  obtain ⟨g, hg⟩ := hb.isAxisSheet.exists_dev_eq hdev
  refine ⟨g, fun p hp => hb.eqOn_ball (F := extend dev) (G := fun q => g (toHalfSpace q))
    (fun a b => ?_) (fun a b => ?_) (fun q hq => ?_) hp⟩
  · have := ((lipschitz_dev (h := h) hdev).completion_extension).dist_le_mul a b
    rwa [NNReal.coe_one, one_mul] at this
  · rw [g.dist_eq]
    exact dist_toHalfSpace_le a b
  · rw [hb.eq_coe q hq]
    exact (extend_coe (h := h) hdev (s q)).trans (hg q ⟨ball_subset_ball (by linarith [C.radius_pos]) hq.1, hq.2⟩)

end IsAxisBall

end Hyperbolic.Branched
