/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Track
import Canon.Lemmas.Surface.PointPush.CentreTrivial
import Canon.Lemmas.Surface.TorusType

/-!
# Isotopies of closed surfaces with given tracks

A bijection of a closed oriented surface without spheres that moves all paths to their images along
tracks is isotopic to the identity, and in the isotopy the points move along these tracks.

Route: Baer's theorem on every component; then the track of one point is right up to a central
loop, which is trivial unless the component is a torus, and turns of the torus undo it.

## Main results

* `FurtherTheorems.GraphHQFT.exists_isotopy_of_isTrack`
-/

open Function
open Path.Homotopic.Quotient (mk mk_surjective trans_assoc symm_trans trans_symm refl_trans)
open scoped unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {C : Type*} [TopologicalSpace C] {h : C(C, C)}
  {δ ε : ∀ q, Path.Homotopic.Quotient q (h q)}

/-- The tracks of the points in a homotopy from the identity are tracks of its end. -/
theorem isTrack_trackPath (H : (ContinuousMap.id C).Homotopy h) :
    IsTrack h fun q => mk (trackPath H q) :=
  fun _ _ p => Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H p)

/-- Tracks of a map that agree at one point agree at every point joined to it. -/
theorem IsTrack.eq_of_joined (hδ : IsTrack h δ) (hε : IsTrack h ε) {a b : C} (hab : Joined a b)
    (ha : δ a = ε a) : δ b = ε b := by
  obtain ⟨p⟩ := hab
  have h1 : (mk p).trans (δ b) = (mk p).trans (ε b) := by rw [hδ p, hε p, ha]
  have h2 := congrArg (Path.Homotopic.Quotient.trans (mk p).symm) h1
  simpa only [← trans_assoc, symm_trans, refl_trans] using h2

/-- The quotient of two tracks at a point commutes with all loops. -/
theorem IsTrack.mem_center (hδ : IsTrack h δ) (hε : IsTrack h ε) (a : C) :
    FundamentalGroup.fromPath ((δ a).trans (ε a).symm) ∈
      Subgroup.center (FundamentalGroup C a) := by
  refine Subgroup.mem_center_iff.2 fun c => ?_
  obtain ⟨p, rfl⟩ := mk_surjective c
  have h1 : ((δ a).trans (ε a).symm).trans (mk p) = (mk p).trans ((δ a).trans (ε a).symm) := by
    have h2 : mk p = ((mk p).trans (ε a)).trans (ε a).symm := by simp
    rw [← trans_assoc (mk p), hδ p]
    nth_rw 1 [h2]
    rw [hε p]
    simp only [trans_assoc]
    rw [← trans_assoc (ε a).symm, symm_trans, refl_trans]
  exact h1

/-- A homeomorphism of a closed surface of positive genus with tracks is the end of an isotopy from
the identity. -/
private theorem exists_isotopy_of_isOfType {g : ℕ} (hC : Surface.IsOfType C g 0 0) (hg : 1 ≤ g)
    (hb : Bijective h) (hδ : IsTrack h δ) :
    ∃ H : (ContinuousMap.id C).Homotopy h, ∀ t, Bijective fun q => H (t, q) := by
  obtain ⟨e⟩ := hC.nonempty_homeomorph_closedModel
  have := e.symm.compactSpace
  have := e.symm.t2Space
  have := hC.pathConnectedSpace
  obtain ⟨x⟩ : Nonempty C := inferInstance
  obtain ⟨d, hd⟩ := mk_surjective (δ x)
  let f : C ≃ₜ C := Continuous.homeoOfEquivCompactToT2 (f := .ofBijective h hb) h.continuous
  have key : Homeomorph.IsotopicThrough ⊤ f 1 := by
    refine hC.isotopicThrough_one_of_conj hg f (x := x) d.symm 1 fun a => ?_
    obtain ⟨p, rfl⟩ := mk_surjective a
    have h1 : (mk d.symm.symm).trans ((mk (p.map h.continuous)).trans (mk d.symm)) = mk p := by
      rw [← trans_assoc, Path.symm_symm, hd, ← hδ p, trans_assoc, ← hd,
        Path.Homotopic.Quotient.mk_symm, trans_symm, Path.Homotopic.Quotient.trans_refl]
    rw [map_one, MulAut.one_apply]
    exact (FundamentalGroup.fundamentalGroupMulEquivOfPath_apply _ _).trans h1
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 key
  refine ⟨⟨F.comp ⟨fun p => (σ p.1, p.2), by fun_prop⟩, fun y => ?_, fun y => ?_⟩, fun t => ?_⟩
  · simp [h1]
  · simpa using! h0 y
  · obtain ⟨k, -, hk⟩ := hF (σ t)
    convert! k.bijective using 1
    exact funext fun y => (hk y).symm

/-- In a space homeomorphic to a topological group every loop is the track of its end in a homotopy
of the identity to itself through bijections. -/
private theorem exists_turns {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (e : C ≃ₜ G) {x : C} (r : Path x x) :
    ∃ R : (ContinuousMap.id C).Homotopy (.id C), (∀ t, Bijective fun q => R (t, q)) ∧
      trackPath R x = r := by
  refine ⟨⟨⟨fun p => e.symm (e p.2 * ((e x)⁻¹ * e (r p.1))), by fun_prop⟩, fun y => ?_,
    fun y => ?_⟩, fun t => ?_, ?_⟩
  · simp
  · simp
  · exact e.symm.bijective.comp
      ((Group.mulRight_bijective ((e x)⁻¹ * e (r t))).comp e.bijective)
  · ext t
    change e.symm (e x * ((e x)⁻¹ * e (r t))) = r t
    simp

/-- A homeomorphism of a closed surface of positive genus with tracks is the end of an isotopy from
the identity along them. -/
private theorem exists_isotopy_of_isTrack_of_isOfType {g : ℕ} (hC : Surface.IsOfType C g 0 0)
    (hg : 1 ≤ g) (hb : Bijective h) (hδ : IsTrack h δ) :
    ∃ H : (ContinuousMap.id C).Homotopy h, (∀ t, Bijective fun q => H (t, q)) ∧
      ∀ q, mk (trackPath H q) = δ q := by
  obtain ⟨H, hH⟩ := exists_isotopy_of_isOfType hC hg hb hδ
  have := hC.pathConnectedSpace
  obtain ⟨x⟩ : Nonempty C := inferInstance
  obtain ⟨r, hr⟩ := mk_surjective ((δ x).trans (mk (trackPath H x)).symm)
  have hδr : (mk r).trans (mk (trackPath H x)) = δ x := by
    rw [hr, trans_assoc, symm_trans, Path.Homotopic.Quotient.trans_refl]
  obtain ⟨R, hR, hRx⟩ : ∃ R : (ContinuousMap.id C).Homotopy (.id C),
      (∀ t, Bijective fun q => R (t, q)) ∧ mk (trackPath R x) = mk r := by
    obtain rfl | hg := hg.eq_or_lt
    · obtain ⟨e₁⟩ := hC.nonempty_homeomorph_closedModel
      obtain ⟨e₂⟩ := Surface.isOfType_torus.nonempty_homeomorph_closedModel
      obtain ⟨R, hR, hRx⟩ := exists_turns (e₁.trans e₂.symm) r
      exact ⟨R, hR, congrArg mk hRx⟩
    · have h1 := hδ.mem_center (isTrack_trackPath H) x
      rw [hC.center_fundamentalGroup_eq_bot (by omega), Subgroup.mem_bot, ← hr] at h1
      exact ⟨.refl _, fun t => bijective_id, h1.symm⟩
  refine ⟨R.trans H, fun t => ?_, fun q => (isTrack_trackPath _).eq_of_joined hδ
    (PathConnectedSpace.joined x q) ?_⟩
  · simp only [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    exacts [hR ⟨2 * t, by linarith [t.2.1], by linarith⟩,
      hH ⟨2 * t - 1, by linarith, by linarith [t.2.2]⟩]
  · rw [← hδr, ← hRx]
    refine congrArg mk (Path.ext (funext fun t => ?_))
    exact (R.trans_apply H (t, x)).trans (Path.trans_apply (trackPath R x) (trackPath H x) t).symm

section Component

variable {S : Type*} [TopologicalSpace S] {D : Set S}

/-- A nonempty open and closed set is a retract. -/
private theorem exists_retraction (hD : IsClopen D) (hne : D.Nonempty) :
    ∃ r : C(S, D), ∀ c : D, r c = c := by
  classical
  obtain ⟨x, hx⟩ := hne
  have hf : Continuous fun y => if y ∈ D then y else x :=
    continuous_id.if (fun y hy => by simp [hD.frontier_eq] at hy) continuous_const
  have hm : ∀ y, (if y ∈ D then y else x) ∈ D := fun y => by split_ifs with h; exacts [h, hx]
  exact ⟨⟨fun y => ⟨_, hm y⟩, hf.subtype_mk hm⟩, fun c => Subtype.ext (if_pos c.2)⟩

/-- The class of a path in a retract between points of it, from that of a path of the space. -/
private def retract (r : C(S, D)) (hr : ∀ c : D, r c = c) {a b : D}
    (P : Path.Homotopic.Quotient (a : S) b) : Path.Homotopic.Quotient a b :=
  (P.map r).cast (hr a).symm (hr b).symm

variable {r : C(S, D)} {hr : ∀ c : D, r c = c} {a b c : D}

private theorem retract_trans (P : Path.Homotopic.Quotient (a : S) b)
    (Q : Path.Homotopic.Quotient (b : S) c) :
    retract r hr (P.trans Q) = (retract r hr P).trans (retract r hr Q) := by
  obtain ⟨p, rfl⟩ := mk_surjective P
  obtain ⟨q, rfl⟩ := mk_surjective Q
  refine congrArg mk (Path.ext (funext fun t => ?_))
  change r (p.trans q t) = ((p.map r.continuous).cast (hr a).symm (hr b).symm).trans
    ((q.map r.continuous).cast (hr b).symm (hr c).symm) t
  simp only [Path.trans_apply]
  split_ifs <;> rfl

private theorem retract_mk (p : Path (a : S) b) (q : Path a b) (hpq : ∀ t, r (p t) = q t) :
    retract r hr (mk p) = mk q :=
  congrArg mk (Path.ext (funext hpq))

/-- Isotopies with given tracks on an open and closed set that is a closed surface. -/
private theorem exists_isotopy_of_isClopen {g : ℕ} (hD : IsClopen D) (hg : 1 ≤ g)
    (hC : Surface.IsOfType D g 0 0) {h : C(S, S)} (hb : Bijective h) (hh : ∀ y, h y ∈ D ↔ y ∈ D)
    {δ : ∀ q, Path.Homotopic.Quotient q (h q)} (hδ : IsTrack h δ) :
    ∃ F : C(I × S, S), (∀ y ∈ D, F (0, y) = y) ∧ (∀ y ∈ D, F (1, y) = h y) ∧
      (∀ t, Set.BijOn (fun y => F (t, y)) D D) ∧
      ∀ y ∈ D, ∀ p : Path y (h y), (∀ t, p t = F (t, y)) → mk p = δ y := by
  have := hC.pathConnectedSpace
  obtain ⟨x⟩ : Nonempty D := inferInstance
  obtain ⟨r, hr⟩ := exists_retraction hD ⟨x, x.2⟩
  have hm : Set.MapsTo h D D := fun y hy => (hh y).2 hy
  let h' : C(D, D) := ⟨hm.restrict, h.continuous.restrict hm⟩
  have hb' : Bijective h' :=
    ⟨hm.restrict_inj.2 hb.1.injOn, fun y => by
      obtain ⟨z, hz⟩ := hb.2 y
      exact ⟨⟨z, (hh z).1 (hz ▸ y.2)⟩, Subtype.ext hz⟩⟩
  obtain ⟨H, hH, hHδ⟩ := exists_isotopy_of_isTrack_of_isOfType hC hg hb'
    (δ := fun q => retract r hr (b := h' q) (δ q)) fun a b p => by
      have h1 := retract_trans (r := r) (hr := hr) (c := h' b) (mk (p.map continuous_subtype_val))
        (δ b)
      have h2 := retract_trans (r := r) (hr := hr) (b := h' a) (c := h' b) (δ a)
        (mk ((p.map continuous_subtype_val).map h.continuous))
      have h3 := retract_mk (hr := hr) (a := h' a) (b := h' b)
        ((p.map continuous_subtype_val).map h.continuous) (p.map h'.continuous)
        fun t => hr (h' (p t))
      rw [retract_mk _ p fun t => hr _] at h1
      exact h1.symm.trans ((congrArg _ (hδ _)).trans (h2.trans (congrArg _ h3)))
  refine ⟨⟨fun p => H (p.1, r p.2), by fun_prop⟩, fun y hy => ?_, fun y hy => ?_, fun t => ?_,
    fun y hy p hp => ?_⟩
  · simp [hr ⟨y, hy⟩]
  · simp [hr ⟨y, hy⟩, h']
  · refine ⟨fun y _ => (H (t, r y)).2, fun y hy z hz hyz => ?_, fun y hy => ?_⟩
    · simpa [hr ⟨y, hy⟩, hr ⟨z, hz⟩] using (hH t).1 (Subtype.ext hyz)
    · obtain ⟨z, hz⟩ := (hH t).2 ⟨y, hy⟩
      exact ⟨z, z.2, by simpa [hr z] using congrArg Subtype.val hz⟩
  · obtain ⟨d, hd⟩ := mk_surjective (δ y)
    have hdD : ∀ t, d t ∈ D := fun t => (isPreconnected_range d.continuous).subset_isClopen hD
      ⟨d 0, ⟨0, rfl⟩, by simpa using hy⟩ ⟨t, rfl⟩
    let d' : Path (⟨y, hy⟩ : D) (h' ⟨y, hy⟩) :=
      ⟨⟨fun t => ⟨d t, hdD t⟩, by fun_prop⟩, Subtype.ext d.source, Subtype.ext d.target⟩
    have h1 : mk (trackPath H ⟨y, hy⟩) = mk d' := by
      rw [hHδ, ← hd]
      exact retract_mk (a := ⟨y, hy⟩) (b := h' ⟨y, hy⟩) d d' fun t => hr (d' t)
    have h2 : p = (trackPath H ⟨y, hy⟩).map continuous_subtype_val := by
      ext t
      exact (hp t).trans (congrArg (fun z => (H (t, z) : S)) (hr ⟨y, hy⟩))
    rw [h2, ← hd]
    exact congrArg (fun c => c.map ⟨Subtype.val, continuous_subtype_val⟩) h1

end Component

/-- **A bijection with tracks of a closed oriented surface without spheres** is the end of an
isotopy from the identity in which the points move along these tracks. -/
theorem exists_isotopy_of_isTrack {S : Type*} [TopologicalSpace S] [LocallyConnectedSpace S]
    (hS : ∀ q : S, ∃ g, 1 ≤ g ∧ Surface.IsOfType (connectedComponent q) g 0 0)
    {h : C(S, S)} (hb : Bijective h) {δ : ∀ q, Path.Homotopic.Quotient q (h q)} (hδ : IsTrack h δ) :
    ∃ H : (ContinuousMap.id S).Homotopy h, (∀ t, Bijective fun q => H (t, q)) ∧
      ∀ q, mk (trackPath H q) = δ q := by
  have hc : ∀ y, connectedComponent (h y) = connectedComponent y := fun y => by
    obtain ⟨d, -⟩ := mk_surjective (δ y)
    exact (connectedComponent_eq (pathComponent_subset_component y ⟨d⟩)).symm
  have hm : ∀ q y : S, y ∈ connectedComponent q ↔ connectedComponent y = connectedComponent q :=
    fun q y => ⟨fun hy => (connectedComponent_eq hy).symm, fun hy => hy ▸ mem_connectedComponent⟩
  have key : ∀ D : Set S, (∃ q, connectedComponent q = D) → ∃ F : C(I × S, S),
      (∀ y ∈ D, F (0, y) = y) ∧ (∀ y ∈ D, F (1, y) = h y) ∧
      (∀ t, Set.BijOn (fun y => F (t, y)) D D) ∧
      ∀ y ∈ D, ∀ p : Path y (h y), (∀ t, p t = F (t, y)) → mk p = δ y := by
    rintro - ⟨q, rfl⟩
    obtain ⟨g, hg, hC⟩ := hS q
    exact exists_isotopy_of_isClopen ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩ hg hC
      hb (fun y => by rw [hm, hc, ← hm]) hδ
  have : Nonempty C(I × S, S) := ⟨.snd⟩
  choose! F h0 h1 hF hFδ using key
  have hmem : ∀ t y, F (connectedComponent y) (t, y) ∈ connectedComponent y := fun t y =>
    (hF _ ⟨y, rfl⟩ t).mapsTo mem_connectedComponent
  refine ⟨⟨⟨fun p => F (connectedComponent p.2) p, ?_⟩, fun y => h0 _ ⟨y, rfl⟩ y
    mem_connectedComponent, fun y => h1 _ ⟨y, rfl⟩ y mem_connectedComponent⟩, fun t => ⟨?_, ?_⟩,
    fun y => hFδ _ ⟨y, rfl⟩ y mem_connectedComponent _ fun _ => rfl⟩
  · refine continuous_iff_continuousAt.2 fun p => ?_
    refine (F (connectedComponent p.2)).continuous.continuousAt.congr ?_
    filter_upwards [(isOpen_connectedComponent.preimage continuous_snd).mem_nhds
      (mem_connectedComponent (x := p.2))] with z hz
    rw [(hm _ _).1 hz]
  · intro y z hyz
    have hyz' : F (connectedComponent y) (t, y) = F (connectedComponent z) (t, z) := hyz
    have hcyz : connectedComponent y = connectedComponent z := by
      rw [← (hm _ _).1 (hmem t y), hyz', (hm _ _).1 (hmem t z)]
    rw [← hcyz] at hyz'
    exact (hF _ ⟨y, rfl⟩ t).injOn mem_connectedComponent ((hm _ _).2 hcyz.symm) hyz'
  · intro y
    obtain ⟨z, hz, hzy⟩ := (hF _ ⟨y, rfl⟩ t).surjOn (mem_connectedComponent (x := y))
    refine ⟨z, ?_⟩
    rw [← hzy, ← (hm _ _).1 hz]
    rfl

end FurtherTheorems.GraphHQFT

end
