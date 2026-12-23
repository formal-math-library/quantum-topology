/-
Lifts over a marking region with a wall that has one door or two.
-/
import Canon.Lemmas.GaugeAnalysis.WebDoors.Wall

/-!
# Lifts through doors

A marking constant in time extends through the doors of a wall, by each lift over the passage.
Through one door isomorphisms extend.  For two doors there are two classes of extensions: one goes
round the wall between the doors without sign, the other with a sign, and no isomorphism of the
bundle takes the first to the second.

## Main results

* `GaugeAnalysis.WebDoors.Wall.exists_doorMarking`: markings extend.
* `GaugeAnalysis.WebDoors.Wall.isCompatible_door`: isomorphisms extend through one door.
* `GaugeAnalysis.WebDoors.Wall.exists_twoLifts`: the two lifts over the passage with two doors.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter TopologicalSpace InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open GaugeAnalysis.BifoldConnection GaugeAnalysis.Marking GaugeAnalysis.WebProductCylinder
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)
open FurtherTheorems.DottedFoams

noncomputable section

namespace GaugeAnalysis.WebDoors.Wall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {S U w : Set M} {A : BifoldAtlas 3 I M S} (W : Wall A U)
  {J J' : Set ℝ} {P Q : BifoldBundle (atlas A)} {τ : FrameZeroForm (atlas A)}

/-- **Markings extend** through doors, by each lift over the passage. -/
theorem exists_doorMarking (hw : w ⊆ U) (c : MarkedConnection A W.region w)
    (K : SpinLift (marked c).bundle (W.hall J)) :
    ∃ L : SpinLift (marked c).bundle (W.doorRegion J \ (univ ×ˢ S ∪ univ ×ˢ w)),
      L.IsMarking (W.doorRegion J) (univ ×ˢ w) ∧ (marked c).spin.pieces ⊆ L.pieces ∧
        (∀ p ∈ (marked c).spin.pieces, ∀ q ∈ (marked c).spin.pieces,
          L.lift p q = (marked c).spin.lift p q) ∧ L.IsCompatible K (W.hall J) fun _ _ => 1 := by
  have e := W.doorRegion_diff hw J
  have e0 := W.doorRegion_diff (w := w) hw ∅
  rw [W.doorRegion_empty] at e0
  have h0 : W.hall ∅ ⊆ W.hall J := image_mono fun z hz => ⟨hz.1, Or.inl (hz.2.resolve_right id)⟩
  have e1 : W.hall ∅ = (atlas A).chart W.tube.index '' {z ∈ W.tube.dom | z 1 ≠ W.point 0} := by
    simp [hall, passage]
  refine exists_gluedMarking (marked c).isMarking K (isCompatible_mono ?_ (isCompatible_sides W.tube
    (isBundleIso_refl _) isOpen_empty W.convex_tube 1 (W.point 0) (empty_disjoint _) ?_ ?_
      (isCompatible_empty _ _ _))) (fun q hq => Or.inl hq.2) ?_
    fun m hm => ⟨trivial, Or.inl (hw hm.1.2)⟩
  · rw [empty_union, ← e1, e0]
    rintro m ⟨h | h, h'⟩
    exacts [absurd h' (disjoint_left.1 (W.disjoint_hall w J) h), h]
  · rw [empty_union, ← e1, e0]
    exact subset_union_right
  · rw [empty_union, ← e1]
    exact h0
  · rw [e, e0, union_assoc]
    exact congrArg _ (union_eq_right.2 h0).symm

/-- **Isomorphisms extend** through one door. -/
theorem isCompatible_door (hw : w ⊆ U) (hU : IsOpen (U \ (S ∪ w))) (hJ : IsDoor J)
    (hτ : P.IsBundleIso Q τ) {L : SpinLift P (W.doorRegion J \ (univ ×ˢ S ∪ univ ×ˢ w))}
    {L' : SpinLift Q (W.doorRegion J \ (univ ×ˢ S ∪ univ ×ˢ w))}
    (h : L.IsCompatible L' (univ ×ˢ (U \ (S ∪ w))) τ) :
    L.IsCompatible L' (W.doorRegion J \ (univ ×ˢ S ∪ univ ×ˢ w)) τ := by
  have e := W.doorRegion_diff hw J
  obtain ⟨z, hz, hs⟩ := W.starConvex_passage hJ
  have ho := W.isOpen_passage hJ.1
  have hp : W.passage J ⊆ W.tube.dom := sep_subset _ _
  have : SimplyConnectedSpace (W.hall J) := simplyConnectedSpace_image W.tube ho hp hs hz
  have : LocallyPathConnectedSpace (W.hall J) := locallyPathConnectedSpace_image W.tube ho hp
  have h1 := isCompatible_union_of_simplyConnected (T₂ := W.hall J) hτ (isOpen_univ.prod hU)
    (isOpen_image W.tube ho hp) e.superset e.superset (by
      rw [(W.disjoint_hall w J).inter_eq]
      exact isPreconnected_empty) h
  rwa [← e] at h1

variable (P) in
/-- **Two lifts** over the passage of two doors, which no isomorphism of the bundle takes into each
other. -/
theorem exists_twoLifts (hJ : IsDoor J) (hJ' : IsDoor J') (h : Disjoint J J') :
    ∃ K K' : SpinLift P (W.hall (J ∪ J')), ∀ τ, P.IsBundleIso P τ →
      ¬ K.IsCompatible K' (W.hall (J ∪ J')) τ := by
  have hp : W.passage (J ∪ J') ⊆ W.tube.dom := sep_subset _ _
  have hV : ∀ b, IsOpen (W.arcs J J' b) ∧ W.arcs J J' b ⊆ W.tube.dom := fun b =>
    ⟨W.isOpen_arcs hJ hJ' b, ((W.twoDoors hJ hJ' h).slit_subset b).trans hp⟩
  let f : Coord 4 → ℝ := fun z => (z 1 - W.point 0) / |z 1 - W.point 0|
  have hf : ∀ z ∈ W.arcs J J' true ∩ W.arcs J J' false, z 1 - W.point 0 ≠ 0 := fun z hz => by
    rw [W.inter_arcs h] at hz
    exact sub_ne_zero.2 hz.2.2
  have hfc : Continuous fun z : Coord 4 => z 1 - W.point 0 :=
    (PiLp.continuous_apply 2 _ 1).sub continuous_const
  let L := signLift W.tube P (V := fun _ => W.tube.dom) (f := fun _ => 1)
    (fun _ => ⟨W.tube.isOpen_dom, subset_rfl⟩) (fun _ _ => Or.inl rfl) continuousOn_const
    (congrArg _ (union_self _))
  let K' := signLift W.tube P (f := f) (R := W.hall (J ∪ J')) hV (fun z hz => by
    rcases lt_or_gt_of_ne (hf z hz) with h | h
    · exact Or.inr (by rw [show f z = _ / |_| from rfl, abs_of_neg h, div_neg, div_self h.ne])
    · exact Or.inl (by rw [show f z = _ / |_| from rfl, abs_of_pos h, div_self h.ne']))
    (hfc.continuousOn.div hfc.abs.continuousOn fun z hz => abs_ne_zero.2 (hf z hz))
    (by rw [W.union_arcs]; rfl)
  obtain ⟨K, -, -, hK⟩ := exists_innerLift L (isOpen_image W.tube
    (W.isOpen_passage (hJ.1.union hJ'.1)) hp) (image_mono hp)
  refine ⟨K, K', fun τ hτ hK' => ?_⟩
  -- the lift in one piece is isomorphic to itself along each isomorphism of the bundle
  have h1 := isCompatible_union_convex W.tube hτ isOpen_empty W.tube.isOpen_dom subset_rfl
    W.convex_tube (empty_disjoint _) (empty_union _).subset (empty_union _).subset
    (isCompatible_empty L L τ)
  rw [empty_union] at h1
  have h2 := isCompatible_trans hτ subset_rfl (isCompatible_trans (isBundleIso_refl P)
    (image_mono hp) (isCompatible_mono (image_mono hp) (isCompatible_symm hτ h1)) hK) hK'
  -- so the sign would not matter
  obtain ⟨t, ht⟩ := hJ'.2.2
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 W.patch.isOpen_dom _ W.point_mem
  have hm : ∀ s : ℝ, |s| < ε → s ≠ 0 →
      joinTime t (W.point + s • EuclideanSpace.single 0 1) ∈ W.arcs J J' true ∩ W.arcs J J' false ∧
        f (joinTime t (W.point + s • EuclideanSpace.single 0 1)) = s / |s| := fun s hs h0 => by
    have e : joinTime t (W.point + s • EuclideanSpace.single 0 1) 1 - W.point 0 = s := by
      rw [show joinTime t (W.point + s • EuclideanSpace.single 0 1) 1 =
        W.point 0 + s * EuclideanSpace.single (0 : Fin 3) (1 : ℝ) 0 from rfl]
      simp
    refine ⟨?_, by rw [show f _ = _ / |_| from rfl, e]⟩
    rw [W.inter_arcs h]
    refine ⟨hb ?_, ht, sub_ne_zero.1 (e.trans_ne h0)⟩
    rw [spaceProj_joinTime, mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
    simpa using hs
  obtain ⟨hx, hfx⟩ := hm (ε / 2) (by rw [abs_of_pos] <;> linarith) (by linarith)
  obtain ⟨hy, hfy⟩ := hm (-(ε / 2)) (by rw [abs_neg, abs_of_pos] <;> linarith) (by linarith)
  refine not_isCompatible_signLift W.tube hV _ _ _ (fun b => ?_) (fun e => ?_) hx hy
    (hfx.trans ?_) (hfy.trans ?_) L ⟨true, rfl⟩ (isCompatible_congr h2 fun i x hx => ?_)
  · have := (W.twoDoors hJ hJ' h).simplyConnected_slit b
    exact isPreconnected_iff_preconnectedSpace.2
      (inferInstanceAs (PreconnectedSpace ((W.twoDoors hJ hJ' h).slit b)))
  · obtain ⟨s, hs⟩ := hJ.2.2
    exact disjoint_left.1 h hs (e.subset (show joinTime s W.point ∈ W.arcs J J' true from
      ⟨by simpa [tube] using W.point_mem, Or.inr hs⟩)).2
  · rw [abs_of_pos (half_pos hε), div_self (half_pos hε).ne']
  · rw [abs_neg, abs_of_pos (half_pos hε), neg_div, div_self (half_pos hε).ne']
  · rw [one_mul, mul_star_of_isRotation (hτ.2.1 i x hx)]

/-- **No more than two lifts** extend a marking through two doors: an isomorphism over the old
region extends to one of two lifts that differ over the passage. -/
theorem isCompatible_or_of_twoDoors (hw : w ⊆ U) (hU : IsOpen (U \ (S ∪ w))) (hJ : IsDoor J)
    (hJ' : IsDoor J') (h : Disjoint J J') (hτ : P.IsBundleIso Q τ)
    {L : SpinLift P (W.doorRegion (J ∪ J') \ (univ ×ˢ S ∪ univ ×ˢ w))}
    {L₁ L₂ : SpinLift Q (W.doorRegion (J ∪ J') \ (univ ×ˢ S ∪ univ ×ˢ w))}
    (h₁ : L.IsCompatible L₁ (univ ×ˢ (U \ (S ∪ w))) τ)
    (h₂ : L₁.IsCompatible L₂ (univ ×ˢ (U \ (S ∪ w))) fun _ _ => 1)
    (hne : ¬ L₁.IsCompatible L₂ (W.hall (J ∪ J')) fun _ _ => 1) :
    L.IsCompatible L₁ (W.doorRegion (J ∪ J') \ (univ ×ˢ S ∪ univ ×ˢ w)) τ ∨
      L.IsCompatible L₂ (W.doorRegion (J ∪ J') \ (univ ×ˢ S ∪ univ ×ˢ w)) τ := by
  have e := W.doorRegion_diff hw (J ∪ J')
  have ho := W.isOpen_passage (hJ.1.union hJ'.1)
  have hp : W.passage (J ∪ J') ⊆ W.tube.dom := sep_subset _ _
  have hs : W.hall (J ∪ J') ⊆ W.doorRegion (J ∪ J') \ (univ ×ˢ S ∪ univ ×ˢ w) :=
    subset_union_right.trans e.superset
  have hs' := subset_union_left.trans e.superset
  obtain ⟨N, hN⟩ := exists_spinPush hτ L
  have h₀ : N.IsCompatible L₁ (univ ×ˢ (U \ (S ∪ w))) fun _ _ => 1 :=
    isCompatible_congr (isCompatible_trans hτ hs' (isCompatible_symm hτ (isCompatible_mono hs' hN))
      h₁) fun i x hx => mul_star_of_isRotation (hτ.2.1 i x hx)
  have key : ∀ {L' : SpinLift Q (W.doorRegion (J ∪ J') \ (univ ×ˢ S ∪ univ ×ˢ w))},
      (N.IsCompatible L' (univ ×ˢ (U \ (S ∪ w))) fun _ _ => 1) →
        (N.IsCompatible L' (W.hall (J ∪ J')) fun _ _ => 1) →
          L.IsCompatible L' (W.doorRegion (J ∪ J') \ (univ ×ˢ S ∪ univ ×ˢ w)) τ := fun k k' => by
    have := isCompatible_union (T₂ := W.hall (J ∪ J')) (isOpen_univ.prod hU)
      (isOpen_image W.tube ho hp) e.superset e.superset (by
        rw [(W.disjoint_hall w _).inter_eq]
        exact isPreconnected_empty) k k'
    rw [← e] at this
    exact isCompatible_congr (isCompatible_trans (isBundleIso_refl _) subset_rfl hN this)
      fun _ _ _ => one_mul _
  rcases isCompatible_or W.tube (W.twoDoors hJ hJ' h) ho hp N L₁ L₂ hs hs hs with k | k | k
  exacts [Or.inl (key h₀ k), absurd k hne, Or.inr (key (isCompatible_one_trans hs' h₀ h₂) k)]

end GaugeAnalysis.WebDoors.Wall

end
