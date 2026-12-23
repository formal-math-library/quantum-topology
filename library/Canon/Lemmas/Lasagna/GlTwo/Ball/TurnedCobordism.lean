/-
Cobordisms turned by a half turn.
-/
import Canon.Lemmas.Lasagna.GlTwo.Ball.HalfTurn

/-!
# Cobordisms turned by a half turn

A half turn of space about the vertical axis carries a link cobordism, level by level, to a
cobordism of the turned links, and the tracks of the turn at the ends make a square with the two
that commutes up to isotopy.

## Main results

* `Lasagna.GlTwo.isImage_halfTurn_of_forall`: links that differ by a half turn and a numbering;
* `Lasagna.GlTwo.exists_halfTurned`: the turned cobordism and the square;
* `Lasagna.GlTwo.isCarried_cylinder`: a cylinder is carried to a cylinder.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

variable {L M L' M' : SpaceLink}

/-- A link with the turned components of another one, in any numbering, is its image under the
half turn. -/
theorem isImage_halfTurn_of_forall {X Y : SpaceLink} (e : Fin X.1 ≃ Fin Y.1)
    (h : ∀ i s, Y.2 (e i) s = turn Real.pi (X.2 i s)) :
    RoundLink.IsImage halfTurnSphere X.round Y.round :=
  ⟨e, fun _ t => t, fun i => ⟨contDiff_id, fun t => by simp, fun _ => rfl, fun t => by
    rw [round_apply, round_apply, halfTurnSphere_stereoInv, h]⟩⟩

/-- The cylinder of a link is carried by a half turn to the cylinder of the turned link. -/
theorem isCarried_cylinder (h : RoundLink.IsImage halfTurnSphere L.round L'.round) :
    IsCarried (sweep (Motion.ofSpaceMotion halfTurn) fun _ => 1) (L := L) (M := L) (L' := L')
      (M' := L') (Knot.LinkCobordism.cylinder L.2) (Knot.LinkCobordism.cylinder L'.2) := by
  obtain ⟨τ, -, -, -, -, -, -, -, hτ, hS⟩ :=
    LevelFamily.exists_profile (L := L) (M := L) (Knot.LinkCobordism.cylinder L.2)
  set W := LevelFamily.ofCobordism (L := L) (M := L) (Knot.LinkCobordism.cylinder L.2)
  have hA : ∀ u ∈ (univ : Set ℝ), ∀ q ∈ W.dom, ∀ y, (q, y) ∈ W.carrier →
      (u, y) ∈ (Motion.ofSpaceMotion halfTurn).source := fun _ _ _ _ _ _ => mem_univ _
  have hdet : ∀ u y, 0 < spaceDet ((Motion.ofSpaceMotion halfTurn).spaceDeriv (u, y)) :=
    fun u y => Motion.spaceDet_pos _
      (fun y _ => by simp [Motion.ofSpaceMotion, halfTurn_apply, turn_zero_apply])
      fun _ _ => mem_univ _
  have hl := hS.isLevelLink_zero hτ
  have hq := hτ.isRegular_ends.1
  have tm := LevelFamily.isTransversal_moved_const (G := Motion.ofSpaceMotion halfTurn)
    (hD := isOpen_univ) (hA := hA) hq.isTransversal_const (mem_univ (1 : ℝ))
  have hc := LevelFamily.isPathCobordism_cylinder (L := L') tm.isRegular_ends.1
    (LevelFamily.isLevelLink_moved_of_isImage (mem_univ _) hq.1 hl
      (fun y _ => by simp [Motion.ofSpaceMotion, halfTurn_apply, halfTurnSphere_stereoInv]) h
      fun y _ => hdet _ y)
  have hc₀ := LevelFamily.isPathCobordism_cylinder hq hl
  exact ⟨injOn_sweep.mono fun p _ => mem_univ _,
    LevelFamily.carrier_sweep (fun _ => mem_univ _) (fun _ => hq.1) hc₀ hc, fun V φ hφ =>
      LevelFamily.isPositiveChart_sweep contDiff_const (fun _ => mem_univ _)
        hq.isTransversal_const tm hc₀ hc (fun z _ => hdet _ z.1) hφ⟩

/-- **A cobordism turned by a half turn**, with the tracks of the turn at its ends: the track
followed by the turned cobordism is isotopic to the cobordism followed by the track. -/
theorem exists_halfTurned (S : Knot.LinkCobordism L.2 M.2)
    (hL : RoundLink.IsImage halfTurnSphere L.round L'.round)
    (hM : RoundLink.IsImage halfTurnSphere M.round M'.round) :
    ∃ (S' : Knot.LinkCobordism L'.2 M'.2) (R : Knot.LinkCobordism L.2 L'.2)
      (R' : Knot.LinkCobordism M.2 M'.2),
      IsCarried (sweep (Motion.ofSpaceMotion halfTurn) fun _ => 1) S S' ∧
      IsTurnTrack Real.pi (fun t => Real.pi * ramp t) R ∧
      IsTurnTrack Real.pi (fun t => Real.pi * ramp t) R' ∧
      (R.stack (S'.stack (Knot.LinkCobordism.cylinder M'.2))).IsotopicB
        ((Knot.LinkCobordism.cylinder L.2).stack (S.stack R')) := by
  obtain ⟨τ, -, -, -, -, -, -, -, hτ, hS⟩ := LevelFamily.exists_profile S
  set W := LevelFamily.ofCobordism S
  set G := Motion.ofSpaceMotion halfTurn
  have hA : ∀ u ∈ (univ : Set ℝ), ∀ q ∈ W.dom, ∀ y, (q, y) ∈ W.carrier → (u, y) ∈ G.source :=
    fun _ _ _ _ _ _ => mem_univ _
  have hdet : ∀ u y, 0 < spaceDet (G.spaceDeriv (u, y)) := fun u y => Motion.spaceDet_pos _
    (fun y _ => by simp [G, Motion.ofSpaceMotion, halfTurn_apply, turn_zero_apply])
    fun _ _ => mem_univ _
  have h0 : ∀ y, (0, y) ∈ G.source → G.toFun (0, y) = y := fun y _ => by
    simp [G, Motion.ofSpaceMotion, halfTurn_apply, turn_zero_apply]
  obtain ⟨hr0, hr1⟩ := hτ.isRegular_ends
  have hL₀ := hS.isLevelLink_zero hτ
  have hM₁ := hS.isLevelLink_one hτ
  have hat : ∀ {q}, q ∈ W.dom → ∀ {K : SpaceLink}, W.IsLevelLink q K → ∀ {K' : SpaceLink},
      RoundLink.IsImage halfTurnSphere K.round K'.round →
      (LevelFamily.moved W G univ isOpen_univ hA).IsLevelLink (1, q) K' :=
    fun {q} hq {K} hK {K'} hi => LevelFamily.isLevelLink_moved_of_isImage (mem_univ _) hq hK
      (fun y _ => by simp [G, Motion.ofSpaceMotion, halfTurn_apply, halfTurnSphere_stereoInv]) hi
      fun y _ => hdet _ y
  have hid : ∀ {q}, q ∈ W.dom → ∀ {K : SpaceLink}, W.IsLevelLink q K →
      (LevelFamily.moved W G univ isOpen_univ hA).IsLevelLink (0, q) K :=
    fun {q} hq {K} hK => LevelFamily.isLevelLink_moved_of_isImage (mem_univ _) hq hK
      (fun y _ => by rw [h0 y (mem_univ _)]; rfl) (RoundLink.isImage_id _) fun y _ => hdet _ y
  have tS := LevelFamily.isTransversal_moved_const (G := G) (hD := isOpen_univ) (hA := hA) hτ
    (mem_univ (1 : ℝ))
  obtain ⟨S', hS'⟩ := LevelFamily.exists_pathCobordism tS (L := L') (M := M')
    (hat hr0.1 hL₀ hL) (hat hr1.1 hM₁ hM)
  obtain ⟨R, hR⟩ := LevelFamily.exists_pathCobordism
    (LevelFamily.isTransversal_moved_ramp (hD := isOpen_univ) (hA := hA) hr0 (subset_univ _))
    (L := L) (M := L') (by simpa using hid hr0.1 hL₀) (by simpa using hat hr0.1 hL₀ hL)
  obtain ⟨R', hR'⟩ := LevelFamily.exists_pathCobordism
    (LevelFamily.isTransversal_moved_ramp (hD := isOpen_univ) (hA := hA) hr1 (subset_univ _))
    (L := M) (M := M') (by simpa using hid hr1.1 hM₁) (by simpa using hat hr1.1 hM₁ hM)
  have htrack : ∀ {K K' : SpaceLink} {q} {P : Knot.LinkCobordism K.2 K'.2}, q ∈ W.dom →
      W.IsLevelLink q K → (LevelFamily.moved W G univ isOpen_univ hA).IsPathCobordism
        (fun t => (ramp t, q)) P → IsTurnTrack Real.pi (fun t => Real.pi * ramp t) P :=
    fun {K K' q P} hq hK hP => ⟨contDiff_const.mul contDiff_ramp, ⟨1 / 3, by norm_num,
      fun t ht => by simp [ramp_of_le ht.le],
      fun t ht => by simp [ramp_of_ge (show (2 : ℝ) / 3 ≤ t by linarith)]⟩, fun t x => by
      rw [LevelFamily.track_carrier hq (subset_univ _) hK hP]
      simp only [G, Motion.ofSpaceMotion, halfTurn_apply]⟩
  refine ⟨S', R, R', ⟨injOn_sweep.mono fun p _ => mem_univ _,
    LevelFamily.carrier_sweep (fun _ => mem_univ _) hτ.2.2.1 hS hS', fun V φ hφ =>
      LevelFamily.isPositiveChart_sweep contDiff_const (fun _ => mem_univ _) hτ tS hS hS'
        (fun z _ => hdet _ z.1) hφ⟩, htrack hr0.1 hL₀ hR, htrack hr1.1 hM₁ hR', ?_⟩
  exact isotopicB_moved_square_along convex_univ (subset_univ _) (mem_univ _) h0 hτ contDiff_const
    ⟨1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => mem_univ _) hL₀ (hat hr1.1 hM₁ hM) hS
    hS' (by simpa using hR) (by simpa using hR')

end Lasagna.GlTwo

end
