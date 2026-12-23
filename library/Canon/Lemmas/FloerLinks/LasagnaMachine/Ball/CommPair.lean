/-
The lasagna machine without quantum degrees: products for balls from products on separated links
(Ball, CommPair).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Ball.Linear
import Canon.Lemmas.FloerLinks.LasagnaMachine.Ball.Straighten
import Canon.Lemmas.FloerLinks.LasagnaMachine.SpaceTheory
import Canon.Lemmas.Lasagna.GlTwo.Ball.CommPair

/-!
# Without quantum degrees: products for balls from products on separated links

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Ball.CommPair`,
whose other lemmas are used as they are.

## Main definitions and results

* `SphereTheory.ballProd_comm_pair`
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

open Lasagna Lasagna.GlTwo

namespace FloerLinks.LasagnaMachine

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) (P : SplitProduct A)

/-- **Two balls on the axis exchange.** -/
theorem SphereTheory.ballProd_comm_pair {K M : SpaceLink} {a b η : ℝ} (hab : a + η < b - η)
    (h : IsBallSplit K M (EuclideanSpace.single 0 b) η)
    (h' : IsBallSplit M K (EuclideanSpace.single 0 a) η)
    (C : Knot.LinkCobordism (K.insert M h).2 (M.insert K h').2) (hC : IsProductOver C)
    {i j l : ℤ} (e : i + j = l) (e' : j + i = l) (y : A.space K i) (z : A.space M j) :
    A.map C l (SphereTheory.ballProd B P h e y z) = ((-1 : k) ^ (i * j)) • SphereTheory.ballProd B
        P h' e' z y := by
  set c := (a + η + (b - η)) / 2
  have hK : ∀ w ∈ K.2.carrier, w 0 < c := fun w hw => by
    have h1 := (coord_mem_of_mem_closedBall (ball_subset_closedBall (h'.1 hw))).2
    simp only [PiLp.single_apply, if_true] at h1
    show w 0 < (a + η + (b - η)) / 2
    linarith
  have hM : ∀ w ∈ M.2.carrier, c < w 0 := fun w hw => by
    have h1 := (coord_mem_of_mem_closedBall (ball_subset_closedBall (h.1 hw))).1
    simp only [PiLp.single_apply, if_true] at h1
    show (a + η + (b - η)) / 2 < w 0
    linarith
  set M' := halfTurnImage M
  set K' := halfTurnImage K
  obtain ⟨RM, cRM, tM⟩ := exists_halfTurn_track (isImage_halfTurnImage M)
  obtain ⟨RK, cRK, tK⟩ := exists_halfTurn_track (isImage_halfTurnImage K)
  have hM' : ∀ w ∈ M'.2.carrier, w 0 < -c := fun w hw => by
    obtain ⟨v, hv, rfl⟩ := mem_carrier_halfTurnImage.1 hw
    simp [turn]
    linarith [hM v hv]
  have hca : -c + η ≤ (EuclideanSpace.single (0 : Fin 3) (-a) : R3) 0 := by
    simp only [PiLp.single_apply, if_true]
    show -((a + η + (b - η)) / 2) + η ≤ -a
    linarith
  have h'' : IsBallSplit M' K' (EuclideanSpace.single 0 (-a)) η := by
    refine ⟨fun w hw => ?_, disjoint_left.2 fun w hw hw' => ?_, h.pos⟩
    · obtain ⟨v, hv, rfl⟩ := mem_carrier_halfTurnImage.1 hw
      rw [mem_ball, dist_eq_norm, ← turn_pi_axis, norm_turn_sub, ← dist_eq_norm]
      exact h'.1 hv
    · linarith [hM' w hw, (coord_mem_of_mem_closedBall hw').1]
  obtain ⟨T, cT, tT⟩ : ∃ T : Knot.LinkCobordism (M.insert K h').2 (M'.insert K' h'').2,
      IsCarried (sweep (Motion.ofSpaceMotion halfTurn) ramp)
        (Knot.LinkCobordism.cylinder (M.insert K h').2) T ∧
      IsTurnTrack Real.pi (fun t => Real.pi * ramp t) T :=
    exists_halfTurn_track ((isImage_halfTurnImage M).insertion h' h'' (isImage_halfTurnImage K))
  obtain ⟨T', -, tT'⟩ := exists_halfTurn_track
    ((isImage_halfTurnImage_back M).insertion h'' h' (isImage_halfTurnImage_back K))
  have hU : IsUnionOf T RM RK := cT.isUnionOf cRM cRK (isUnionOf_cylinder h'.disjoint)
    (disjoint_left.2 fun p hp hp' =>
      disjoint_left.1 h'.2.1 hp (ball_subset_closedBall (h'.1 hp')))
  have nat := SphereTheory.map_ballProd B P
    (o := fun t => turn (Real.pi * ramp t) (EuclideanSpace.single 0 a)) (ρ := fun _ => η)
    (contDiff_turn_path (contDiff_const.mul contDiff_ramp) _) contDiff_const h' h'' RM RK T
    ⟨1 / 3, by norm_num, fun t ht => ⟨by rw [ramp_of_le ht.le, mul_zero, turn_zero_apply], rfl⟩,
      fun t ht => ⟨by rw [ramp_of_ge (show (2 : ℝ) / 3 ≤ t by linarith), mul_one, turn_pi_axis],
        rfl⟩⟩
    (fun _ => h.pos) (fun p hp hp' => by
      obtain ⟨v, hv, e⟩ := (tM.2.2 p.2 p.1).1 hp
      rw [mem_closedBall, dist_eq_norm, ← e, norm_turn_sub, ← dist_eq_norm] at hp'
      exact disjoint_left.1 h'.2.1 hv hp')
    (fun p hp => by
      obtain ⟨v, hv, e⟩ := (tK.2.2 p.2 p.1).1 hp
      rw [mem_ball, dist_eq_norm, ← e, norm_turn_sub, ← dist_eq_norm]
      exact h'.1 hv) hU e' z y
  have hcb : c + η ≤ (EuclideanSpace.single (0 : Fin 3) b : R3) 0 := by
    simp only [PiLp.single_apply, if_true]
    show (a + η + (b - η)) / 2 + η ≤ b
    linarith
  have s : IsSeparated K M := h.isSeparated_of_plane hK hcb
  have s' : IsSeparated M' K' := h''.isSeparated_of_plane hM' hca
  have swap := P.mul_comm' s s' (fun t => Real.pi * ramp (2 * t - 1))
    ((Knot.LinkCobordism.cylinder K.2).stack RK) ((Knot.LinkCobordism.cylinder M.2).stack RM)
    (C.stack T) ((isProductOver_cylinder K).isTurnTrack_stack tK)
    ((isProductOver_cylinder M).isTurnTrack_stack tM) (hC.isTurnTrack_stack tT) e e' y z
  refine A.map_injective_of_halfTurn tT tT' l ?_
  rw [map_smul, nat, SphereTheory.ballProd_eq_mul_plane B P h'' hM' hca s',
    SphereTheory.ballProd_eq_mul_plane B P h hK hcb s]
  refine (DFunLike.congr_fun (A.map_stack' (L := K.insert M h) (M := M.insert K h')
    (N := M'.insert K' h'') C T l) (P.mul s e y z)).symm.trans (swap.trans ?_)
  rw [A.map_stack', A.map_stack', A.map_cylinder', A.map_cylinder']
  rfl

end FloerLinks.LasagnaMachine

end
