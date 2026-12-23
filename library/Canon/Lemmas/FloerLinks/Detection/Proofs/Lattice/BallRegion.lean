/-
Lemmas only: balls with one suture are products relative to their signs.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Model
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.BallPiece
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Discs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band

/-!
# Balls with one suture

A taut piece with spherical edge and one suture is a ball, and a circle cuts a sphere into two
discs, each of one sign.  So either part of the edge is path connected and, the ball being simply
connected, carries all loops: a region modelling such a piece is a product relative to its signs.

## Main results

* `FloerLinks.Lattice.isPathConnected_part`: the parts of the edge.
* `FloerLinks.Lattice.IsFinishedRegion.isProductRegion`: a finished region is a product
  relative to its signs.
-/

noncomputable section

open Set Metric Topology Canon.Sutured Grid.Cubical
open Canon (SphereThree planeDisc)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- A part of a spherical edge with one suture is path connected. -/
theorem isPathConnected_part (P : Piece SphereThree)
    (e : P.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hs : IsConnected P.sutures) (a : ℝ) :
    IsPathConnected {x | x ∈ P.edge ∧ 0 ≤ a * P.sign x} := by
  set R := {x | x ∈ P.edge ∧ 0 ≤ a * P.sign x}
  obtain ⟨s, hsm⟩ := hs.nonempty
  obtain ⟨k⟩ := P.nonempty_homeomorph_circle_of_mem_sutures hsm
  rw [hs.isPreconnected.connectedComponentIn hsm] at k
  let γ : Circle → SphereThree := fun z => k.symm z
  have hγc : Continuous γ := continuous_subtype_val.comp k.symm.continuous
  have hγr : range γ = P.sutures := by
    rw [show γ = Subtype.val ∘ k.symm from rfl, range_comp, k.symm.surjective.range_eq,
      image_univ, Subtype.range_coe]
  obtain ⟨f, g, hf, hg, hfr, hgr, -, hun⟩ := Canon.exists_discs_of_homeomorph_sphere e
    (γ := γ) hγc (Subtype.val_injective.comp k.symm.injective)
    (hγr.trans_subset fun x hx => hx.1)
  rw [hγr] at hfr hgr
  have hsR : P.sutures ⊆ R := fun x hx => ⟨hx.1, by rw [hx.2, mul_zero]⟩
  have hspc : IsPathConnected P.sutures := hγr ▸ isPathConnected_range hγc
  have : PathConnectedSpace planeDisc := isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isPathConnected
      ⟨0, mem_closedBall_self zero_le_one⟩)
  -- a disc with a point of the part off the sutures lies in the part
  have hdisc : ∀ {h : planeDisc → SphereThree}, IsEmbedding h → range h ⊆ P.edge →
      h '' {p | ‖p.1‖ = 1} = P.sutures → ∀ p, 0 < a * P.sign (h p) → range h ⊆ R := by
    rintro h hh hE hr p hp _ ⟨q, rfl⟩
    refine ⟨hE (mem_range_self q), le_of_not_gt fun hq => ?_⟩
    set U : Set planeDisc := Subtype.val ⁻¹' ball 0 1
    have hU : IsPreconnected U := by
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.2 ball_subset_closedBall]
      exact isPreconnected_ball
    have hmem : ∀ x, a * P.sign (h x) ≠ 0 → x ∈ U := fun x hx =>
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 x.2).lt_of_ne fun h₁ =>
        hx (by rw [(hr.le (mem_image_of_mem h h₁)).2, mul_zero]))
    obtain ⟨x, hx, h₀⟩ := (hU.image _
      ((P.contMDiff_sign.continuous.comp hh.continuous).const_mul a).continuousOn).Icc_subset
        (mem_image_of_mem _ (hmem q hq.ne)) (mem_image_of_mem _ (hmem p hp.ne'))
        ⟨hq.le, hp.le⟩
    obtain ⟨y, hy, hyx⟩ : h x ∈ h '' {p | ‖p.1‖ = 1} :=
      hr.ge ⟨hE (mem_range_self x), (mul_eq_zero.1 h₀).resolve_left fun ha => by simp [ha] at hp⟩
    exact (mem_ball_zero_iff.1 hx).ne (hh.injective hyx ▸ hy)
  refine ⟨s, hsR hsm, fun {x} hx => ?_⟩
  by_cases hx₀ : x ∈ P.sutures
  · exact (hspc.joinedIn s hsm x hx₀).mono hsR
  have hne : P.sign x ≠ 0 := fun h => hx₀ ⟨hx.1, h⟩
  obtain ⟨h, hh, hE, hr, p, rfl⟩ : ∃ h : planeDisc → SphereThree, IsEmbedding h ∧
      range h ⊆ P.edge ∧ h '' {p | ‖p.1‖ = 1} = P.sutures ∧ ∃ p, h p = x := by
    rcases hun.ge hx.1 with ⟨p, hp⟩ | ⟨p, hp⟩
    · exact ⟨f, hf, hun ▸ subset_union_left, hfr, p, hp⟩
    · exact ⟨g, hg, hun ▸ subset_union_right, hgr, p, hp⟩
  have hsh : s ∈ range h := image_subset_range h _ (hr.ge hsm)
  rcases eq_or_ne a 0 with rfl | ha
  · exact ((isPathConnected_range hh.continuous).joinedIn s hsh _ (mem_range_self p)).mono
      fun y hy => ⟨hE hy, (zero_mul (P.sign y)).ge⟩
  · exact ((isPathConnected_range hh.continuous).joinedIn s hsh _ (mem_range_self p)).mono
      (hdisc hh hE hr p (hx.2.lt_of_ne (mul_ne_zero ha hne).symm))

/-- The side of a taut piece with spherical edge is simply connected. -/
theorem simplyConnectedSpace_side {P : Piece SphereThree} (ht : P.IsTaut)
    (e : P.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    SimplyConnectedSpace P.side := by
  have : Nonempty P.edge := ⟨e.symm ⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨⟨x, hx⟩⟩ := this
  have hconn : IsPreconnected P.edge := by
    rw [isPreconnected_iff_preconnectedSpace]
    have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
    exact e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  obtain ⟨b⟩ := P.isCompactSide.nonempty_homeomorph_closedBall ht.spheresBoundBalls
    (show P.height x = 0 from hx) (by
      show Nonempty (connectedComponentIn P.edge x ≃ₜ _)
      rw [hconn.connectedComponentIn hx]
      exact ⟨e⟩)
  have hside : connectedComponentIn {y | 0 ≤ P.height y} x = P.side :=
    P.isConnected.isPreconnected.connectedComponentIn (show P.height x = 0 from hx).ge
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  exact ((Homeomorph.setCongr hside.symm).trans b).toHomotopyEquiv.simplyConnectedSpace

variable {N : ℕ} {κ : ℝ} {L : Layout} {c : Vertex} {P : Piece SphereThree}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}

/-- **A ball with one suture is a product relative to its signs.** -/
theorem IsModel.isProductAt (hm : IsModel N κ L c P e) (ht : P.IsTaut)
    (he : Nonempty (P.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hs : IsConnected P.sutures) : IsProductAt N κ L c := by
  obtain ⟨h₀⟩ := he
  have hsimp := simplyConnectedSpace_side ht h₀
  intro b
  let a : ℝ := if b then -1 else 1
  refine ⟨e '' {x | x ∈ P.edge ∧ 0 ≤ a * P.sign x}, ?_,
    (isPathConnected_part P h₀ hs a).image e.continuous, ?_, ?_, fun q hq p hp => ?_⟩
  · rw [← hm.edge]
    exact image_mono fun x hx => hx.1
  · rintro y ⟨x, ⟨hx, hsx⟩, hxy⟩ hpure
    cases b
    · have := hm.sign_neg x hx y hxy.symm hpure
      simp only [a, Bool.false_eq_true, if_false, one_mul] at hsx
      linarith
    · have := hm.sign_pos x hx y hxy.symm hpure
      simp only [a, if_true, neg_mul, one_mul, Left.nonneg_neg_iff] at hsx
      linarith
  · intro y hy hpure
    rw [← hm.edge] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    refine ⟨x, ⟨hx, ?_⟩, hxy⟩
    cases b
    · simpa [a] using (hm.sign_pos x hx y hxy.symm hpure).le
    · simpa [a] using (hm.sign_neg x hx y hxy.symm hpure).le
  · have hside : q ∈ roundedSide N κ L.sheets c := hp ⟨0, p.source⟩
    have : SimplyConnectedSpace (roundedSide N κ L.sheets c) :=
      ((e.toHomeomorph.image P.side).trans
        (Homeomorph.setCongr hm.side)).symm.toHomotopyEquiv.simplyConnectedSpace
    let p' : Path (⟨q, hside⟩ : roundedSide N κ L.sheets c) ⟨q, hside⟩ :=
      { toFun := fun t => ⟨p t, hp ⟨t, rfl⟩⟩
        continuous_toFun := p.continuous.subtype_mk _
        source' := Subtype.ext p.source
        target' := Subtype.ext p.target }
    obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic p' (Path.refl _)
    refine ⟨Path.refl q, ?_, ((F.map ⟨Subtype.val, continuous_subtype_val⟩).cast ?_ ?_), ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact hq
    · ext t
      rfl
    · ext t
      rfl
    · rintro _ ⟨t, rfl⟩
      exact (F t).2

/-- **A finished region is a product relative to its signs.** -/
theorem IsFinishedRegion.isProductRegion (h : IsFinishedRegion N L c) :
    IsProductRegion N L c := by
  rcases h with ⟨P, κ, e, ht, he, hs, hm⟩ | h
  · exact ⟨κ, hm.pos, hm.le_one, hm.isProductAt ht he hs⟩
  · exact h

end FloerLinks.Lattice

end
