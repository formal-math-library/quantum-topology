/-
The number of orbits of critical connections for a link and a Hopf link in a ball off it is odd.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Space
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.HopfSplitting
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OddOrbits
import Canon.Lemmas.FurtherProofs.WebHomology.BallShell
import Canon.Lemmas.FurtherProofs.WebHomology.Irreducible

/-!
# Orbits for links

Add a Hopf link in a ball to a link in a simply connected manifold, and let the Hopf map have the
first circle and the link as zeros of the first function, and the second circle as those of the
second one.  Then the signs of the square roots split the bundle of the Hopf map, and the number of
orbits of critical connections is odd.

## Main result

* `FurtherProofs.WebHomology.IsHopfBall.odd_natCard_orbit`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Metric

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.OrbifoldSpace TightWeb
open InstantonWeb (hopfLink)

/-- The part of a chart over the open unit ball is simply connected. -/
private theorem simplyConnectedSpace_unitPart {N : Type*} [TopologicalSpace N]
    [ChartedSpace Space N] {φ : OpenPartialHomeomorph N Space} (hφ : closedBall 0 1 ⊆ φ.target) :
    SimplyConnectedSpace (unitPart φ : Set N) := by
  have h1 : ball 0 1 ⊆ φ.target := ball_subset_closedBall.trans hφ
  have : ContractibleSpace (ball (0 : Space) 1) :=
    (convex_ball 0 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  have e : ball (0 : Space) 1 ≃ₜ (unitPart φ : Set N) :=
    φ.symm.homeomorphOfImageSubsetSource h1 (φ.symm_image_eq_source_inter_preimage h1)
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

variable {N : SliceDatum (𝓡 3)} [ChartedSpace Space N.Slice] [IsManifold (𝓡 3) ∞ N.Slice]
  {o : Manifold.Orientation (𝓡 3) N.Slice} {L : Set N.Slice}
  {φ : OpenPartialHomeomorph N.Slice Space}

/-- **The number of orbits is odd** for a link and a Hopf link in a ball off it. -/
theorem IsHopfBall.odd_natCard_orbit [SimplyConnectedSpace N.Slice] (hφ : IsHopfBall o L φ)
    (hL : IsClosed L) {ψ : N.Slice → ℂ × ℂ} (hψ : IsHopfMap (𝓡 3) ψ) (hX : IsHopfSpace (𝓡 3) ψ)
    (h1 : ∀ x, (ψ x).1 = 0 ↔ x ∈ L ∪ φ.symm '' {v | (hopfFunctions v).1 = 0})
    (h2 : ∀ x, (ψ x).2 = 0 ↔ x ∈ φ.symm '' {v | (hopfFunctions v).2 = 0})
    {U : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hF : N.bundle.IsHopfBy ψ U) (hm : IsMarked N.bundle φ)
    (hJ : IsLocallyDouble (𝓡 3) N.Slice) (hr : N.term.IsRegular)
    (hG : N.IsSymmetryGroup (N.bundle.innerOver (unitPart φ)))
    {c d : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {ha : N.bundle.IsTurn N.bundle (signAction U (-1) 1) c}
    {hb : N.bundle.IsTurn N.bundle (signAction U 1 (-1)) d} (hka : ha.Keeps N.term.toFun)
    (hkb : hb.Keeps N.term.toFun) :
    Odd (Nat.card (N.Orbit (N.bundle.innerOver (unitPart φ)))) := by
  have := simplyConnectedSpace_unitPart hφ.closedBall_subset
  have h3 : φ.symm '' ball 0 1 = (unitPart φ : Set N.Slice) :=
    φ.symm_image_eq_source_inter_preimage (ball_subset_closedBall.trans hφ.closedBall_subset)
  have h4 {Z : Set Space} (hZ : Z ⊆ hopfLink 1) : Z ⊆ ball 0 1 := fun v hv =>
    mem_ball_zero_iff.2 ((norm_lt_of_mem_hopfLink (hZ hv)).trans (by norm_num))
  -- the two circles
  have h5 {Z : Set Space} (hZ : Z ⊆ hopfLink 1) : φ.symm '' Z ⊆ (unitPart φ : Set N.Slice) :=
    (image_mono (h4 hZ)).trans h3.le
  have h6 {Z : Set Space} (hZ : Z ⊆ hopfLink 1) (hZ' : IsPreconnected Z) (hZ0 : Z.Nonempty) :
      IsConnected (φ.symm '' Z) := ⟨hZ0.image _, hZ'.image _ (φ.continuousOn_symm.mono
        ((h4 hZ).trans (ball_subset_closedBall.trans hφ.closedBall_subset)))⟩
  have hZ1 : {v | (hopfFunctions v).1 = 0} ⊆ hopfLink 1 := fun v hv => mem_hopfLink_iff.2 (.inl hv)
  have hZ2 : {v | (hopfFunctions v).2 = 0} ⊆ hopfLink 1 := fun v hv => mem_hopfLink_iff.2 (.inr hv)
  have h7 {x : N.Slice} : signAction U (-1) 1 ∉ N.bundle.innerAt x ↔ (ψ x).2 = 0 :=
    (hF.exists_mem_innerOver_left_iff hψ hX).not_left
  have h8 {x : N.Slice} : signAction U 1 (-1) ∉ N.bundle.innerAt x ↔ (ψ x).1 = 0 :=
    (hF.exists_mem_innerOver_right_iff hψ hX).not_left
  have h9 {x : N.Slice} (hx : x ∈ (unitPart φ : Set N.Slice)) : x ∈ φ.symm '' closedBall 0 1 :=
    image_mono ball_subset_closedBall (h3.ge hx)
  have h10 (x) (hx : x ∈ singularSet (𝓡 3) N.Slice) : (ψ x).1 = 0 ∨ (ψ x).2 = 0 := by
    by_contra! h
    rw [← proj_lift (I := 𝓡 3) x] at h hx
    obtain ⟨W, hW, hxW, -, hi⟩ := exists_injOn_proj (hX.mem_regular_iff.2 h)
    exact proj_mem_singularSet.1 hx W (hW.mem_nhds hxW) hi
  obtain ⟨χ, hχ, hχ0, hχ1, _, -⟩ := hφ.exists_shell hL
  refine SliceDatum.odd_natCard_orbit hJ hr (fun x hx => hF.isTwistedAt hψ hX (h10 x hx))
    (unitPart φ).isOpen hG (fun C hC => hm.isIrreducibleOver hφ.closedBall_subset hC.1)
    hF.isSplitting hka hkb (fun x hx => ?_) ?_ ?_ (fun x _ => ?_) (hχ.comp hX.contMDiff_proj)
    (fun x hx => (hχ0 x (h9 hx)).self_of_nhds.le) fun x hx hxR => ?_
  · by_contra h
    exact hx (h5 hZ2 ((h2 x).1 (h7.1 h)))
  · convert h6 hZ2 isPreconnected_hopfFunctions.2 ⟨!₂[3 / 8, 0, 0], ?_⟩ using 1
    · ext x
      exact (and_congr_right fun _ => h7.trans (h2 x)).trans (and_iff_right_of_imp (h5 hZ2 ·))
    · simp [hopfFunctions, Complex.ext_iff]
      norm_num
  · convert h6 hZ1 isPreconnected_hopfFunctions.1 ⟨!₂[1 / 8, 0, 0], ?_⟩ using 1
    · ext x
      refine (and_congr_right fun hx => (h8.trans (h1 x)).trans (or_iff_right fun h =>
        disjoint_left.1 hφ.disjoint (h9 hx) h)).trans (and_iff_right_of_imp (h5 hZ1 ·))
    · simp [hopfFunctions, Complex.ext_iff]
      norm_num
  · by_contra! h
    exact hψ.ne_zero x (Prod.ext (h8.1 h.2) (h7.1 h.1))
  · refine (hχ1 x ?_).mono fun y hy => hy.ge
    obtain h | h := h10 x hx
    · exact ((h1 x).1 h).resolve_right fun h => hxR (h5 hZ1 h)
    · exact (hxR (h5 hZ2 ((h2 x).1 h))).elim

end FurtherProofs.WebHomology
