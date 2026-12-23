/-
The cap of a part of a free splitting is a free splitting of the sphere.
-/
import Canon.Bridge.Proofs.Waldhausen.Diagonal
import Canon.Bridge.Proofs.Waldhausen.OpenSides
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.RadialExtension
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.SideRetract
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TypeCompact

/-!
# Capping a part of a free splitting

Let the sides of a free splitting be, in a chart onto three-space, those of a function which is the
third coordinate outside a ball.  Then the sides of the cap of the function are connected with free
fundamental groups, so the cap is a free splitting of the three-sphere as soon as its zeros are a
closed surface.

## Main results

* `FurtherProofs.StabilisationBall.isFreeSplitting_cap`.
-/

noncomputable section

open Set Metric Filter Function Topology Canon Canon.Chartwise WaldhausenSphere
open scoped Manifold ContDiff

namespace FurtherProofs.StabilisationBall

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {κ : Space → ℝ} {R : ℝ}

/-- Turning space over keeps the functions which are the third coordinate outside a ball. -/
theorem IsFlatOutside.neg (h : IsFlatOutside κ R) : IsFlatOutside (fun y => -κ (-y)) R := by
  refine ⟨h.pos, (h.contDiff.comp contDiff_neg).neg, fun x hx h0 => ?_, fun x hx => ?_⟩
  · have hd : DifferentiableAt ℝ κ (-x) := h.contDiff.differentiable (by simp) _
    have h1 : HasFDerivAt (fun y => -κ (-y)) (-((fderiv ℝ κ (-x)).comp (-ContinuousLinearMap.id ℝ Space))) x :=
      (hd.hasFDerivAt.comp x (hasFDerivAt_id x).neg).neg
    rw [h1.fderiv] at h0
    refine h.fderiv_ne_zero _ (neg_eq_zero.1 hx) (ContinuousLinearMap.ext fun v => ?_)
    simpa using DFunLike.congr_fun h0 v
  · rw [h.eq_coord _ (by rwa [norm_neg])]
    simp

section Side

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Space X] [IsManifold (𝓡 3) ∞ X] [T2Space X]
  [CompactSpace X] {k : X → ℝ} {ψ : OpenPartialHomeomorph X Space}

/-- The lower side in the chart is path connected with free fundamental groups. -/
theorem isFree_lowerSide (hk : IsFreeSplitting k) (hψ : ψ.target = univ) (h : IsFlatOutside κ R)
    (hs : ∀ x ∈ ψ.source, k x < 0 ↔ κ (ψ x) < 0) :
    PathConnectedSpace {y // κ y < 0} ∧ ∀ y, IsFreeGroup (FundamentalGroup {y // κ y < 0} y) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact Space X
  have hc := hk.neg.isCompactSide
  obtain ⟨e, -⟩ := nonempty_homotopyEquiv_pos hc
  have hp : PathConnectedSpace {x // 0 ≤ -k x} :=
    isPathConnected_iff_pathConnectedSpace.1 hk.neg.isPathConnected_nonneg
  -- the lower side has a point far below
  have hdeep : κ (EuclideanSpace.single 2 (-R)) < 0 := by
    have hn : ‖(EuclideanSpace.single 2 (-R) : Space)‖ = R := by simp [h.pos.le]
    rw [h.eq_coord _ hn.ge]
    simpa using h.pos
  have hne : Nonempty {y // κ y < 0} := ⟨⟨_, hdeep⟩⟩
  have hW : ∀ x ∈ ψ.source, x ∈ {x | 0 < -k x} ↔ ψ x ∈ {y | κ y < 0} := fun x hx => by
    simpa using hs x hx
  have hP : ∀ y : Space, R ≤ ‖y‖ → (y ∈ {y | κ y < 0} ↔ y 2 < 0) := fun y hy => by
    rw [mem_ofPred_eq, h.eq_coord y hy]
  obtain ⟨ρ, hρ⟩ := exists_retract hψ hW h.pos hP
  have hneW : Nonempty {x | 0 < -k x} := hne.map (chartPart hψ hW)
  have hpo : PathConnectedSpace {x | 0 < -k x} :=
    pathConnectedSpace_of_retract (s := e.toFun) (ρ := e.invFun) e.left_inv
  exact ⟨pathConnectedSpace_of_retract hρ, isFreeGroup_of_retract hρ
    (isFreeGroup_pos_of_nonneg hc hk.neg.isFreeGroup_nonneg)⟩

/-- The upper side in the chart is path connected with free fundamental groups. -/
theorem isFree_upperSide (hk : IsFreeSplitting k) (hψ : ψ.target = univ) (h : IsFlatOutside κ R)
    (hs : ∀ x ∈ ψ.source, 0 < k x ↔ 0 < κ (ψ x)) :
    PathConnectedSpace {y // 0 < κ y} ∧ ∀ y, IsFreeGroup (FundamentalGroup {y // 0 < κ y} y) := by
  obtain ⟨h1, h2⟩ := isFree_lowerSide hk.neg (ψ := ψ.transHomeomorph (Homeomorph.neg Space))
    (by simp [hψ]) h.neg fun x hx => by
      simpa using hs x (by simpa using hx)
  let e : {y // 0 < κ y} ≃ₜ {y : Space // -κ (-y) < 0} :=
    (Homeomorph.neg Space).subtype fun y => by simp
  exact ⟨e.symm.surjective.pathConnectedSpace e.symm.continuous,
    fun y => isFreeGroup_of_homotopyEquiv e.toHomotopyEquiv y h2⟩

end Side

/-- A side of the cap is the side in space. -/
def capSide {p : ℝ → Prop} (hp : ¬ p 0) (hκ : ∀ x, p (cap κ (Knot.stereoInv x)) ↔ p (κ x)) :
    {x : Space // p (κ x)} ≃ₜ {y : S3 // p (cap κ y)} :=
  have hi : IsEmbedding (codRestrict (fun x : {x : Space // p (κ x)} => Knot.stereoInv x.1)
      {y | p (cap κ y)} fun x => (hκ _).2 x.2) :=
    (Knot.isOpenEmbedding_stereoInv.isEmbedding.comp .subtypeVal).codRestrict _ _
  hi.toHomeomorphOfSurjective fun y => by
    have h3 : y.1.1 3 ≠ 1 := fun h3 => hp (cap_of_pole (κ := κ) h3 ▸ y.2)
    obtain ⟨x, hx⟩ := exists_stereoInv_eq h3
    exact ⟨⟨x, (hκ x).1 (hx ▸ y.2)⟩, Subtype.ext hx⟩

/-- **The cap of a part of a free splitting** is a free splitting of the genus of its zeros. -/
theorem isFreeSplitting_cap {X : Type*} [TopologicalSpace X] [ChartedSpace Space X]
    [IsManifold (𝓡 3) ∞ X] [T2Space X] [CompactSpace X] {k : X → ℝ}
    {ψ : OpenPartialHomeomorph X Space} (hk : IsFreeSplitting k) (hψ : ψ.target = univ)
    (h : IsFlatOutside κ R)
    (hs : ∀ x ∈ ψ.source, (k x < 0 ↔ κ (ψ x) < 0) ∧ (0 < k x ↔ 0 < κ (ψ x))) {g : ℕ}
    (hg : HasGenus (cap κ) g) : IsFreeSplitting (cap κ) := by
  have hreg : ∀ y, cap κ y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (cap κ) y ≠ 0 := fun y =>
    h.mfderiv_cap_ne_zero
  have hc : IsCompactSide (cap κ) :=
    ⟨h.contMDiff_cap, hreg, (isClosed_le continuous_const h.contMDiff_cap.continuous).isCompact⟩
  have hcn : IsCompactSide fun y => -cap κ y := ⟨h.contMDiff_cap.neg, fun y hy h0 => by
    rw [show (fun y => -cap κ y) = -cap κ from rfl, mfderiv_neg] at h0
    exact hreg y (neg_eq_zero.1 hy) (neg_eq_zero.1 h0),
    (isClosed_le continuous_const h.contMDiff_cap.continuous.neg).isCompact⟩
  obtain ⟨hl, hlf⟩ := isFree_lowerSide hk hψ h fun x hx => (hs x hx).1
  obtain ⟨hu, huf⟩ := isFree_upperSide hk hψ h fun x hx => (hs x hx).2
  -- the open sides of the cap
  let el : {x : Space // κ x < 0} ≃ₜ {y : S3 // cap κ y < 0} :=
    capSide (p := fun t => t < 0) (lt_irrefl 0) fun x => cap_stereoInv_neg_iff x
  let eu : {x : Space // 0 < κ x} ≃ₜ {y : S3 // 0 < cap κ y} :=
    capSide (p := fun t => 0 < t) (lt_irrefl 0) fun x => cap_stereoInv_pos_iff x
  let en : {y : S3 // cap κ y < 0} ≃ₜ {y : S3 // 0 < -cap κ y} :=
    (Homeomorph.refl S3).subtype fun y => by simp
  let ec : {y : S3 // 0 ≤ -cap κ y} ≃ₜ {y : S3 // cap κ y ≤ 0} :=
    (Homeomorph.refl S3).subtype fun y => by simp
  have hpu : PathConnectedSpace {y : S3 // 0 < cap κ y} :=
    eu.surjective.pathConnectedSpace eu.continuous
  have hpl : PathConnectedSpace {y : S3 // 0 < -cap κ y} :=
    (el.trans en).surjective.pathConnectedSpace (el.trans en).continuous
  obtain ⟨e, -⟩ := nonempty_homotopyEquiv_pos hc
  obtain ⟨e', -⟩ := nonempty_homotopyEquiv_pos hcn
  have hz : Nonempty {y : S3 | 0 ≤ cap κ y} := ⟨⟨pole, (cap_of_pole pole_apply).ge⟩⟩
  have hz' : Nonempty {y : S3 // 0 ≤ -cap κ y} :=
    ⟨⟨pole, by rw [cap_of_pole pole_apply, neg_zero]⟩⟩
  refine ⟨h.contMDiff_cap, hreg, isConnected_iff_connectedSpace.2 (Surface.IsOfType.connectedSpace hg),
    isPathConnected_iff_pathConnectedSpace.2
      (pathConnectedSpace_of_retract (s := e.invFun) (ρ := e.toFun) e.right_inv),
    ?_, isFreeGroup_of_pos hc fun y => isFreeGroup_of_homotopyEquiv eu.symm.toHomotopyEquiv y huf,
    fun y => isFreeGroup_of_homotopyEquiv ec.symm.toHomotopyEquiv y (isFreeGroup_of_pos hcn fun y =>
      isFreeGroup_of_homotopyEquiv (el.trans en).symm.toHomotopyEquiv y hlf)⟩
  have hp : PathConnectedSpace {y : S3 // 0 ≤ -cap κ y} :=
    pathConnectedSpace_of_retract (s := e'.invFun) (ρ := e'.toFun) e'.right_inv
  exact isPathConnected_iff_pathConnectedSpace.2 (ec.surjective.pathConnectedSpace ec.continuous)

end FurtherProofs.StabilisationBall

end
