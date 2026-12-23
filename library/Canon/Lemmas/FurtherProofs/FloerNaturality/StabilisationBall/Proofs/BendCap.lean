/-
The cap of the standard bend of a half space is a free splitting of genus one.
-/
import Canon.Bridge.Proofs.Heegaard.NodeHandlebodies
import Canon.Bridge.Proofs.Heegaard.Stable.TubeBend
import Canon.Bridge.Proofs.Waldhausen.OpenSides
import Canon.Bridge.Proofs.Waldhausen.SmoothSplitting
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.SmoothHeegaard
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.CapFunction

/-!
# The standard bend

The bend of the lower half space, in the coordinates in which the model of a birth without critical
points is the third coordinate, is the lower side of a function which is the third coordinate outside
a ball.  Its cap is a bend of a hemisphere of the three-sphere, so it is a free splitting of genus one.

## Main definitions and results

* `FurtherProofs.StabilisationBall.bendFun`: the function.
* `FurtherProofs.StabilisationBall.exists_isFlatOutside_bendFun`.
* `FurtherProofs.StabilisationBall.isFreeSplitting_cap_bendFun`.
-/

noncomputable section

open Set Metric Filter Function Topology Canon Canon.Chartwise Bridge Bridge.HeegaardStable Bridge.Stable
  WaldhausenSphere Manifold3
open Canon.BirthModel hiding scale Space
open scoped Manifold ContDiff RealInnerProductSpace

namespace FurtherProofs.StabilisationBall

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The function whose lower side is the standard bend of the lower half space. -/
def bendFun (y : Space) : ℝ := scale * height 1 (-1) 0 (modelCoord.symm y)

/-- Far out the function is the third coordinate. -/
theorem exists_isFlatOutside_bendFun : ∃ R, IsFlatOutside bendFun R := by
  obtain ⟨r, hr⟩ := ((isCompact_closedBall (0 : Space) 46).image
    modelCoord.continuous).isBounded.subset_closedBall 0
  let G : Space ≃ₘ[ℝ] Space := ⟨modelCoord.symm.toEquiv, contDiff_modelCoord_symm.contMDiff,
    contDiff_modelCoord.contMDiff⟩
  have hh := contDiff_height 1 (-1) 0
  refine ⟨max 1 (r + 1), by positivity, contDiff_const.mul (hh.comp contDiff_modelCoord_symm),
    fun x hx => ?_, fun x hx => ?_⟩
  · have h0 : height 1 (-1) 0 (modelCoord.symm x) = 0 :=
      (mul_eq_zero.1 hx).resolve_left scale_pos.ne'
    have h1 := fderiv_comp_ne_zero hh G (x := x) (fderiv_height_ne_zero h0)
    have hd : HasFDerivAt (fun y => height 1 (-1) 0 (G y)) _ x :=
      ((hh.comp G.contDiff).differentiable (by simp) x).hasFDerivAt
    rw [show bendFun = fun y => scale * height 1 (-1) 0 (G y) from rfl, (hd.const_mul scale).fderiv,
      smul_ne_zero_iff]
    exact ⟨scale_pos.ne', h1⟩
  · have h46 : 46 < ‖modelCoord.symm x‖ := by
      by_contra! hle
      have := mem_closedBall_zero_iff.1 (hr ⟨_, mem_closedBall_zero_iff.2 hle,
        modelCoord.apply_symm_apply x⟩)
      linarith [le_max_right 1 (r + 1)]
    rw [bendFun, height_zero_eq_flat _ _ (by nlinarith), ← (modelCoord_apply _).2.2,
      modelCoord.apply_symm_apply]

/-- A function with the sides of a free splitting, up to a homeomorphism, is one of the same genus. -/
theorem isFreeSplitting_of_homeomorph {N : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    {h k : N → ℝ} {g : ℕ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hk : IsFreeSplitting k)
    (hg : HasGenus k g) (e : N ≃ₜ N) (h1 : ∀ x, 0 ≤ h x ↔ 0 ≤ k (e x))
    (h2 : ∀ x, h x ≤ 0 ↔ k (e x) ≤ 0) : IsFreeSplitting h ∧ HasGenus h g := by
  have h3 : ∀ x, h x = 0 ↔ k (e x) = 0 := fun x => by
    rw [le_antisymm_iff, le_antisymm_iff, h1, h2]
  let e₁ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ k x} := e.subtype h1
  let e₂ : {x // h x ≤ 0} ≃ₜ {x // k x ≤ 0} := e.subtype h2
  let e₃ : {x // h x = 0} ≃ₜ {x // k x = 0} := e.subtype h3
  have hp₁ : PathConnectedSpace {x // 0 ≤ k x} :=
    isPathConnected_iff_pathConnectedSpace.1 hk.isPathConnected_nonneg
  have hp₂ : PathConnectedSpace {x // k x ≤ 0} :=
    isPathConnected_iff_pathConnectedSpace.1 hk.isPathConnected_nonpos
  have hp₃ : ConnectedSpace {x // k x = 0} :=
    isConnected_iff_connectedSpace.1 hk.isConnected_zeros
  exact ⟨⟨hh, hreg,
    isConnected_iff_connectedSpace.2 (e₃.symm.surjective.connectedSpace e₃.symm.continuous),
    isPathConnected_iff_pathConnectedSpace.2
      (e₁.symm.surjective.pathConnectedSpace e₁.symm.continuous),
    isPathConnected_iff_pathConnectedSpace.2
      (e₂.symm.surjective.pathConnectedSpace e₂.symm.continuous),
    fun x => isFreeGroup_of_homotopyEquiv e₁.toHomotopyEquiv x hk.isFreeGroup_nonneg,
    fun x => isFreeGroup_of_homotopyEquiv e₂.toHomotopyEquiv x hk.isFreeGroup_nonpos⟩,
    Surface.IsOfType.of_homeomorph hg e₃.symm⟩

/-- The standard bend of the low side of a node in a parametrised ball is, up to a homeomorphism, the
side of a free splitting of the next genus. -/
theorem exists_isFreeSplitting_bend {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    {N : SplittingNode M} {φ : Space → M.carrier} (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ)
    (hinj : Injective φ) {V : Set M.carrier} (hU : ∀ y, φ y ∈ N.middle.lowSide ↔ y 2 < 0)
    (hV : ∀ y, φ y ∈ V ↔ bendFun y < 0) (hout : ∀ x ∉ range φ, (x ∈ V ↔ x ∈ N.middle.lowSide)) :
    ∃ (k : M.carrier → ℝ) (e : M.carrier ≃ₜ M.carrier), IsFreeSplitting k ∧
      HasGenus k (N.genus + 1) ∧ (∀ x, x ∈ closure V ↔ 0 ≤ k (e x)) ∧ ∀ x, x ∈ Vᶜ ↔ k (e x) ≤ 0 := by
  obtain ⟨e₀, he₀, he₀t, he₀s, he₀φ⟩ := exists_chart_of_isLocalDiffeomorph hφ hinj
  set e := e₀.transHomeomorph modelCoord.symm
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier :=
    transHomeomorph_mem_maximalAtlas_of_contDiff he₀ _ contDiff_modelCoord_symm contDiff_modelCoord
  have het : e.target = univ := by simp [e, he₀t]
  have hes : e.source = range φ := by simp [e, he₀s]
  have hsymm : ∀ p, e.symm p = φ (modelCoord p) := fun p => by simp [e, he₀φ]
  have hleft : ∀ x ∈ e.source, φ (modelCoord (e x)) = x := fun x hx => by
    rw [← hsymm, e.left_inv hx]
  have hbend : IsBend N.middle.lowSide V := by
    refine ⟨e, he, het ▸ subset_univ _, fun x hx => ⟨?_, ?_⟩, fun x hx => hout x (hes ▸ hx)⟩
    · rw [← hleft x hx, hU, (modelCoord_apply _).2.2, hleft x hx, mul_neg_iff]
      have := scale_pos
      constructor
      · rintro (h | h)
        exacts [h.2, absurd h.1 this.not_gt]
      · exact fun h => .inl ⟨this, h⟩
    · rw [← hleft x hx, hV, bendFun, modelCoord.symm_apply_apply, hleft x hx, mul_neg_iff]
      have := scale_pos
      constructor
      · rintro (h | h)
        exacts [h.2, absurd h.1 this.not_gt]
      · exact fun h => .inl ⟨this, h⟩
  obtain ⟨N', hN', hV'⟩ := hbend.exists_node (Relation.ReflTransGen.refl)
  obtain ⟨d, -, hd, hdc, -⟩ := exists_isIsotopyEnd_of_isFlowMovable hV'
  obtain ⟨k, hk, hkg, h₁, h₂⟩ := exists_isFreeSplitting (isSmoothHeegaardSplitting_node N')
  refine ⟨k, d.toHomeomorph, hk, hN' ▸ hkg, fun x => ?_, fun x => ?_⟩
  · have h3 : d x ∈ d '' closure V ↔ x ∈ closure V := d.injective.mem_set_image
    rw [← h3, hdc, ← h₁]
    rfl
  · have h3 : d x ∈ d '' V ↔ x ∈ V := d.injective.mem_set_image
    rw [mem_compl_iff, ← h3, hd, ← mem_compl_iff, ← h₂]
    rfl

/-- **The cap of the standard bend** is a free splitting of genus one. -/
theorem isFreeSplitting_cap_bendFun :
    IsFreeSplitting (cap bendFun) ∧ HasGenus (cap bendFun) 1 := by
  have hfin : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hconn : ConnectedSpace orientedSphereThree.carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 zero_le_one)
  obtain ⟨R, hR⟩ := exists_isFlatOutside_bendFun
  -- the hemispheres
  let v : S3 := ⟨EuclideanSpace.single 2 (-1), by simp⟩
  have hin : ∀ x : S3, ⟪x.1, v.1⟫ = -x.1 2 := fun x => by
    simp [v, EuclideanSpace.inner_single_right]
  obtain ⟨N, hN, -, hcompl⟩ := exists_node_of_isSmoothHeegaardSplitting (M := orientedSphereThree)
    (isSmoothHeegaardSplitting_hemispheres v)
  have hU : ∀ x : orientedSphereThree.carrier, x ∈ N.middle.lowSide ↔ (show S3 from x).1 2 < 0 :=
    fun x => by
      have h1 : x ∈ N.middle.lowSideᶜ ↔ ⟪(show S3 from x).1, v.1⟫ ≤ 0 := Set.ext_iff.1 hcompl x
      rw [hin] at h1
      refine ⟨fun hx => not_le.1 fun hle => h1.2 (neg_nonpos.2 hle) hx, fun hx => by_contra fun hx'
          => ?_⟩
      exact (h1.1 hx').not_gt (neg_pos.2 hx)
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Knot.stereoInv : Space → S3) := fun x =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 3))
      (Eventually.of_forall fun y => Knot.contMDiff_stereoInv y) (Knot.mfderiv_stereoInv_bijective x)
  have hlast : ∀ y : Space, (Knot.stereoInv y).1 2 < 0 ↔ y 2 < 0 := fun y => by
    have h1 : 0 < ‖y‖ ^ 2 + 1 := by positivity
    have h2 : (Knot.stereoInv y).1 2 = 2 / (‖y‖ ^ 2 + 1) * y 2 := by
      rw [Knot.stereoInv_apply]
      simp
      exact mul_div_right_comm _ _ _
    rw [h2]
    have h3 : 0 < 2 / (‖y‖ ^ 2 + 1) := by positivity
    constructor
    · intro h
      by_contra! hle
      exact (mul_nonneg h3.le hle).not_gt h
    · exact fun h => mul_neg_of_pos_of_neg h3 h
  obtain ⟨k, e, hk, hkg, h₁, h₂⟩ := exists_isFreeSplitting_bend (M := orientedSphereThree) (N := N) hl
    Knot.stereoInv_injective (V := {y : S3 | cap bendFun y < 0}) (fun y => (hU _).trans (hlast y))
    (fun y => cap_stereoInv_neg_iff y) fun x hx => by
      have h3 : (show S3 from x).1 3 = 1 := by
        by_contra h3
        exact hx (exists_stereoInv_eq h3)
      have h4 : (show S3 from x).1 2 = 0 := by
        rw [eq_of_apply_three h3 pole_apply]
        simp [pole]
      exact iff_of_false (fun h => ((cap_of_pole h3).not_lt h)) fun h => ((hU x).1 h).ne h4
  have hc : IsCompactSide (cap bendFun) := ⟨hR.contMDiff_cap, fun y => hR.mfderiv_cap_ne_zero,
    (isClosed_le continuous_const hR.contMDiff_cap.continuous).isCompact⟩
  have hcl : closure {y : S3 | cap bendFun y < 0} = {y | cap bendFun y ≤ 0} := by
    refine subset_antisymm (closure_lt_subset_le hR.contMDiff_cap.continuous continuous_const)
      fun y (hy : cap bendFun y ≤ 0) => ?_
    rcases hy.lt_or_eq with hy | hy
    · exact subset_closure hy
    · exact hc.zero_mem_closure_neg hy
  let e₀ : {x // k x = 0} ≃ₜ {x // -k x = 0} :=
    (Homeomorph.refl orientedSphereThree.carrier).subtype fun x => by simp
  have hkn : HasGenus (fun x => -k x) 1 :=
    Surface.IsOfType.of_homeomorph (by rwa [HasGenus, hN, zero_add] at hkg) e₀
  refine isFreeSplitting_of_homeomorph (N := orientedSphereThree.carrier) hR.contMDiff_cap
    (fun y => hR.mfderiv_cap_ne_zero) hk.neg hkn e (fun x => ?_) fun x => ?_
  · rw [neg_nonneg, ← h₂ x]
    exact not_lt.symm
  · rw [neg_nonpos, ← h₁ x]
    exact (Set.ext_iff.1 hcl x).symm

end FurtherProofs.StabilisationBall

end
