/-
Positive bands about the upper circles of the meridian filling.
-/
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Lemmas.FloerAnalysis.Diag.Assembly
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Diagram
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.SurfaceBand
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.TriangleTorus
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.UpperCircles
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.RadialBands
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TrivialFilling

/-!
# Bands about the upper circles

On the Riemann surface of a tube with tunnels the band about the meridian is positive, and the
circles around the tunnels have positive bands off the boundary torus.  The surface has genus one
more than the number of tunnels.

## Main results

* `FloerAnalysis.Surgery.SurfaceCollar.isOfType`: the type of the surface.
* `FloerAnalysis.Surgery.SurfaceCollar.exists_frameBands`: the bands.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φ : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}

omit [T2Space X] in
/-- The surface of a tube with tunnels has genus one more than the number of tunnels. -/
theorem SurfaceCollar.isOfType (h : SurfaceCollar oY T φ oX C) (hT : T.PreservesOrientation oY)
    (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ)) :
    _root_.Surface.IsOfType X (t + 1) 0 0 := by
  set F := Filling.meridian hT
  have hι : Topology.IsEmbedding (level (F.extend ∘ C)) := (Continuous.isClosedEmbedding
    ((h.isLocalDiffeomorph_comp F).contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const))
    fun _ _ e => congrArg Prod.fst (h.injective_comp F e)).isEmbedding
  obtain ⟨e₁⟩ := (Bridge.isHeegaardSplitting_of_smooth
    (F.isSmoothHeegaardSplitting hφ hH)).nonempty_homeomorph_inter
  obtain ⟨e₂⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard (t + 1)
  exact _root_.Surface.isOfType_of_homeomorph_standard
    ((hι.toHomeomorph.trans (Homeomorph.setCongr (h.range_level_comp F hφ))).trans (e₁.trans e₂))

omit [T2Space X] [CompactSpace X] in
/-- The band about the meridian is positive. -/
theorem signedArea_pos_of_bandPlane (h : SurfaceCollar oY T φ oX C)
    (hT : T.PreservesOrientation oY) (hφ : IsTunnelCharts T.closedTube φ) {S : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (hΦ : oS.Preserves oX Φ) {G : ℝ × ℝ → S} (hG : IsBand G)
    {a₀ δ : ℝ} (hδ : 0 < δ) (hlev : ∀ x, level C (Φ (G x)) = bandPlane T a₀ δ x)
    (hfeet : T 0 (a₀, (Circle.exp 0 : ℂ)) ∉ ⋃ i, φ i '' closedFeet) :
    ∀ p : ℝ × ℝ, |p.2| < 1 →
      0 < signedArea (bandDeriv G p ((1 : ℝ), (0 : ℝ))) (bandDeriv G p ((0 : ℝ), (1 : ℝ))) := by
  refine (forall_pos_or_forall_neg hG).resolve_right fun hneg => ?_
  have hπ : (2 * π) ≠ 0 := Real.two_pi_pos.ne'
  set L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (2 * π) hπ)).prodCongr
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (2 * π / δ) (div_ne_zero hπ hδ.ne')))
    with hL
  have hLx : ∀ x : ℝ × ℝ, L x = (2 * π * x.1, 2 * π / δ * x.2) := fun x => by
    simp [hL, mul_comm]
  have h0 : L 0 = ((0 : ℝ), (0 : ℝ)) := map_zero L
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (G ∘ L) 0 :=
    (L.toDiffeomorph.isLocalDiffeomorph 0).comp _ _ (hG.isLocalDiffeomorphAt _ (by
      show |(L 0).2| < 1
      simp [h0]))
  have hev : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), level C (Φ ((G ∘ L) y)) = torusPlane T a₀ 0 y := by
    filter_upwards [(L.continuous.snd.abs.tendsto 0).eventually
      (Iio_mem_nhds (show |(L 0).2| < 1 by simp [h0]))] with y hy
    rw [comp_apply, hlev, bandPlane, torusPlane, torusCoord]
    have hy' : |(L y).2| ≤ 1 := le_of_lt hy
    rw [clampParam_of_abs_le hy', hLx]
    simp only [zero_add]
    congr 2
    field_simp
  have hp := signedArea_pos_of_torusPlane hT hφ h hoS hΦ hloc hev
    (by simpa [torusPlane, torusCoord] using hfeet)
  have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (G ∘ L) 0 =
      (bandDeriv G (0, 0)).comp (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) := by
    rw [mfderiv_comp 0 (hG.contMDiff.mdifferentiableAt (by simp))
      L.hasFDerivAt.hasMFDerivAt.mdifferentiableAt, L.hasFDerivAt.hasMFDerivAt.mfderiv, h0]
    rfl
  have hap : ∀ v : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (G ∘ L) 0 v =
      bandDeriv G (0, 0) (2 * π * v.1, 2 * π / δ * v.2) := fun v => by
    rw [hd, ← hLx]
    rfl
  rw [hap, hap, Isotopy.signedArea_map (bandDeriv G (0, 0))] at hp
  simp only [mul_one, mul_zero, sub_zero] at hp
  have hn := hneg (0, 0) (by simp)
  exact absurd hp (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn.le))

/-- **The bands about the upper circles of the meridian filling.**  They are positive and
disjoint, the one about the meridian is the band of the torus, and the others miss the torus. -/
theorem SurfaceCollar.exists_frameBands (h : SurfaceCollar oY T φ oX C)
    (hT : T.PreservesOrientation oY) (hφ : IsTunnelCharts T.closedTube φ) {S : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (hΦ : oS.Preserves oX Φ) {a₀ δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hfeet : ∀ a θ : ℝ, |a - a₀| ≤ 2 * δ →
      T 0 (a, (Circle.exp θ : ℂ)) ∉ ⋃ i, φ i '' closedFeet) :
    ∃ B : Fin (t + 1) → ℝ × ℝ → S, (∀ j, IsBand (B j)) ∧
      (∀ j (p : ℝ × ℝ), |p.2| < 1 →
        0 < signedArea (bandDeriv (B j) p ((1 : ℝ), (0 : ℝ)))
          (bandDeriv (B j) p ((0 : ℝ), (1 : ℝ)))) ∧
      (∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → B i p = B j q → i = j) ∧
      (∀ p, level C (Φ (B (Fin.last t) p)) = bandPlane T a₀ δ p) ∧
      (∀ (i : Fin t) (p : ℝ × ℝ), |p.2| < 1 →
        level C (Φ (B i.castSucc p)) ∉ T.boundaryTorus 0) ∧
      ∀ j, (level C ∘ Φ) '' range (graphCircle (B j) 0) =
        range (upperCircle T φ (fun _ => 0) 1 0 0 1 (fun _ => a₀) j) := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have : CompactSpace S := Φ.symm.toHomeomorph.compactSpace
  have hι : Injective (level C ∘ Φ) := fun x y e =>
    Φ.injective (congrArg Prod.fst (h.injective e))
  obtain ⟨G₀, hG₀, hG₀l⟩ := exists_band h hφ Φ hδ (hδ1.trans_lt (by linarith [Real.pi_gt_three]))
    hfeet
  have hmer : range (slopeLoop T 1 0 0 1 fun _ => a₀) =
      range fun s : ℝ => T 0 (a₀, (Circle.exp s : ℂ)) := by
    have e : ∀ u : Circle, slopeLoop T 1 0 0 1 (fun _ => a₀) u = T 0 (a₀, (u : ℂ)) := fun u => by
      simp [slopeLoop, Circle.exp_arg]
    rw [funext e, ← Circle.exp_surjective.range_comp fun u : Circle => T 0 (a₀, (u : ℂ))]
    rfl
  have hdisj : Disjoint (range (slopeLoop T 1 0 0 1 fun _ => a₀))
      (⋃ i, φ i '' closedFeet) := by
    rw [hmer, disjoint_left]
    rintro _ ⟨s, rfl⟩
    exact hfeet _ _ (by rw [sub_self, abs_zero]; positivity)
  obtain ⟨bX, hb, hbl, hbd, -⟩ := exists_upperCircles h hφ (c := fun _ => (0 : ℝ))
    (fun _ => by simp) (p := 1) (q := 0) (r := 0) (s := 1) (by norm_num)
    (f := fun _ => a₀) contMDiff_const hdisj
  have hbs : ∀ i : Fin t, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Φ.symm ∘ bX i.castSucc) :=
    fun i => isSmoothEmbedding_diffeomorph_comp Φ.symm (hb _)
  have hfam : HeegaardFloer.CurveFamily.IsCurveFamily fun i : Fin t => Φ.symm ∘ bX i.castSucc :=
    TorusChart.isCurveFamily hbs fun i j hij => by
      simp only [range_comp]
      exact (disjoint_image_iff (f := ⇑Φ.symm) Φ.symm.injective).2
        (hbd fun e => hij (Fin.castSucc_inj.1 e))
  have hside : ∀ (i : Fin t) u,
      level C (Φ (Φ.symm (bX i.castSucc u))) = φ i (Surgery.sidePoint 0 u) := fun i u => by
    rw [Φ.apply_symm_apply, hbl]
    simp [upperCircle]
  have hK : IsClosed ((level C ∘ Φ) ⁻¹' T.boundaryTorus 0) := by
    refine IsClosed.preimage ((contMDiff_level h.isLocalDiffeomorph).continuous.comp Φ.continuous)
      ?_
    have e : T.boundaryTorus 0 = T.exterior ∩ T.closedTube := by
      rw [T.exterior_inter_closedTube]
      ext x
      simp [Fin.exists_fin_one]
    rw [e]
    exact T.isClosed_exterior.inter T.isCompact_closedTube.isClosed
  obtain ⟨Gs, hGs, hGpos, hGr, hGK, hGd⟩ := exists_positive_bands
    (γ := fun i s => Φ.symm (bX (Fin.castSucc i) (Circle.exp s)))
    (fun i => (hbs i).contMDiff.comp contMDiff_circleExp)
    (fun i s => by simp only [Circle.exp_add_two_pi])
    (fun i s => by
      refine (RegionIndex.curveVelocity_comp_exp (c := Φ.symm ∘ bX i.castSucc) (hfam.contMDiff i)
        s).trans_ne ?_
      exact hfam.velocity_ne_zero i _)
    (fun i s r e => by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hbs i).isEmbedding.injective e)
      exact ⟨k, by linarith⟩)
    (fun i j hij => (hfam.disjoint hij).mono
      (range_comp_subset_range Circle.exp (Φ.symm ∘ bX i.castSucc))
      (range_comp_subset_range Circle.exp (Φ.symm ∘ bX j.castSucc)))
    hK fun i => disjoint_left.2 fun x ⟨s, hs⟩ hx => by
      subst hs
      refine sideCircle_notMem_boundaryTorus hφ i (show |(0 : ℝ)| < 1 by simp) (Circle.exp s) ?_
      rw [← hside i]
      exact hx
  set B : Fin (t + 1) → ℝ × ℝ → S := Fin.snoc (α := fun _ => ℝ × ℝ → S) Gs G₀ with hBdef
  have hBl : B (Fin.last t) = G₀ := by simp [hBdef]
  have hBc : ∀ i : Fin t, B i.castSucc = Gs i := fun i => by simp [hBdef]
  have hoff : ∀ (i : Fin t) (p : ℝ × ℝ), |p.2| < 1 →
      level C (Φ (B i.castSucc p)) ∉ T.boundaryTorus 0 := fun i p hp hmem =>
    hGK i p hp (by rw [hBc] at hmem; exact hmem)
  have htor : ∀ p, level C (Φ (G₀ p)) ∈ T.boundaryTorus 0 := fun p => by
    rw [hG₀l]
    exact T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe _⟩
  refine ⟨B, fun j => ?_, fun j => ?_, fun i j p q hp hq e => ?_, fun p => by rw [hBl, hG₀l],
    hoff, fun j => ?_⟩
  · induction j using Fin.lastCases with
    | last => rw [hBl]; exact hG₀
    | cast i => rw [hBc]; exact hGs i
  · induction j using Fin.lastCases with
    | last =>
      rw [hBl]
      exact signedArea_pos_of_bandPlane h hT hφ hoS Φ hΦ hG₀ hδ hG₀l
        (hfeet _ _ (by rw [sub_self, abs_zero]; positivity))
    | cast i => rw [hBc]; exact hGpos i
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j => exact (hoff j q hq (e ▸ hBl.symm ▸ htor p)).elim
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact (hoff i p hp (e.symm ▸ hBl.symm ▸ htor q)).elim
      | cast j =>
        rw [hBc, hBc] at e
        exact congrArg Fin.castSucc (hGd i j p q hp hq e)
  · induction j using Fin.lastCases with
    | last =>
      have e : range (graphCircle (B (Fin.last t)) 0) = range fun s => G₀ (s, 0) := by
        rw [hBl, ← Circle.exp_surjective.range_comp (graphCircle G₀ 0)]
        exact congrArg range (funext (graphCircle_zero_exp hG₀))
      simp only [upperCircle, Fin.snoc_last, hmer, e, ← range_comp]
      refine congrArg range (funext fun s => ?_)
      simp [hG₀l, bandPlane, clampParam]
    | cast i =>
      have e : range (graphCircle (B i.castSucc) 0) = range (Φ.symm ∘ bX i.castSucc) := by
        rw [hBc, ← Circle.exp_surjective.range_comp (graphCircle (Gs i) 0),
          ← Circle.exp_surjective.range_comp (Φ.symm ∘ bX i.castSucc)]
        exact (congrArg range (funext (graphCircle_zero_exp (hGs i)))).trans (hGr i)
      rw [e, ← range_comp]
      refine congrArg range (funext fun u => ?_)
      exact ((hside i u).trans (by simp [upperCircle]))

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
