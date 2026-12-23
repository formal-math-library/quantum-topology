import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.Retraction
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.TorusRetraction
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Geometry.Proofs.TraceModelFlow
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Geometry.Restriction

/-!
# The structure of two joined fields

The crossing back of a saddle flow is positive in oriented frames, and the change of frame of the
trace model undoes its differential.  So fields without zeros on the ends that are homotopic along
a part containing the outside of a tube of the core, off finitely many instants, are the ends of
glued fields: their structure restricts to the classes of the two fields.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.crossBack_spec`: the crossing back.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.exists_joinData_of_joined_fields`:
  the structure. -/

open Set Filter Function Topology Manifold Bundle Module

open Canon (coreCircle)

open FurtherProofs.DInvariant.FloerAnalysis (collarFrame)
open FloerAnalysis (RestrictsTo)

open FloerAnalysis.SpinClass (frameMap frameMap_apply frameVector frameCoord frameVector_frameCoord
  frameCoord_frameVector injective_frameMap continuous_frameMap)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

open _root_.FloerTheory.NegativeDefinite _root_.FloerTheory.NegativeDefinite.SpinC

open FurtherProofs.DInvariant

variable {M N : BordismB.ClosedOrientedManifold 3} {U : Type} [TopologicalSpace U] [T2Space U]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U] {W : BordismB M N}
  {ι : U → W.carrier} {φ : ℝ → U → U} {X : U → EuclideanSpace ℝ (Fin 4)} {b : ℂ × ℂ → U} {p : U}
  {κ : M.carrier → U} {κ' : N.carrier → U} {oU : Manifold.Orientation (𝓡 4) U}
  {C : EuclideanHalfSpace 1 × M.carrier → W.carrier}
  {C' : EuclideanHalfSpace 1 × N.carrier → W.carrier}
  [Nonempty M.carrier] [Nonempty N.carrier]
  (S : IsSaddleFlow W ι φ X b p κ κ' oU C C')
  (FM : InstantonFloer.Closed.OrientedFrame M.orientation)
  (FN : InstantonFloer.Closed.OrientedFrame N.orientation)

/-- **The crossing back** is a positive map of the complement of the high core, and the change of
frame of the trace model undoes its differential. -/
theorem crossBack_spec :
    let V := (coreCircle (highFoot φ κ' b))ᶜ
    let Ψ := crossMap φ κ' κ
    let D := traceModelOfFlow S FM FN
    IsOpen V ∧ ContMDiffOn (𝓡 3) (𝓡 3) 1 Ψ V ∧ InjOn Ψ V ∧
      (∀ z ∈ V, 0 < LinearMap.det (frameChange FM.isFrame FN.toFun Ψ z).toLinearMap) ∧
      ∀ z ∈ V, Ψ z ∉ D.core ∧ D.across (Ψ z) = z ∧
        ∀ v, D.transfer (Ψ z) (frameChange FM.isFrame FN.toFun Ψ z v) = v := by
  intro V Ψ D
  set O := orbitCollarsOfFlow S with hO
  have hV : IsOpen V := by
    show IsOpen (coreCircle (highFoot φ κ' b))ᶜ
    rw [← symm_core_orbitCollarsOfFlow S]
    exact O.symm.isClosed_core.isOpen_compl
  have hback : ∀ z ∈ V, Ψ z ∉ D.core ∧ D.across (Ψ z) = z := fun z hz => by
    obtain ⟨hc, he⟩ := S.crossMap_back' hz
    have hc' : Ψ z ∉ D.core := by rwa [traceModelOfFlow_core]
    exact ⟨hc', (traceModelOfFlow_across S FM FN hc').trans he⟩
  refine ⟨hV, fun z hz => ((S.crossMap_back_spec hz).1.of_le (by simp)).contMDiffWithinAt,
    fun z hz z' hz' e => by rw [← (hback z hz).2, ← (hback z' hz').2, e],
    fun z hz => det_frameChange_pos FM.isFrame FN.isFrame (FN.positive z) (FM.positive _)
      (S.crossMap_back_spec hz).2, fun z hz => ⟨(hback z hz).1, (hback z hz).2, fun v => ?_⟩⟩
  obtain ⟨hc, hyz⟩ := hback z hz
  have hΨ := (S.crossMap_back_spec hz).1.mdifferentiableAt (by simp)
  have hA := (O.contMDiffAt_across (y := Ψ z) hc).mdifferentiableAt (by simp)
  have heq : O.across ∘ Ψ =ᶠ[𝓝 z] id :=
    eventually_of_mem (hV.mem_nhds hz) fun z' hz' => (hback z' hz').2
  have hd := heq.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_comp z hA hΨ, mfderiv_id] at hd
  show O.crossFrame FN.isFrame FM.toFun (Ψ z) (frameChange FM.isFrame FN.toFun Ψ z v) = v
  show frameMap FN.isFrame (O.across (Ψ z)) (mfderiv (𝓡 3) (𝓡 3) O.across (Ψ z)
    (frameInv FM.toFun (Ψ z) (frameMap FM.isFrame (Ψ z)
      (mfderiv (𝓡 3) (𝓡 3) Ψ z (frameVectorLinear FN.toFun z v))))) = v
  rw [frameInv_apply, frameMap_apply FM.isFrame, frameVector_frameCoord]
  have hu := DFunLike.congr_fun hd (frameVectorLinear FN.toFun z v)
  erw [hu]
  rw [show O.across (Ψ z) = z from hyz]
  show frameMap FN.isFrame z (frameVectorLinear FN.toFun z v) = v
  rw [frameVectorLinear_apply, frameMap_apply, frameCoord_frameVector]

/-- The coordinates of a field without zeros are continuous and without zeros. -/
theorem continuous_frameMap_field {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {u : ∀ y : Y, TangentSpace (𝓡 3) y}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u) :
    Continuous (fun y => frameMap he y (u y)) ∧ ∀ y, frameMap he y (u y) ≠ 0 :=
  ⟨by simpa only [frameMap_apply] using FloerAnalysis.SpinClass.continuous_frameCoord he hu.1,
    fun y h => hu.2.1 y (injective_frameMap he y (h.trans (map_zero (frameMap he y)).symm))⟩

/-- **Glued fields from a homotopy off the tube of the core.**  There is a set without inner
points, the feet of whose points the zeros of the homotopy have to avoid; outside the tube the
joining is the homotopy. -/
theorem exists_joinData_of_torus {X' : Type} [TopologicalSpace X']
    [ChartedSpace (EuclideanHalfSpace 4) X'] [IsManifold (𝓡∂ 4) ∞ X'] {M' N' : Type}
    [TopologicalSpace M'] [T2Space M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
    [IsManifold (𝓡 3) ∞ M'] [TopologicalSpace N'] {D : TraceModel X' M' N'} (hD : D.IsRegular)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {K₀ : Knot.Link (𝓡 3) Y 1} {oY : Manifold.Orientation (𝓡 3) Y}
    {T : Knot.Tube K₀} {p' q' r' s' : ℤ} {oM : Manifold.Orientation (𝓡 3) M'}
    (Fi : FloerAnalysis.Surgery.Filling oY T p' q' r' s' M' oM) (hcore : D.core = Fi.coreCircle) :
    ∃ S₀ : Set M', interior S₀ = ∅ ∧ ∀ (a : M' → ℝ × ℂ) (b' : N' → ℝ × ℂ)
      (Z : Set (ℝ × M')) (H : ℝ → M' → ℝ × ℂ),
      Continuous a → (∀ y, a y ≠ 0) → Continuous b' → (∀ y, b' y ≠ 0) → Z.Finite →
      (∀ w ∈ Z, w.1 ∈ Ioo (0 : ℝ) 1 ∧ w.2 ∉ S₀) →
      ContinuousOn (fun w : ℝ × M' => H w.1 w.2) (Icc 0 1 ×ˢ Fi.openTorusᶜ) →
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∉ Fi.openTorus, (τ, y) ∉ Z → H τ y ≠ 0) →
      (∀ y ∉ Fi.openTorus, H 0 y = a y ∧ D.transfer y (H 1 y) = b' (D.across y)) →
      ∃ (P : Finset (ℝ × M')) (G : D.JoinData (P : Set (ℝ × M')))
        (_ : ∀ w ∈ P, w.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint w)),
        G.lowerMap = a ∧ G.upperMap = b' ∧ (∀ w ∈ P, ∃ τ, (τ, w.2) ∈ Z) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∉ Fi.openTorus,
          G.joining t y = H (max 0 (min 1 (3 * t - 1))) y := by
  obtain ⟨S₁, r, hS₁, hr, hrU, hr0, hr1, hrK, hrS, hdisj⟩ := Fi.exists_retraction
  rw [← hcore] at hr hrU hr0 hr1 hrK hrS hdisj
  refine ⟨S₁, hS₁, fun a b' Z H ha ha0 hb hb0 hZ hZS hH hH0 hH01 => ?_⟩
  obtain ⟨P, G, hGa, hGb, hGZ, hGj⟩ := D.exists_joinData_of_retraction hr hrU hr0 hr1 (hrK 1) hrS
    hdisj ha ha0 hb hb0 hZ hZS hH hH0 (fun y hy => (hH01 y hy).1) fun y hy => (hH01 y hy).2
  refine ⟨P, G, fun w hw hy => ?_, hGa, hGb, hGZ, fun t ht y hy =>
    hGj y ⟨fun hc => disjoint_left.1 hdisj hy hc, hy⟩
      (fun τ _ => hrK τ y ⟨fun hc => disjoint_left.1 hdisj hy hc, hy⟩) t ht⟩
  obtain ⟨⟨hl, hu⟩, hb, ht, hm⟩ := D.phase_phasePoint (Ioo_subset_Icc_self (G.mem_Ioo w hw)) hy
  exact hD.interior_of_time _ hl hu (ht ▸ hm.1) (by rw [hb, ht]; exact hm.2)

omit [T2Space U] [Nonempty M.carrier] [Nonempty N.carrier] in
/-- **The classes of glued coordinates.**  Where the ends are read in oriented frames, glued
coordinates of two fields give a structure restricting to the classes of the fields. -/
theorem restrictsTo_gluedFields_frameMap {D : TraceModel W.carrier M.carrier N.carrier}
    (hin : ∀ y, W.inCollar (0, y) ∈ D.lower.domain ∧ D.lower.base (W.inCollar (0, y)) = y ∧
      D.lower.time (W.inCollar (0, y)) = 0 ∧
      ((collarFrame (-1) W.inCollar (FloerAnalysis.frameMap FM) (0, y)).inverse
        (D.T (W.inCollar (0, y)))).2 < 0 ∧
      ∀ v, D.lower.read (W.inCollar (0, y)) (mfderiv (𝓡 3) (𝓡∂ 4) (fun y => W.inCollar (0, y)) y
        (FloerAnalysis.frameMap FM y (coordEquiv.symm v))) = v)
    (hout : ∀ y, W.outCollar (0, y) ∈ D.upper.domain ∧ D.upper.base (W.outCollar (0, y)) = y ∧
      D.upper.time (W.outCollar (0, y)) = 0 ∧
      ((collarFrame 1 W.outCollar (FloerAnalysis.frameMap FN) (0, y)).inverse
        (D.T (W.outCollar (0, y)))).2 < 0 ∧
      ∀ v, D.upper.read (W.outCollar (0, y)) (mfderiv (𝓡 3) (𝓡∂ 4) (fun y => W.outCollar (0, y)) y
        (FloerAnalysis.frameMap FN y (coordEquiv.symm v))) = v)
    (g : Metric4 W.carrier) {P : Finset (ℝ × M.carrier)}
    (G : D.JoinData (P : Set (ℝ × M.carrier)))
    (hP : ∀ w ∈ P, w.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint w))
    {u : ∀ q : M.carrier, TangentSpace (𝓡 3) q}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    {u' : ∀ q : N.carrier, TangentSpace (𝓡 3) q}
    (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u')
    (hGa : G.lowerMap = fun q => frameMap FM.isFrame q (u q))
    (hGb : G.upperMap = fun q => frameMap FN.isFrame q (u' q)) :
    RestrictsTo M.orientation (fun y => W.inCollar (0, y))
      (pairOfFields W.orientation g (TraceModel.gluedFields G hP)).spinC
      (Manifold.VectorFieldClass.mk u hu) ∧
    RestrictsTo N.orientation (fun y => W.outCollar (0, y))
      (pairOfFields W.orientation g (TraceModel.gluedFields G hP)).spinC
      (Manifold.VectorFieldClass.mk u' hu') := by
  have h00 : ((0 : EuclideanHalfSpace 1).1 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
  constructor
  · have h := TraceModel.restrictsTo_gluedFields_lower (D := D) (oX := W.orientation) (g := g)
      (F := G) (hP := hP) (FloerAnalysis.isEndFrame_inEnd W (0 : EuclideanHalfSpace 1)
        (FloerAnalysis.isPositiveFrame_frameMap FM))
      (FloerAnalysis.isBoundaryPiece_inEnd W h00) coordEquiv
      (ι := ContinuousMap.id _) (fun y => ⟨(hin y).1, (hin y).2.1, (hin y).2.2.1⟩)
      (fun y => (hin y).2.2.2.2) (fun y => (hin y).2.2.2.1)
    convert h using 2
    funext y
    show u y = FloerAnalysis.frameMap FM y (coordEquiv.symm (G.lowerMap y))
    rw [frameMap_coordEquiv_symm, hGa]
    show u y = frameVector FM.toFun y (frameMap FM.isFrame y (u y))
    rw [frameMap_apply, frameVector_frameCoord]
  · have h := TraceModel.restrictsTo_gluedFields_upper (D := D) (oX := W.orientation) (g := g)
      (F := G) (hP := hP) (FloerAnalysis.isEndFrame_outEnd W (0 : EuclideanHalfSpace 1)
        (FloerAnalysis.isPositiveFrame_frameMap FN))
      (FloerAnalysis.isBoundaryPiece_outEnd W h00) coordEquiv
      (ι := ContinuousMap.id _) (fun y => ⟨(hout y).1, (hout y).2.1, (hout y).2.2.1⟩)
      (fun y => (hout y).2.2.2.2) (fun y => (hout y).2.2.2.1)
    convert h using 2
    funext y
    show u' y = FloerAnalysis.frameMap FN y (coordEquiv.symm (G.upperMap y))
    rw [frameMap_coordEquiv_symm, hGb]
    show u' y = frameVector FN.toFun y (frameMap FN.isFrame y (u' y))
    rw [frameMap_apply, frameVector_frameCoord]

/-- **The structure of two joined fields.**  There is a set without inner points such that fields
without zeros on the ends, homotopic along a part containing the outside of a tube of the core
off finitely many instants with feet off this set, are the ends of glued fields, whose structure
restricts to their classes; outside the tube the joining is the homotopy. -/
theorem exists_joinData_of_joined_fields {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {K₀ : Knot.Link (𝓡 3) Y 1} {oY : Manifold.Orientation (𝓡 3) Y} {T : Knot.Tube K₀}
    {p' q' r' s' : ℤ} {oM : Manifold.Orientation (𝓡 3) M.carrier}
    (Fi : FloerAnalysis.Surgery.Filling oY T p' q' r' s' M.carrier oM)
    (hcore : Fi.coreCircle = coreCircle (lowFoot φ κ b)) {K : Set N.carrier}
    (hK : Fi.openTorusᶜ ⊆ crossMap φ κ' κ '' K) (hKV : K ⊆ (coreCircle (highFoot φ κ' b))ᶜ)
    (g : Metric4 W.carrier) :
    let D := traceModelOfFlow S FM FN
    let Ψ := crossMap φ κ' κ
    ∃ S₀ : Set M.carrier, interior S₀ = ∅ ∧
      ∀ (u : ∀ q : M.carrier, TangentSpace (𝓡 3) q)
        (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
        (u' : ∀ q : N.carrier, TangentSpace (𝓡 3) q)
        (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u')
        (Z : Set (ℝ × M.carrier)) (H : ℝ → M.carrier → ℝ × ℂ), Z.Finite →
        (∀ w ∈ Z, w.1 ∈ Ioo (0 : ℝ) 1 ∧ w.2 ∉ S₀) →
        ContinuousOn (fun w : ℝ × M.carrier => H w.1 w.2) (Icc 0 1 ×ˢ (Ψ '' K)) →
        (∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ Ψ '' K, (τ, y) ∉ Z → H τ y ≠ 0) →
        (∀ z ∈ K, H 0 (Ψ z) = frameMap FM.isFrame (Ψ z) (u (Ψ z)) ∧
          H 1 (Ψ z) = frameChange FM.isFrame FN.toFun Ψ z (frameMap FN.isFrame z (u' z))) →
        ∃ (P : Finset (ℝ × M.carrier)) (G : D.JoinData (P : Set (ℝ × M.carrier)))
          (hP : ∀ w ∈ P, w.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint w)),
          G.lowerMap = (fun q => frameMap FM.isFrame q (u q)) ∧
          G.upperMap = (fun q => frameMap FN.isFrame q (u' q)) ∧
          RestrictsTo M.orientation (fun y => W.inCollar (0, y))
            (pairOfFields W.orientation g (TraceModel.gluedFields G hP)).spinC
            (Manifold.VectorFieldClass.mk u hu) ∧
          RestrictsTo N.orientation (fun y => W.outCollar (0, y))
            (pairOfFields W.orientation g (TraceModel.gluedFields G hP)).spinC
            (Manifold.VectorFieldClass.mk u' hu') ∧
          (∀ v ∈ P, ∃ τ, (τ, v.2) ∈ Z) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∉ Fi.openTorus,
            G.joining t y = H (max 0 (min 1 (3 * t - 1))) y := by
  intro D Ψ
  obtain ⟨-, -, -, -, hback⟩ := crossBack_spec S FM FN
  obtain ⟨S₀, hS₀, hmk⟩ := exists_joinData_of_torus (isRegular_traceModelOfFlow S FM FN) Fi
    ((traceModelOfFlow_core S FM FN).trans hcore.symm)
  refine ⟨S₀, hS₀, fun u hu u' hu' Z H hZ hZS hH hH0 hH01 => ?_⟩
  obtain ⟨ha, ha0⟩ := continuous_frameMap_field FM.isFrame hu
  obtain ⟨hb, hb0⟩ := continuous_frameMap_field FN.isFrame hu'
  obtain ⟨P, G, hP, hGa, hGb, hGZ, hGj⟩ := hmk _ _ Z H ha ha0 hb hb0 hZ hZS
    (hH.mono (prod_mono subset_rfl hK)) (fun τ hτ y hy => hH0 τ hτ y (hK hy)) fun y hy => by
      obtain ⟨z, hz, rfl⟩ := hK hy
      obtain ⟨-, hyz, htr⟩ := hback z (hKV hz)
      refine ⟨(hH01 z hz).1, ?_⟩
      rw [(hH01 z hz).2, htr]
      exact (congrArg (fun q => frameMap FN.isFrame q (u' q)) hyz).symm
  have h0 : (0 : EuclideanHalfSpace 1) = halfLineMk 0 :=
    Manifold.halfLine_ext (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm
  have ej : (fun y => W.inCollar ((0 : EuclideanHalfSpace 1), y)) = ⇑W.inEnd := by
    rw [h0]
    rfl
  have ek : (fun y => W.outCollar ((0 : EuclideanHalfSpace 1), y)) = ⇑W.outEnd := by
    rw [h0]
    rfl
  have hin := traceModelOfFlow_inEnd S FM FN
  have hout := traceModelOfFlow_outEnd S FM FN
  rw [← ej, ← h0] at hin
  rw [← ek, ← h0] at hout
  obtain ⟨h₁, h₂⟩ := restrictsTo_gluedFields_frameMap FM FN hin hout g G hP hu hu' hGa hGb
  exact ⟨P, G, hP, hGa, hGb, h₁, h₂, hGZ, hGj⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

end
