import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.Generators
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Fields.Proofs.FillingTunnels
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Geometry.Proofs.Member

/-!
# The structure of two generators

Let the ends of the trace of a saddle flow be fillings of one knot, the outgoing the crossing of
the incoming, and let the fillings share tunnels, surface and lower circles, with upper circles
that are graphs in the bands of the tunnels.  Two generators whose points are joined by short
arcs of the lower circles off lines above the graphs then give glued fields, whose structure
restricts to their classes.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.crossMap_back_eq_fillingChange`: the
  crossing back.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.exists_joinData_of_generators`: the
  structure. -/

open Set Filter Function Topology Metric Manifold Bundle Module

open Canon (coreCircle)

open Bridge (tunnelCylinder isCompact_tunnelCylinder)

open FloerAnalysis (RestrictsTo)

open FloerAnalysis.Surgery (Filling SurfaceCollar tunnelExterior tunnelExterior_subset_complement)
open FurtherProofs.DInvariant.FloerAnalysis.Surgery (IsTriangleCoordinates
  isSmoothEmbedding_level_comp)

open FloerAnalysis.SpinClass FloerAnalysis.SpinClass.LowerFlow FloerAnalysis.Isotopy

open HeegaardFloer HeegaardFloer.IsGeneratorSpinClass Manifold3 Manifold3.TunnelFilling

open PoleDegree EulerVect FloerAnalysis.Diag

open scoped Manifold ContDiff Real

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
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {p₀ q₀ r₀ s₀ p₁ q₁ r₁ s₁ : ℤ}
  (S : IsSaddleFlow W ι φ X b p κ κ' oU C C')
  (F₀ : Filling oY T p₀ q₀ r₀ s₀ M.carrier M.orientation)
  (F₁ : Filling oY T p₁ q₁ r₁ s₁ N.carrier N.orientation)
  (hcore : F₀.coreCircle = coreCircle (lowFoot φ κ b))
  (hcross : ∀ y, F₁.e y = crossMap φ κ κ' (F₀.e y))

omit [T2Space U] in
include S hcore hcross in
/-- **The crossing back is the change of filling.** -/
theorem crossMap_back_eq_fillingChange {z : N.carrier} (hz : z ∈ range F₁.e) :
    z ∉ coreCircle (highFoot φ κ' b) ∧ crossMap φ κ' κ z = fillingChange F₁ F₀ z := by
  obtain ⟨y, rfl⟩ := hz
  have hy : F₀.e y ∉ coreCircle (lowFoot φ κ b) := by
    rw [← hcore]
    rintro ⟨t, ht⟩
    exact SurgeryData.core_notMem_range F₀.isOpenEmbedding.isInducing
      (fun _ : Fin 1 => F₀.contMDiff_h.continuous) F₀.glue' 0 t ⟨y, ht.symm⟩
  rw [← F₁.extend_apply, fillingChange_extend F₁ F₀ y.2, F₁.extend_apply, F₀.extend_apply, hcross]
  exact S.crossMap_back hy

/-- The differential in frames depends only on the germ of the map. -/
theorem frameChange_congr {M' N' : Type} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
    {e' : Fin 3 → (x : M') → TangentSpace (𝓡 3) x}
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    {e : Fin 3 → (x : N') → TangentSpace (𝓡 3) x} {Ψ Ψ' : N' → M'} {x : N'}
    (h : Ψ =ᶠ[𝓝 x] Ψ') (v : ℝ × ℂ) :
    frameChange he' e Ψ x v = frameChange he' e Ψ' x v := by
  show FloerAnalysis.SpinClass.frameMap he' (Ψ x) (mfderiv (𝓡 3) (𝓡 3) Ψ x _) =
    FloerAnalysis.SpinClass.frameMap he' (Ψ' x) (mfderiv (𝓡 3) (𝓡 3) Ψ' x _)
  rw [h.mfderiv_eq, h.eq_of_nhds]

include S hcore hcross in
/-- **The structure of two generators.**  The fields, the homotopy and the lifts of
`exists_homotopy_generators` on the fillings come with glued fields that restrict to the classes
of the generators and follow the homotopy off the open solid torus. -/
theorem exists_joinData_of_generators (FM : InstantonFloer.Closed.OrientedFrame M.orientation)
    (FN : InstantonFloer.Closed.OrientedFrame N.orientation) (g : Metric4 W.carrier) {t : ℕ}
    {χ : Fin t → EuclideanSpace ℝ (Fin 3) → Y} (hχ : IsTunnelCharts T.closedTube χ) {X₀ : Type}
    [TopologicalSpace X₀] [T2Space X₀] [CompactSpace X₀]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X₀] [IsManifold (𝓡 2) ∞ X₀]
    {oX : Manifold.Orientation (𝓡 2) X₀} {Col : X₀ × ℝ → Y}
    (hCol : SurfaceCollar oY T χ oX Col) {Sf : Type} [TopologicalSpace Sf] [ChartedSpace ℂ Sf]
    [RiemannSurface Sf] [CompactSpace Sf] [PreconnectedSpace Sf] [Nonempty Sf]
    (Φ : Sf ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X₀) {a₀ θ₀ R₀ : ℝ} {G : Fin t → ℝ × ℝ → Sf} {A : ℝ × ℝ → Sf}
    (H : IsTriangleCoordinates T χ (level Col ∘ Φ) a₀ θ₀ R₀ G A)
    -- the circles
    {a c c' : Fin (t + 1) → Circle → Sf} (ha : CurveFamily.IsCurveFamily a)
    (hc : CurveFamily.IsCurveFamily c) (hc' : CurveFamily.IsCurveFamily c')
    (hbound : ∀ i, Bridge.BoundsSingularDisc (tunnelExterior T χ)
      ((level Col ∘ Φ) '' range (a i)))
    {f f' : Fin t → ℝ → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hf' : ∀ j, ContDiff ℝ ∞ (f' j))
    (hfp : ∀ j, Periodic (f j) (2 * π)) (hfp' : ∀ j, Periodic (f' j) (2 * π)) {bd h : Fin t → ℝ}
    (hbd : ∀ j, 0 < bd j) (hh : ∀ j, h j < 1) (hfb : ∀ j θ, |f j θ| + bd j ≤ h j)
    (hfb' : ∀ j θ, |f' j θ| + bd j ≤ h j)
    {Gc Gc' : Fin (t + 1) → ℝ × ℝ → Sf} (hGc : ∀ i, IsBand (Gc i)) (hGc' : ∀ i, IsBand (Gc' i))
    (hGc0 : ∀ i θ, c i (Circle.exp θ) = Gc i (θ, 0))
    (hGc0' : ∀ i θ, c' i (Circle.exp θ) = Gc' i (θ, 0))
    (hGce : ∀ j, Gc j.castSucc = fun q => G j (q.1, f j q.1 + bd j * q.2))
    (hGce' : ∀ j, Gc' j.castSucc = fun q => G j (q.1, f' j q.1 + bd j * q.2))
    {z : Sf} (hza : ∀ i, z ∉ range (a i)) (hzc : ∀ j, z ∉ range (c j))
    (hzc' : ∀ j, z ∉ range (c' j))
    (hGcn : ∀ i ∉ range (Fin.castSucc : Fin t → _), ∀ q : ℝ × ℝ, |q.2| < 1 →
      Gc i q ≠ z ∧ ∀ l φ, Gc i q = c l φ → q.2 = 0)
    (hGcn' : ∀ i ∉ range (Fin.castSucc : Fin t → _), ∀ q : ℝ × ℝ, |q.2| < 1 →
      Gc' i q ≠ z ∧ ∀ l φ, Gc' i q = c' l φ → q.2 = 0)
    -- the generators
    {x y : Fin (t + 1) → Sf} (πx πy : Equiv.Perm (Fin (t + 1))) {s s' : Fin (t + 1) → ℝ}
    (hxa : ∀ k, a k (Circle.exp (s k)) = x k) (hya : ∀ k, a k (Circle.exp (s' k)) = y k)
    (hxc : ∀ k, x (πx k) ∈ range (c k)) (hyc : ∀ k, y (πy k) ∈ range (c' k))
    (hst : ∀ k, |s k - s' k| < 2 * π)
    (harc : ∀ k, ∀ θ ∈ uIcc (s k) (s' k), ∀ j τ, a k (Circle.exp θ) ≠ G j (τ, h j))
    (hxG : ∀ k j τ u, |u| ≤ h j → x k = G j (τ, u) → u = f j τ)
    (hyG : ∀ k j τ u, |u| ≤ h j → y k = G j (τ, u) → u = f' j τ)
    (hzG : ∀ j τ u, |u| ≤ h j → z ≠ G j (τ, u))
    {Ga : Fin (t + 1) → ℝ × ℝ → Sf} (hGa : ∀ i, IsBand (Ga i))
    (hGa0 : ∀ i θ, a i (Circle.exp θ) = Ga i (θ, 0))
    (hGaz : ∀ i (q : ℝ × ℝ), |q.2| < 1 → Ga i q ≠ z)
    (hGad : ∀ i j (q q' : ℝ × ℝ), |q.2| < 1 → |q'.2| < 1 → Ga i q = Ga j q' → i = j)
    {Wn : Set Sf} (hWn : IsOpen Wn) (hzW : z ∈ Wn)
    (harcW : ∀ k, ∀ θ ∈ uIcc (s k) (s' k), a k (Circle.exp θ) ∈ Wn)
    {Wx Wy : Set Sf} (hWx : IsOpen Wx) (hWy : IsOpen Wy) (hzWx : z ∈ Wx) (hzWy : z ∈ Wy)
    (hxW : ∀ k, x k ∈ Wx) (hyW : ∀ k, y k ∈ Wy) {d₀ : ℝ} (hd₀ : 0 < d₀)
    {sx : Manifold.VectorFieldClass (𝓡 3) M.carrier}
    {sy : Manifold.VectorFieldClass (𝓡 3) N.carrier}
    (hsx : IsGeneratorSpinClass (F₀.lowerBody χ) (F₀.upperBody χ)
      (fun i => (F₀.extend ∘ level Col ∘ Φ) ∘ a i) (fun j => (F₀.extend ∘ level Col ∘ Φ) ∘ c j)
      ((F₀.extend ∘ level Col ∘ Φ) z) ((F₀.extend ∘ level Col ∘ Φ) ∘ x) sx)
    (hsy : IsGeneratorSpinClass (F₁.lowerBody χ) (F₁.upperBody χ)
      (fun i => (F₁.extend ∘ level Col ∘ Φ) ∘ a i) (fun j => (F₁.extend ∘ level Col ∘ Φ) ∘ c' j)
      ((F₁.extend ∘ level Col ∘ Φ) z) ((F₁.extend ∘ level Col ∘ Φ) ∘ y) sy) :
    let D := traceModelOfFlow S FM FN
    let Ψ := fillingChange F₁ F₀
    let ι₁ := F₁.extend ∘ level Col ∘ Φ
    Ψ ∘ ι₁ = F₀.extend ∘ level Col ∘ Φ ∧
    ∃ (w : ∀ q : M.carrier, TangentSpace (𝓡 3) q) (w' : ∀ q : N.carrier, TangentSpace (𝓡 3) q)
      (_ : IsCompatibleField (F₀.lowerBody χ) (F₀.upperBody χ) (fun i => (Ψ ∘ ι₁) ∘ a i)
        (fun j => (Ψ ∘ ι₁) ∘ c j) w)
      (_ : IsCompatibleField (F₁.lowerBody χ) (F₁.upperBody χ) (fun i => ι₁ ∘ a i)
        (fun j => ι₁ ∘ c' j) w')
      (u : ∀ q : M.carrier, TangentSpace (𝓡 3) q)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
      (u' : ∀ q : N.carrier, TangentSpace (𝓡 3) q)
      (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u'),
      Manifold.VectorFieldClass.mk u hu = sx ∧ Manifold.VectorFieldClass.mk u' hu' = sy ∧
      (∀ q ∉ Wn, u (Ψ (ι₁ q)) = w (Ψ (ι₁ q)) ∧ u' (ι₁ q) = w' (ι₁ q)) ∧
      (∀ q ∉ Wx, u (Ψ (ι₁ q)) = w (Ψ (ι₁ q))) ∧ (∀ q ∉ Wy, u' (ι₁ q) = w' (ι₁ q)) ∧
      (∃ (ξa ξc ξc' : Fin (t + 1) → ℤ) (d : ℝ), 0 < d ∧ d ≤ 1 / 4 ∧ d ≤ d₀ ∧
        (∀ i, (ξa i = 1 ∨ ξa i = -1) ∧ (ξc i = 1 ∨ ξc i = -1) ∧ (ξc' i = 1 ∨ ξc' i = -1)) ∧
        (∀ i τ e (σ : ℤ), e ∈ Icc d (1 / 4) → σ = 1 ∨ σ = -1 →
          u (Ψ (ι₁ (Ga i (τ, σ * e)))) = w (Ψ (ι₁ (Ga i (τ, σ * e)))) ∧
          u (Ψ (ι₁ (Gc i (τ, σ * e)))) = w (Ψ (ι₁ (Gc i (τ, σ * e)))) ∧
          u' (ι₁ (Ga i (τ, σ * e))) = w' (ι₁ (Ga i (τ, σ * e))) ∧
          u' (ι₁ (Gc' i (τ, σ * e))) = w' (ι₁ (Gc' i (τ, σ * e)))) ∧
        (∀ i, ∀ q : ℝ × ℝ, |q.2| < 1 → ∀ G₀ ξ,
          (G₀, ξ) ∈ ({(Ga i, ξa i), (Gc i, ξc i), (Gc' i, ξc' i)} :
            Set ((ℝ × ℝ → Sf) × ℤ)) →
          0 < (ξ : ℝ) * triple
            (frameMap FM.isFrame ((Ψ ∘ ι₁) (G₀ q)) (w ((Ψ ∘ ι₁) (G₀ q))))
            (bandVel (Ψ ∘ ι₁) (fun q => frameMap FM.isFrame q) G₀ q (1, 0))
            (bandVel (Ψ ∘ ι₁) (fun q => frameMap FM.isFrame q) G₀ q (0, 1))) ∧
        (∀ r : M.carrier → ℂ × ℂ, ContinuousOn r (F₀.lowerBody χ) →
          (∀ q ∈ F₀.lowerBody χ, IsSpinor (frameMap FM.isFrame q (u q)) (r q) ∧ r q ≠ 0) →
          ∀ i, HasSideTurns (Ψ ∘ ι₁) (fun q => frameMap FM.isFrame q) (Ga i) (ξa i) d r) ∧
        (∀ r : M.carrier → ℂ × ℂ, ContinuousOn r (F₀.upperBody χ) →
          (∀ q ∈ F₀.upperBody χ, IsSpinor (frameMap FM.isFrame q (u q)) (r q) ∧ r q ≠ 0) →
          ∀ i, HasSideTurns (Ψ ∘ ι₁) (fun q => frameMap FM.isFrame q) (Gc i) (ξc i) d r) ∧
        (∀ r : N.carrier → ℂ × ℂ, ContinuousOn r (F₁.lowerBody χ) →
          (∀ q ∈ F₁.lowerBody χ, IsSpinor (frameMap FN.isFrame q (u' q)) (r q) ∧ r q ≠ 0) →
          ∀ i, HasSideTurns ι₁ (fun q => frameMap FN.isFrame q) (Ga i) (ξa i) d r) ∧
        ∀ r : N.carrier → ℂ × ℂ, ContinuousOn r (F₁.upperBody χ) →
          (∀ q ∈ F₁.upperBody χ, IsSpinor (frameMap FN.isFrame q (u' q)) (r q) ∧ r q ≠ 0) →
          ∀ i, HasSideTurns ι₁ (fun q => frameMap FN.isFrame q) (Gc' i) (ξc' i) d r) ∧
      ∃ (P : Finset (ℝ × M.carrier)) (J : D.JoinData (P : Set (ℝ × M.carrier)))
        (hP : ∀ v ∈ P, v.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint v))
        (Z : Set (ℝ × M.carrier)) (Hh : ℝ → M.carrier → ℝ × ℂ)
        (R Tl : ℝ × M.carrier → ℂ × ℂ) (e : M.carrier → ℂ),
        J.lowerMap = (fun q => frameMap FM.isFrame q (u q)) ∧
        J.upperMap = (fun q => frameMap FN.isFrame q (u' q)) ∧
        RestrictsTo M.orientation (fun q => W.inCollar (0, q))
          (pairOfFields W.orientation g (TraceModel.gluedFields J hP)).spinC sx ∧
        RestrictsTo N.orientation (fun q => W.outCollar (0, q))
          (pairOfFields W.orientation g (TraceModel.gluedFields J hP)).spinC sy ∧
        Z.Finite ∧ (∀ σ q, (σ, Ψ (ι₁ q)) ∉ Z) ∧ (∀ σ q, (σ, Ψ (ι₁ q)) ∉ P) ∧
        (∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∉ F₀.openTorus,
          J.joining τ q = Hh (max 0 (min 1 (3 * τ - 1))) q) ∧
        ContinuousOn R (Icc 0 1 ×ˢ ((Ψ ∘ ι₁) '' Wnᶜ)) ∧
        ContinuousOn Tl (Icc 0 1 ×ˢ ((Ψ ∘ ι₁) '' Wnᶜ)) ∧
        ContinuousOn e ((Ψ ∘ ι₁) '' Wnᶜ) ∧
        ∀ q ∉ Wn,
          (∀ τ ∈ Icc (0 : ℝ) 1, (IsSpinor (segmentAt τ
              (frameChange FM.isFrame FN.toFun Ψ (ι₁ q) (frameMap FN.isFrame (ι₁ q) (w' (ι₁ q))))
              (frameMap FM.isFrame (Ψ (ι₁ q)) (w (Ψ (ι₁ q))))) (Tl (τ, Ψ (ι₁ q))) ∧
              Tl (τ, Ψ (ι₁ q)) ≠ 0) ∧
            ((τ, Ψ (ι₁ q)) ∉ Z →
              IsSpinor (Hh τ (Ψ (ι₁ q))) (R (τ, Ψ (ι₁ q))) ∧ R (τ, Ψ (ι₁ q)) ≠ 0)) ∧
          R (1, Ψ (ι₁ q)) = Tl (0, Ψ (ι₁ q)) ∧
          R (0, Ψ (ι₁ q)) = (Complex.exp (e (Ψ (ι₁ q))) * (Tl (1, Ψ (ι₁ q))).1,
            Complex.exp (e (Ψ (ι₁ q))) * (Tl (1, Ψ (ι₁ q))).2) := by
  intro D Ψ ι₁
  have hmem : ∀ q, (level Col ∘ Φ) q ∈ K.complement := fun q => hCol.mem_complement _
  have hΨι : Ψ ∘ ι₁ = F₀.extend ∘ level Col ∘ Φ := fillingChange_comp F₁ F₀ hmem
  refine ⟨hΨι, ?_⟩
  obtain ⟨w, hw, v, hv, hball, rfl⟩ := FloerAnalysis.SpinBalls.isGeneratorSpinClass_iff.1 hsx
  obtain ⟨w', hw', v', hv', hball', rfl⟩ := FloerAnalysis.SpinBalls.isGeneratorSpinClass_iff.1 hsy
  obtain ⟨hι, hemb, hdι, hr⟩ := fillingSurface_spec F₁ hχ hCol Φ
  obtain ⟨hι', hemb', hdι', hr'⟩ := fillingSurface_spec F₀ hχ hCol Φ
  rw [← hΨι] at hι' hemb' hdι' hr' hw
  have hball₀ : FloerAnalysis.SpinBalls.IsBallChange w (Ψ (ι₁ z)) (Ψ ∘ ι₁ ∘ x) v := by
    have e : Ψ ∘ ι₁ ∘ x = (F₀.extend ∘ level Col ∘ Φ) ∘ x := by rw [← hΨι]; rfl
    rw [e, show Ψ (ι₁ z) = (F₀.extend ∘ level Col ∘ Φ) z from congrFun hΨι z]
    exact hball
  set V : Set N.carrier := F₁.lowerBody χ ∪ ⋃ j, (F₁.extend ∘ χ j) '' tunnelCylinder
  have hVr : V ⊆ range F₁.e := union_subset (lowerBody_subset_range F₁)
    (iUnion_subset fun j => image_extend_chart_subset F₁ hχ j)
  have hVb := fun q (hq : q ∈ range F₁.e) =>
    crossMap_back_eq_fillingChange S F₀ F₁ hcore hcross hq
  have hΨV : crossMap φ κ' κ '' V = Ψ '' V := image_congr fun q hq => (hVb q (hVr hq)).2
  have hK : F₀.openTorusᶜ ⊆ crossMap φ κ' κ '' V := by
    rw [hΨV, image_fillingChange_lower F₁ hχ F₀]
    exact compl_openTorus_subset F₀ hχ
  obtain ⟨S₀, hS₀, hmk⟩ := exists_joinData_of_joined_fields S FM FN F₀ hcore hK
    (fun q hq => (hVb q (hVr hq)).1) g
  have hΨH : Ψ '' F₁.lowerBody χ = F₀.lowerBody χ :=
    image_fillingChange F₁ F₀ tunnelExterior_subset_complement
  have : IsManifold 𝓘(ℝ, ℂ) ∞ Sf := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have hlev : Topology.IsEmbedding (level Col ∘ Φ) :=
    (isSmoothEmbedding_level_comp hCol.isLocalDiffeomorph hCol.injective Φ).isEmbedding
  obtain ⟨u, hu, u', hu', hmu, hmu', hout, houtx, houty, hturn, hH⟩ := exists_homotopy_generators
    FN.isFrame FM.isFrame (U := range F₁.e) F₁.isOpenEmbedding.isOpen_range
    (contMDiffOn_fillingChange F₁ F₀) (injOn_fillingChange F₁ F₀)
    (det_frameChange_fillingChange F₁ F₀ FN.isFrame FM.isFrame FN.positive FM.positive)
    hι hemb hdι hι' hemb' hdι' (lowerBody_union_upperBody F₀ hχ)
    (lowerBody_union_upperBody F₁ hχ) hr' hr (lowerBody_subset_range F₁) hΨH ha hc hc'
    hw hw' hza hzc hzc'
    (fun i => exists_disc_lower F₁ hlev
      (((ha.continuous i).isClosedEmbedding (ha.injective i)).isEmbedding) (hbound i))
    (idx := Fin.castSucc) (idx' := Fin.castSucc) H.isBand hf hf' hfp hfp' hbd hh hfb hfb'
    hGc hGc' hGc0 hGc0' hGce hGce' hGcn hGcn' (isCompact_tunnelCylinder) (p₀ := 0)
    (by simp [tunnelCylinder])
    starConvex_tunnelCylinder (fun j => continuousOn_extend_chart F₁ hχ j)
    (fun j => injOn_extend_chart F₁ hχ j) (fun j => image_extend_chart_subset F₁ hχ j)
    (pairwise_disjoint_extend_chart F₁ hχ)
    (fun j => exists_disc_line F₁ hχ hCol Φ H F₀ j (abs_lt.2 ⟨by
      linarith [abs_nonneg (f j 0), hfb j 0, hbd j], hh j⟩))
    (fun j ρ hρ hρ0 hw => exists_log_line F₁ hχ hCol Φ H j (abs_lt.2 ⟨by
      linarith [abs_nonneg (f j 0), hfb j 0, hbd j], hh j⟩) hρ hρ0 hw)
    πx πy hxa hya hxc hyc hst harc hxG hyG hzG hGa hGa0 hGaz hGad hWn hzW harcW hWx hWy hzWx hzWy
    hxW hyW hd₀ hv hv' hball₀ hball'
  refine ⟨w, w', hw, hw', u, hu, u', hu', hmu, hmu', hout, houtx, houty, hturn, ?_⟩
  have hS : interior (range (Ψ ∘ ι₁) ∪ S₀) = ∅ := by
    rw [interior_union_isClosed_of_interior_empty (isCompact_range hι'.continuous).isClosed hS₀,
      hΨι, interior_fillingSurface F₀ hCol Φ]
  obtain ⟨Z, Hh, hZ, hZS', hHc, hH0, hH01, R, Tl, e, hR, hTl, he, hlift⟩ := hH _ hS
  have hZι : ∀ σ q, (σ, Ψ (ι₁ q)) ∉ Z := fun σ q hσ =>
    (hZS' _ hσ).2 (Or.inl ⟨q, rfl⟩)
  have hZS : ∀ v ∈ Z, v.1 ∈ Ioo (0 : ℝ) 1 ∧ v.2 ∉ S₀ := fun v hv =>
    ⟨(hZS' v hv).1, fun h => (hZS' v hv).2 (Or.inr h)⟩
  rw [← hΨV] at hHc hH0
  obtain ⟨P, J, hP, hJa, hJb, h₁, h₂, hPZ, hJj⟩ := hmk u hu u' hu' Z Hh hZ hZS hHc hH0
      fun q hq => by
    have hn : ∀ᶠ q' in 𝓝 q, crossMap φ κ' κ q' = Ψ q' :=
      eventually_of_mem (F₁.isOpenEmbedding.isOpen_range.mem_nhds (hVr hq)) fun q' h' =>
        (hVb q' h').2
    rw [(hVb q (hVr hq)).2, frameChange_congr FM.isFrame hn]
    exact hH01 q hq
  rw [hmu] at h₁
  rw [hmu'] at h₂
  exact ⟨P, J, hP, Z, Hh, R, Tl, e, hJa, hJb, h₁, h₂, hZ, hZι, fun σ q hσ => by
      obtain ⟨τ, hτ⟩ := hPZ _ hσ
      exact hZι τ q hτ, hJj, hR, hTl, he, hlift⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

end
