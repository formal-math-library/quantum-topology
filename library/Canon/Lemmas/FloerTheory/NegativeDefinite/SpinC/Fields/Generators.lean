/-
The fields of generators of two diagrams of one exterior, joined on it.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.ArcRects
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.JoinedPair
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.PushedFields
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.ThinPair
import Canon.Lemmas.FloerAnalysis.SpinClass.FieldIndependence

/-!
# The fields of two generators joined on the common exterior

Let two closed manifolds share the lower handlebody and tunnels, carried by a positive map, and
let two diagrams with the same lower circles on one surface have upper circles that are graphs in
the bands of the tunnels.  Let the points of a generator of each diagram lie in arcs of the lower
circles off lines above the graphs.  Then fields of the two generators, equal to the compatible
fields near caps and lines, are homotopic on the common part without zeros off finitely many
instants.  Given a neighbourhood of the arcs and of the base point, both are the compatible
fields on the rest of the surface, the homotopy there is the segment between these run backwards,
and their lifts over the handlebodies turn by sides along the bands of all circles.  Each may be
the compatible field off any neighbourhood of its own tuple and the base point, and on lines of
these bands from any small height on.  So structures
of the two ends are joined over a cobordism with one two-handle (Ozsváth
and Szabó, Holomorphic triangles and invariants for smooth four-manifolds, §2.2).

## Main results

* `FloerTheory.NegativeDefinite.exists_homotopy_generators`
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Filter Function PoleDegree EulerVect FloerAnalysis.SpinClass
  FloerAnalysis.SpinClass.LowerFlow FloerAnalysis.Isotopy HeegaardFloer
  HeegaardFloer.IsGeneratorSpinClass

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- The sheared band has the sign of the band. -/
theorem bandSign_shear_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {S : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}
    {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
    {Γ G : ℝ × ℝ → S} (hΓ : IsBand Γ) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hkp : Periodic k (2 * π)) {b : ℝ} (hb : 0 < b) (hkb : ∀ t, |k t| + b ≤ 1)
    (hG : G = fun p => Γ (p.1, k p.1 + b * p.2)) {ξ ξ' : ℤ} (h1 : ξ = 1 ∨ ξ = -1)
    (h1' : ξ' = 1 ∨ ξ' = -1)
    (h : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξ : ℝ) * triple (L (ι (Γ p)) (w (ι (Γ p))))
      (bandVel ι L Γ p (1, 0)) (bandVel ι L Γ p (0, 1)))
    (h' : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξ' : ℝ) * triple (L (ι (G p)) (w (ι (G p))))
      (bandVel ι L G p (1, 0)) (bandVel ι L G p (0, 1))) : ξ' = ξ := by
  subst hG
  have e1 := h' (0, 0) (by simp)
  rw [triple_bandVel_shear hΓ hk hkp hb hkb] at e1
  have e2 := h (0, k 0 + b * 0) (by
    show |k 0 + b * 0| < 1
    rw [mul_zero, add_zero]
    linarith [hkb 0])
  rcases h1' with e | e <;> rcases h1 with e' | e' <;> rw [e, e'] <;>
    rw [e] at e1 <;> rw [e'] at e2 <;> push_cast at e1 e2 <;> nlinarith

variable {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [PreconnectedSpace S]
  [Nonempty S]

/-- **The fields of the two generators joined.** -/
theorem exists_homotopy_generators {eN : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
    (heN : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ eN univ)
    {eM : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (heM : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ eM univ)
    -- the common part
    {U : Set N} (hU : IsOpen U) {Ψ : N → M} (hΨ : ContMDiffOn (𝓡 3) (𝓡 3) 1 Ψ U)
    (hi : InjOn Ψ U) (hdet : ∀ x ∈ U, 0 < LinearMap.det (frameChange heM eN Ψ x).toLinearMap)
    {ι : S → N} (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hdι : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p))
    (hι' : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (Ψ ∘ ι)) (hemb' : Topology.IsEmbedding (Ψ ∘ ι))
    (hdι' : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (Ψ ∘ ι) p))
    -- the diagrams
    {g : ℕ} {H₁ H₂ : Set M} {H₁' H₂' : Set N} (hH : H₁ ∪ H₂ = univ) (hH' : H₁' ∪ H₂' = univ)
    (hrange : range (Ψ ∘ ι) = H₁ ∩ H₂) (hrange' : range ι = H₁' ∩ H₂') (hHU : H₁' ⊆ U)
    (hΨH : Ψ '' H₁' = H₁) {a c c' : Fin g → Circle → S} (ha : CurveFamily.IsCurveFamily a)
    (hc : CurveFamily.IsCurveFamily c) (hc' : CurveFamily.IsCurveFamily c')
    {w : ∀ q : M, TangentSpace (𝓡 3) q} {w' : ∀ q : N, TangentSpace (𝓡 3) q}
    (hw : IsCompatibleField H₁ H₂ (fun i => (Ψ ∘ ι) ∘ a i) (fun j => (Ψ ∘ ι) ∘ c j) w)
    (hw' : IsCompatibleField H₁' H₂' (fun i => ι ∘ a i) (fun j => ι ∘ c' j) w')
    {z : S} (hza : ∀ i, z ∉ range (a i)) (hzc : ∀ j, z ∉ range (c j))
    (hzc' : ∀ j, z ∉ range (c' j)) (hD : ∀ i, ∃ D : ℂ → N, ContinuousOn D (closedBall 0 1) ∧
      MapsTo D (closedBall 0 1) H₁' ∧ ∀ θ, D (rim θ) = ι (a i (Circle.exp θ)))
    -- the tunnels
    {κ : Type*} [Finite κ] {idx idx' : κ → Fin g}
    {Γ : κ → ℝ × ℝ → S} (hΓ : ∀ j, IsBand (Γ j)) {f f' : κ → ℝ → ℝ}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hf' : ∀ j, ContDiff ℝ ∞ (f' j))
    (hfp : ∀ j, Periodic (f j) (2 * π)) (hfp' : ∀ j, Periodic (f' j) (2 * π)) {b h : κ → ℝ}
    (hb : ∀ j, 0 < b j) (hh : ∀ j, h j < 1) (hfb : ∀ j t, |f j t| + b j ≤ h j)
    (hfb' : ∀ j t, |f' j t| + b j ≤ h j)
    -- the bands of the upper circles
    {Γc Γc' : Fin g → ℝ × ℝ → S} (hΓc : ∀ i, IsBand (Γc i)) (hΓc' : ∀ i, IsBand (Γc' i))
    (hΓc0 : ∀ i θ, c i (Circle.exp θ) = Γc i (θ, 0))
    (hΓc0' : ∀ i θ, c' i (Circle.exp θ) = Γc' i (θ, 0))
    (hΓce : ∀ j, Γc (idx j) = fun p => Γ j (p.1, f j p.1 + b j * p.2))
    (hΓce' : ∀ j, Γc' (idx' j) = fun p => Γ j (p.1, f' j p.1 + b j * p.2))
    (hΓcn : ∀ i ∉ range idx, ∀ p : ℝ × ℝ, |p.2| < 1 →
      Γc i p ≠ z ∧ ∀ l φ, Γc i p = c l φ → p.2 = 0)
    (hΓcn' : ∀ i ∉ range idx', ∀ p : ℝ × ℝ, |p.2| < 1 →
      Γc' i p ≠ z ∧ ∀ l φ, Γc' i p = c' l φ → p.2 = 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} (hC : IsCompact C) {p₀ : E}
    (hp₀ : p₀ ∈ C) (hstar : StarConvex ℝ p₀ C) {φ : κ → E → N}
    (hφc : ∀ j, ContinuousOn (φ j) C) (hφi : ∀ j, InjOn (φ j) C)
    (hφU : ∀ j, φ j '' C ⊆ U) (hφd : Pairwise fun j k => Disjoint (φ j '' C) (φ k '' C))
    (hline : ∀ j, ∃ D : ℂ → N, ContinuousOn D (closedBall 0 1) ∧
      MapsTo D (closedBall 0 1) (φ j '' C) ∧
      (∀ q ∈ closedBall (0 : ℂ) 1, D q ∈ H₂' ∧ Ψ (D q) ∈ H₂) ∧
      ∀ θ, D (rim θ) = ι (Γ j (θ, h j)))
    (hlog : ∀ (j : κ) (ρ : N → ℂ), ContinuousOn ρ (H₁' ∩ φ j '' C) →
      (∀ q ∈ H₁' ∩ φ j '' C, ρ q ≠ 0) → Winds (fun θ => ρ (ι (Γ j (θ, h j)))) 0 →
      ∃ l : N → ℂ, ContinuousOn l (H₁' ∩ φ j '' C) ∧
        ∀ q ∈ H₁' ∩ φ j '' C, Complex.exp (l q) = ρ q)
    -- the generators
    {x y : Fin g → S} (πx πy : Equiv.Perm (Fin g)) {s t : Fin g → ℝ}
    (hxa : ∀ k, a k (Circle.exp (s k)) = x k) (hya : ∀ k, a k (Circle.exp (t k)) = y k)
    (hxc : ∀ k, x (πx k) ∈ range (c k)) (hyc : ∀ k, y (πy k) ∈ range (c' k))
    (hst : ∀ k, |s k - t k| < 2 * π)
    (harc : ∀ k, ∀ θ ∈ uIcc (s k) (t k), ∀ j τ, a k (Circle.exp θ) ≠ Γ j (τ, h j))
    (hxΓ : ∀ k j τ u, |u| ≤ h j → x k = Γ j (τ, u) → u = f j τ)
    (hyΓ : ∀ k j τ u, |u| ≤ h j → y k = Γ j (τ, u) → u = f' j τ)
    (hzΓ : ∀ j τ u, |u| ≤ h j → z ≠ Γ j (τ, u))
    -- the bands of the lower circles and a neighbourhood of the arcs and the base point
    {Γa : Fin g → ℝ × ℝ → S} (hΓa : ∀ i, IsBand (Γa i))
    (hΓa0 : ∀ i θ, a i (Circle.exp θ) = Γa i (θ, 0))
    (hΓaz : ∀ i (p : ℝ × ℝ), |p.2| < 1 → Γa i p ≠ z)
    (hΓad : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → Γa i p = Γa j q → i = j)
    {W : Set S} (hW : IsOpen W) (hzW : z ∈ W)
    (harcW : ∀ k, ∀ θ ∈ uIcc (s k) (t k), a k (Circle.exp θ) ∈ W)
    -- neighbourhoods of the two tuples and a bound on the height of the lines
    {Wx Wy : Set S} (hWx : IsOpen Wx) (hWy : IsOpen Wy) (hzWx : z ∈ Wx) (hzWy : z ∈ Wy)
    (hxW : ∀ k, x k ∈ Wx) (hyW : ∀ k, y k ∈ Wy) {d₀ : ℝ} (hd₀ : 0 < d₀)
    {v : ∀ q : M, TangentSpace (𝓡 3) q} {v' : ∀ q : N, TangentSpace (𝓡 3) q}
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (hv' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v')
    (hball : FloerAnalysis.SpinBalls.IsBallChange w (Ψ (ι z)) (Ψ ∘ ι ∘ x) v)
    (hball' : FloerAnalysis.SpinBalls.IsBallChange w' (ι z) (ι ∘ y) v') :
    ∃ (u : ∀ q : M, TangentSpace (𝓡 3) q)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
      (u' : ∀ q : N, TangentSpace (𝓡 3) q)
      (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u'),
      Manifold.VectorFieldClass.mk u hu = Manifold.VectorFieldClass.mk v hv ∧
      Manifold.VectorFieldClass.mk u' hu' = Manifold.VectorFieldClass.mk v' hv' ∧
      (∀ p ∉ W, u (Ψ (ι p)) = w (Ψ (ι p)) ∧ u' (ι p) = w' (ι p)) ∧
      (∀ p ∉ Wx, u (Ψ (ι p)) = w (Ψ (ι p))) ∧ (∀ p ∉ Wy, u' (ι p) = w' (ι p)) ∧
      (∃ (ξa ξc ξc' : Fin g → ℤ) (d : ℝ), 0 < d ∧ d ≤ 1 / 4 ∧ d ≤ d₀ ∧
        (∀ i, (ξa i = 1 ∨ ξa i = -1) ∧ (ξc i = 1 ∨ ξc i = -1) ∧ (ξc' i = 1 ∨ ξc' i = -1)) ∧
        (∀ i τ e (σ : ℤ), e ∈ Icc d (1 / 4) → σ = 1 ∨ σ = -1 →
          u (Ψ (ι (Γa i (τ, σ * e)))) = w (Ψ (ι (Γa i (τ, σ * e)))) ∧
          u (Ψ (ι (Γc i (τ, σ * e)))) = w (Ψ (ι (Γc i (τ, σ * e)))) ∧
          u' (ι (Γa i (τ, σ * e))) = w' (ι (Γa i (τ, σ * e))) ∧
          u' (ι (Γc' i (τ, σ * e))) = w' (ι (Γc' i (τ, σ * e)))) ∧
        (∀ i, ∀ p : ℝ × ℝ, |p.2| < 1 → ∀ G₀ ξ,
          (G₀, ξ) ∈ ({(Γa i, ξa i), (Γc i, ξc i), (Γc' i, ξc' i)} : Set ((ℝ × ℝ → S) × ℤ)) →
          0 < (ξ : ℝ) * triple (frameMap heM ((Ψ ∘ ι) (G₀ p)) (w ((Ψ ∘ ι) (G₀ p))))
            (bandVel (Ψ ∘ ι) (fun q => frameMap heM q) G₀ p (1, 0))
            (bandVel (Ψ ∘ ι) (fun q => frameMap heM q) G₀ p (0, 1))) ∧
        (∀ r : M → ℂ × ℂ, ContinuousOn r H₁ →
          (∀ q ∈ H₁, IsSpinor (frameMap heM q (u q)) (r q) ∧ r q ≠ 0) →
          ∀ i, HasSideTurns (Ψ ∘ ι) (fun q => frameMap heM q) (Γa i) (ξa i) d r) ∧
        (∀ r : M → ℂ × ℂ, ContinuousOn r H₂ →
          (∀ q ∈ H₂, IsSpinor (frameMap heM q (u q)) (r q) ∧ r q ≠ 0) →
          ∀ i, HasSideTurns (Ψ ∘ ι) (fun q => frameMap heM q) (Γc i) (ξc i) d r) ∧
        (∀ r : N → ℂ × ℂ, ContinuousOn r H₁' →
          (∀ q ∈ H₁', IsSpinor (frameMap heN q (u' q)) (r q) ∧ r q ≠ 0) →
          ∀ i, HasSideTurns ι (fun q => frameMap heN q) (Γa i) (ξa i) d r) ∧
        ∀ r : N → ℂ × ℂ, ContinuousOn r H₂' →
          (∀ q ∈ H₂', IsSpinor (frameMap heN q (u' q)) (r q) ∧ r q ≠ 0) →
          ∀ i, HasSideTurns ι (fun q => frameMap heN q) (Γc' i) (ξc' i) d r) ∧
      ∀ S₀ : Set M, interior S₀ = ∅ →
        ∃ (Z : Set (ℝ × M)) (H : ℝ → M → ℝ × ℂ), Z.Finite ∧
          (∀ p ∈ Z, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∉ S₀) ∧
          ContinuousOn (fun p : ℝ × M => H p.1 p.2)
            (Icc 0 1 ×ˢ (Ψ '' (H₁' ∪ ⋃ j, φ j '' C))) ∧
          (∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ Ψ '' (H₁' ∪ ⋃ j, φ j '' C), (τ, q) ∉ Z → H τ q ≠ 0) ∧
          (∀ q ∈ H₁' ∪ ⋃ j, φ j '' C, H 0 (Ψ q) = frameMap heM (Ψ q) (u (Ψ q)) ∧
            H 1 (Ψ q) = frameChange heM eN Ψ q (frameMap heN q (u' q))) ∧
          ∃ (R T : ℝ × M → ℂ × ℂ) (e : M → ℂ),
            ContinuousOn R (Icc 0 1 ×ˢ ((Ψ ∘ ι) '' Wᶜ)) ∧
            ContinuousOn T (Icc 0 1 ×ˢ ((Ψ ∘ ι) '' Wᶜ)) ∧ ContinuousOn e ((Ψ ∘ ι) '' Wᶜ) ∧
            ∀ p ∉ W,
              (∀ τ ∈ Icc (0 : ℝ) 1, (IsSpinor (segmentAt τ
                  (frameChange heM eN Ψ (ι p) (frameMap heN (ι p) (w' (ι p))))
                  (frameMap heM (Ψ (ι p)) (w (Ψ (ι p))))) (T (τ, Ψ (ι p))) ∧
                  T (τ, Ψ (ι p)) ≠ 0) ∧
                ((τ, Ψ (ι p)) ∉ Z →
                  IsSpinor (H τ (Ψ (ι p))) (R (τ, Ψ (ι p))) ∧ R (τ, Ψ (ι p)) ≠ 0)) ∧
              R (1, Ψ (ι p)) = T (0, Ψ (ι p)) ∧
              R (0, Ψ (ι p)) = (Complex.exp (e (Ψ (ι p))) * (T (1, Ψ (ι p))).1,
                Complex.exp (e (Ψ (ι p))) * (T (1, Ψ (ι p))).2) := by
  classical
  -- the flows
  obtain ⟨F, rfl, hFl, hFc⟩ := exists_lowerFlow hw hH
  obtain ⟨G, rfl, hGl, hGc⟩ := exists_lowerFlow (isCompatibleField_neg hw)
    ((union_comm _ _).trans hH)
  obtain ⟨F', rfl, hFl', hFc'⟩ := exists_lowerFlow hw' hH'
  obtain ⟨G', rfl, hGl', hGc'⟩ := exists_lowerFlow (isCompatibleField_neg hw')
    ((union_comm _ _).trans hH')
  have hlev : G.level = F.level := by rw [hGl, hFl, inter_comm]
  have hlev' : G'.level = F'.level := by rw [hGl', hFl', inter_comm]
  have hJr : range (Ψ ∘ ι) = F.level := hrange.trans hFl.symm
  have hιr : range ι = F'.level := hrange'.trans hFl'.symm
  have hJl : ∀ p, (Ψ ∘ ι) p ∈ F.level := fun p => hJr.le (mem_range_self p)
  have hιU : range ι ⊆ U := fun q hq => hHU (F'.mem_below_of_level (hιr.le hq))
  have : CompactSpace S :=
    Topology.IsClosedEmbedding.compactSpace ⟨hemb', hJr ▸ F.isClosed_level⟩
  have hFC : ∀ i, IsCompact (F.circle i) := fun i =>
    hFc i ▸ isCompact_range (hι'.continuous.comp (ha.continuous i))
  have hFne : ∀ i, (F.circle i).Nonempty := fun i => hFc i ▸ range_nonempty _
  have hGC : ∀ i, IsCompact (G.circle i) := fun i =>
    hGc i ▸ isCompact_range (hι'.continuous.comp (hc.continuous i))
  have hFC' : ∀ i, IsCompact (F'.circle i) := fun i =>
    hFc' i ▸ isCompact_range (hι.continuous.comp (ha.continuous i))
  have hGC' : ∀ i, IsCompact (G'.circle i) := fun i =>
    hGc' i ▸ isCompact_range (hι.continuous.comp (hc'.continuous i))
  -- the signs
  have hwc : Continuous fun q => frameMap heM q (w q) :=
    continuous_frame (continuous_frameMap heM) hw.1.continuous
  have hwc' : Continuous fun q => frameMap heN q (w' q) :=
    continuous_frame (continuous_frameMap heN) hw'.1.continuous
  obtain ⟨τ, hτ, hsign⟩ := exists_surfaceSign hι' hdι' (continuous_frameMap heM)
    (injective_frameMap heM) F.f_smooth (fun p => show (Ψ ∘ ι) p ∈ F.level from hJl p) (V := w)
    hwc fun p => (F.increasing _ (F.ne_zero_of_level (hJl p))).ne'
  obtain ⟨τ', hτ', hsign'⟩ := exists_surfaceSign hι hdι (continuous_frameMap heN)
    (injective_frameMap heN) F'.f_smooth
    (fun p => show ι p ∈ F'.level from hιr.le (mem_range_self p)) (V := w') hwc'
    fun p => (F'.increasing _ (F'.ne_zero_of_level (hιr.le (mem_range_self p)))).ne'
  obtain ⟨V, hV, hVsign⟩ := exists_carried_sign F F' heN heM hU hΨ hi hdet hHU hΨH
    (by rw [← hJr, ← hιr, range_comp]) hιr.le hdι' hι' hτ hsign
  have hsignN : ∀ {G₀ : ℝ × ℝ → S} {ξ : ℤ},
      (∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξ : ℝ) *
        triple (frameMap heM ((Ψ ∘ ι) (G₀ p)) (w ((Ψ ∘ ι) (G₀ p))))
          (bandVel (Ψ ∘ ι) (fun q => frameMap heM q) G₀ p (1, 0))
              (bandVel (Ψ ∘ ι) (fun q => frameMap heM q) G₀ p (0, 1))) →
      ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < (ξ : ℝ) * triple (frameMap heN (ι (G₀ p)) (w' (ι (G₀ p))))
        (bandVel ι (fun q => frameMap heN q) G₀ p (1, 0))
            (bandVel ι (fun q => frameMap heN q) G₀ p (0, 1)) := fun {G₀ ξ} hξ p hp => by
    refine bandSign_of_frameChange heN heM hU hΨ hdet hι hιU ?_
    rw [← hV (G₀ p)]
    exact bandSign_of_sign hι' hsign hVsign (hξ p hp)
  -- band coordinates
  have hfb1 : ∀ j u, |f j u| + b j ≤ 1 := fun j u => (hfb j u).trans (hh j).le
  have hfb1' : ∀ j u, |f' j u| + b j ≤ 1 := fun j u => (hfb' j u).trans (hh j).le
  choose ξa hξa1 hξa using fun i =>
    exists_bandSign hι' (continuous_frameMap heM) (hΓa i) (hwc.comp hι'.continuous) hsign
  choose ξt hξt1 hξt using fun j =>
    exists_bandSign hι' (continuous_frameMap heM) (hΓ j) (hwc.comp hι'.continuous) hsign
  choose ξc hξc1 hξc using fun i =>
    exists_bandSign hι' (continuous_frameMap heM) (hΓc i) (hwc.comp hι'.continuous) hsign
  choose ξc' hξc1' hξc' using fun i =>
    exists_bandSign hι' (continuous_frameMap heM) (hΓc' i) (hwc.comp hι'.continuous) hsign
  have hξce : ∀ j, ξc (idx j) = ξt j := fun j => bandSign_shear_eq (hΓ j) (hf j) (hfp j) (hb j)
    (hfb1 j) (hΓce j) (hξt1 j) (hξc1 _) (hξt j) (hξc _)
  have hξce' : ∀ j, ξc' (idx' j) = ξt j := fun j => bandSign_shear_eq (hΓ j) (hf' j) (hfp' j)
    (hb j) (hfb1' j) (hΓce' j) (hξt1 j) (hξc1' _) (hξt j) (hξc' _)
  -- the part of the surface the disc about the base point misses
  obtain ⟨R, hR⟩ : ∃ R : Set S, R = (⋃ i, Γa i '' (Icc 0 (2 * π) ×ˢ
      Icc (-(1 / 4) : ℝ) (1 / 4))) ∪ (⋃ j, Γ j '' (Icc 0 (2 * π) ×ˢ Icc (-h j) (h j))) ∪ Wᶜ :=
    ⟨_, rfl⟩
  have hRc : IsCompact R := hR ▸ ((isCompact_iUnion fun i =>
    (isCompact_Icc.prod isCompact_Icc).image (hΓa i).contMDiff.continuous).union
      (isCompact_iUnion fun j =>
        (isCompact_Icc.prod isCompact_Icc).image (hΓ j).contMDiff.continuous)).union
    hW.isClosed_compl.isCompact
  have hzR : z ∉ R := by
    rw [hR]
    rintro ((hz | hz) | hz)
    rotate_right
    · exact hz hzW
    all_goals obtain ⟨i, ⟨τ₁, u₁⟩, ⟨-, hu⟩, e⟩ := mem_iUnion.1 hz
    · exact hΓaz i (τ₁, u₁) (by show |u₁| < 1; linarith [abs_le.2 hu]) e
    · exact hzΓ i τ₁ u₁ (abs_le.2 hu) e.symm
  have hcX : ∀ i, F.circle i ⊆ (Ψ ∘ ι) '' R := fun i => by
    rw [hFc i, hR]
    rintro _ ⟨φ₁, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective φ₁
    refine mem_image_of_mem (Ψ ∘ ι) (Or.inl (Or.inl (mem_iUnion.2 ⟨i, ?_⟩)))
    rw [hΓa0 i θ]
    exact mem_image_strip (hΓa i) ⟨by norm_num, by norm_num⟩
  have hzX : (Ψ ∘ ι) z ∉ (Ψ ∘ ι) '' R := fun hz => hzR (hemb'.injective.mem_set_image.1 hz)
  obtain ⟨O, D₀, hzO, hOD, hD₀, hD₀c, hO, -, -, -, hext⟩ := F.exists_sourceDisc (hJl z)
    ((F.tendsto_atBot_of_level (hJl z)).resolve_right fun ⟨i, hi'⟩ => hzX (hcX i hi'))
    (hRc.image hι'.continuous).isClosed.isOpen_compl hzX
  -- thin bands
  obtain ⟨B₀, Bc, ε₁, hB₀D, hBcz, hε₁, hB⟩ := exists_thinPair hι' hemb' hdι'
    (continuous_frameMap heM) (injective_frameMap heM) F G hJr (hJr.trans hlev.symm) hwc hτ hsign
    ha hc (fun i => (hFc i).symm) (fun j => (hGc j).symm) hΓa hΓa0 hΓc hΓc0 hξa1 hξc1 hξa hξc
    hD₀c (fun i => disjoint_left.2 fun q hq hq' => (hD₀ hq').2 (hcX i hq))
    (D' := {(Ψ ∘ ι) z}) isCompact_singleton fun j => by
      rw [hGc j]
      exact disjoint_singleton_right.2 fun ⟨φ₁, e⟩ => hzc j ⟨φ₁, hemb'.injective e⟩
  obtain ⟨B'₀, Bc', ε₁', hB'₀z, hBcz', hε₁', hB'⟩ := exists_thinPair hι hemb hdι
    (continuous_frameMap heN) (injective_frameMap heN) F' G' hιr (hιr.trans hlev'.symm) hwc' hτ'
    hsign' ha hc' (fun i => (hFc' i).symm) (fun j => (hGc' j).symm) hΓa hΓa0 hΓc' hΓc0' hξa1
    hξc1' (fun i => hsignN (hξa i)) (fun i => hsignN (hξc' i)) (D := {ι z}) isCompact_singleton
    (fun i => by
      rw [hFc' i]
      exact disjoint_singleton_right.2 fun ⟨φ₁, e⟩ => hza i ⟨φ₁, hemb.injective e⟩)
    (D' := {ι z}) isCompact_singleton fun j => by
      rw [hGc' j]
      exact disjoint_singleton_right.2 fun ⟨φ₁, e⟩ => hzc' j ⟨φ₁, hemb.injective e⟩
  -- the arcs
  obtain ⟨Lines, hLd⟩ : ∃ Lines : Set S,
      Lines = (⋃ j, Γ j '' (Icc 0 (2 * π) ×ˢ {h j})) ∪ Wᶜ :=
    ⟨_, rfl⟩
  have hLines : IsClosed ((Ψ ∘ ι) '' Lines) := hLd ▸ (((isCompact_iUnion fun j =>
    (isCompact_Icc.prod isCompact_singleton).image (hΓ j).contMDiff.continuous).union
      hW.isClosed_compl.isCompact).image hι'.continuous).isClosed
  choose θx θy θm r η₀ ε₀ hθx hθy hη₀ hrx hry hrπ hε₀ hrect using fun i =>
    exists_arc_rect hι' hemb' hdι' hJr (continuous_frameMap heM) (injective_frameMap heM)
      (hwc.comp hι'.continuous) hFC hFne B₀ i hτ hsign (ha.injective i) (ha.contMDiff i)
      (ha.velocity_ne_zero i) (hFc i).symm (hΓa i) (hΓa0 i) (hξa i) hLines (hst i)
      fun θ hθ hmem => by
        rw [hLd] at hmem
        rcases hemb'.injective.mem_set_image.1 hmem with hmem | hmem
        swap
        · exact hmem (harcW i θ hθ)
        obtain ⟨j, ⟨τ₁, u₁⟩, ⟨-, hu⟩, e⟩ := mem_iUnion.1 hmem
        obtain rfl : u₁ = h j := hu
        exact harc i θ hθ j τ₁ e.symm
  have hev : ∀ {v₀ : Fin g → ℝ}, (∀ i, 0 < v₀ i) →
      ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e ∧ ∀ i, e ≤ v₀ i :=
    fun hv₀ => eventually_mem_nhdsWithin.and (eventually_all.2 fun i =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hv₀ i)))
  obtain ⟨ε, ⟨hε, hεle⟩, hε1⟩ := ((hev hε₀).and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hε₁))).exists
  obtain ⟨η, ⟨hη, hηle⟩, hηπ⟩ := ((hev hη₀).and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds Real.pi_pos))).exists
  obtain ⟨B, hBR, hBo, hBsub, hBle⟩ := B₀.exists_shrink hε
  obtain ⟨B', hBR', hBo', hBsub', hBle'⟩ := B'₀.exists_shrink hε₁'
  have hparam : ∀ i p, B.param i p = B₀.param i p := fun i p => by simp [Bands.param, hBR]
  obtain ⟨d, ⟨⟨hBa, hBcs⟩, hBa', hBcs'⟩, hd0, hd⟩ :=
    (((hB B hBR hBo fun i => (hBle i).trans hε1).and (hB' B' hBR' hBo' hBle')).and
      (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
        (eventually_le_nhds (lt_min (show (0 : ℝ) < 1 / 4 by norm_num) hd₀))))).exists
  have hd0 : (0 : ℝ) < d := hd0
  obtain ⟨hd, hdd₀⟩ := le_min_iff.1 hd
  -- the sets
  obtain ⟨Qa, hQad⟩ : ∃ Qa : Set S, Qa = ⋃ i, Γa i '' (Icc 0 (2 * π) ×ˢ
      (Icc d (1 / 4) ∪ Icc (-(1 / 4) : ℝ) (-d))) := ⟨_, rfl⟩
  have hQac : IsCompact Qa := hQad ▸ isCompact_iUnion fun i =>
    (isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc)).image (hΓa i).contMDiff.continuous
  have hQan : ∀ p ∈ Qa, p ≠ z ∧ ∀ k φ₁, a k φ₁ ≠ p := fun p hp => by
    rw [hQad] at hp
    obtain ⟨i, ⟨τ₁, u₁⟩, ⟨-, hu⟩, rfl⟩ := mem_iUnion.1 hp
    have hu1 : |u₁| < 1 ∧ u₁ ≠ 0 := by
      rcases hu with hu | hu <;> refine ⟨abs_lt.2 ⟨?_, ?_⟩, fun e0 => ?_⟩ <;>
        linarith [hu.1, hu.2]
    refine ⟨hΓaz i _ hu1.1, fun k φ₁ e => ?_⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective φ₁
    rw [hΓa0 k θ] at e
    obtain rfl := hΓad k i (θ, 0) (τ₁, u₁) (by simp) hu1.1 e
    exact hu1.2 ((hΓa k).injective (θ, 0) (τ₁, u₁) (by simp) hu1.1 e).1.symm
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : (Fin g → ℝ) → Set M,
      P₀ = fun θ => F.level \ (O ∪ ⋃ i, B.openRect i (θ i) η) := ⟨_, rfl⟩
  have hP₀c : ∀ θ, IsCompact (P₀ θ) := fun θ => hP₀ ▸ B.isCompact_level_sdiff hO hη hηπ θ
  have hmid : ∀ (θ : Fin g → ℝ) (p : Fin g → S),
      (∀ i, B₀.param i (0, θ i) = (Ψ ∘ ι) (p i)) → ∀ k, (Ψ ∘ ι) (p k) ∉ P₀ θ := by
    intro θ p hp k hmem
    rw [hP₀] at hmem
    refine hmem.2 (Or.inr (mem_iUnion.2 ⟨k, ?_⟩))
    rw [← hp k, ← hparam]
    exact B.param_mem_openRect k _ hη
  have hzP₀ : ∀ θ, (Ψ ∘ ι) z ∉ P₀ θ := fun θ hmem => by
    rw [hP₀] at hmem
    exact hmem.2 (Or.inl hzO)
  -- the lines beside the upper circles
  obtain ⟨Qu, hQud⟩ : ∃ Qu : (Fin g → ℝ × ℝ → S) → Set S, Qu = fun G₀ => ⋃ i, G₀ i ''
      (Icc 0 (2 * π) ×ˢ (Icc d (1 / 4) ∪ Icc (-(1 / 4) : ℝ) (-d))) := ⟨_, rfl⟩
  have hQuc : ∀ {G₀ : Fin g → ℝ × ℝ → S}, (∀ i, IsBand (G₀ i)) → IsCompact (Qu G₀) :=
    fun hG₀ => hQud ▸ isCompact_iUnion fun i =>
      (isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc)).image (hG₀ i).contMDiff.continuous
  have hQun : ∀ {A : Fin g → Circle → S} {id' : κ → Fin g} {k : κ → ℝ → ℝ}
      {G₀ : Fin g → ℝ × ℝ → S}, (∀ j u, |k j u| + b j ≤ h j) →
      (∀ j, G₀ (id' j) = fun p => Γ j (p.1, k j p.1 + b j * p.2)) →
      (∀ i ∉ range id', ∀ p : ℝ × ℝ, |p.2| < 1 → G₀ i p ≠ z ∧ ∀ l φ, G₀ i p = A l φ → p.2 = 0) →
      z ∉ Qu G₀ ∧ ∀ q, (∀ j τ u, |u| ≤ h j → q = Γ j (τ, u) → u = k j τ) →
        (∃ l, q ∈ range (A l)) → q ∉ Qu G₀ := by
    intro A id' k G₀ hk heq hn
    have key : ∀ q ∈ Qu G₀, (∃ j τ u, |u| ≤ h j ∧ u ≠ k j τ ∧ q = Γ j (τ, u)) ∨
        ∃ i ∉ range id', ∃ p : ℝ × ℝ, |p.2| < 1 ∧ p.2 ≠ 0 ∧ q = G₀ i p := fun q hq => by
      rw [hQud] at hq
      obtain ⟨i, ⟨τ₁, u₁⟩, ⟨-, hu⟩, rfl⟩ := mem_iUnion.1 hq
      have hu1 : |u₁| < 1 ∧ u₁ ≠ 0 := by
        rcases hu with hu | hu <;> refine ⟨abs_lt.2 ⟨?_, ?_⟩, fun e0 => ?_⟩ <;>
          linarith [hu.1, hu.2]
      by_cases hi : i ∈ range id'
      · obtain ⟨j, rfl⟩ := hi
        refine Or.inl ⟨j, τ₁, k j τ₁ + b j * u₁, ?_, ?_, by rw [heq]⟩
        · exact (abs_add_le _ _).trans ((add_le_add_right (by
            rw [abs_mul, abs_of_pos (hb j)]
            exact mul_le_of_le_one_right (hb j).le hu1.1.le) _).trans (hk j τ₁))
        · simp [(hb j).ne', hu1.2]
      · exact Or.inr ⟨i, hi, (τ₁, u₁), hu1.1, hu1.2, rfl⟩
    refine ⟨fun hz => ?_, fun q hqΓ ⟨l, φ₁, hl⟩ hq => ?_⟩
    · rcases key z hz with ⟨j, τ₁, u₁, h1, -, e⟩ | ⟨i, hi, p, h1, -, e⟩
      · exact hzΓ j τ₁ u₁ h1 e
      · exact (hn i hi p h1).1 e.symm
    · rcases key q hq with ⟨j, τ₁, u₁, h1, h2, e⟩ | ⟨i, hi, p, h1, h2, e⟩
      · exact h2 (hqΓ j τ₁ u₁ h1 e)
      · exact h2 ((hn i hi p h1).2 l φ₁ (e.symm.trans hl.symm))
  obtain ⟨hzQu, hxQu⟩ := hQun hfb hΓce hΓcn
  obtain ⟨hzQu', hyQu⟩ := hQun hfb' hΓce' hΓcn'
  have hzQc : ∀ k, z ∉ awayPart Γ k b h d := fun k =>
    notMem_awayPart hb hd0 fun j τ₁ u hu e => absurd e (hzΓ j τ₁ u hu)
  -- the fields
  obtain ⟨u, hu, hucl, hueq⟩ := exists_eqOn_caps hw hFc hGc hFl hlev B Bc hFC hGC
    (hrange.le (mem_range_self z))
    (fun i hi' => disjoint_left.1 ((hB₀D i).mono_right (hBsub i)) (hOD hzO) hi')
    (fun j => disjoint_left.1 (hBcz j) rfl) (Equiv.refl _) πx.symm
    (x := fun k => (Ψ ∘ ι) (x k)) (fun k => ⟨Circle.exp (s k), congrArg (Ψ ∘ ι) (hxa k)⟩)
    (fun k => by
      obtain ⟨φ₁, hφ₁⟩ := hxc (πx.symm k)
      exact ⟨φ₁, congrArg (Ψ ∘ ι) (hφ₁.trans (by rw [Equiv.apply_symm_apply]))⟩)
    hv hball (Q := P₀ θx ∪ (Ψ ∘ ι) '' (awayPart Γ f b h d ∪ Qa ∪ Qu Γc ∪ Wxᶜ))
    ((hP₀c θx).union (((((isCompact_awayPart hΓ fun j => (hf j).continuous).union hQac).union
      (hQuc hΓc)).union hWx.isClosed_compl.isCompact).image hι'.continuous))
    (union_subset (by rw [hP₀]; exact sdiff_subset) ((image_subset_range _ _).trans hJr.le))
    (by
      rintro (hz | hz)
      · exact hzP₀ θx hz
      · rcases hemb'.injective.mem_set_image.1 hz with ((hz | hz) | hz) | hz
        · exact hzQc f hz
        · exact (hQan z hz).1 rfl
        · exact hzQu hz
        · exact hz hzWx)
    fun k => by
      rintro (hk | hk)
      · exact hmid θx x (fun i => (hθx i).trans (congrArg (Ψ ∘ ι) (hxa i))) k hk
      · rcases hemb'.injective.mem_set_image.1 hk with ((hk | hk) | hk) | hk
        · exact notMem_awayPart hb hd0 (hxΓ k) hk
        · exact (hQan _ hk).2 k _ (hxa k)
        · exact hxQu _ (hxΓ k) ⟨_, by simpa using hxc (πx.symm k)⟩ hk
        · exact hk (hxW k)
  obtain ⟨Q, hQd⟩ : ∃ Q : Set S,
      Q = (Ψ ∘ ι) ⁻¹' P₀ θy ∪ Qa ∪ awayPart Γ f' b h d ∪ Qu Γc' ∪ Wyᶜ := ⟨_, rfl⟩
  have hQc : IsCompact Q := hQd ▸ ((((((hP₀c θy).isClosed.preimage hι'.continuous).isCompact).union
    hQac).union (isCompact_awayPart hΓ fun j => (hf' j).continuous)).union
      (hQuc hΓc')).union hWy.isClosed_compl.isCompact
  obtain ⟨u', hu', hucl', hueq'⟩ := exists_eqOn_caps hw' hFc' hGc' hFl' hlev' B' Bc' hFC' hGC'
    (hrange'.le (mem_range_self z))
    (fun i hi' => disjoint_left.1 ((hB'₀z i).mono_right (hBsub' i)) rfl hi')
    (fun j => disjoint_left.1 (hBcz' j) rfl) (Equiv.refl _) πy.symm
    (x := fun k => ι (y k)) (fun k => ⟨Circle.exp (t k), congrArg ι (hya k)⟩)
    (fun k => by
      obtain ⟨φ₁, hφ₁⟩ := hyc (πy.symm k)
      exact ⟨φ₁, congrArg ι (hφ₁.trans (by rw [Equiv.apply_symm_apply]))⟩)
    hv' hball' (Q := ι '' Q) (hQc.image hι.continuous) ((image_subset_range _ _).trans hιr.le)
    (fun hz => by
      have := hemb.injective.mem_set_image.1 hz
      rw [hQd] at this
      rcases this with (((hz | hz) | hz) | hz) | hz
      · exact hzP₀ θy hz
      · exact (hQan z hz).1 rfl
      · exact hzQc f' hz
      · exact hzQu' hz
      · exact hz hzWy)
    fun k hk => by
      have := hemb.injective.mem_set_image.1 hk
      rw [hQd] at this
      rcases this with (((hk | hk) | hk) | hk) | hk
      · exact hmid θy y (fun i => (hθy i).trans (congrArg (Ψ ∘ ι) (hya i))) k hk
      · exact (hQan _ hk).2 k _ (hya k)
      · exact notMem_awayPart hb hd0 (hyΓ k) hk
      · exact hyQu _ (hyΓ k) ⟨_, by simpa using hyc (πy.symm k)⟩ hk
      · exact hk (hyW k)
  have hsub : ∀ p ∉ W, (Ψ ∘ ι) p ∈ F.level \ (O ∪ ⋃ i, B.openRect i (θm i) (r i)) := by
    refine fun p hp => ⟨hJl p, fun hq => ?_⟩
    rcases hq with hq | hq
    · exact (hD₀ (hOD hq)).2 (mem_image_of_mem (Ψ ∘ ι) (hR ▸ Or.inr hp))
    · obtain ⟨i, ⟨δ, θ₁⟩, ⟨hδ, hθ₁⟩, e⟩ := mem_iUnion.1 hq
      refine hrect i δ θ₁ (((abs_lt.2 hδ).le.trans (hBle i)).trans (hεle i))
        (abs_le.2 ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩) ?_
      rw [← hparam, show B.param i (δ, θ₁) = (Ψ ∘ ι) p from e, hLd]
      exact mem_image_of_mem _ (Or.inr hp)
  have hoff : ∀ (θ : Fin g → ℝ), (∀ i, |θ i - θm i| + η₀ i ≤ r i) → ∀ p ∉ W,
      (Ψ ∘ ι) p ∈ P₀ θ := by
    intro θ hθ p hp
    rw [hP₀]
    refine ⟨hJl p, fun hq => (hsub p hp).2 (hq.imp id fun hq => ?_)⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    exact mem_iUnion.2 ⟨i, image_mono (Set.prod_mono le_rfl (Ioo_subset_Ioo
      (by linarith [hθ i, hηle i, neg_abs_le (θ i - θm i)])
      (by linarith [hθ i, hηle i, le_abs_self (θ i - θm i)]))) hi⟩
  have hstrip : ∀ {G₀ : ℝ × ℝ → S}, IsBand G₀ → ∀ (τ₁ e : ℝ) (σ : ℤ), e ∈ Icc d (1 / 4) →
      σ = 1 ∨ σ = -1 → G₀ (τ₁, σ * e) ∈ G₀ '' (Icc 0 (2 * π) ×ˢ
        (Icc d (1 / 4) ∪ Icc (-(1 / 4) : ℝ) (-d))) := by
    intro G₀ hG₀ τ₁ e σ he hσ
    refine mem_image_strip hG₀ ?_
    rcases hσ with rfl | rfl <;> push_cast <;> [left; right] <;> constructor <;>
      linarith [he.1, he.2]
  have hMW : ∀ p ∉ Wx, u (Ψ (ι p)) = w (Ψ (ι p)) := fun p hp =>
    hueq _ (Or.inr (Or.inr (mem_image_of_mem (Ψ ∘ ι) (Or.inr hp))))
  have hQsub : ∀ p, p ∈ Q → u' (ι p) = w' (ι p) := fun p hp =>
    hueq' _ (Or.inr (mem_image_of_mem ι hp))
  have hlines : ∀ i τ₁ e (σ : ℤ), e ∈ Icc d (1 / 4) → σ = 1 ∨ σ = -1 →
      u (Ψ (ι (Γa i (τ₁, σ * e)))) = w (Ψ (ι (Γa i (τ₁, σ * e)))) ∧
      u (Ψ (ι (Γc i (τ₁, σ * e)))) = w (Ψ (ι (Γc i (τ₁, σ * e)))) ∧
      u' (ι (Γa i (τ₁, σ * e))) = w' (ι (Γa i (τ₁, σ * e))) ∧
      u' (ι (Γc' i (τ₁, σ * e))) = w' (ι (Γc' i (τ₁, σ * e))) := fun i τ₁ e σ he hσ =>
    ⟨hueq _ (Or.inr (Or.inr (mem_image_of_mem (Ψ ∘ ι) (Or.inl (Or.inl (Or.inr
      (hQad ▸ mem_iUnion.2 ⟨i, hstrip (hΓa i) τ₁ e σ he hσ⟩))))))),
    hueq _ (Or.inr (Or.inr (mem_image_of_mem (Ψ ∘ ι) (Or.inl (Or.inr
      (hQud ▸ mem_iUnion.2 ⟨i, hstrip (hΓc i) τ₁ e σ he hσ⟩)))))),
    hQsub _ (hQd ▸ Or.inl (Or.inl (Or.inl (Or.inr
      (hQad ▸ mem_iUnion.2 ⟨i, hstrip (hΓa i) τ₁ e σ he hσ⟩))))),
    hQsub _ (hQd ▸ Or.inl (Or.inr
      (hQud ▸ mem_iUnion.2 ⟨i, hstrip (hΓc' i) τ₁ e σ he hσ⟩)))⟩
  refine ⟨u, hu, u', hu', hucl, hucl', fun p hp => ⟨hueq _ (Or.inr (Or.inl (hoff θx hrx p hp))),
      hQsub _ (hQd ▸ Or.inl (Or.inl (Or.inl (Or.inl (hoff θy hry p hp)))))⟩, hMW,
    fun p hp => hQsub _ (hQd ▸ Or.inr hp),
    ⟨ξa, ξc, ξc', d, hd0, hd, hdd₀, fun i => ⟨hξa1 i, hξc1 i, hξc1' i⟩, hlines, ?_, fun rl hrl hrlp i => ?_,
      fun rl hrl hrlp i => ?_, fun rl hrl hrlp i => ?_, fun rl hrl hrlp i => ?_⟩,
    fun S₀ hS₀ => ?_⟩
  · rintro i p hp G₀ ξ (e | e | e) <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    exacts [hξa i p hp, hξc i p hp, hξc' i p hp]
  · refine hasSideTurns_of_eqOn B (continuous_frameMap heM) (injective_frameMap heM) (hBa i) hrl
      hrlp (fun q hq => ⟨((B.caps_spec i (hFC i) (hFne i)).2 q hq).1, congrArg (frameMap heM q)
        (hueq q (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hq⟩))))⟩) fun τ₁ l e σ _ he hσ => ?_
    rw [mul_zero, zero_add]
    exact ⟨F.mem_below_of_level (hJl _), congrArg (frameMap heM _) (hlines i τ₁ e σ he hσ).1⟩
  · refine hasSideTurns_neg_iff.1 (hasSideTurns_of_eqOn Bc (w := fun q => -w q)
      (L := fun q => -frameMap heM q) (continuous_frameMap heM).neg
      (fun q => neg_injective.comp (injective_frameMap heM q)) (hBcs i) hrl hrlp
      (fun q hq => ⟨((Bc.caps_spec i (hGC i) (hGc i ▸ range_nonempty _)).2 q hq).1,
        (congrArg (frameMap heM q) (hueq q (Or.inl (Or.inr (mem_iUnion.2 ⟨i, hq⟩))))).trans
          (by simp)⟩) fun τ₁ l e σ _ he hσ => ?_)
    rw [mul_zero, zero_add]
    exact ⟨G.mem_below_of_level ((hJr.trans hlev.symm).le (mem_range_self _)),
      (congrArg (frameMap heM _) (hlines i τ₁ e σ he hσ).2.1).trans (by simp)⟩
  · refine hasSideTurns_of_eqOn B' (continuous_frameMap heN) (injective_frameMap heN) (hBa' i) hrl
      hrlp (fun q hq => ⟨((B'.caps_spec i (hFC' i) (hFc' i ▸ range_nonempty _)).2 q hq).1,
        congrArg (frameMap heN q) (hueq' q (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hq⟩))))⟩)
      fun τ₁ l e σ _ he hσ => ?_
    rw [mul_zero, zero_add]
    exact ⟨F'.mem_below_of_level (hιr.le (mem_range_self _)), congrArg (frameMap heN _)
      (hlines i τ₁ e σ he hσ).2.2.1⟩
  · refine hasSideTurns_neg_iff.1 (hasSideTurns_of_eqOn Bc' (w := fun q => -w' q)
      (L := fun q => -frameMap heN q) (continuous_frameMap heN).neg
      (fun q => neg_injective.comp (injective_frameMap heN q)) (hBcs' i) hrl hrlp
      (fun q hq => ⟨((Bc'.caps_spec i (hGC' i) (hGc' i ▸ range_nonempty _)).2 q hq).1,
        (congrArg (frameMap heN q) (hueq' q (Or.inl (Or.inr (mem_iUnion.2 ⟨i, hq⟩))))).trans
          (by simp)⟩) fun τ₁ l e σ _ he hσ => ?_)
    rw [mul_zero, zero_add]
    exact ⟨G'.mem_below_of_level ((hιr.trans hlev'.symm).le (mem_range_self _)),
      (congrArg (frameMap heN _) (hlines i τ₁ e σ he hσ).2.2.2).trans (by simp)⟩
  have hfree : ∀ j θ, Ψ (ι (Γ j (θ, h j))) ∉ O ∪ ⋃ i, B.openRect i (θm i) (r i) := by
    rintro j θ (hq | hq)
    · refine (hD₀ (hOD hq)).2 (mem_image_of_mem (Ψ ∘ ι) ?_)
      rw [hR]
      refine Or.inl (Or.inr (mem_iUnion.2 ⟨j, mem_image_strip (hΓ j) ⟨?_, le_rfl⟩⟩))
      linarith [hfb j 0, abs_nonneg (f j 0), hb j]
    · obtain ⟨i, ⟨δ, θ₁⟩, ⟨hδ, hθ₁⟩, e⟩ := mem_iUnion.1 hq
      refine hrect i δ θ₁ (((abs_lt.2 hδ).le.trans (hBle i)).trans (hεle i))
        (abs_le.2 ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩) ?_
      rw [← hparam, show B.param i (δ, θ₁) = (Ψ ∘ ι) (Γ j (θ, h j)) from e, hLd]
      exact mem_image_of_mem _ (Or.inl (mem_iUnion.2 ⟨j, mem_image_strip (hΓ j) rfl⟩))
  have hD' : ∀ i, ∃ D : ℂ → N, ContinuousOn D (closedBall 0 1) ∧
      MapsTo D (closedBall 0 1) F'.below ∧ ∀ θ, D (rim θ) = ι (Γa i (θ, 0)) := fun i => by
    obtain ⟨D₁, h1, h2, h3⟩ := hD i
    exact ⟨D₁, h1, h2, fun θ => (h3 θ).trans (congrArg ι (hΓa0 i θ))⟩
  obtain ⟨Z, H, h1, h2, h3, h4, h5, R', T, e, hR', hT, he, h6⟩ := exists_homotopy_settled heN heM hU
      hΨ hi hdet hι hι' F G F' G' hJr
    (hJr.trans hlev.symm) hιr (hιr.trans hlev'.symm) hHU hΨH hFC hFne hGC
    (fun i => hGc i ▸ range_nonempty _) hFC' (fun i => hFc' i ▸ range_nonempty _) hGC'
    (fun i => hGc' i ▸ range_nonempty _) hsign hV hVsign hΓa hξa hΓ hf hf' hfp hfp' hb hh hfb
    hfb' hξt B Bc B' Bc' hd0 hd hBa
    (fun j => by rw [← hΓce j, ← hξce j]; exact hBcs (idx j)) hBa'
    (fun j => by rw [← hΓce' j, ← hξce' j]; exact hBcs' (idx' j)) hO
    (fun i => ((hB₀D i).mono_right (hBsub i)).mono_left hOD) hext hη hrπ
    (θx := θx) (θy := θy) (θm := θm)
    (fun i => (add_le_add_right (hηle i) _).trans (hrx i))
    (fun i => (add_le_add_right (hηle i) _).trans (hry i))
    hD' hC hp₀ hstar hφc hφi hφU hφd hline hlog hfree
    (n := fun q => frameMap heM q (u q))
    (continuous_frame (continuous_frameMap heM) hu.1)
    (fun q e => hu.2.1 q (injective_frameMap heM q (e.trans (map_zero _).symm)))
    (fun q hq => congrArg (frameMap heM q) (hueq q (hq.elim (fun h' => Or.inl (Or.inl h'))
      fun h' => Or.inr (Or.inl (by rw [hP₀]; exact h')))))
    (fun j q hq => congrArg (frameMap heM q)
      (hueq q (Or.inl (Or.inr (mem_iUnion.2 ⟨j, hq⟩)))))
    (fun p hp => congrArg (frameMap heM _) (hueq _ (Or.inr
        (Or.inr (mem_image_of_mem _ (Or.inl (Or.inl (Or.inl hp))))))))
    (m := fun q => frameMap heN q (u' q))
    (continuous_frame (continuous_frameMap heN) hu'.1)
    (fun q e => hu'.2.1 q (injective_frameMap heN q (e.trans (map_zero _).symm)))
    (fun i q hq => congrArg (frameMap heN q)
      (hueq' q (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hq⟩)))))
    (fun j q hq => congrArg (frameMap heN q)
      (hueq' q (Or.inl (Or.inr (mem_iUnion.2 ⟨j, hq⟩)))))
    (Q := Q) hQc
    (fun i θ e σ he hσ => by
      rw [hQd, hQad]
      refine Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨i, mem_image_strip (hΓa i) ?_⟩))))
      rcases hσ with rfl | rfl
      · exact Or.inl (by simpa using he)
      · exact Or.inr ⟨by push_cast; linarith [he.2], by push_cast; linarith [he.1]⟩)
    (fun p hp => by rw [hQd]; exact Or.inl (Or.inl (Or.inl (Or.inl (by rw [hP₀]; exact hp)))))
    (by rw [hQd]; exact subset_union_right.trans (subset_union_left.trans subset_union_left))
    (fun p hp => congrArg (frameMap heN _) (hueq' _ (Or.inr (mem_image_of_mem ι hp)))) hS₀
  refine ⟨Z, H, h1, h2, h3, h4, h5, R', T, e, hR'.mono (prod_mono subset_rfl ?_),
    hT.mono (prod_mono subset_rfl ?_), he.mono ?_, fun p hp => h6 p (hsub p hp)⟩ <;>
    exact image_subset_iff.2 fun p hp => hsub p hp

end FloerTheory.NegativeDefinite

end
