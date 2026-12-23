import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Fields.Proofs.CircleDiscs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.BandTurns
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.Proofs.MemberLift

/-!
# The discs beside the circles of a member

The circles of a compatible field bound discs of the two bodies, over which the fields of a member
lift to spinors.  These lifts turn by sides along the lines of the bands, so on the disc of a line
a vector field of the surface without zeros beside the circle turns against the lift by the side
and the turns of the velocity of the circle against it.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_disc_circleLine`: in a handlebody of
  a field.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.exists_memberDiscs`: in the two ends
  of a trace. -/

open Set Filter Function Topology Metric Manifold Bundle Module

open Canon (coreCircle)

open FloerAnalysis.Surgery (Filling SurfaceCollar)

open FloerAnalysis.SpinClass FloerAnalysis.SpinClass.LowerFlow
  FurtherProofs.DInvariant.FloerAnalysis.SpinClass.LowerFlow FloerAnalysis.Isotopy

open HeegaardFloer HeegaardFloer.IsGeneratorSpinClass Manifold3 Manifold3.TunnelFilling

open PoleDegree EulerVect FloerAnalysis FloerAnalysis.Diag

open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- **The disc of a line in a handlebody.**  Beside a circle of a field whose level holds the
surface, where a field without zeros is the compatible field of sign `τ`. -/
theorem exists_disc_circleLine {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {ι : S → M}
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    {w : ∀ q : M, TangentSpace (𝓡 3) q} {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ p₀ : S, ∀ v ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) v)
    -- the handlebody
    {g : ℕ} {v : ∀ q : M, TangentSpace (𝓡 3) q} (F : LowerFlow v g) (hιF : range ι ⊆ F.level)
    {a : Fin g → Circle → S} (ha : CurveFamily.IsCurveFamily a)
    (hFc : ∀ i, F.circle i = range (ι ∘ a i)) {n : M → ℝ × ℂ} (hn : Continuous n)
    (hn0 : ∀ q, n q ≠ 0)
    -- the band
    {Γ : Fin g → ℝ × ℝ → S} (hΓ : ∀ i, IsBand (Γ i))
    (hΓ0 : ∀ i θ, a i (Circle.exp θ) = Γ i (θ, 0)) {ξ : Fin g → ℤ} {d h₀ : ℝ}
    (hd : 0 < d) (hdh : d ≤ h₀) (hh : h₀ < 1)
    (hside : ∀ r : M → ℂ × ℂ, ContinuousOn r F.below →
      (∀ q ∈ F.below, IsSpinor (n q) (r q) ∧ r q ≠ 0) → ∀ i, HasSideTurns ι L (Γ i) (ξ i) d r)
    (hgood : ∀ i t (s : ℤ), s = 1 ∨ s = -1 → ∀ e ∈ Icc d h₀,
      n (ι (Γ i (t, s * e))) = L _ (w (ι (Γ i (t, s * e)))))
    {Yf : S → ℂ} {O : Set S} (hY : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (TransverseField.component Yf φ) (φ.source ∩ O))
    (hY0 : ∀ p ∈ O, Yf p ≠ 0) (hO : ∀ i t y, |y| ≤ h₀ → Γ i (t, y) ∈ O) {T : Fin g → ℤ}
    (hT : ∀ i, Winds (fun t => bandDeriv (Γ i) (t, 0) (1, 0) / Yf (Γ i (t, 0))) (T i))
    (i : Fin g) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ (D : C(closedBall (0 : ℂ) 1, M)) (sd : closedBall (0 : ℂ) 1 → ℂ × ℂ),
      (∀ θ, D (discRim (Circle.exp θ)) = ι (Γ i (θ, s * h₀))) ∧ Continuous sd ∧
      (∀ x, IsSpinor (n (D x)) (sd x) ∧ sd x ≠ 0) ∧
      Winds (fun θ => normal (sd (discRim (Circle.exp θ)))
        (tangentValue ι L Yf (Γ i (θ, s * h₀)))) (-(s * ξ i) - τ * T i) := by
  obtain ⟨r, hr, hrp⟩ := exists_lift_below_of_continuousOn F hn.continuousOn fun q _ => hn0 q
  have he : Topology.IsEmbedding (ι ∘ a i) :=
    hemb.comp (((ha.continuous i).isClosedEmbedding (ha.injective i)).isEmbedding)
  obtain ⟨D, hD, hDK, hDr⟩ := F.exists_disc_circle
    (hFc i ▸ isCompact_range he.continuous) he (hFc i).symm
  exact exists_disc_bandLine hι hLc hτ hsign (hΓ i)
    (fun q hq => F.mem_below_of_level (hιF hq)) hD hDK
    (fun θ => (hDr θ).trans (congrArg ι (hΓ0 i θ))) hr hrp hd hdh hh (hside r hr hrp i) hs
    (fun t => hgood i t s hs) hY hY0 (hO i) (hT i)

namespace SpinC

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
  (FM : InstantonFloer.Closed.OrientedFrame M.orientation)
  (FN : InstantonFloer.Closed.OrientedFrame N.orientation) {t : ℕ}
  {χ : Fin t → EuclideanSpace ℝ (Fin 3) → Y} (hχ : IsTunnelCharts T.closedTube χ) {X₀ : Type}
  [TopologicalSpace X₀] [T2Space X₀] [CompactSpace X₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X₀] [IsManifold (𝓡 2) ∞ X₀]
  {oX : Manifold.Orientation (𝓡 2) X₀} {Col : X₀ × ℝ → Y}
  (hCol : SurfaceCollar oY T χ oX Col) {Sf : Type} [TopologicalSpace Sf] [ChartedSpace ℂ Sf]
  [RiemannSurface Sf] [CompactSpace Sf] [PreconnectedSpace Sf] [Nonempty Sf]
  (Φ : Sf ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X₀)

omit [T2Space X₀] [CompactSpace X₀] in
include S hcore hcross hχ hCol in
/-- **The discs of a member.**  The lines beside the first two families bound discs in the
incoming end and those beside the third in the outgoing end, with the turns of their sides. -/
theorem exists_memberDiscs {g : ℕ} {a c c' : Fin g → Circle → Sf}
    (ha : CurveFamily.IsCurveFamily a) (hc : CurveFamily.IsCurveFamily c)
    (hc' : CurveFamily.IsCurveFamily c')
    {w : ∀ q : M.carrier, TangentSpace (𝓡 3) q} {w' : ∀ q : N.carrier, TangentSpace (𝓡 3) q}
    (hw : IsCompatibleField (F₀.lowerBody χ) (F₀.upperBody χ)
      (fun i => (fillingChange F₁ F₀ ∘ F₁.extend ∘ level Col ∘ Φ) ∘ a i)
      (fun j => (fillingChange F₁ F₀ ∘ F₁.extend ∘ level Col ∘ Φ) ∘ c j) w)
    (hw' : IsCompatibleField (F₁.lowerBody χ) (F₁.upperBody χ)
      (fun i => (F₁.extend ∘ level Col ∘ Φ) ∘ a i)
      (fun j => (F₁.extend ∘ level Col ∘ Φ) ∘ c' j) w')
    {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ q₀ : Sf, ∀ v ∈ (chartAt ℂ q₀).target, 0 < (τ : ℝ) *
      surfaceTriple (fillingChange F₁ F₀ ∘ F₁.extend ∘ level Col ∘ Φ)
        (fun x => frameMap FM.isFrame x) w (chartAt ℂ q₀) v) :
    let Ψ := fillingChange F₁ F₀
    let ι₁ := F₁.extend ∘ level Col ∘ Φ
    ∀ {u : ∀ q : M.carrier, TangentSpace (𝓡 3) q}
      (_ : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
      {u' : ∀ q : N.carrier, TangentSpace (𝓡 3) q}
      (_ : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u')
      {Ga Gc Gc' : Fin g → ℝ × ℝ → Sf}, (∀ i, IsBand (Ga i)) → (∀ i, IsBand (Gc i)) →
      (∀ i, IsBand (Gc' i)) → (∀ i θ, a i (Circle.exp θ) = Ga i (θ, 0)) →
      (∀ i θ, c i (Circle.exp θ) = Gc i (θ, 0)) → (∀ i θ, c' i (Circle.exp θ) = Gc' i (θ, 0)) →
      ∀ {ξa ξc ξc' : Fin g → ℤ} {d : ℝ}, 0 < d →
      (∀ i τ e (σ : ℤ), e ∈ Icc d (1 / 4) → σ = 1 ∨ σ = -1 →
        u (Ψ (ι₁ (Ga i (τ, σ * e)))) = w (Ψ (ι₁ (Ga i (τ, σ * e)))) ∧
        u (Ψ (ι₁ (Gc i (τ, σ * e)))) = w (Ψ (ι₁ (Gc i (τ, σ * e)))) ∧
        u' (ι₁ (Ga i (τ, σ * e))) = w' (ι₁ (Ga i (τ, σ * e))) ∧
        u' (ι₁ (Gc' i (τ, σ * e))) = w' (ι₁ (Gc' i (τ, σ * e)))) →
      (∀ r : M.carrier → ℂ × ℂ, ContinuousOn r (F₀.lowerBody χ) →
        (∀ q ∈ F₀.lowerBody χ, IsSpinor (frameMap FM.isFrame q (u q)) (r q) ∧ r q ≠ 0) →
        ∀ i, HasSideTurns (Ψ ∘ ι₁) (fun q => frameMap FM.isFrame q) (Ga i) (ξa i) d r) →
      (∀ r : M.carrier → ℂ × ℂ, ContinuousOn r (F₀.upperBody χ) →
        (∀ q ∈ F₀.upperBody χ, IsSpinor (frameMap FM.isFrame q (u q)) (r q) ∧ r q ≠ 0) →
        ∀ i, HasSideTurns (Ψ ∘ ι₁) (fun q => frameMap FM.isFrame q) (Gc i) (ξc i) d r) →
      (∀ r : N.carrier → ℂ × ℂ, ContinuousOn r (F₁.upperBody χ) →
        (∀ q ∈ F₁.upperBody χ, IsSpinor (frameMap FN.isFrame q (u' q)) (r q) ∧ r q ≠ 0) →
        ∀ i, HasSideTurns ι₁ (fun q => frameMap FN.isFrame q) (Gc' i) (ξc' i) d r) →
      ∀ {ha₀ hb₀ hc₀ : ℝ}, ha₀ ∈ Icc d (1 / 4) → hb₀ ∈ Icc d (1 / 4) → hc₀ ∈ Icc d (1 / 4) →
      ∀ {Yf : Sf → ℂ} {O : Set Sf},
        (∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Sf,
          ContinuousOn (TransverseField.component Yf ψ) (ψ.source ∩ O)) →
        (∀ q ∈ O, Yf q ≠ 0) →
        (∀ i t y, |y| ≤ ha₀ → Ga i (t, y) ∈ O) → (∀ i t y, |y| ≤ hb₀ → Gc i (t, y) ∈ O) →
        (∀ i t y, |y| ≤ hc₀ → Gc' i (t, y) ∈ O) →
      ∀ {Ta Tb Tc : Fin g → ℤ},
        (∀ i, Winds (fun t => bandDeriv (Ga i) (t, 0) (1, 0) / Yf (Ga i (t, 0))) (Ta i)) →
        (∀ i, Winds (fun t => bandDeriv (Gc i) (t, 0) (1, 0) / Yf (Gc i (t, 0))) (Tb i)) →
        (∀ i, Winds (fun t => bandDeriv (Gc' i) (t, 0) (1, 0) / Yf (Gc' i (t, 0))) (Tc i)) →
        (∀ (G : Fin g → ℝ × ℝ → Sf) (h₀ : ℝ) (ξ T' : Fin g → ℤ),
          (G, h₀, ξ, T') ∈ ({(Ga, ha₀, ξa, Ta), (Gc, hb₀, ξc, Tb)} : Set _) →
          ∀ i, ∀ s : ℤ, s = 1 ∨ s = -1 →
          ∃ (D : C(closedBall (0 : ℂ) 1, M.carrier)) (sd : closedBall (0 : ℂ) 1 → ℂ × ℂ),
            (∀ θ, D (discRim (Circle.exp θ)) = Ψ (ι₁ (G i (θ, s * h₀)))) ∧ Continuous sd ∧
            (∀ v, IsSpinor (frameMap FM.isFrame (D v) (u (D v))) (sd v) ∧ sd v ≠ 0) ∧
            Winds (fun θ => normal (sd (discRim (Circle.exp θ)))
              (tangentValue (Ψ ∘ ι₁) (fun x => frameMap FM.isFrame x) Yf (G i (θ, s * h₀))))
              (-(s * ξ i) - τ * T' i)) ∧
        ∀ i, ∀ s : ℤ, s = 1 ∨ s = -1 →
          ∃ (D : C(closedBall (0 : ℂ) 1, N.carrier)) (sd : closedBall (0 : ℂ) 1 → ℂ × ℂ),
            (∀ θ, D (discRim (Circle.exp θ)) = ι₁ (Gc' i (θ, s * hc₀))) ∧ Continuous sd ∧
            (∀ v, IsSpinor (frameMap FN.isFrame (D v) (u' (D v))) (sd v) ∧ sd v ≠ 0) ∧
            Winds (fun θ => normal (sd (discRim (Circle.exp θ)))
              (tangentValue ι₁ (fun x => frameMap FN.isFrame x) Yf (Gc' i (θ, s * hc₀))))
              (-(s * ξc' i) - τ * Tc i) := by
  intro Ψ ι₁ u hu u' hu' Ga Gc Gc' hGa hGc hGc' hGa0 hGc0 hGc0' ξa ξc ξc' d hd heq hsa hsc hsc'
    ha₀ hb₀ hc₀ hah hbh hch Yf O hY hY0 hOa hOc hOc' Ta Tb Tc hTa hTb hTc
  obtain ⟨hι', hι, hsign', -⟩ :=
    memberSurface_spec S F₀ F₁ hcore hcross FM FN hχ hCol Φ hw hw' hτ hsign
  have hmem : ∀ q, (level Col ∘ Φ) q ∈ K.complement := fun q => hCol.mem_complement _
  obtain ⟨-, hemb, -, hr⟩ := fillingSurface_spec F₁ hχ hCol Φ
  obtain ⟨-, hemb', -, hr'⟩ := fillingSurface_spec F₀ hχ hCol Φ
  rw [← fillingChange_comp F₁ F₀ hmem] at hemb' hr'
  obtain ⟨hn, hn0⟩ := continuous_frameMap_field FM.isFrame hu
  obtain ⟨hn', hn0'⟩ := continuous_frameMap_field FN.isFrame hu'
  have hH := lowerBody_union_upperBody F₀ hχ
  have hH' := lowerBody_union_upperBody F₁ hχ
  obtain ⟨F, hFb, hFl, hFc⟩ := exists_lowerFlow hw hH
  obtain ⟨G, hGb, hGl, hGc1⟩ := exists_lowerFlow (isCompatibleField_neg hw)
    ((union_comm _ _).trans hH)
  obtain ⟨G', hGb', hGl', hGc1'⟩ := exists_lowerFlow (isCompatibleField_neg hw')
    ((union_comm _ _).trans hH')
  have hlt : ∀ {h₀ : ℝ}, h₀ ∈ Icc d (1 / 4) → h₀ < 1 := fun h => by linarith [h.2]
  refine ⟨fun G₀ h₀ ξ T' hmemG i s hs => ?_, fun i s hs => ?_⟩
  · rcases hmemG with e | e <;> simp only [Prod.mk.injEq, mem_singleton_iff] at e <;>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    · exact exists_disc_circleLine hι' hemb' (continuous_frameMap FM.isFrame) hτ hsign F
        (hr'.le.trans hFl.ge) ha hFc hn hn0 hGa hGa0 hd hah.1 (hlt hah) (hFb.symm ▸ hsa)
        (fun i t σ hσ e he => congrArg (frameMap FM.isFrame _)
          (heq i t e σ ⟨he.1, he.2.trans hah.2⟩ hσ).1) hY hY0 hOa hTa i hs
    · exact exists_disc_circleLine hι' hemb' (continuous_frameMap FM.isFrame) hτ hsign G
        (hr'.le.trans (inter_comm _ _ ▸ hGl.ge)) hc hGc1 hn hn0 hGc hGc0 hd hbh.1 (hlt hbh)
        (hGb.symm ▸ hsc) (fun i t σ hσ e he => congrArg (frameMap FM.isFrame _)
          (heq i t e σ ⟨he.1, he.2.trans hbh.2⟩ hσ).2.1) hY hY0 hOc hTb i hs
  · exact exists_disc_circleLine hι hemb (continuous_frameMap FN.isFrame) hτ hsign' G'
      (hr.le.trans (inter_comm _ _ ▸ hGl'.ge)) hc' hGc1' hn' hn0' hGc' hGc0' hd hch.1 (hlt hch)
      (hGb'.symm ▸ hsc') (fun i t σ hσ e he => congrArg (frameMap FN.isFrame _)
        (heq i t e σ ⟨he.1, he.2.trans hch.2⟩ hσ).2.2.2) hY hY0 hOc' hTc i hs

end SpinC

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
