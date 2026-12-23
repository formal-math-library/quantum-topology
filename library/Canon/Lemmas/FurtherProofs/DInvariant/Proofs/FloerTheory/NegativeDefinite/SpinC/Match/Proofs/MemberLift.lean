import Canon.Lemmas.FloerAnalysis.SpinPairing.SurfaceReading
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Geometry.Proofs.SurfaceTrace
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.BandLift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.LineTurns

/-!
# Lifts over the bands of loops of the surface

On the ends of the trace of a saddle flow, fillings of one knot with one surface, the compatible
fields of two generators lie to one side of the surface, with one sign, and a vector field of the
surface read in the two frames is transferred by the trace model and is nowhere along them.
Where the joined fields are the compatible fields the homotopy is the segment run backwards, so it
lifts over the band of a loop of the surface, and a field without zeros turns alike against the
two ends of the lift.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.memberSurface_spec`: the surface in
  the trace model.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.exists_memberLift`: the lift. -/

open Set Filter Function Topology Metric Manifold Bundle Module

open Canon (coreCircle)

open FloerAnalysis.Surgery (Filling SurfaceCollar tunnelExterior tunnelBody
  tunnelExterior_subset_complement)
open FurtherProofs.DInvariant.FloerAnalysis.Surgery (IsTriangleCoordinates
  isSmoothEmbedding_level_comp)

open FloerAnalysis.SpinClass FloerAnalysis.SpinClass.LowerFlow FloerAnalysis.Isotopy

open FloerAnalysis.SpinPairing (surfaceVel)

open HeegaardFloer HeegaardFloer.IsGeneratorSpinClass Manifold3 Manifold3.TunnelFilling

open PoleDegree EulerVect FloerAnalysis FloerAnalysis.Diag

open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A nonzero vector of the surface is not along a vector to one side of it. -/
theorem tangentValue_ne_smul {ι : S → M} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}
    {p : S} {n : ℝ × ℂ} {τ : ℝ}
    (h : 0 < τ * triple n (surfaceVel ι L p 1) (surfaceVel ι L p Complex.I)) {Y : S → ℂ}
    (hY : Y p ≠ 0) (r : ℝ) : tangentValue ι L Y p ≠ r • n := by
  set K : ℂ →ₗ[ℝ] ℝ × ℂ := (L (ι p)).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p).toLinearMap
  refine ne_smul_of_triple_ne_zero (X := K (Y p)) (Y := K (Complex.I * Y p)) ?_ r
  rw [triple_change, mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.mul_im]
  simp only [Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul,
    zero_add]
  exact mul_ne_zero (Complex.normSq_pos.2 hY).ne' fun e => h.ne' (mul_eq_zero_of_right _ e)

/-- The differential in frames carries the readings of the surface. -/
theorem frameChange_surfaceVel {eN : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
    (heN : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ eN univ)
    {eM : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (heM : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ eM univ) {U : Set N} (hU : IsOpen U)
    {Ψ : N → M} (hΨ : ContMDiffOn (𝓡 3) (𝓡 3) 1 Ψ U) {ι : S → N}
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) {p : S} (hp : ι p ∈ U) (v : ℂ) :
    frameChange heM eN Ψ (ι p) (surfaceVel ι (fun x => frameMap heN x) p v) =
      surfaceVel (Ψ ∘ ι) (fun x => frameMap heM x) p v := by
  show frameChange heM eN Ψ _ (frameMap heN _ _) = frameMap heM _ _
  rw [frameMap_apply, frameChange_frameCoord heM heN, frameMap_apply, mfderiv_comp _
    ((hΨ.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt one_ne_zero)
    ((hι _).mdifferentiableAt (by simp))]
  rfl

end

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
  {T : Knot.Tube K}

omit [T2Space U] [Nonempty M.carrier] in
/-- The surface misses the open solid torus of a filling. -/
theorem fillingSurface_notMem_openTorus {p' q' r' s' : ℤ}
    (Fi : Filling oY T p' q' r' s' M.carrier M.orientation) {t : ℕ}
    {χ : Fin t → EuclideanSpace ℝ (Fin 3) → Y} (hχ : IsTunnelCharts T.closedTube χ) {m : M.carrier}
    (hm : m ∈ Fi.lowerBody χ) : m ∉ Fi.openTorus := by
  intro hO
  obtain ⟨y, hy, rfl⟩ := hm
  have hyK : y ∈ K.complement := tunnelExterior_subset_complement hy
  have hopen : IsOpen (Subtype.val '' (Fi.e ⁻¹' Fi.openTorus)) :=
    K.complement.isOpen.isOpenMap_subtype_val _
      (Fi.isOpen_openTorus.preimage Fi.isOpenEmbedding.continuous)
  obtain ⟨_, ⟨z, hz, rfl⟩, hzb⟩ := mem_closure_iff.1 hy _ hopen
    ⟨⟨y, hyK⟩, by rwa [mem_preimage, ← Fi.extend_apply], rfl⟩
  have hup : Fi.e z ∈ Fi.upperBody χ := by
    obtain ⟨x, hx, hxe⟩ := hz
    exact Or.inl ⟨x, ⟨hx.1, ball_subset_closedBall hx.2⟩, hxe⟩
  exact (Fi.compl_upperBody hχ).ge ⟨z, hzb, Fi.extend_apply z⟩ hup

variable {p₀ q₀ r₀ s₀ p₁ q₁ r₁ s₁ : ℤ}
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
/-- **The surface in the trace model.**  It misses the open solid torus, the model transfers
readings of its vector fields, and at a compatible field of the one end to the side `τ` of it the
compatible fields of the other end, there and carried over, are to the same side; so neither is
along a vector of the surface but zero. -/
theorem memberSurface_spec {g : ℕ} {a c c' : Fin g → Circle → Sf}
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
    let D := traceModelOfFlow S FM FN
    let Ψ := fillingChange F₁ F₀
    let ι₁ := F₁.extend ∘ level Col ∘ Φ
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (Ψ ∘ ι₁) ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι₁ ∧
      (∀ q₀ : Sf, ∀ v ∈ (chartAt ℂ q₀).target, 0 < (τ : ℝ) *
        surfaceTriple ι₁ (fun x => frameMap FN.isFrame x) w' (chartAt ℂ q₀) v) ∧
      ∀ q, Ψ (ι₁ q) ∉ F₀.openTorus ∧
        0 < (τ : ℝ) * triple
            (frameChange FM.isFrame FN.toFun Ψ (ι₁ q) (frameMap FN.isFrame (ι₁ q) (w' (ι₁ q))))
            (surfaceVel (Ψ ∘ ι₁) (fun x => frameMap FM.isFrame x) q 1)
            (surfaceVel (Ψ ∘ ι₁) (fun x => frameMap FM.isFrame x) q Complex.I) ∧
        ∀ V : Sf → ℂ,
          D.transfer (Ψ (ι₁ q)) (tangentValue (Ψ ∘ ι₁) (fun x => frameMap FM.isFrame x) V q) =
              tangentValue ι₁ (fun x => frameMap FN.isFrame x) V q ∧
            (V q ≠ 0 → ∀ r : ℝ,
              tangentValue (Ψ ∘ ι₁) (fun x => frameMap FM.isFrame x) V q ≠
                  r • frameMap FM.isFrame (Ψ (ι₁ q)) (w (Ψ (ι₁ q))) ∧
                tangentValue ι₁ (fun x => frameMap FN.isFrame x) V q ≠
                  r • frameMap FN.isFrame (ι₁ q) (w' (ι₁ q))) := by
  intro D Ψ ι₁
  have hmem : ∀ q, (level Col ∘ Φ) q ∈ K.complement := fun q => hCol.mem_complement _
  have hΨι : Ψ ∘ ι₁ = F₀.extend ∘ level Col ∘ Φ := fillingChange_comp F₁ F₀ hmem
  obtain ⟨hι, -, hdι, hr⟩ := fillingSurface_spec F₁ hχ hCol Φ
  obtain ⟨hι', -, hdι', hr'⟩ := fillingSurface_spec F₀ hχ hCol Φ
  rw [← hΨι] at hι' hdι' hr'
  have hU : ∀ q, ι₁ q ∈ range F₁.e := fun q =>
    ⟨⟨_, hmem q⟩, (F₁.extend_apply ⟨_, hmem q⟩).symm⟩
  have hΨH : Ψ '' F₁.lowerBody χ = F₀.lowerBody χ :=
    image_fillingChange F₁ F₀ tunnelExterior_subset_complement
  have htr : ∀ q (V : Sf → ℂ), D.transfer (Ψ (ι₁ q))
      (tangentValue (Ψ ∘ ι₁) (fun x => frameMap FM.isFrame x) V q) =
        tangentValue ι₁ (fun x => frameMap FN.isFrame x) V q := fun q V => by
    show D.transfer _ (surfaceVel (Ψ ∘ ι₁) (fun x => frameMap FM.isFrame x) q (V q)) = _
    rw [← frameChange_surfaceVel FN.isFrame FM.isFrame F₁.isOpenEmbedding.isOpen_range
      (contMDiffOn_fillingChange F₁ F₀) hι (hU q),
      show Ψ (ι₁ q) = F₀.extend ((level Col ∘ Φ) q) from congrFun hΨι q]
    exact (surface_traceModelOfFlow S FM FN F₀ F₁ hcore hcross (hmem q)).2.2 _
  -- the signs
  obtain ⟨F, hFb, hFl, -⟩ := exists_lowerFlow hw (lowerBody_union_upperBody F₀ hχ)
  obtain ⟨F', hFb', hFl', -⟩ := exists_lowerFlow hw' (lowerBody_union_upperBody F₁ hχ)
  have hJl : range (Ψ ∘ ι₁) = F.level := hr'.trans hFl.symm
  have hιl : range ι₁ = F'.level := hr.trans hFl'.symm
  obtain ⟨τ', hτ', hsign'⟩ := exists_surfaceSign hι hdι (continuous_frameMap FN.isFrame)
    (injective_frameMap FN.isFrame) F'.f_smooth
    (fun q => show ι₁ q ∈ F'.level from hιl.le (mem_range_self q)) (V := w')
    (continuous_frame (continuous_frameMap FN.isFrame) hw'.1.continuous) fun q =>
      (F'.increasing _ (F'.ne_zero_of_level (hιl.le (mem_range_self q)))).ne'
  obtain ⟨V, hV, hVsign⟩ := exists_carried_sign F F' FN.isFrame FM.isFrame
    F₁.isOpenEmbedding.isOpen_range (contMDiffOn_fillingChange F₁ F₀)
    (injOn_fillingChange F₁ F₀)
    (det_frameChange_fillingChange F₁ F₀ FN.isFrame FM.isFrame FN.positive FM.positive)
    (hFb'.le.trans (lowerBody_subset_range F₁)) (by rw [hFb', hFb, hΨH])
    (by rw [← hJl, ← hιl]; exact (range_comp Ψ ι₁).symm.le) hιl.le hdι' hι' hτ hsign
  have hpos : ∀ q, 0 < (τ : ℝ) * triple
      (frameChange FM.isFrame FN.toFun Ψ (ι₁ q) (frameMap FN.isFrame (ι₁ q) (w' (ι₁ q))))
      (surfaceVel (Ψ ∘ ι₁) (fun x => frameMap FM.isFrame x) q 1)
      (surfaceVel (Ψ ∘ ι₁) (fun x => frameMap FM.isFrame x) q Complex.I) := fun q => by
    have h := hVsign q _ (mem_chart_target ℂ q)
    rw [surfaceTriple, chartVel_self _ _ hι', chartVel_self _ _ hι',
      (chartAt ℂ q).left_inv (mem_chart_source ℂ q)] at h
    rwa [← hV q]
  obtain rfl : τ' = τ := by
    obtain ⟨q⟩ := ‹Nonempty Sf›
    have h1 := hpos q
    rw [← frameChange_surfaceVel FN.isFrame FM.isFrame F₁.isOpenEmbedding.isOpen_range
      (contMDiffOn_fillingChange F₁ F₀) hι (hU q), ← frameChange_surfaceVel FN.isFrame FM.isFrame
      F₁.isOpenEmbedding.isOpen_range (contMDiffOn_fillingChange F₁ F₀) hι (hU q),
      ← ContinuousLinearMap.coe_coe, triple_map, mul_left_comm] at h1
    have h2 : 0 < (τ : ℝ) * triple (frameMap FN.isFrame (ι₁ q) (w' (ι₁ q)))
        (surfaceVel ι₁ (fun x => frameMap FN.isFrame x) q 1)
        (surfaceVel ι₁ (fun x => frameMap FN.isFrame x) q Complex.I) :=
      pos_of_mul_pos_right h1 (det_frameChange_fillingChange F₁ F₀ FN.isFrame FM.isFrame
        FN.positive FM.positive _ (hU q)).le
    have h3 := hsign' q _ (mem_chart_target ℂ q)
    rw [surfaceTriple, chartVel_self _ _ hι, chartVel_self _ _ hι,
      (chartAt ℂ q).left_inv (mem_chart_source ℂ q)] at h3
    change 0 < (τ' : ℝ) * triple _ (surfaceVel ι₁ (fun x => frameMap FN.isFrame x) q 1)
      (surfaceVel ι₁ (fun x => frameMap FN.isFrame x) q Complex.I) at h3
    rcases hτ with rfl | rfl <;> rcases hτ' with rfl | rfl <;>
      first | rfl | (push_cast at h2 h3; nlinarith)
  refine ⟨hι', hι, hsign', fun q => ⟨fillingSurface_notMem_openTorus F₀ hχ
    (hr'.le (mem_range_self q)).1, hpos q, fun V => ⟨htr q V, fun hV r => ⟨?_, ?_⟩⟩⟩⟩
  · have h := hsign q _ (mem_chart_target ℂ q)
    rw [surfaceTriple, chartVel_self _ _ hι', chartVel_self _ _ hι',
      (chartAt ℂ q).left_inv (mem_chart_source ℂ q)] at h
    exact tangentValue_ne_smul h hV r
  · have h := hsign' q _ (mem_chart_target ℂ q)
    rw [surfaceTriple, chartVel_self _ _ hι, chartVel_self _ _ hι,
      (chartAt ℂ q).left_inv (mem_chart_source ℂ q)] at h
    exact tangentValue_ne_smul h hV r

omit [T2Space X₀] [CompactSpace X₀] in
include S hcore hcross hχ hCol in
/-- **The lift.**  Over the band of a loop of the surface off the part where the fields differ
from the compatible ones and off the zeros of a vector field of the surface, the joining lifts,
and the field read in the frame turns alike against both ends. -/
theorem exists_memberLift {g : ℕ} {a c c' : Fin g → Circle → Sf}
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
    let D := traceModelOfFlow S FM FN
    let Ψ := fillingChange F₁ F₀
    let ι₁ := F₁.extend ∘ level Col ∘ Φ
    ∀ {P : Set (ℝ × M.carrier)} (J : D.JoinData P) {Z : Set (ℝ × M.carrier)}
      {Hh : ℝ → M.carrier → ℝ × ℂ} {R Tl : ℝ × M.carrier → ℂ × ℂ} {e : M.carrier → ℂ}
      {Wn : Set Sf}, (∀ σ q, (σ, Ψ (ι₁ q)) ∉ Z) →
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∉ F₀.openTorus,
        J.joining τ q = Hh (max 0 (min 1 (3 * τ - 1))) q) →
      ContinuousOn R (Icc 0 1 ×ˢ ((Ψ ∘ ι₁) '' Wnᶜ)) →
      ContinuousOn Tl (Icc 0 1 ×ˢ ((Ψ ∘ ι₁) '' Wnᶜ)) →
      ContinuousOn e ((Ψ ∘ ι₁) '' Wnᶜ) →
      (∀ q ∉ Wn,
        (∀ τ ∈ Icc (0 : ℝ) 1, (IsSpinor (segmentAt τ
            (frameChange FM.isFrame FN.toFun Ψ (ι₁ q) (frameMap FN.isFrame (ι₁ q) (w' (ι₁ q))))
            (frameMap FM.isFrame (Ψ (ι₁ q)) (w (Ψ (ι₁ q))))) (Tl (τ, Ψ (ι₁ q))) ∧
            Tl (τ, Ψ (ι₁ q)) ≠ 0) ∧
          ((τ, Ψ (ι₁ q)) ∉ Z →
            IsSpinor (Hh τ (Ψ (ι₁ q))) (R (τ, Ψ (ι₁ q))) ∧ R (τ, Ψ (ι₁ q)) ≠ 0)) ∧
        R (1, Ψ (ι₁ q)) = Tl (0, Ψ (ι₁ q)) ∧
        R (0, Ψ (ι₁ q)) = (Complex.exp (e (Ψ (ι₁ q))) * (Tl (1, Ψ (ι₁ q))).1,
          Complex.exp (e (Ψ (ι₁ q))) * (Tl (1, Ψ (ι₁ q))).2)) →
      ∀ {Yf : Sf → ℂ} {Zs : Set Sf},
        (∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Sf,
          ContinuousOn (TransverseField.component Yf ψ) (ψ.source ∩ Zsᶜ)) →
        (∀ q ∉ Zs, Yf q ≠ 0) →
        ∀ {ιM : C(Sf, M.carrier)}, (∀ q, ιM q = Ψ (ι₁ q)) → ∀ (hoff : ∀ q, ιM q ∉ D.core)
          (f : C(Circle, Sf)), (∀ u, f u ∉ Wn ∧ f u ∉ Zs) →
          ∃ (Sb : C(unitInterval × Circle, ℂ × ℂ)) (k : ℤ),
            (∀ v, IsSpinor (J.joining (D.phase (D.band (ιM.comp f) (fun _ => hoff _) v))
              (ιM (f v.2))) (Sb v) ∧ Sb v ≠ 0) ∧
            Winds (fun θ => normal (Sb (0, Circle.exp θ))
              (tangentValue (Ψ ∘ ι₁) (fun x => frameMap FM.isFrame x) Yf (f (Circle.exp θ)))) k ∧
            Winds (fun θ => normal (Sb (1, Circle.exp θ))
              (tangentValue (Ψ ∘ ι₁) (fun x => frameMap FM.isFrame x) Yf (f (Circle.exp θ))))
              k := by
  intro D Ψ ι₁ P J Z Hh R Tl e Wn hZ hjoin hR hTl he hlift Yf Zs hY hY0 ιM hιM hoff f hf
  obtain ⟨hι', -, -, hsurf⟩ :=
    memberSurface_spec S F₀ F₁ hcore hcross FM FN hχ hCol Φ hw hw' hτ hsign
  have hmem : ∀ u, ιM (f u) ∈ (Ψ ∘ ι₁) '' Wnᶜ := fun u => ⟨f u, (hf u).1, (hιM _).symm⟩
  have hfc : Continuous fun u => ιM (f u) := ιM.continuous.comp f.continuous
  set v : C(Circle, ℝ × ℂ) := ⟨fun u => tangentValue (Ψ ∘ ι₁) (fun x => frameMap FM.isFrame x) Yf
      (f u),
    (continuousOn_tangentValue hι' (continuous_frameMap FM.isFrame) hY).comp_continuous
      f.continuous fun u => (hf u).2⟩ with hv
  have hseg : ∀ τ' ∈ Icc (0 : ℝ) 1, ∀ u, 0 < (τ : ℝ) * triple (segmentAt τ'
      (frameChange FM.isFrame FN.toFun Ψ (ι₁ (f u))
        (frameMap FN.isFrame (ι₁ (f u)) (w' (ι₁ (f u)))))
      (frameMap FM.isFrame (Ψ (ι₁ (f u))) (w (Ψ (ι₁ (f u))))))
      (surfaceVel (Ψ ∘ ι₁) (fun x => frameMap FM.isFrame x) (f u) 1)
      (surfaceVel (Ψ ∘ ι₁) (fun x => frameMap FM.isFrame x) (f u) Complex.I) := fun τ' hτ' u => by
    refine triple_segmentAt_pos (hsurf (f u)).2.1 ?_ hτ'
    have h := hsign (f u) _ (mem_chart_target ℂ _)
    rw [surfaceTriple, chartVel_self _ _ hι', chartVel_self _ _ hι',
      (chartAt ℂ (f u)).left_inv (mem_chart_source ℂ _)] at h
    exact h
  refine TraceModel.exists_bandLift J (l := ιM.comp f) (hl := fun _ => hoff _)
    (H := fun s u => Hh s (ιM (f u))) (fun s hs u => hjoin s hs _ ?_)
    (R := fun x => R (x.1, ιM (f x.2))) (T := fun x => Tl (x.1, ιM (f x.2)))
    (e := fun u => e (ιM (f u))) ?_ ?_ (he.comp_continuous hfc hmem) (fun s hs u => ?_)
    (n₁ := fun u => frameChange FM.isFrame FN.toFun Ψ (ι₁ (f u))
      (frameMap FN.isFrame (ι₁ (f u)) (w' (ι₁ (f u)))))
    (n₀ := fun u => frameMap FM.isFrame (Ψ (ι₁ (f u))) (w (Ψ (ι₁ (f u)))))
    (fun s hs u => ?_) (fun u => ?_) (fun u => ?_) (fun s hs u e0 => ?_) (v := v)
    fun s hs u r => ?_
  · show ιM (f u) ∉ F₀.openTorus
    rw [hιM]
    exact (hsurf _).1
  · exact hR.comp (f := fun x : ℝ × Circle => (x.1, ιM (f x.2))) (by fun_prop)
      fun x hx => ⟨hx.1, hmem _⟩
  · exact hTl.comp (f := fun x : ℝ × Circle => (x.1, ιM (f x.2))) (by fun_prop)
      fun x hx => ⟨hx.1, hmem _⟩
  · simp only [hιM]
    exact ((hlift _ (hf u).1).1 s hs).2 (hZ s _)
  · simp only [hιM]
    exact ((hlift _ (hf u).1).1 s hs).1
  · simp only [hιM]
    exact (hlift _ (hf u).1).2.1
  · simp only [hιM]
    exact (hlift _ (hf u).1).2.2
  · have h := hseg s hs u
    rw [e0] at h
    simp [triple] at h
  · exact tangentValue_ne_smul (hseg s hs u) (hY0 _ (hf u).2) r

end SpinC

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
