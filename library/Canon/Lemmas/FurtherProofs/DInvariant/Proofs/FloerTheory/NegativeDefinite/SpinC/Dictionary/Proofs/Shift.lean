import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Cylinder
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Insert
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Geometry.Proofs.EveryStructure
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinCFour.RestrictionUnique

/-!
# The shift of the numbers

Two structures with one pair of restrictions `t`, `t₁` and numbers `L₁`, `L₂` give for every
structure over `t` and every integer `w` a structure with the same pair of restrictions as that
one and number greater by `w (L₁ - L₂)`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.exists_restrictsTo_add`:
  one step.
*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.exists_restrictsTo_add_mul`:
  all steps, on the cylinder over the longitude. -/

open Module Set Metric AlgebraicTopology FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  SingularSimplex

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel

open _root_.FloerTheory.NegativeDefinite _root_.FloerTheory.NegativeDefinite.SpinC
  _root_.FloerTheory.NegativeDefinite.SpinC.TraceModel

open FurtherProofs.DInvariant

open TraceSquare

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}
  {D : TraceModel W.carrier M.carrier N.carrier} {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {K : Knot.Link (𝓡 3) Y 1} {oY : Manifold.Orientation (𝓡 3) Y} {T : Knot.Tube K}
  {p q r s : ℤ} {oN : Manifold.Orientation (𝓡 3) N.carrier}
  {Fi : Surgery.Filling oY T p q r s N.carrier oN} {a₀ : ℝ}
  {C : singularChain (unitInterval × Circle) 2}
  {eM : ∀ y : M.carrier, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
  {AM : ∀ y : M.carrier, LoopSurgery.TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (W.inCollar (0, y))}
  {eN : ∀ y : N.carrier, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
  {AN : ∀ y : N.carrier, LoopSurgery.TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (W.outCollar (0, y))}
  {κ κ' : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ}

/-- **One step of the shift.** -/
theorem exists_restrictsTo_add (hD : D.IsRegular)
    (hlow : D.lower.IsPositive W.orientation) (hup : D.upper.IsPositive W.orientation)
    (hfootM : ∀ y, W.inEnd y ∈ D.lower.domain ∧ D.lower.base (W.inEnd y) = y ∧
      D.lower.time (W.inEnd y) = 0)
    (hfootN : ∀ y, W.outEnd y ∈ D.upper.domain ∧ D.upper.base (W.outEnd y) = y ∧
      D.upper.time (W.outEnd y) = 0)
    (hAM : IsEndFrame W.orientation M.orientation (fun y => W.inCollar (0, y)) eM AM)
    (hreadM : ∀ y u, D.lower.read (W.inCollar (0, y))
      (mfderiv (𝓡 3) (𝓡∂ 4) (fun y => W.inCollar (0, y)) y (eM y (κ.symm u))) = u)
    (hTM : ∀ y, ((AM y).inverse (D.T (W.inCollar (0, y)))).2 < 0)
    (hAN : IsEndFrame W.orientation N.orientation (fun y => W.outCollar (0, y)) eN AN)
    (hreadN : ∀ y u, D.upper.read (W.outCollar (0, y))
      (mfderiv (𝓡 3) (𝓡∂ 4) (fun y => W.outCollar (0, y)) y (eN y (κ'.symm u))) = u)
    (hTN : ∀ y, ((AN y).inverse (D.T (W.outCollar (0, y)))).2 < 0)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hcore : interior D.core = ∅) (hrange : D.across '' D.coreᶜ = Fi.coreCircleᶜ)
    (hC : singularChainBoundary _ 2 C = Finsupp.single (ofPath (loopPath (annulusRim 1))) 1 -
      Finsupp.single (ofPath (loopPath (annulusRim 0))) 1)
    {t : Manifold.VectorFieldClass (𝓡 3) M.carrier}
    {t₁ t' : Manifold.VectorFieldClass (𝓡 3) N.carrier}
    {σ₁ σ₂ σ : SpinCStructure W.orientation} {L₁ L₂ Λ : ℚ}
    (hσ₁ : RestrictsTo M.orientation (fun y => W.inCollar (0, y)) σ₁ t ∧
      RestrictsTo N.orientation (fun y => W.outCollar (0, y)) σ₁ t₁)
    (hσ₂ : RestrictsTo M.orientation (fun y => W.inCollar (0, y)) σ₂ t ∧
      RestrictsTo N.orientation (fun y => W.outCollar (0, y)) σ₂ t₁)
    (hσ : RestrictsTo M.orientation (fun y => W.inCollar (0, y)) σ t ∧
      RestrictsTo N.orientation (fun y => W.outCollar (0, y)) σ t')
    (h₁ : HasTraceValue (circleLoop (meridianCircle Fi a₀ 1))
      (circleLoop (meridianBack hrange a₀ one_pos))
      (singularChainPush 2 (D.band _ (meridianBack_notMem hrange a₀ one_pos)) C) σ₁ L₁)
    (h₂ : HasTraceValue (circleLoop (meridianCircle Fi a₀ 1))
      (circleLoop (meridianBack hrange a₀ one_pos))
      (singularChainPush 2 (D.band _ (meridianBack_notMem hrange a₀ one_pos)) C) σ₂ L₂)
    (h : HasTraceValue (circleLoop (meridianCircle Fi a₀ 1))
      (circleLoop (meridianBack hrange a₀ one_pos))
      (singularChainPush 2 (D.band _ (meridianBack_notMem hrange a₀ one_pos)) C) σ Λ) :
    ∃ σ' : SpinCStructure W.orientation,
      RestrictsTo M.orientation (fun y => W.inCollar (0, y)) σ' t ∧
      RestrictsTo N.orientation (fun y => W.outCollar (0, y)) σ' t' ∧
      HasTraceValue (circleLoop (meridianCircle Fi a₀ 1))
        (circleLoop (meridianBack hrange a₀ one_pos))
        (singularChainPush 2 (D.band _ (meridianBack_notMem hrange a₀ one_pos)) C) σ'
        (Λ + (L₁ - L₂)) := by
  classical
  obtain ⟨g⟩ : Nonempty (Metric4 W.carrier) :=
    FloerAnalysis.exists_riemannianMetric_of_modelWithCorners
  have hconnM := hM.2.2.2.2.1
  have hconnN := hN.2.2.2.2.1
  have hz : ∀ {Z : Type} (κ₀ : EuclideanHalfSpace 1 × Z → W.carrier) (y : Z),
      κ₀ (0, y) = κ₀ (Manifold.halfLineMk 0, y) := fun κ₀ y =>
    congrArg (fun x => κ₀ (x, y))
      (Subtype.ext (show (0 : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 (max 0 0) by
        simp only [max_self]
        exact ((PiLp.single_eq_zero_iff 2 _).2 rfl).symm))
  have hdomM : ∀ y, W.inCollar (0, y) ∈ D.lower.domain ∧
      D.lower.base (W.inCollar (0, y)) = ContinuousMap.id M.carrier y ∧
      D.lower.time (W.inCollar (0, y)) = 0 := fun y => by
    rw [hz W.inCollar]; exact hfootM y
  have hdomN : ∀ y, W.outCollar (0, y) ∈ D.upper.domain ∧
      D.upper.base (W.outCollar (0, y)) = ContinuousMap.id N.carrier y ∧
      D.upper.time (W.outCollar (0, y)) = 0 := fun y => by
    rw [hz W.outCollar]; exact hfootN y
  obtain ⟨P, F, hP, rfl⟩ := exists_joinData_spinC_eq g hD σ
  obtain ⟨x⟩ := hconnM.toNonempty
  obtain ⟨z⟩ := hconnN.toNonempty
  have e := (restrictsTo_gluedFields_lower F hP hAM hσ.1.1 κ hdomM hreadM hTM).eq_of_restrictsTo
    hσ.1
  -- data with the map of `F` on `M`
  have same : ∀ {τ : SpinCStructure W.orientation},
      RestrictsTo M.orientation (fun y => W.inCollar (0, y)) τ t →
      ∃ (P' : Finset (ℝ × M.carrier)) (F' : D.JoinData (P' : Set (ℝ × M.carrier)))
        (hP' : ∀ q ∈ P', q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)),
        F'.lowerMap = F.lowerMap ∧
        τ = (pairOfFields W.orientation g (gluedFields F' hP')).spinC := fun {τ} hτ => by
    obtain ⟨P₀, F₀, hP₀, rfl⟩ := exists_joinData_spinC_eq g hD τ
    have e₀ := (restrictsTo_gluedFields_lower F₀ hP₀ hAM hσ.1.1 κ hdomM hreadM
      hTM).eq_of_restrictsTo hτ
    obtain ⟨f, hf, hf0, hf01⟩ := D.lower.exists_homotopy_of_mk_eq hAM hσ.1.1 κ
      (fun y => (hdomM y).1) hreadM (F.continuous_lowerMap.comp (ContinuousMap.id _).continuous)
      (fun y => F.lowerMap_ne_zero _)
      (F₀.continuous_lowerMap.comp (ContinuousMap.id _).continuous)
      (fun y => F₀.lowerMap_ne_zero _) (e.trans e₀.symm) x
    obtain ⟨P', F', hP', hl, -, heq⟩ := exists_joinData_lowerMap_eq (oX := W.orientation) (g := g)
      hD hcore F₀ hP₀ F.continuous_lowerMap F.lowerMap_ne_zero hf hf0 hf01
    exact ⟨P', F', hP', hl, heq⟩
  obtain ⟨P₁, F₁, hP₁, ha₁, rfl⟩ := same hσ₁.1
  obtain ⟨P₂, F₂, hP₂, ha₂, rfl⟩ := same hσ₂.1
  have e₁ := (restrictsTo_gluedFields_upper F₁ hP₁ hAN hσ.2.1 κ' hdomN hreadN
    hTN).eq_of_restrictsTo hσ₁.2
  have e₂ := (restrictsTo_gluedFields_upper F₂ hP₂ hAN hσ.2.1 κ' hdomN hreadN
    hTN).eq_of_restrictsTo hσ₂.2
  obtain ⟨f, hf, hf0, hf01⟩ := D.upper.exists_homotopy_of_mk_eq hAN hσ.2.1 κ'
    (fun y => (hdomN y).1) hreadN (F₁.continuous_upperMap.comp (ContinuousMap.id _).continuous)
    (fun y => F₁.upperMap_ne_zero _)
    (F₂.continuous_upperMap.comp (ContinuousMap.id _).continuous)
    (fun y => F₂.upperMap_ne_zero _) (e₁.trans e₂.symm) z
  obtain ⟨P', G, hP', hGl, hGu, hG⟩ := exists_joinData_add hD hlow hup hfootM hfootN hM hN ha₁ ha₂
    hrange hC hf hf0 hf01 h h₁ h₂
  have e' := (restrictsTo_gluedFields_upper F hP hAN hσ.2.1 κ' hdomN hreadN
    hTN).eq_of_restrictsTo hσ.2
  refine ⟨_, ?_, ?_, hG⟩
  · rw [← e]
    have h' := restrictsTo_gluedFields_lower (oX := W.orientation) (g := g) G hP' hAM hσ.1.1 κ
      hdomM hreadM hTM
    simp only [hGl] at h'
    exact h'
  · rw [← e']
    have h' := restrictsTo_gluedFields_upper (oX := W.orientation) (g := g) G hP' hAN hσ.2.1 κ'
      hdomN hreadN hTN
    simp only [hGu] at h'
    exact h'

/-- **The shift.**  The numbers are read on a loop `γ` over the longitude and a chain `A` of the
cylinder. -/
theorem exists_restrictsTo_add_mul {Fs : Manifold.FramedSphere.Embedding M.orientation 1 2}
    {c : M.carrier × unitInterval → W.carrier} {h : Plane × Plane → W.carrier}
    (hS : Fs.IsTraceWith N.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h)
    (hD : D.IsRegular)
    (hlow : D.lower.IsPositive W.orientation) (hup : D.upper.IsPositive W.orientation)
    (hfootM : ∀ y, W.inEnd y ∈ D.lower.domain ∧ D.lower.base (W.inEnd y) = y ∧
      D.lower.time (W.inEnd y) = 0)
    (hfootN : ∀ y, W.outEnd y ∈ D.upper.domain ∧ D.upper.base (W.outEnd y) = y ∧
      D.upper.time (W.outEnd y) = 0)
    (hAM : IsEndFrame W.orientation M.orientation (fun y => W.inCollar (0, y)) eM AM)
    (hreadM : ∀ y u, D.lower.read (W.inCollar (0, y))
      (mfderiv (𝓡 3) (𝓡∂ 4) (fun y => W.inCollar (0, y)) y (eM y (κ.symm u))) = u)
    (hTM : ∀ y, ((AM y).inverse (D.T (W.inCollar (0, y)))).2 < 0)
    (hAN : IsEndFrame W.orientation N.orientation (fun y => W.outCollar (0, y)) eN AN)
    (hreadN : ∀ y u, D.upper.read (W.outCollar (0, y))
      (mfderiv (𝓡 3) (𝓡∂ 4) (fun y => W.outCollar (0, y)) y (eN y (κ'.symm u))) = u)
    (hTN : ∀ y, ((AN y).inverse (D.T (W.outCollar (0, y)))).2 < 0)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hcore : interior D.core = ∅) (hrange : D.across '' D.coreᶜ = Fi.coreCircleᶜ)
    (hlong : ∀ u : ℝ, meridianBack hrange a₀ one_pos (Circle.exp (2 * π * u)) =
      (longitudeLoop Fs u : M.carrier))
    (hcyl : ∀ (u : ℝ) (σ : unitInterval),
      c ((longitudeLoop Fs u : M.carrier), σ) ∈ D.lower.domain ∧
      D.lower.base (c ((longitudeLoop Fs u : M.carrier), σ)) = (longitudeLoop Fs u : M.carrier))
    {γ : C(ℝ, N.carrier)}
    (hγ : ∀ u ∈ Icc (0 : ℝ) 1, W.outEnd (γ u) = c ((longitudeLoop Fs u : M.carrier), 1))
    {A : singularChain W.carrier 2} (hA : A ∈ singularChainsIn W.carrier (range c) 2)
    (hAb : singularChainBoundary W.carrier 2 A = Finsupp.single (seg (W.outEnd.comp γ) 0 1) 1 -
      Finsupp.single (seg (W.inEnd.comp ((exteriorIncl Fs).comp (longitudeLoop Fs))) 0 1) 1)
    {t : Manifold.VectorFieldClass (𝓡 3) M.carrier}
    {t₁ : Manifold.VectorFieldClass (𝓡 3) N.carrier} {σ₁ σ₂ : SpinCStructure W.orientation}
    {L₁ L₂ : ℚ}
    (hσ₁ : RestrictsTo M.orientation (fun y => W.inCollar (0, y)) σ₁ t ∧
      RestrictsTo N.orientation (fun y => W.outCollar (0, y)) σ₁ t₁)
    (hσ₂ : RestrictsTo M.orientation (fun y => W.inCollar (0, y)) σ₂ t ∧
      RestrictsTo N.orientation (fun y => W.outCollar (0, y)) σ₂ t₁)
    (h₁ : HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A σ₁ L₁)
    (h₂ : HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A σ₂ L₂)
    {t' : Manifold.VectorFieldClass (𝓡 3) N.carrier} {σ : SpinCStructure W.orientation} {Λ : ℚ}
    (hσM : RestrictsTo M.orientation (fun y => W.inCollar (0, y)) σ t)
    (hσN : RestrictsTo N.orientation (fun y => W.outCollar (0, y)) σ t')
    (hΛ : HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A σ Λ) (w : ℤ) :
    ∃ σ' : SpinCStructure W.orientation,
      RestrictsTo M.orientation (fun y => W.inCollar (0, y)) σ' t ∧
      RestrictsTo N.orientation (fun y => W.outCollar (0, y)) σ' t' ∧
      HasTraceValue γ ((exteriorIncl Fs).comp (longitudeLoop Fs)) A σ' (Λ + w * (L₁ - L₂)) := by
  obtain ⟨C, hC⟩ := exists_annulusChain
  have hband := hasTraceValue_band_iff hS hfootM hfootN hM hN hrange hlong hcyl hγ hA hAb hC
  simp only [hband] at h₁ h₂ hΛ ⊢
  induction w using Int.induction_on with
  | zero => exact ⟨σ, hσM, hσN, by simpa using hΛ⟩
  | succ i ih =>
    obtain ⟨σ', h', h'', hv⟩ := ih
    obtain ⟨σ'', k', k'', kv⟩ := exists_restrictsTo_add hD hlow hup hfootM hfootN hAM hreadM hTM hAN
      hreadN hTN hM hN hcore hrange hC hσ₁ hσ₂ ⟨h', h''⟩ h₁ h₂ hv
    refine ⟨σ'', k', k'', ?_⟩
    convert kv using 1
    push_cast
    ring
  | pred i ih =>
    obtain ⟨σ', h', h'', hv⟩ := ih
    obtain ⟨σ'', k', k'', kv⟩ := exists_restrictsTo_add hD hlow hup hfootM hfootN hAM hreadM hTM hAN
      hreadN hTN hM hN hcore hrange hC hσ₂ hσ₁ ⟨h', h''⟩ h₂ h₁ hv
    refine ⟨σ'', k', k'', ?_⟩
    convert kv using 1
    push_cast
    ring

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel

end
