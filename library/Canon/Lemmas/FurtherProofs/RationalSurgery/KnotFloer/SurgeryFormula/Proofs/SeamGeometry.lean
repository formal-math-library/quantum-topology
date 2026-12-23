/-
The steps of the seam on the families of waves.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SeamStep
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepCountsGeneric
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepInjective

/-!
# The steps of the seam on families of waves

Where the segment from `w` to `z` meets a step's four families only in the meridian at height
zero, it joins the two points off the lower circles and both families of waves, so an admissible
quadruple about `w` whose corners are cycles with unit product gives the forward half of a step of
the seam at generic choices on any common data, and an injective triangle of the first three
families gives the half backwards.

## Main results

* `KnotFloer.SurgeryFormula.IsStepSystem.segment_properties`: the segment.
* `KnotFloer.SurgeryFormula.IsStepSystem.exists_seamForward`: the forward half.
* `KnotFloer.SurgeryFormula.IsStepSystem.exists_seamBack`: the half backwards.
* `KnotFloer.SurgeryFormula.IsStepSystem.exists_seamCounts`: the counts of a level.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Function Filter Metric HeegaardFloer Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsStepSystem

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {Ns : ℤ} {ε b' b η : ℝ}
  {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S} {d r : ℤ} {l₁ h₁ l₂ h₂ : ℝ}

omit [RiemannSurface S] in
/-- **The segment from `w` to `z`** joins the points off all four families, and meets none of the
first three. -/
theorem segment_properties
    (hseg : ∀ θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ i : Fin 4, (θ ≠ 0 ∨ i ≠ 3) →
      F.band F.μ (F.s₀, θ) ∉ circleSet (stepFamilies F v' v γ' γ i)) :
    (∀ i, F.wPoint ∉ circleSet (stepFamilies F v' v γ' γ i)) ∧
      (∀ i, F.zPoint ∉ circleSet (stepFamilies F v' v γ' γ i)) ∧
      ∃ U : Set S, IsPreconnected U ∧ F.wPoint ∈ U ∧ F.zPoint ∈ U ∧
        ∀ i, i ≠ 3 → Disjoint U (circleSet (stepFamilies F v' v γ' γ i)) := by
  refine ⟨fun i => hseg _ ⟨le_rfl, by norm_num⟩ i (Or.inl (by norm_num)),
    fun i => hseg _ ⟨by norm_num, le_rfl⟩ i (Or.inl (by norm_num)),
    (fun θ => F.band F.μ (F.s₀, θ)) '' Icc (-(1 / 4) : ℝ) (1 / 4),
    isPreconnected_Icc.image _
      ((F.isBand _).contMDiff.continuous.comp (by fun_prop)).continuousOn,
    ⟨-(1 / 4), ⟨le_rfl, by norm_num⟩, rfl⟩, ⟨1 / 4, ⟨by norm_num, le_rfl⟩, rfl⟩,
    fun i hi => disjoint_left.2 ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  exact hseg θ hθ i (Or.inr hi)

variable [Nonempty S]
  (D : IsStepSystem T φT ι F a₀ δ₀ σ q Ns ε b' b η L' L v' v γ' γ d r l₁ h₁ l₂ h₂)
  {B : Set S} {V : Set (SymmetricProductSpace S (t + 1))}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  (hns : ∀ i j : Fin 4, ∃ J, IsNearlySymmetric (range ∘ stepFamilies F v' v γ' γ i)
    (range ∘ stepFamilies F v' v γ' γ j) B V g J)

include D

/-- **The forward half of a step of the seam** on common data, in the shape that the seam at
generic choices takes. -/
theorem exists_seamForward [Fact (1 ≤ (3 : ℝ≥0∞))] {hw : ∀ i, F.wPoint ∉ circleSet
      (stepFamilies F v' v γ' γ i)}
    (hseg : ∀ θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ i : Fin 4, (θ ≠ 0 ∨ i ≠ 3) →
      F.band F.μ (F.s₀, θ) ∉ circleSet (stepFamilies F v' v γ' γ i))
    (hadm : (D.quadruple F.wPoint hw).IsAdmissible)
    (Δ : MultiAnalyticData (D.quadruple F.wPoint hw)) (hB : Δ.marked = B)
    (hV : Δ.nearDiagonal = V) (hg : Δ.metric = g) (I : MinusParity.SystemInputs)
    (hfacts : Plus.HasPlusTriangleFacts) {N : ℕ}
    {μ : Gen (waveFamily F v' γ') (waveFamily F v γ)} {θ' : Gen (waveFamily F v' γ') F.core}
    {θ'' : Gen (waveFamily F v γ) F.core}
    (hprod : ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S (t + 1))),
      ∃ P₁₂ P₂₃ P₁₃ : (ℝ → ∀ x : SymmetricProductSpace S (t + 1),
        TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) → Prop,
      HoldsForGenericPath (hns 1 2) P₁₂ ∧ HoldsForGenericPath (hns 2 3) P₂₃ ∧
      HoldsForGenericPath (hns 1 3) P₁₃ ∧
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₃ →
        P₁₂ J₁ → P₂₃ J₂ → P₁₃ J₃ →
        (∀ y, discSum (twistedValue N 0) (waveFamily F v' γ') (waveFamily F v γ)
          ![F.wPoint, F.wPoint, F.zPoint] J₁ μ y = 0) ∧
        (∀ y, discSum (twistedValue N 0) (waveFamily F v' γ') F.core
          ![F.wPoint, F.wPoint, F.zPoint] J₃ θ' y = 0) ∧
        (∀ y, discSum (twistedValue N 0) (waveFamily F v γ) F.core
          ![F.wPoint, F.wPoint, F.zPoint] J₂ θ'' y = 0) ∧
        ∀ Q, HoldsForGenericTriangleFamily (range ∘ waveFamily F v' γ')
            (range ∘ waveFamily F v γ) (range ∘ F.core) B V g J₁ J₂ J₃ Q →
          ∃ L, Q L ∧ ∀ [DecidableEq (Gen (waveFamily F v' γ') F.core)] u,
            triangleSum (twistedValue N 0) (waveFamily F v' γ') (waveFamily F v γ) F.core
              ![F.wPoint, F.wPoint, F.zPoint] L μ θ'' u = if u = θ' then 1 else 0) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S (t + 1))),
      ∃ G₁ G₁' G₂ G₂' G₃ : (ℝ → ∀ x : SymmetricProductSpace S (t + 1),
        TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) → Prop,
      HoldsForGenericPath (hns 0 1) G₁ ∧ HoldsForGenericPath (hns 0 2) G₁' ∧
      HoldsForGenericPath (hns 1 3) G₂ ∧ HoldsForGenericPath (hns 2 3) G₂' ∧
      HoldsForGenericPath (hns 0 3) G₃ ∧
      ∀ J₁ ∈ O, ∀ J₁' ∈ O, ∀ J₂ ∈ O, ∀ J₂' ∈ O, ∀ J₃ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁' →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂' →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₃ →
        G₁ J₁ → G₁' J₁' → G₂ J₂ → G₂' J₂' → G₃ J₃ → ∃ F₁ F₂,
        HoldsForGenericTriangleFamily (range ∘ F.lower) (range ∘ waveFamily F v' γ')
          (range ∘ F.core) B V g J₁ J₂ J₃ F₁ ∧
        HoldsForGenericTriangleFamily (range ∘ F.lower) (range ∘ waveFamily F v γ)
          (range ∘ F.core) B V g J₁' J₂' J₃ F₂ ∧
        ∀ K₄ K₂, F₁ K₄ → F₂ K₂ → ∀ [Fintype (Gen (waveFamily F v' γ') (waveFamily F v γ))]
          [Fintype (Gen (waveFamily F v' γ') F.core)]
          [DecidableEq (Gen (waveFamily F v' γ') F.core)],
        ∃ (Jm : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x)
          (K₁ K₃ : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x)
          (Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x)
          (μ₀ : Gen (waveFamily F v' γ') (waveFamily F v γ))
          (e : Unit → Gen (waveFamily F v' γ') F.core → TwistedRing N 0),
          MiddleMoveInputs N 0 F.lower (waveFamily F v' γ') (waveFamily F v γ) F.core
            ![F.wPoint, F.wPoint, F.zPoint] J₁ Jm J₂' J₁' J₂ J₃ K₁ K₂ K₃ K₄ Jr
            (fun _ : Unit => μ₀) (fun _ => θ') (fun _ => θ'') (fun _ => 0) e ∧
          ∀ y, IsEffective (e () y) := by
  obtain ⟨-, hz, U, hU, hwU, hzU, hUd⟩ := segment_properties hseg
  subst hB hV hg
  obtain ⟨O, hO, G₁, G₁', G₂, G₂', G₃, h₁, h₁', h₂, h₂', h₃, h⟩ :=
    exists_generic_forward Δ I rfl hadm hfacts (0 : Fin 1) (w := F.wPoint) (z := F.zPoint) rfl hz
      hU hwU hzU hUd (μ := μ) (θ' := θ') (θ'' := θ'') hprod
  refine ⟨O, hO, G₁, G₁', G₂, G₂', G₃, h₁, h₁', h₂, h₂', h₃, ?_⟩
  intro J₁ o₁ J₁' o₁' J₂ o₂ J₂' o₂' J₃ o₃ p₁ p₁' p₂ p₂' p₃ g₁ g₁' g₂ g₂' g₃
  obtain ⟨F₁, F₂, hF₁, hF₂, hin⟩ :=
    h J₁ o₁ J₁' o₁' J₂ o₂ J₂' o₂' J₃ o₃ p₁ p₁' p₂ p₂' p₃ g₁ g₁' g₂ g₂' g₃
  refine ⟨F₁, F₂, hF₁, hF₂, fun K₄ K₂ k₄ k₂ i₁ i₂ i₃ => ?_⟩
  obtain ⟨Jm, K₁, K₃, Jr, e, hmv, he⟩ := @hin K₄ K₂ k₄ k₂ i₁ i₂ i₃
  exact ⟨Jm, K₁, K₃, Jr, μ, e, hmv, he⟩

/-- **The half of a step backwards** on common data, in the shape that the seam at generic choices
takes: the map of the first corners is injective in the triangle of the first three families. -/
theorem exists_seamBack [Fact (1 ≤ (3 : ℝ≥0∞))] {hw : ∀ i, F.wPoint ∉ circleSet
      (stepFamilies F v' v γ' γ i)}
    (hseg : ∀ θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ i : Fin 4, (θ ≠ 0 ∨ i ≠ 3) →
      F.band F.μ (F.s₀, θ) ∉ circleSet (stepFamilies F v' v γ' γ i))
    (hadm : (D.quadruple F.wPoint hw).IsAdmissible)
    (Δ : MultiAnalyticData (D.quadruple F.wPoint hw)) (hB : Δ.marked = B)
    (hV : Δ.nearDiagonal = V) (hg : Δ.metric = g) (I : MinusParity.SystemInputs)
    (hfacts : Plus.HasPlusTriangleFacts) {N : ℕ} (hN : 0 < N)
    {h₀₁ : ∃ J, IsNearlySymmetric (range ∘ F.lower) (range ∘ waveFamily F v' γ') B V g J}
    {h₁₂ : ∃ J, IsNearlySymmetric (range ∘ waveFamily F v' γ') (range ∘ waveFamily F v γ) B V g J}
    {h₀₂ : ∃ J, IsNearlySymmetric (range ∘ F.lower) (range ∘ waveFamily F v γ) B V g J}
    {θ : Gen (waveFamily F v' γ') (waveFamily F v γ)}
    (hinj : IsInjectiveTriangle (range ∘ F.lower) (range ∘ waveFamily F v' γ')
      (range ∘ waveFamily F v γ) (fun _ : Fin 1 => F.wPoint) B V g h₀₁ h₁₂ h₀₂ θ) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S (t + 1))),
      ∃ G₁' G₁ : (ℝ → ∀ x : SymmetricProductSpace S (t + 1),
        TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) → Prop,
      HoldsForGenericPath h₀₁ G₁' ∧ HoldsForGenericPath h₀₂ G₁ ∧
      ∀ J₁' ∈ O, ∀ J₁ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁' →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁ → G₁' J₁' → G₁ J₁ →
        ∀ [Fintype (Gen F.lower (waveFamily F v' γ'))] [Fintype (Gen F.lower (waveFamily F v γ))],
        ∃ (Jm : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x)
          (Kr : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x)
          (μ : Gen (waveFamily F v' γ') (waveFamily F v γ)),
          TriangleEnds (baseValue N) F.lower (waveFamily F v' γ') (waveFamily F v γ)
            ![F.wPoint, F.wPoint, F.zPoint] J₁' Jm J₁ Kr ∧
          levelMap (coefficientsAt (middleMoveMap N 0 F.lower (waveFamily F v' γ')
                (waveFamily F v γ) ![F.wPoint, F.wPoint, F.zPoint] Kr fun _ : Unit => μ))
                Flavour.hat.levels ∘ₗ
              levelMap (coefficientsAt (middleDifferential N 0 F.lower (waveFamily F v' γ')
                ![F.wPoint, F.wPoint, F.zPoint] J₁')) Flavour.hat.levels =
            levelMap (coefficientsAt (middleDifferential N 0 F.lower (waveFamily F v γ)
                ![F.wPoint, F.wPoint, F.zPoint] J₁)) Flavour.hat.levels ∘ₗ
              levelMap (coefficientsAt (middleMoveMap N 0 F.lower (waveFamily F v' γ')
                (waveFamily F v γ) ![F.wPoint, F.wPoint, F.zPoint] Kr fun _ : Unit => μ))
                Flavour.hat.levels ∧
          ∀ u, levelMap (coefficientsAt (middleDifferential N 0 F.lower (waveFamily F v' γ')
              ![F.wPoint, F.wPoint, F.zPoint] J₁')) Flavour.hat.levels u = 0 →
            levelMap (coefficientsAt (middleMoveMap N 0 F.lower (waveFamily F v' γ')
                (waveFamily F v γ) ![F.wPoint, F.wPoint, F.zPoint] Kr fun _ : Unit => μ))
                Flavour.hat.levels u ∈
              LinearMap.range (levelMap (coefficientsAt (middleDifferential N 0 F.lower
                (waveFamily F v γ) ![F.wPoint, F.wPoint, F.zPoint] J₁)) Flavour.hat.levels) →
            u ∈ LinearMap.range (levelMap (coefficientsAt (middleDifferential N 0 F.lower
              (waveFamily F v' γ') ![F.wPoint, F.wPoint, F.zPoint] J₁')) Flavour.hat.levels) := by
  obtain ⟨-, hz, U, hU, hwU, hzU, hUd⟩ := segment_properties hseg
  subst hB hV hg
  have hgen : IsGenericallyInjective Δ θ := hinj
  obtain ⟨O, hO, G₁', G₁, h₁', h₁, h⟩ := hgen.exists_generic_back I rfl hadm hfacts (0 : Fin 1)
    (w := F.wPoint) (z := F.zPoint) rfl hz hU hwU hzU hUd hN
  refine ⟨O, hO, G₁', G₁, h₁', h₁, fun J₁' o₁' J₁ o₁ p₁' p₁ g₁' g₁ i₁ i₂ => ?_⟩
  obtain ⟨Jm, Kr, hK⟩ := @h J₁' o₁' J₁ o₁ p₁' p₁ g₁' g₁ i₁ i₂
  exact ⟨Jm, Kr, θ, hK⟩

/-- **The counts of one level** on common data, in the shape that the seam at generic choices
takes, at a corner through all tops. -/
theorem exists_seamCounts [Fact (1 ≤ (3 : ℝ≥0∞))]
    (hfree' : ∀ j (x : ℝ), |x| ≤ 1 / 4 → F.s₀ ≠ L' j x)
    (hfree : ∀ j (x : ℝ), |x| ≤ 1 / 4 → F.s₀ ≠ L j x) (hε : 0 < ε)
    (hεη : |b - F.s₀| + ε * q ≤ η / 2) (hι : Topology.IsEmbedding ι)
    (hadm : (D.quadruple F.wPoint (D.wPoint_notMem hfree' hfree)).IsAdmissible)
    (Δ : MultiAnalyticData (D.quadruple F.wPoint (D.wPoint_notMem hfree' hfree)))
    (hB : Δ.marked = B) (hV : Δ.nearDiagonal = V) (hg : Δ.metric = g)
    (hnullY : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower)
      (circleSet (waveFamily F v γ)) (range fun _ : Fin 1 => F.zPoint) f →
        ∀ u ∉ circleSet F.lower ∪ circleSet (waveFamily F v γ), f u = 0)
    (hnullK : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.core)
      (range fun _ : Fin 1 => F.wPoint) f →
        ∀ u ∉ circleSet F.lower ∪ circleSet F.core, f u = 0)
    {Hb H : Fin (t + 1) → ℝ → ℝ}
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H)
    {θ : Gen (waveFamily F v γ) F.core}
    (hθ : ∀ k, k ≠ F.μ → Isotopy.topPoint F.band v 0 k ∈ SymmetricProductSpace.points θ.1)
    (lev : ℤ) :
    ∃ G₁ G₂ G₃, HoldsForGenericPath (hns 0 2) G₁ ∧ HoldsForGenericPath (hns 2 3) G₂ ∧
      HoldsForGenericPath (hns 0 3) G₃ ∧ ∀ J₁ J₂ J₃, G₁ J₁ → G₂ J₂ → G₃ J₃ →
        HoldsForGenericTriangleFamily (range ∘ F.lower) (range ∘ waveFamily F v γ) (range ∘ F.core)
          B V g J₁ J₂ J₃ fun K => LevelTriangles.HasCounts (range ∘ F.lower)
            (range ∘ waveFamily F v γ) (range ∘ F.core) F.wPoint F.zPoint (F.coreGrading Hb) lev
            J₁ J₂ J₃ K θ := by
  subst hB hV hg
  obtain ⟨P₁, P₂, P₃, h₁, h₂, h₃, hP⟩ :=
    D.exists_generic_hasCounts hfree' hfree hε hεη hι hadm Δ hnullY hnullK hW
  refine ⟨P₁, P₂, P₃, h₁, h₂, h₃, fun J₁ J₂ J₃ g₁ g₂ g₃ τ hτ => ?_⟩
  obtain ⟨hne, U, hU, hd, hUP⟩ := hP J₁ J₂ J₃ g₁ g₂ g₃ τ hτ
  exact ⟨hne, U, hU, hd, fun K hK => hUP K hK lev θ hθ⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsStepSystem

end
