/-
The official signs of monopole trajectories from signs in normal form.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Degrees
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.EndSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TrajectoryBorders

/-!
# Official signs of trajectories

Borders orient the classes of critical points and the trajectories in the complex of monopole Floer
homology.  There are signs in normal form of the linearised monopole equations over the cylinder
which give the sign of each trajectory that is oriented by conditions on the variations of pairs.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isGluingSign_iff`
-/

open Set Module Filter Topology UniformSpace MeasureTheory Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open Supplements (IsGluingSign)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)
open SingularInstanton (Border)
open scoped Manifold ContDiff BoundedContinuousFunction unitInterval

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

/-- Each class of critical points lies over a monopole. -/
private theorem exists_blowUp_eq (d : D.OrientationData) (a : D.CriticalClass) :
    ∃ x : D.Monopole, blowUp D.frame x.1 = d.representative a :=
  have h := (d.isOrientation a).1
  ⟨⟨_, (a.isRepresentedBy_blowDown h).isGenerator⟩,
    blowUp_blowDown h.choose.1 (a.radius_ne_zero h)⟩

/-- Monopoles below transforms of a point are transforms. -/
private theorem exists_smul_eq {x y : D.Monopole} {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice)
    (h : blowUp D.frame y.1 =
      (blowUp D.frame x.1).gauge (e := D.frame) D.isLocalFrameOn D.field g) :
    ∃ G : D.turns, (fun y => (G.1 y : ℂ)) = g ∧ G • x = y := by
  obtain ⟨G, rfl⟩ : ∃ G : D.turns, (fun y => (G.1 y : ℂ)) = g :=
    ⟨⟨fun y => ⟨g y, mem_sphere_zero_iff_norm.2 (hg.2 y)⟩, hg.1⟩, rfl⟩
  have h1 := congrArg BlownUp.blowDown (h.trans (blowUp_gaugeField D.field_ne_zero hg _).symm)
  rw [blowDown_blowUp D.isLocalFrameOn y.2.smooth y.2.spinor_ne_zero] at h1
  exact ⟨G, rfl, Subtype.ext ((blowDown_blowUp D.isLocalFrameOn (G • x).2.smooth
    (G • x).2.spinor_ne_zero).symm.trans h1.symm)⟩

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
  {hT : SolvableOperator (freeOperator hn)}
  {b : D.Monopole → I → Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair)} {γ : EReal → BlownUp D.Slice}
  {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {k' : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair))}

/-- The sign of a trajectory is the product of the signs of its border and of the borders of its
ends. -/
private theorem eventually_isGluingSign_normal (hD : D.HasRegularLines)
    (hb : ArePointPaths hn b) (h : AreSwitchedTerms hT D.perturbation γ K N k' B) {x y : D.Monopole}
    (h₀ : γ ⊥ = blowUp D.frame x.1) (h₁ : γ ⊤ = blowUp D.frame y.1)
    {β f g : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hβ : β.IsFraming (pathOperator D.isLocalFrameOn D.field D.perturbation (fun t : ℝ => γ t)
      fun _ => 0) (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
    (hm : β.m = 0)
    (hf : f.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation (γ ⊥))
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
    (hg : g.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation (γ ⊤))
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {ς : D.Label → D.Label →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)},
      IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
        (fun s t => D.lines (-1) (by norm_num) (movedTerm b δ 1 s) (movedTerm b δ 1 t)) D.jetTurns
          D.lpTurns (range .inr) (fun _ _ => complexSigns D.jetsI D.lpI) ς →
      ∀ {βx βy : D.ComplexTerm}, βx.1 = D.sliceTerms B δ (⊥, ⊥) → βy.1 = D.sliceTerms B δ (⊥, ⊤) →
      ∀ {sb sf sg : ℤ}, IsSigned hδ (D.cylinderOperator B δ ⊤ 0)
          ((ς (.inl y) (.inl x)).carried D.pairJets D.pairLp) β sb →
        IsSigned hδ (D.cylinderOperator B δ 0 ⊥)
          ((ς (.inl x) (.inr βx)).carried D.pairJets D.pairLp) f sf →
        IsSigned hδ (D.cylinderOperator B δ 0 ⊤)
          ((ς (.inl y) (.inr βy)).carried D.pairJets D.pairLp) g sg → ∀ s,
          IsGluingSign D.isLocalFrameOn D.field D.perturbation (fun t : ℝ => γ t) β f g s ↔
            s = sb * sf * sg := by
  have hx : IsPointPath hn D.perturbation (γ ⊥) (b x) := h₀ ▸ hb.isPointPath x
  have hy : IsPointPath hn D.perturbation (γ ⊤) (b y) := h₁ ▸ hb.isPointPath y
  have h2 := eventually_isGluingSign_iff.{0} h.haveOperators_zero h.haveOperators_one
    h.isSquareTerm h.adjoint_apply (h.eq_zero hy (hb.hasGap y 1)) hβ hf hg
  filter_upwards [h2, hb.eventually_staysInvertible hT x, hb.eventually_staysInvertible hT y] with
    δ h2 h3 h4 hδ ς hς βx βy hβx hβy sb sf sg hsb hsf hsg s
  have h5 := h2 hδ (areSigns_carried (isInvertible_movedTerm hD 1) hς) (x := .inl x)
    (x' := .inr βx) (y := .inl y) (y' := .inr βy)
    ((movedTerm_inl h3 1).trans (sliceTerms_top_eq h hx δ).symm) hβx
    ((movedTerm_inl h4 1).trans (sliceTerms_top_eq h hy δ).symm) hβy
    (isMultiple_carried_complexSigns βy.2.1 βx.2.1 (hς.eq_given ⟨βy, rfl⟩ ⟨βx, rfl⟩)) hsb hsf hsg s
  rwa [hm, zero_mul, pow_zero, one_mul, one_mul] at h5

/-- The terms of the linearised equation along the trajectory above a flow line. -/
private theorem exists_areSwitchedTerms_flowLine (hT : SolvableOperator (freeOperator hn))
    {x y : D.Monopole} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z) :
    ∃ (γ : EReal → BlownUp D.Slice) (K N k' : _) (B : _), γ ⊥ = blowUp D.frame x.1 ∧
      γ ⊤ = blowUp D.frame y.1 ∧ (∀ t : ℝ, γ t = blowUp D.frame (z t)) ∧
        AreSwitchedTerms hT D.perturbation γ K N k' B := by
  have hr (x : D.Monopole) : (blowUp D.frame x.1).radius ≠ 0 :=
    (isConfiguration_blowUp D.isLocalFrameOn x.2.smooth x.2.spinor_ne_zero).2.ne'
  have hzs := isSmoothField_slice hz.smooth
  have h1 := isTrajectory_iff.2 ⟨x.1, y.1, z, x.isRepresentedBy, y.isRepresentedBy, hz, rfl⟩
  have h2 := tendsToPoint_blowUp D.isLocalFrameOn hzs x.2.smooth x.2.spinor_ne_zero hz.tendsto_atBot
  have h3 := tendsToPoint_blowUp D.isLocalFrameOn hzs y.2.smooth y.2.spinor_ne_zero hz.tendsto_atTop
  have h4 := exists_areSwitchedTerms D.contMDiff_field D.field_ne_zero D.isTame hT h1
    x.2.isCriticalPoint y.2.isCriticalPoint (hr x) (hr y) h2 h3
  obtain ⟨K, N, k', B, h⟩ := h4
  exact ⟨_, K, N, k', B, rfl, rfl, fun t => rfl, h⟩

/-- The linearised equation along a flow line has the limits of the two monopoles. -/
private theorem corner_mem_lines (hD : D.HasRegularLines) {x y : D.Monopole}
    {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z) {k : ℕ} {t₀ : ℝ}
    {Λ : Completion (SmoothSection D.pairs) →L[ℝ] Fin k → ℝ} {S β} (hS : D.IsGivenAt z t₀ Λ S β) :
    corner S ∈ D.lines (-1) (by norm_num) (D.limitTerm y.2.smooth) (D.limitTerm x.2.smooth) := by
  have h0 (x : D.Monopole) : D.IsNondegenerate x.1 :=
    hD.isNondegenerate x.2.toIsMonopole
  have h1 := exists_tendsto_limitTerm (h0 x) (h0 y) hz
  obtain ⟨C, hC, h1, h2⟩ := h1
  have h3 := operator_pathEquiv_eq (h0 x) (h0 y) hz fun t v =>
    (DFunLike.congr_fun (hC t) (v : Completion (SmoothSection D.pairs))).trans
      (D.limitTerm_coe _ v)
  have h4 : Tendsto (fun t : ℝ => (-1 : ℝ) * t) atBot atTop :=
    (tendsto_neg_atBot_atTop).congr fun t => (neg_one_mul t).symm
  have h5 : Tendsto (fun t : ℝ => (-1 : ℝ) * t) atTop atBot :=
    (tendsto_neg_atTop_atBot).congr fun t => (neg_one_mul t).symm
  have h6 : D.line C ∈ D.lines (-1) (by norm_num) (D.limitTerm y.2.smooth)
    (D.limitTerm x.2.smooth) := ⟨C, h2.comp h4, h1.comp h5, rfl⟩
  exact (congrArg (· ∈ D.lines (-1) (by norm_num) (D.limitTerm y.2.smooth)
    (D.limitTerm x.2.smooth)) (hS.corner_eq.trans h3)).mpr h6

/-- The sign of a trajectory, if conditions on the variations of pairs orient it. -/
private theorem eventually_isGluingSign_isGivenAt (hD : D.HasRegularLines)
    (hb : ArePointPaths hn b) {x y : D.Monopole} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z) {t₀ : ℝ} {P Q C}
    (hP : IsTrajectoryPath hT D.perturbation (fun t => blowUp D.frame (z t)) x.1 y.1 t₀ (b x) (b y)
      P Q C) (h : AreSwitchedTerms hT D.perturbation γ K N k' B)
    (h₀ : γ ⊥ = blowUp D.frame x.1) (h₁ : γ ⊤ = blowUp D.frame y.1)
    (hγ : ∀ t : ℝ, γ t = blowUp D.frame (z t)) {k : ℕ}
    {Λ : Completion (SmoothSection D.pairs) →L[ℝ] Fin k → ℝ} {S β}
    (hΛ : SeparatesVariations D.isLocalFrameOn D.field D.perturbation x.1 y.1 z t₀
      fun v => Λ (D.sectionEquiv v : Completion (SmoothSection D.pairs)))
    (hS : D.IsGivenAt z t₀ Λ S β) {f g : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hf : f.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation (γ ⊥))
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
    (hg : g.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation (γ ⊤))
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {ς : I → D.Label → D.Label →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)},
      IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
        (fun s t => D.lines (-1) (by norm_num) (movedTerm b δ 1 s) (movedTerm b δ 1 t)) D.jetTurns
          D.lpTurns (range .inr) (fun _ _ => complexSigns D.jetsI D.lpI) (ς 1) →
      (∃ K, OrientsMoving K (fun z => D.lines (-1) (by norm_num) (movedTerm b δ z (.inl y))
        (movedTerm b δ z (.inl x))) fun z => ς z (.inl y) (.inl x)) →
      ∀ {βx βy : D.ComplexTerm}, βx.1 = D.sliceTerms B δ (⊥, ⊥) → βy.1 = D.sliceTerms B δ (⊥, ⊤) →
      ∀ {sf sg : ℤ}, IsSigned hδ (D.cylinderOperator B δ 0 ⊥)
          ((ς 1 (.inl x) (.inr βx)).carried D.pairJets D.pairLp) f sf →
        IsSigned hδ (D.cylinderOperator B δ 0 ⊤)
          ((ς 1 (.inl y) (.inr βy)).carried D.pairJets D.pairLp) g sg → ∀ s,
          IsGluingSign D.isLocalFrameOn D.field D.perturbation (fun t : ℝ => γ t) β f g s ↔
            s = ς 0 (.inl y) (.inl x) S * sf * sg := by
  have h0 (x : D.Monopole) : D.IsNondegenerate x.1 :=
    hD.isNondegenerate x.2.toIsMonopole
  have hβ : β.IsFraming (pathOperator D.isLocalFrameOn D.field D.perturbation (fun t : ℝ => γ t)
      fun _ => 0) (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice) := by
    simpa only [hγ] using hS.isFraming
  filter_upwards [eventually_isGluingSign_normal hD hb h h₀ h₁ hβ hS.m_eq hf hg,
    hb.eventually_isSigned hz (h0 x) (h0 y) hP hγ h hΛ hS] with
    δ h1 h2 hδ ς hς hς' βx βy hβx hβy sf sg hsf hsg s
  obtain ⟨K₀, hK₀⟩ := hς'
  exact h1 hδ hς hβx hβy (h2 hδ hK₀) hsf hsg s

/-- The sign of the orientation of a critical point, for all monopoles of its class. -/
private theorem exists_classSign (hD : D.HasRegularLines) (hT : SolvableOperator (freeOperator hn))
    (hb : ArePointPaths hn b) {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ 𝓝[>] 0)
    {τ : D.Label → D.Label → BorderFunction D.spinc.pairs.jets
      (Lp PairSpace 2 D.metric.cylinder.volume)} {ς : ℝ → D.Label → D.Label → BorderFunction
        D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hς : ∀ δ, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
      (fun s t => D.lines (-1) (by norm_num) (movedTerm b δ 1 s) (movedTerm b δ 1 t)) D.jetTurns
        D.lpTurns (range .inr) τ (ς δ)) {c₀ : BlownUp D.Slice} {x₀ : D.Monopole}
    (hx₀ : c₀ = blowUp D.frame x₀.1) {f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hf : f.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation c₀)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice)) :
    ∃ m : ℤ, m * m = 1 ∧ ∀ {x : D.Monopole} {g : D.Slice → ℂ}, g ∈ gaugeGroup D.Slice →
      blowUp D.frame x.1 = c₀.gauge (e := D.frame) D.isLocalFrameOn D.field g →
      (f.transport (gaugePath (e := D.frame) D.isLocalFrameOn D.field g)
        (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g y)⁻¹)).IsFraming
        (endOperator D.isLocalFrameOn D.field D.perturbation (blowUp D.frame x.1))
          (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice) ∧
      ∀ {γ : EReal → BlownUp D.Slice}
        {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
        {k : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
        {B : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
          Completion (FrameFields D.isLocalFrameOn SpinorPair))},
        AreSwitchedTerms hT D.perturbation γ K N k B → ∀ {c : EReal}, (∀ t : ℝ, t + c = c) →
        γ c = blowUp D.frame x.1 → ∀ᶠ δ in (U : Filter ℝ), ∀ (hδ : 0 < δ) (β : D.ComplexTerm),
          β.1 = D.sliceTerms B δ (⊥, c) → IsSigned hδ (D.cylinderOperator B δ 0 c)
            ((ς δ (.inl x) (.inr β)).carried D.pairJets D.pairLp)
            (f.transport (gaugePath (e := D.frame) D.isLocalFrameOn D.field g)
              (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g y)⁻¹)) m := by
  subst hx₀
  have h1 := exists_endSign hD hT hb hU hς x₀ hf
  obtain ⟨m, hm, h1⟩ := h1
  refine ⟨m, hm, fun {x g} hg hx => ?_⟩
  have h2 := exists_smul_eq hg hx
  obtain ⟨G, rfl, rfl⟩ := h2
  exact ⟨hb.isFraming_smul hT G hf, fun h _ hc hγ => h1 G h hc hγ⟩

/-- The sign of a trajectory, if the signs of the ends are known. -/
private theorem isGluingSign_iff (hD : D.HasRegularLines) (hb : ArePointPaths hn b)
    {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ 𝓝[>] 0) {ς : ℝ → I → D.Label → D.Label →
      BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
    (hς : ∀ δ, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
      (fun s t => D.lines (-1) (by norm_num) (movedTerm b δ 1 s) (movedTerm b δ 1 t)) D.jetTurns
        D.lpTurns (range .inr) (fun _ _ => complexSigns D.jetsI D.lpI) (ς δ 1))
    {x y : D.Monopole} (hς' : ∀ δ, ∃ K, OrientsMoving K (fun z => D.lines (-1) (by norm_num)
      (movedTerm b δ z (.inl y)) (movedTerm b δ z (.inl x))) fun z => ς δ z (.inl y) (.inl x))
    {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z) {t₀ : ℝ} {P Q C}
    (hP : IsTrajectoryPath hT D.perturbation (fun t => blowUp D.frame (z t)) x.1 y.1 t₀ (b x) (b y)
      P Q C) (h : AreSwitchedTerms hT D.perturbation γ K N k' B)
    (h₀ : γ ⊥ = blowUp D.frame x.1) (h₁ : γ ⊤ = blowUp D.frame y.1)
    (hγ : ∀ t : ℝ, γ t = blowUp D.frame (z t)) {k : ℕ}
    {Λ : Completion (SmoothSection D.pairs) →L[ℝ] Fin k → ℝ} {S β}
    (hΛ : SeparatesVariations D.isLocalFrameOn D.field D.perturbation x.1 y.1 z t₀
      fun v => Λ (D.sectionEquiv v : Completion (SmoothSection D.pairs)))
    (hS : D.IsGivenAt z t₀ Λ S β) {f g : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hf : f.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation (blowUp D.frame x.1))
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
    (hg : g.IsFraming (endOperator D.isLocalFrameOn D.field D.perturbation (blowUp D.frame y.1))
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice)) {s₀ sf sg : ℤ}
    (hs₀ : ∀ δ, ς δ 0 (.inl y) (.inl x) S = s₀)
    (hsf : ∀ᶠ δ in (U : Filter ℝ), ∀ (hδ : 0 < δ) (β : D.ComplexTerm),
      β.1 = D.sliceTerms B δ (⊥, ⊥) → IsSigned hδ (D.cylinderOperator B δ 0 ⊥)
        ((ς δ 1 (.inl x) (.inr β)).carried D.pairJets D.pairLp) f sf)
    (hsg : ∀ᶠ δ in (U : Filter ℝ), ∀ (hδ : 0 < δ) (β : D.ComplexTerm),
      β.1 = D.sliceTerms B δ (⊥, ⊤) → IsSigned hδ (D.cylinderOperator B δ 0 ⊤)
        ((ς δ 1 (.inl y) (.inr β)).carried D.pairJets D.pairLp) g sg) (s : ℤ) :
    IsGluingSign D.isLocalFrameOn D.field D.perturbation (fun t => blowUp D.frame (z t)) β f g s
      ↔ s = s₀ * sf * sg := by
  have h1 := eventually_isGluingSign_isGivenAt hD hb hz hP h h₀ h₁ hγ hΛ hS (f := f) (g := g)
    (h₀.symm ▸ hf) (h₁.symm ▸ hg)
  have h2 := ((h1.and self_mem_nhdsWithin).and ((eventually_exists_complexTerm h ⊥).and
    (eventually_exists_complexTerm h ⊤))).filter_mono hU
  obtain ⟨δ, ⟨⟨h1, hδ⟩, ⟨βx, hβx⟩, βy, hβy⟩, hsf, hsg⟩ := (h2.and (hsf.and hsg)).exists
  have h3 := h1 hδ (hς δ) (hς' δ) hβx hβy (hsf hδ βx hβx) (hsg hδ βy hβy) s
  rw [hs₀] at h3
  simpa only [hγ] using h3

/-- **Signs in normal form are official signs** of trajectories, for given orientations of the
critical points.  The conditions `Λ` on the variations at one time orient the trajectory. -/
theorem exists_isGluingSign_iff (hD : D.HasRegularLines) (d : D.OrientationData) :
    ∃ ρ, IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
        (fun s t : D.Label => D.lines (-1) (by norm_num) s.term t.term) D.jetTurns D.lpTurns
        (range .inr) (fun _ _ => complexSigns D.jetsI D.lpI) ρ ∧
      ∀ {x y : D.Monopole} {z : ℝ → MonopoleFloer.Field D.Slice} {g g' : D.Slice → ℂ},
        IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z →
        g ∈ gaugeGroup D.Slice → g' ∈ gaugeGroup D.Slice →
        blowUp D.frame x.1 = (d.representative x.toClass).gauge (e := D.frame) D.isLocalFrameOn
          D.field g →
        blowUp D.frame y.1 = (d.representative y.toClass).gauge (e := D.frame) D.isLocalFrameOn
          D.field g' →
        ∀ {k : ℕ} {t₀ : ℝ} {Λ : Completion (SmoothSection D.pairs) →L[ℝ] Fin k → ℝ} {S b},
          SeparatesVariations D.isLocalFrameOn D.field D.perturbation x.1 y.1 z t₀
            (fun v => Λ (D.sectionEquiv v : Completion (SmoothSection D.pairs))) →
          D.IsGivenAt z t₀ Λ S b → ∀ s, IsGluingSign D.isLocalFrameOn D.field D.perturbation
            (fun t => blowUp D.frame (z t)) b
            ((d.framing x.toClass).transport (gaugePath (e := D.frame) D.isLocalFrameOn D.field g)
              (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g y)⁻¹))
            ((d.framing y.toClass).transport (gaugePath (e := D.frame) D.isLocalFrameOn D.field g')
              (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g' y)⁻¹)) s ↔
            s = ρ (.inl y) (.inl x) S := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  have hT := solvableOperator_of_isLocalFrameOn D.contMDiff_field D.field_ne_zero hn
  have h0 := exists_arePointPaths hD hT
  obtain ⟨b, hb, hP⟩ := h0
  have h0 := exists_isNormalLine hD (-1) (by norm_num)
  obtain ⟨ρ, hρ⟩ := h0
  have h0 (δ : ℝ) := hb.exists_orientsMoving (η := δ) hD hρ
  choose ς h1 h2 h3 using h0
  have hU := Ultrafilter.of_le (𝓝[>] (0 : ℝ))
  have h4 (a : D.CriticalClass) : ∃ x : D.Monopole, d.representative a = blowUp D.frame x.1 :=
    (exists_blowUp_eq d a).imp fun _ h => h.symm
  choose x₀ hx₀ using h4
  have h5 (a) := exists_classSign hD hT hb hU (fun δ => h1 δ 1) (hx₀ a) (d.isOrientation a).2
  choose μ hμ hμ' using h5
  refine ⟨twistedSigns (Sum.elim (fun x => μ x.toClass) fun _ => 1) ρ, ?_, ?_⟩
  · refine hρ.twist ?_ (fun r s t => .of_forall fun a => isGlueing_lines hD (-1) _ a r s t) ?_ ?_
    · exact Sum.rec (fun x => hμ _) fun _ => rfl
    · rintro _ ⟨β, rfl⟩
      rfl
    · exact fun g => Sum.rec (fun x => congrArg μ (Monopole.toClass_smul g x)) fun _ => rfl
  · intro x y z g g' hz hg hg' hx hy k t₀ Λ S β hΛ hS s
    have h6 := exists_areSwitchedTerms_flowLine hT hz
    obtain ⟨γ, K, N, k', B, h₀, h₁, hγ, h⟩ := h6
    have h6 := hP hz t₀
    obtain ⟨P, Q, C, h6⟩ := h6
    have h7 := hμ' x.toClass hg hx
    have h8 := hμ' y.toClass hg' hy
    have h9 := isGluingSign_iff hD hb hU (fun δ => h1 δ 1) (fun δ => h3 δ (.inl y) (.inl x))
      hz h6 h h₀ h₁ hγ hΛ hS h7.1 h8.1 (s₀ := ρ (.inl y) (.inl x) S) (fun δ => ?_)
      (h7.2 h (fun t => EReal.add_bot _) h₀) (h8.2 h (fun t => EReal.coe_add_top t) h₁) s
    · have h10 (a b c : ℤ) : a * b * c = c * b * a := by ring
      exact h9.trans (Eq.congr_right (h10 _ _ _))
    · exact (h2 δ (.inl y) (.inl x) S (corner_mem_lines hD hz hS) hS.isInvertible).trans (one_mul _)

end FurtherProofs.MonopoleKnot.SliceDatum
