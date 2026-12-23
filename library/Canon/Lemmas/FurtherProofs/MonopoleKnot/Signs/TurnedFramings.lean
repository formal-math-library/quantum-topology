/-
Gauge transformations of the framings that orient critical points.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GapFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.GluedPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TurnedBorders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TurnedTerms

/-!
# Framings and gauge transformations

Gauge transformations of a slice carry the framings that orient a critical point to framings of the
operators of its transform, and their signs are the same.

## Main results

* `FurtherProofs.MonopoleKnot.isFraming_gaugePath_of_iff`,
  `FurtherProofs.MonopoleKnot.SliceDatum.isFraming_gaugePath`: framings.
* `FurtherProofs.MonopoleKnot.SliceDatum.isSigned_gaugePath`: **their signs**.
-/

open Set Module Filter Topology UniformSpace Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul direction_sq_add_sq_add_sq spinorSMul_spinorSMul)
open SingularInstanton (Border)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Linear isomorphisms which carry the equation of `D` to that of `D'` carry framings along. -/
private theorem isFraming_transport {X : Type*} [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X}
    {Q₀ : Set (X → ℝ)} {D D' : X → X} (φ : X ≃ₗ[ℝ] X) (hφ : ∀ u, φ u ∈ U ↔ u ∈ U)
    (hQ : ∀ q ∈ Q₀, (fun u => q (φ.symm u)) ∈ Q₀)
    (hD : ∀ u ∈ U, ∀ w ∈ U, D' (φ u) = φ w ↔ D u = w) {b : Border X X}
    (hb : b.IsFraming D U U Q₀) : (b.transport φ φ.symm).IsFraming D' U U Q₀ := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  have h6 {u : X} (hu : u ∈ U) : φ.symm u ∈ U := (hφ _).1 ((φ.apply_symm_apply u).symm ▸ hu)
  refine ⟨fun j => (hφ _).2 (h1 j), fun i => hQ _ (h2 i), fun u hu v hv => ?_, fun c u hu => ?_, ?_⟩
  · exact (congrArg Q (map_add φ.symm u v)).trans (h3 _ (h6 hu) _ (h6 hv))
  · exact (congrArg Q (map_smul φ.symm c u)).trans (h4 c _ (h6 hu))
  · show ∀ g ∈ U, ∀ y : Fin n → ℝ, ∃! x : X × (Fin m → ℝ), x.1 ∈ U ∧
      Border.extend D' (fun j => φ (ψ j)) (fun u => Q (φ.symm u)) M x = (g, y)
    intro g hg y
    obtain ⟨g, rfl⟩ := φ.surjective g
    have h7 (x : X) (c : Fin m → ℝ) : (φ x ∈ U ∧ Border.extend D' (fun j => φ (ψ j))
        (fun u => Q (φ.symm u)) M (φ x, c) = (φ g, y)) ↔
          x ∈ U ∧ Border.extend D ψ Q M (x, c) = (g, y) := by
      rw [hφ]
      refine and_congr_right fun hx => ?_
      have h8 : g - ∑ j, c j • ψ j ∈ U :=
        sub_mem ((hφ _).1 hg) (sum_mem fun j _ => U.smul_mem _ (h1 j))
      simp only [Border.extend, Prod.mk.injEq, φ.symm_apply_apply, ← map_smul, ← map_sum]
      exact and_congr_left fun _ => by
        rw [← eq_sub_iff_add_eq, ← map_sub, hD _ hx _ h8, eq_sub_iff_add_eq]
    obtain ⟨x, hx, hu⟩ := h5 g ((hφ _).1 hg) y
    refine ⟨(φ x.1, x.2), (h7 _ _).2 hx, fun z hz => ?_⟩
    have h8 := hu (φ.symm z.1, z.2) ((h7 _ _).1 ((φ.apply_symm_apply z.1).symm ▸ hz))
    exact Prod.ext (φ.symm_apply_eq.1 (congrArg Prod.fst h8)) (congrArg (fun x => x.2) h8)

section Paths

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {g : Y → ℂ}

/-- Gauge transformations act on paths of triples. -/
theorem exists_linearEquiv_gaugePath (hu0 : ∀ x, u x ≠ 0) (hg : g ∈ gaugeGroup Y) :
    ∃ φ : ExtendedPath Y ≃ₗ[ℝ] ExtendedPath Y, ⇑φ = gaugePath (e := e) he u g ∧
      ⇑φ.symm = gaugePath (e := e) he u fun y => (g y)⁻¹ := by
  have h1 (y : Y) (ψ : ℍ[ℝ]) {z w : ℂ} (hz : z * w = 1) :
      spinorSMul (direction he u y) w (spinorSMul (direction he u y) z ψ) = ψ := by
    rw [spinorSMul_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)), hz]
    simp [spinorSMul]
  have h2 (y : Y) : g y ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.2 y])
  refine ⟨{ toFun := gaugePath (e := e) he u g
            invFun := gaugePath (e := e) he u fun y => (g y)⁻¹
            map_add' := fun v w => ?_
            map_smul' := fun c v => ?_
            left_inv := fun v => ?_
            right_inv := fun v => ?_ }, rfl, rfl⟩
  · exact funext fun t => Prod.ext rfl (Prod.ext rfl (funext fun y =>
      SeibergWitten.spinorSMul_add _ _ _ _))
  · exact funext fun t => Prod.ext rfl (Prod.ext rfl (funext fun y =>
      SeibergWitten.spinorSMul_smul _ _ _ _))
  · exact funext fun t => Prod.ext rfl (Prod.ext rfl (funext fun y =>
      h1 y _ (mul_inv_cancel₀ (h2 y))))
  · exact funext fun t => Prod.ext rfl (Prod.ext rfl (funext fun y =>
      h1 y _ (inv_mul_cancel₀ (h2 y))))

/-- Gauge transformations act on evaluations. -/
theorem comp_gaugePath_mem_evalForms (hu0 : ∀ x, u x ≠ 0) (hg : g ∈ gaugeGroup Y)
    {l : ExtendedPath Y → ℝ} (hl : l ∈ evalForms Y) :
    (fun v => l (gaugePath (e := e) he u g v)) ∈ evalForms Y := by
  obtain ⟨p, a, w, z, rfl⟩ := hl
  have h0 := direction_sq_add_sq_add_sq he u (hu0 p.2)
  have h2 : g p.2 ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.2 p.2])
  refine ⟨p, a, w, spinorSMul (direction he u p.2) (g p.2)⁻¹ z, funext fun v => ?_⟩
  have h1 := inner_spinorSMul h0 (hg.2 p.2) (spinorSMul (direction he u p.2) (g p.2)⁻¹ z)
    ((v p.1).2.2 p.2)
  rw [spinorSMul_spinorSMul h0, inv_mul_cancel₀ h2] at h1
  refine congrArg (a * (v p.1).1 p.2 + ∑ i, w i * (v p.1).2.1 p.2 i + ·) (Eq.trans ?_ h1)
  simp [gaugePath, spinorSMul]

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ x, u x ≠ 0)
  (hg : g ∈ gaugeGroup Y)
include hn hu0 hg

/-- Gauge transformations act on slow paths. -/
theorem gaugePath_mem_slowPaths {δ : ℝ} {v : ExtendedPath Y} (hv : v ∈ slowPaths Y δ) :
    gaugePath (e := e) he u g v ∈ slowPaths Y δ :=
  have ⟨w, hw, _⟩ := exists_eq_gaugePath hn hu0 hg ⟨v, hv⟩
  hw ▸ w.2

/-- **Gauge transformations carry framings to framings**, if they carry the equation along. -/
theorem isFraming_gaugePath_of_iff {D D' : ExtendedPath Y → ExtendedPath Y}
    (hD : ∀ v w : slowPaths Y 0,
      D' (gaugePath (e := e) he u g v) = gaugePath (e := e) he u g w ↔ D v = w)
    {b : Border (ExtendedPath Y) (ExtendedPath Y)}
    (hb : b.IsFraming D (slowPaths Y 0) (slowPaths Y 0) (evalForms Y)) :
    (b.transport (gaugePath (e := e) he u g) (gaugePath (e := e) he u fun y => (g y)⁻¹)).IsFraming
      D' (slowPaths Y 0) (slowPaths Y 0) (evalForms Y) := by
  obtain ⟨φ, h1, h2⟩ := exists_linearEquiv_gaugePath (e := e) (he := he) hu0 hg
  rw [← h1, ← h2]
  refine isFraming_transport φ (fun v => ⟨fun hv => ?_, fun hv => ?_⟩)
    (fun l hl => h2 ▸ comp_gaugePath_mem_evalForms hu0 (inv_mem_gaugeGroup hg) hl)
      (fun v hv w hw => h1 ▸ hD ⟨v, hv⟩ ⟨w, hw⟩) hb
  · rw [← φ.symm_apply_apply v, h2]
    exact gaugePath_mem_slowPaths hn hu0 (inv_mem_gaugeGroup hg) hv
  · exact h1 ▸ gaugePath_mem_slowPaths hn hu0 hg hv

end Paths

section Solutions

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {k k' : ℝ → End ℝ S} {f p : ℝ → S}

private theorem SolvesPath.map (U : S ≃ₗᵢ[ℝ] S)
    (h : ∀ t v, k' t (U v) - T (U v) = U (k t v - T v)) (hp : SolvesPath T k f p) :
    SolvesPath T k' (fun t => U (f t)) fun t => U (p t) := fun t => by
  have h1 := (completionCongr U).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt t (hp t)
  have h2 : U (f t) + T (U (p t)) - k' t (U (p t)) = U (f t + T (p t) - k t (p t)) := by
    rw [add_sub_assoc, add_sub_assoc, ← neg_sub, h, ← map_neg, ← map_add, neg_sub]
  rw [h2]
  refine (h1.congr_deriv (completionCongr_coe U _)).congr_of_eventuallyEq (.of_forall fun s => ?_)
  exact (completionCongr_coe U _).symm

/-- Isometries which carry the operators along carry solutions to solutions. -/
private theorem solvesPath_map_iff (U : S ≃ₗᵢ[ℝ] S)
    (h : ∀ t v, k' t (U v) - T (U v) = U (k t v - T v)) :
    SolvesPath T k' (fun t => U (f t)) (fun t => U (p t)) ↔ SolvesPath T k f p := by
  refine ⟨fun hp => ?_, SolvesPath.map U h⟩
  simpa using SolvesPath.map U.symm (k' := k) (fun t v => U.injective (by
    simpa using (h t (U.symm v)).symm)) hp

/-- Terms after the weight, where the second time does not change, are carried along. -/
private theorem carriesTerm_weightedTerm {S S' : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] {T : End ℝ S}
    {T' : End ℝ S'} {U : S ≃ₗᵢ[ℝ] S} {U' : S' ≃ₗᵢ[ℝ] S'} {V : S ≃ₗᵢ[ℝ] S'}
    {B B' : C(EReal × EReal, Completion S →L[ℝ] Completion S)} {a a' : EReal}
    (ha : ∀ t : ℝ, t + a = a) (ha' : ∀ t : ℝ, t + a' = a')
    (hc : ∀ t, CarriesTerm T U (B (t, a)) (B' (t, a'))) (hT : ∀ v, T' (V v) = V (T v))
    (hU : ∀ v, U' (V v) = V (U v)) (δ t : ℝ) :
    CarriesTerm T' U' (weightedTerm V (hasRates_mul δ) (InstantonKnot.diagonal B 0 a) t)
      (weightedTerm V (hasRates_mul δ) (InstantonKnot.diagonal B' 0 a') t) := by
  rw [weightedTerm_hasRates_mul_apply, weightedTerm_hasRates_mul_apply, diagonal_apply,
    diagonal_apply, ha, ha']
  exact (hc (t + 0)).termCongr hT hU δ

/-- The limits of terms after the weight, where the second time does not change. -/
private theorem tendsto_weightedTerm {S S' : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] (V : S ≃ₗᵢ[ℝ] S')
    {B : C(EReal × EReal, Completion S →L[ℝ] Completion S)} {a : EReal}
    (ha : ∀ t : ℝ, t + a = a) (δ : ℝ) {ε : ℝ} {l : Filter ℝ} {p : EReal}
    (h : Tendsto (fun t : ℝ => ((ε * t : ℝ) : EReal)) l (𝓝 p)) :
    Tendsto (fun t => weightedTerm V (hasRates_mul δ) (InstantonKnot.diagonal B 0 a) (ε * t)) l
      (𝓝 (termCongr V (B (p, a)) - δ • .id ℝ _)) := by
  have h1 (t : ℝ) : weightedTerm V (hasRates_mul δ) (InstantonKnot.diagonal B 0 a) t =
      termCongr V (B (t, a)) - δ • .id ℝ _ := by
    rw [weightedTerm_apply, diagonal_apply, ha, add_zero]
    simp
  simp only [h1]
  exact (((termCongr V).continuous.comp B.continuous).tendsto _ |>.comp
    (h.prodMk_nhds tendsto_const_nhds)).sub_const _

end Solutions

namespace SliceDatum

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
  {hT : SolvableOperator (freeOperator hn)} {γ γ' : EReal → BlownUp D.Slice}
  {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {K K' N N' : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {k k' : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B B' : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair))} {g : D.Slice → ℂ} {a a' : EReal}

/-- Gauge transformations carry the equation on slow paths along. -/
private theorem switchedOperator_gaugePath_iff (h : AreSwitchedTerms hT q γ K N k B)
    (h' : AreSwitchedTerms hT q γ' K' N' k' B') (hg : g ∈ gaugeGroup D.Slice)
    (ha : ∀ t : ℝ, t + a = a) (ha' : ∀ t : ℝ, t + a' = a') (hc : ∀ t, CarriesTerm
      (-freeOperator hn) (turnFields hn D.field_ne_zero hg) (B (t, a)) (B' (t, a')))
    (v w : slowPaths D.Slice 0) :
    switchedOperator D.isLocalFrameOn D.field q γ' 0 a'
      (gaugePath (e := D.frame) D.isLocalFrameOn D.field g v) =
        gaugePath (e := D.frame) D.isLocalFrameOn D.field g w ↔
      switchedOperator D.isLocalFrameOn D.field q γ 0 a v = w := by
  obtain ⟨v', hv, hv'⟩ := exists_eq_gaugePath hn D.field_ne_zero hg v
  obtain ⟨w', hw, hw'⟩ := exists_eq_gaugePath hn D.field_ne_zero hg w
  rw [← hv, ← hw, (switchedOperator_eq_iff h.haveOperators_zero h.haveOperators_one 0 a).2,
    (switchedOperator_eq_iff h'.haveOperators_zero h'.haveOperators_one 0 a').2, funext hv',
    funext hw']
  refine solvesPath_map_iff _ fun t v => Completion.coe_injective _ ?_
  have h1 := hc (t + 0) v
  rw [h.isSquareTerm.apply_coe, h'.isSquareTerm.apply_coe, ← Completion.coe_add,
    ← Completion.coe_add, completionCongr_coe] at h1
  simpa only [ha, ha', LinearMap.neg_apply, ← sub_eq_add_neg] using h1

/-- **Gauge transformations carry framings to framings**, if they carry the terms along. -/
theorem isFraming_gaugePath (h : AreSwitchedTerms hT q γ K N k B)
    (h' : AreSwitchedTerms hT q γ' K' N' k' B') (hg : g ∈ gaugeGroup D.Slice)
    (ha : ∀ t : ℝ, t + a = a) (ha' : ∀ t : ℝ, t + a' = a') (hc : ∀ t, CarriesTerm
      (-freeOperator hn) (turnFields hn D.field_ne_zero hg) (B (t, a)) (B' (t, a')))
    {b : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hb : b.IsFraming (switchedOperator D.isLocalFrameOn D.field q γ 0 a) (slowPaths D.Slice 0)
      (slowPaths D.Slice 0) (evalForms D.Slice)) :
    (b.transport (gaugePath (e := D.frame) D.isLocalFrameOn D.field g)
      (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g y)⁻¹)).IsFraming
      (switchedOperator D.isLocalFrameOn D.field q γ' 0 a') (slowPaths D.Slice 0)
        (slowPaths D.Slice 0) (evalForms D.Slice) :=
  isFraming_gaugePath_of_iff hn D.field_ne_zero hg
    (switchedOperator_gaugePath_iff h h' hg ha ha' hc) hb

/-- The operators that orient a critical point have their limits. -/
private theorem line_weightedTerm_mem (ha : ∀ t : ℝ, t + a = a) {δ : ℝ} {β₀ β₁ : D.ZeroTerm}
    (h₀ : β₀ = D.sliceTerms B δ (⊤, a)) (h₁ : β₁ = D.sliceTerms B δ (⊥, a)) :
    D.line (weightedTerm D.sectionEquiv (hasRates_mul δ) (diagonal B 0 a)) ∈
      D.lines (-1) (by norm_num) β₀ β₁ := by
  subst h₀ h₁
  have h1 : Tendsto (fun t : ℝ => (-1 : ℝ) * t) atBot atTop :=
    (tendsto_neg_atBot_atTop).congr fun t => (neg_one_mul t).symm
  have h2 : Tendsto (fun t : ℝ => (-1 : ℝ) * t) atTop atBot :=
    (tendsto_neg_atTop_atBot).congr fun t => (neg_one_mul t).symm
  exact ⟨_, tendsto_weightedTerm D.sectionEquiv ha δ (EReal.tendsto_coe_atTop.comp h1),
    tendsto_weightedTerm D.sectionEquiv ha δ (EReal.tendsto_coe_atBot.comp h2), rfl⟩

variable {𝓛 : Type*} [MulAction D.turns 𝓛] {β : 𝓛 → D.ZeroTerm} {C : Set 𝓛}
  {σ τ : 𝓛 → 𝓛 → BorderFunction D.spinc.pairs.jets
    (MeasureTheory.Lp PairSpace 2 D.metric.cylinder.volume)}

/-- The terms after the weight are carried along. -/
private theorem carriesTerm_weighted (g : D.turns) (ha : ∀ t : ℝ, t + a = a)
    (ha' : ∀ t : ℝ, t + a' = a') (hc : ∀ t, CarriesTerm (-freeOperator hn)
      (turnFields hn D.field_ne_zero (coe_mem_gaugeGroup g)) (B (t, a)) (B' (t, a')))
    (δ t : ℝ) : CarriesTerm D.isParallelSymbol_slicePairSymbol.operator (D.turnSection g)
      (weightedTerm D.sectionEquiv (hasRates_mul δ) (diagonal B 0 a) t)
      (weightedTerm D.sectionEquiv (hasRates_mul δ) (diagonal B' 0 a') t) :=
  carriesTerm_weightedTerm ha ha' hc (fun v => by
    rw [LinearMap.neg_apply, map_neg, sectionEquiv_freeOperator, neg_neg])
      (fun v => (sectionEquiv_turnFields g v).symm) δ t

/-- The signs of borders of evolution operators are carried along. -/
private theorem hasSign_evolution (hσ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) =>
      D.cuts (-1) (by norm_num) a) (fun s t => D.lines (-1) (by norm_num) (β s) (β t)) D.jetTurns
        D.lpTurns C τ σ) (g : D.turns) (ha : ∀ t : ℝ, t + a = a)
    (ha' : ∀ t : ℝ, t + a' = a') (hc : ∀ t, CarriesTerm (-freeOperator hn)
      (turnFields hn D.field_ne_zero (coe_mem_gaugeGroup g)) (B (t, a)) (B' (t, a')))
    {δ : ℝ} (hδ : 0 < δ) {x y : 𝓛} (hx : β x = D.sliceTerms B δ (⊤, a))
    (hy : β y = D.sliceTerms B δ (⊥, a))
    {f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)} {s : ℤ}
    (hf : (D.slowSpaces hδ (hasRates_mul δ)).HasSign (D.pairs.evolution slicePairSymbol
      (weightedTerm D.sectionEquiv (hasRates_mul δ) (diagonal B 0 a)))
        ((σ x y).carried D.pairJets D.pairLp) f s) :
    (D.slowSpaces hδ (hasRates_mul δ)).HasSign (D.pairs.evolution slicePairSymbol
      (weightedTerm D.sectionEquiv (hasRates_mul δ) (diagonal B' 0 a')))
      ((σ (g • x) (g • y)).carried D.pairJets D.pairLp)
      (f.transport (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ))
        (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ)⁻¹)) s := by
  exact hasSign_gaugePath g (hσ.isKept g x y) (carriesTerm_weighted g ha ha' hc δ)
    (line_weightedTerm_mem ha hx hy) (isCarried_slowSpaces g hδ (hasRates_mul δ)) hf

private theorem hasSign_iff {δ : ℝ} (hδ : 0 < δ) {σ : BorderFunction D.pairs.cylinder.jets
      (MeasureTheory.Lp SlicePair 2 D.metric.cylinder.volume)}
    {f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)} {s : ℤ} :
    (D.slowSpaces hδ (hasRates_mul δ)).HasSign (D.cylinderOperator B δ 0 a) σ f s ↔
      (D.slowSpaces hδ (hasRates_mul δ)).HasSign (D.pairs.evolution slicePairSymbol
        (weightedTerm D.sectionEquiv (hasRates_mul δ) (diagonal B 0 a))) σ f s := by
  rw [cylinderOperator_eq]

/-- **The signs of framings are carried along** by gauge transformations. -/
theorem isSigned_gaugePath (hσ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) =>
      D.cuts (-1) (by norm_num) a) (fun s t => D.lines (-1) (by norm_num) (β s) (β t)) D.jetTurns
        D.lpTurns C τ σ) (g : D.turns) (ha : ∀ t : ℝ, t + a = a)
    (ha' : ∀ t : ℝ, t + a' = a') (hc : ∀ t, CarriesTerm (-freeOperator hn)
      (turnFields hn D.field_ne_zero (coe_mem_gaugeGroup g)) (B (t, a)) (B' (t, a')))
    {δ : ℝ} (hδ : 0 < δ) {x y : 𝓛} (hx : β x = D.sliceTerms B δ (⊤, a))
    (hy : β y = D.sliceTerms B δ (⊥, a))
    {f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)} {s : ℤ}
    (hf : IsSigned hδ (D.cylinderOperator B δ 0 a) ((σ x y).carried D.pairJets D.pairLp) f s) :
    IsSigned hδ (D.cylinderOperator B' δ 0 a')
      ((σ (g • x) (g • y)).carried D.pairJets D.pairLp)
      (f.transport (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ))
        (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g.1 y : ℂ)⁻¹)) s where
  mem_evalForms k := comp_gaugePath_mem_evalForms D.field_ne_zero
    (inv_mem_gaugeGroup (coe_mem_gaugeGroup g)) (hf.mem_evalForms k)
  hasSign := (hasSign_iff hδ).2
    (hasSign_evolution hσ g ha ha' hc hδ hx hy ((hasSign_iff hδ).1 hf.hasSign))

end SliceDatum

end FurtherProofs.MonopoleKnot
