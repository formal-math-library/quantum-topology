/-
The index on a manifold in two pieces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.Core
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.StabilisedPieces
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.UniformInverse

/-!
# The index on a manifold in two pieces

A framed manifold is covered by parts of two models with shared cut-offs whose squares have the sum
one.  If finitely many unknowns and equations which live where the cut-offs are one make the
operators on the models invertible, they make the operator on the manifold invertible.  So its
index is the sum of those of the models.

## Main results

* `FurtherProofs.PropertyP.exists_equiv_stabilised_of_twistedCutoffs`: the inverse.
* `FurtherProofs.PropertyP.index_eq_add_of_twistedCutoffs`: the index.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion
open MeasureTheory Set Filter Manifold
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N]
  {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace H N₂] [IsManifold I ∞ N₂] [MeasurableSpace N₂]
  [BorelSpace N₂] [BoundarylessManifold I N₂] [T2Space N₂] [SigmaCompactSpace N₂]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] [MulAction G N₂]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {e' : ι → (x : N) → TangentSpace I x}
  {e₂ : ι → (x : N₂) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}
  {he₂ : IsLocalFrameOn I E ∞ e₂ univ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {s : G → W →L[ℝ] W} {W₀ : Submodule ℝ W}
  {j : OpenPartialHomeomorph N M} {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ}
  {j₂ : OpenPartialHomeomorph N₂ M} {χ₂ : N₂ → ℝ} {χ₂' : M → ℝ} {K : Set N} {K₂ : Set N₂}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I N] [T2Space N]
  [SigmaCompactSpace N] [Fintype ι] in
/-- Where one cut-off is one, the other one is zero. -/
theorem IsTwistedCutoff.eventually_eq_zero (h : IsTwistedCutoff G e' e j δ χ χ')
    (hsum : ∀ y, χ' y * χ' y + χ₂' y * χ₂' y = 1) {x : N} (hx : χ =ᶠ[𝓝 x] fun _ => 1) :
    χ₂' =ᶠ[𝓝 (j x)] fun _ => 0 := by
  have h1 : x ∈ j.source := by
    by_contra h1
    exact zero_ne_one ((h.cutoff.eq_zero h1).symm.trans hx.self_of_nhds)
  have h2 := (j.tendsto_symm h1).eventually hx
  filter_upwards [h2, j.open_target.mem_nhds (j.map_source h1)] with y h3 h4
  have h5 := hsum y
  rw [← h.cutoff.apply_symm h4, h3] at h5
  simpa using h5

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [T2Space N] in
/-- Functions which live where the cut-off is one do not change when they are glued and cut. -/
theorem cut_glue_eq (h : IsTwistedCutoff G e' e j δ χ χ')
    {cut : TwistedLp s W₀ 2 (frameVolume e) →L[ℝ] TwistedLp s W₀ 2 (frameVolume e')}
    {glue : TwistedLp s W₀ 2 (frameVolume e') →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)}
    (hc : CutsFunctions j χ cut) (hg : CutsFunctions j.symm χ' glue)
    (hK : ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1) {F : TwistedLp s W₀ 2 (frameVolume e')}
    (hF : ∀ᵐ x ∂frameVolume e', x ∉ K → F.1 x = 0) : cut (glue F) = F := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [(hc (glue F)).trans (h.symm.cutoff.ae_glue_cut h.symm.identification
    (fun y hy => h.symm.cutoff.eq_zero' hy) (hg F)), hF] with x h1 h2
  refine h1.trans ?_
  by_cases hx : x ∈ K
  · rw [(hK x hx).self_of_nhds, one_mul, one_smul]
  · rw [h2 hx, smul_zero]

omit [T2Space N₂] [T2Space M] [BoundarylessManifold I N] [T2Space N] [SigmaCompactSpace N] in
/-- Functions which live where one cut-off is one vanish in the other piece. -/
theorem cut_glue_eq_zero (h : IsTwistedCutoff G e' e j δ χ χ')
    (h₂ : IsTwistedCutoff G e₂ e j₂ δ χ₂ χ₂') (hsum : ∀ y, χ' y * χ' y + χ₂' y * χ₂' y = 1)
    {cut₂ : TwistedLp s W₀ 2 (frameVolume e) →L[ℝ] TwistedLp s W₀ 2 (frameVolume e₂)}
    {glue : TwistedLp s W₀ 2 (frameVolume e') →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)}
    (hc₂ : CutsFunctions j₂ χ₂ cut₂) (hg : CutsFunctions j.symm χ' glue)
    (hK : ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1) {F : TwistedLp s W₀ 2 (frameVolume e')}
    (hF : ∀ᵐ x ∂frameVolume e', x ∉ K → F.1 x = 0) : cut₂ (glue F) = 0 := by
  have h1 : (F.1 : N → W) =ᵐ[frameVolume e'] K.indicator F.1 := by
    filter_upwards [hF] with x hx
    by_cases h2 : x ∈ K
    · rw [indicator_of_mem h2]
    · rw [indicator_of_notMem h2, hx h2]
  have h2 : (fun y => χ₂' y • (glue F).1 y) =ᵐ[frameVolume e] fun _ => 0 := by
    filter_upwards [hg F, h.symm.identification.ae_eq_comp h1] with y h3 h4
    refine (congrArg _ h3).trans ?_
    by_cases hy : y ∈ j.target
    · rw [h4 hy]
      by_cases h5 : j.symm y ∈ K
      · have h6 := (h.eventually_eq_zero hsum (hK _ h5)).self_of_nhds
        rw [j.right_inv hy] at h6
        rw [h6, zero_smul]
      · rw [indicator_of_notMem h5, smul_zero, smul_zero]
    · rw [h.cutoff.eq_zero' hy, zero_smul, smul_zero]
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [hc₂ (glue F), h₂.identification.ae_eq_comp h2,
    Lp.coeFn_zero W 2 (frameVolume e₂)] with x h3 h4 h5
  refine h3.trans (Eq.trans ?_ h5.symm)
  by_cases hx : x ∈ j₂.source
  · rw [← h₂.cutoff.apply_eq x hx]
    exact h4 hx
  · rw [h₂.cutoff.eq_zero hx, zero_smul]
    rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [Fintype ι] in
/-- A function which is constant near a point has no derivative there. -/
private theorem frameDeriv_eq_zero_of_eventuallyEq {f : M → ℝ} {x : M} {c : ℝ}
    (h : f =ᶠ[𝓝 x] fun _ => c) (i : ι) : frameDeriv e i f x = 0 := by
  unfold frameDeriv
  rw [h.mfderiv_eq, mfderiv_const]
  rfl

omit [T2Space M] [SigmaCompactSpace M] [T2Space N] in
/-- Jets do not change where the cut-off is one when they are glued and cut. -/
theorem cut_glue_jet_eq (h : IsTwistedCutoff G e' e j δ χ χ')
    {cut : TwistedJets r V₀ he →L[ℝ] TwistedJets r V₀ he'}
    {glue : TwistedJets r V₀ he' →L[ℝ] TwistedJets r V₀ he}
    (hc : CutsJets j χ cut) (hg : CutsJets j.symm χ' glue)
    (hK : ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1) (J : TwistedJets r V₀ he') :
    ∀ᵐ x ∂frameVolume e', x ∈ K → (cut (glue J) - J).1.1 x = 0 := by
  filter_upwards [(hc (glue J)).trans (h.symm.cutoff.ae_glue_cutJet h.symm.identification
    h.symm.cutoff.contMDiff' h.symm.cutoff.tsupport_subset' (hg J)),
    Lp.coeFn_sub (cut (glue J)).1.1 J.1.1] with x h1 h2 hx
  have h3 : (fun z => χ z * χ z) =ᶠ[𝓝 x] fun _ => 1 := (hK x hx).mono fun z hz => by
    show χ z * χ z = 1
    rw [hz, one_mul]
  refine h2.trans (sub_eq_zero.2 (h1.trans ?_))
  have h4 := h3.self_of_nhds
  simp only [frameDeriv_eq_zero_of_eventuallyEq h3] at h4 ⊢
  simp only [h4, one_smul, zero_smul, add_zero]

omit [T2Space N] [SigmaCompactSpace N] [T2Space M] [SigmaCompactSpace M] [T2Space N₂] in
/-- Glued jets vanish where the other cut-off is one. -/
theorem cut_glue_jet_eq_zero (h₂ : IsTwistedCutoff G e₂ e j₂ δ χ₂ χ₂')
    (hsum : ∀ y, χ₂' y * χ₂' y + χ' y * χ' y = 1)
    {cut₂ : TwistedJets r V₀ he →L[ℝ] TwistedJets r V₀ he₂}
    {glue : TwistedJets r V₀ he' →L[ℝ] TwistedJets r V₀ he}
    (hc₂ : CutsJets j₂ χ₂ cut₂) (hg : CutsJets j.symm χ' glue)
    (hK₂ : ∀ x ∈ K₂, χ₂ =ᶠ[𝓝 x] fun _ => 1) (J : TwistedJets r V₀ he') :
    ∀ᵐ x ∂frameVolume e₂, x ∈ K₂ → (cut₂ (glue J)).1.1 x = 0 := by
  filter_upwards [hc₂ (glue J), h₂.identification.ae_eq_comp (hg J)] with x h1 h2 hx
  have h3 := h₂.eventually_eq_zero hsum (hK₂ x hx)
  have h4 : x ∈ j₂.source := by
    by_contra h4
    exact zero_ne_one ((h₂.cutoff.eq_zero h4).symm.trans (hK₂ x hx).self_of_nhds)
  have h5 : (glue J).1.1 (j₂ x) = 0 := by
    refine (h2 h4).trans ?_
    simp only [frameDeriv_eq_zero_of_eventuallyEq h3, h3.self_of_nhds, zero_smul, add_zero]
    rfl
  refine h1.trans ((congrArg (fun v : V × (ι → V) => (χ₂ x • v.1, fun i =>
    χ₂ x • v.2 i + frameDeriv e₂ i χ₂ x • v.1)) h5).trans ?_)
  exact Prod.ext (smul_zero _) (funext fun i => by simp)

variable {q : G → ℍ[ℝ]}
  {T : TwistedJets r V₀ he →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)}
  {T₁ : TwistedJets r V₀ he' →L[ℝ] TwistedLp s W₀ 2 (frameVolume e')}
  {T₂ : TwistedJets r V₀ he₂ →L[ℝ] TwistedLp s W₀ 2 (frameVolume e₂)}
  {σ : (ι → V) →L[ℝ] W}
  {b : TwistedJets r V₀ he →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)}
  {b₁ : TwistedJets r V₀ he' →L[ℝ] TwistedLp s W₀ 2 (frameVolume e')}
  {b₂ : TwistedJets r V₀ he₂ →L[ℝ] TwistedLp s W₀ 2 (frameVolume e₂)}

/-- One piece: the cut-off and glueing maps of a twisted cut-off. -/
theorem exists_twistedPiece (hT : HasSymbol T σ b) (hT₁ : HasSymbol T₁ σ b₁) (ht : IsTwist e q)
    (ht₁ : IsTwist e' q) (h : IsTwistedCutoff G e' e j δ χ χ') {η : ℝ}
    (hb : CommutesUpTo j χ b b₁ η) (hb' : CommutesUpTo j.symm χ' b₁ b η) (hδ : δ ≤ 1) :
    ∃ (cut : TwistedJets r V₀ he →L[ℝ] TwistedJets r V₀ he')
      (cutF : TwistedLp s W₀ 2 (frameVolume e) →L[ℝ] TwistedLp s W₀ 2 (frameVolume e'))
      (glue : TwistedJets r V₀ he' →L[ℝ] TwistedJets r V₀ he)
      (glueF : TwistedLp s W₀ 2 (frameVolume e') →L[ℝ] TwistedLp s W₀ 2 (frameVolume e)),
      IsPiece T T₁ cut cutF glue glueF (‖σ‖ * δ + η) ∧ CutsJets j χ cut ∧
        CutsFunctions j χ cutF ∧ CutsJets j.symm χ' glue ∧ CutsFunctions j.symm χ' glueF :=
  exists_isPiece hT hT₁ ht ht₁ h hb hb' hδ

variable [FiniteDimensional ℝ W]
  {U₁ U₂ X₁ X₂ : Type*} [NormedAddCommGroup U₁] [NormedSpace ℝ U₁] [CompleteSpace U₁]
  [NormedAddCommGroup U₂] [NormedSpace ℝ U₂] [CompleteSpace U₂]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂]
  {B₁ : U₁ →L[ℝ] TwistedLp s W₀ 2 (frameVolume e')} {C₁ : TwistedJets r V₀ he' →L[ℝ] X₁}
  {B₂ : U₂ →L[ℝ] TwistedLp s W₀ 2 (frameVolume e₂)} {C₂ : TwistedJets r V₀ he₂ →L[ℝ] X₂}

/-- **Further unknowns and equations on a manifold in two pieces**: if they live where the cut-offs
are one and make the operators on the models invertible, they make the operator on the manifold
invertible, with a bound which only depends on those of the models. -/
theorem exists_equiv_stabilised_of_twistedCutoffs (hT : HasSymbol T σ b) (hT₁ : HasSymbol T₁ σ b₁)
    (hT₂ : HasSymbol T₂ σ b₂) (ht : IsTwist e q) (ht₁ : IsTwist e' q) (ht₂ : IsTwist e₂ q)
    (h₁ : IsTwistedCutoff G e' e j δ χ χ') (h₂ : IsTwistedCutoff G e₂ e j₂ δ χ₂ χ₂')
    (hsum : ∀ y, χ' y * χ' y + χ₂' y * χ₂' y = 1) {η c : ℝ}
    (hb₁ : CommutesUpTo j χ b b₁ η) (hb₁' : CommutesUpTo j.symm χ' b₁ b η)
    (hb₂ : CommutesUpTo j₂ χ₂ b b₂ η) (hb₂' : CommutesUpTo j₂.symm χ₂' b₂ b η)
    (hη : 0 ≤ η) (hδ : δ ≤ 1) (hK : ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1)
    (hK₂ : ∀ x ∈ K₂, χ₂ =ᶠ[𝓝 x] fun _ => 1) (hl₁ : LivesIn K B₁ C₁) (hl₂ : LivesIn K₂ B₂ C₂)
    {S₁ : (TwistedJets r V₀ he' × U₁) ≃L[ℝ] TwistedLp s W₀ 2 (frameVolume e') × X₁}
    {S₂ : (TwistedJets r V₀ he₂ × U₂) ≃L[ℝ] TwistedLp s W₀ 2 (frameVolume e₂) × X₂}
    (hS₁ : S₁.toContinuousLinearMap = stabilised T₁ B₁ C₁)
    (hS₂ : S₂.toContinuousLinearMap = stabilised T₂ B₂ C₂) (hc0 : 0 ≤ c)
    (hc₁ : ∀ w, ‖S₁.symm w‖ ≤ c * ‖w‖) (hc₂ : ∀ w, ‖S₂.symm w‖ ≤ c * ‖w‖)
    (hsmall : 8 * (c * (‖σ‖ * δ + η)) ≤ 1) :
    ∃ (cut₁ : TwistedJets r V₀ he →L[ℝ] TwistedJets r V₀ he')
      (cut₂ : TwistedJets r V₀ he →L[ℝ] TwistedJets r V₀ he₂)
      (glue₁ : TwistedLp s W₀ 2 (frameVolume e') →L[ℝ] TwistedLp s W₀ 2 (frameVolume e))
      (glue₂ : TwistedLp s W₀ 2 (frameVolume e₂) →L[ℝ] TwistedLp s W₀ 2 (frameVolume e))
      (S : (TwistedJets r V₀ he × (U₁ × U₂)) ≃L[ℝ]
        TwistedLp s W₀ 2 (frameVolume e) × (X₁ × X₂)),
      CutsJets j χ cut₁ ∧ CutsJets j₂ χ₂ cut₂ ∧ CutsFunctions j.symm χ' glue₁ ∧
        CutsFunctions j₂.symm χ₂' glue₂ ∧ S.toContinuousLinearMap =
          stabilised T ((glue₁ ∘L B₁).coprod (glue₂ ∘L B₂)) ((C₁ ∘L cut₁).prod (C₂ ∘L cut₂)) ∧
          ∀ w, ‖S.symm w‖ ≤ 8 * c * ‖w‖ := by
  have hsum' : ∀ y, χ₂' y * χ₂' y + χ' y * χ' y = 1 := fun y => (add_comm _ _).trans (hsum y)
  obtain ⟨cut₁, cutF₁, glue₁, glueF₁, hp₁, hc₁', hcF₁, hg₁, hgF₁⟩ :=
    exists_twistedPiece hT hT₁ ht ht₁ h₁ hb₁ hb₁' hδ
  obtain ⟨cut₂, cutF₂, glue₂, glueF₂, hp₂, hc₂', hcF₂, hg₂, hgF₂⟩ :=
    exists_twistedPiece hT hT₂ ht ht₂ h₂ hb₂ hb₂' hδ
  have hC₁ (J : TwistedJets r V₀ he') : C₁ (cut₁ (glue₁ J)) = C₁ J := by
    have h := hl₁.eq_zero _ (cut_glue_jet_eq h₁ hc₁' hg₁ hK J)
    exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans h)
  have hC₂ (J : TwistedJets r V₀ he₂) : C₂ (cut₂ (glue₂ J)) = C₂ J := by
    have h := hl₂.eq_zero _ (cut_glue_jet_eq h₂ hc₂' hg₂ hK₂ J)
    exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans h)
  obtain ⟨S, hS, hSb⟩ := exists_equiv_stabilised hp₁ hp₂
    (glue_cut_add_jets h₁ h₂ hsum hc₁' hg₁ hc₂' hg₂)
    (glue_cut_add_functions h₁ h₂ hsum hcF₁ hgF₁ hcF₂ hgF₂)
    (add_nonneg (mul_nonneg (norm_nonneg _) h₁.cutoff.nonneg) hη)
    (fun u => cut_glue_eq h₁ hcF₁ hgF₁ hK (hl₁.ae_eq_zero u))
    (fun u => cut_glue_eq_zero h₁ h₂ hsum hcF₂ hgF₁ hK (hl₁.ae_eq_zero u))
    (fun u => cut_glue_eq h₂ hcF₂ hgF₂ hK₂ (hl₂.ae_eq_zero u))
    (fun u => cut_glue_eq_zero h₂ h₁ hsum' hcF₁ hgF₂ hK₂ (hl₂.ae_eq_zero u))
    hC₁ (fun J => hl₁.eq_zero _ (cut_glue_jet_eq_zero h₁ hsum hc₁' hg₂ hK J))
    hC₂ (fun J => hl₂.eq_zero _ (cut_glue_jet_eq_zero h₂ hsum' hc₂' hg₁ hK₂ J))
    hS₁ hS₂ hc0 hc₁ hc₂ hsmall
  exact ⟨cut₁, cut₂, glueF₁, glueF₂, S, hc₁', hc₂', hgF₁, hgF₂, hS, hSb⟩

/-- **The index on a manifold in two pieces** is the sum of those of the models. -/
theorem index_eq_add_of_twistedCutoffs [FiniteDimensional ℝ U₁] [FiniteDimensional ℝ U₂]
    [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂] (hT : HasSymbol T σ b)
    (hT₁ : HasSymbol T₁ σ b₁) (hT₂ : HasSymbol T₂ σ b₂) (ht : IsTwist e q) (ht₁ : IsTwist e' q)
    (ht₂ : IsTwist e₂ q)
    (h₁ : IsTwistedCutoff G e' e j δ χ χ') (h₂ : IsTwistedCutoff G e₂ e j₂ δ χ₂ χ₂')
    (hsum : ∀ y, χ' y * χ' y + χ₂' y * χ₂' y = 1) {η c : ℝ}
    (hb₁ : CommutesUpTo j χ b b₁ η) (hb₁' : CommutesUpTo j.symm χ' b₁ b η)
    (hb₂ : CommutesUpTo j₂ χ₂ b b₂ η) (hb₂' : CommutesUpTo j₂.symm χ₂' b₂ b η)
    (hη : 0 ≤ η) (hδ : δ ≤ 1) (hK : ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1)
    (hK₂ : ∀ x ∈ K₂, χ₂ =ᶠ[𝓝 x] fun _ => 1) (hl₁ : LivesIn K B₁ C₁) (hl₂ : LivesIn K₂ B₂ C₂)
    {S₁ : (TwistedJets r V₀ he' × U₁) ≃L[ℝ] TwistedLp s W₀ 2 (frameVolume e') × X₁}
    {S₂ : (TwistedJets r V₀ he₂ × U₂) ≃L[ℝ] TwistedLp s W₀ 2 (frameVolume e₂) × X₂}
    (hS₁ : S₁.toContinuousLinearMap = stabilised T₁ B₁ C₁)
    (hS₂ : S₂.toContinuousLinearMap = stabilised T₂ B₂ C₂) (hc0 : 0 ≤ c)
    (hc₁ : ∀ w, ‖S₁.symm w‖ ≤ c * ‖w‖) (hc₂ : ∀ w, ‖S₂.symm w‖ ≤ c * ‖w‖)
    (hsmall : 8 * (c * (‖σ‖ * δ + η)) ≤ 1) :
    IsFredholm T ∧ T.toLinearMap.index = T₁.toLinearMap.index + T₂.toLinearMap.index := by
  obtain ⟨_, _, _, _, S, -, -, -, -, hS, -⟩ := exists_equiv_stabilised_of_twistedCutoffs hT
    hT₁ hT₂ ht ht₁ ht₂ h₁ h₂ hsum hb₁ hb₁' hb₂ hb₂' hη hδ hK hK₂ hl₁ hl₂ hS₁ hS₂ hc0 hc₁ hc₂ hsmall
  obtain ⟨hF, hi⟩ := isFredholm_of_stabilised ⟨S, hS⟩
  rw [hi, (isFredholm_of_stabilised ⟨S₁, hS₁⟩).2, (isFredholm_of_stabilised ⟨S₂, hS₂⟩).2,
    Module.finrank_prod, Module.finrank_prod]
  refine ⟨hF, ?_⟩
  push_cast
  ring

end FurtherProofs.PropertyP
