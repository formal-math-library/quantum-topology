/-
The operator of a framed manifold with a long neck is invertible, with a bound independent of the
neck, if those of its pieces are.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.Parametrix
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.TwistedCut

/-!
# The inverse on a manifold in two pieces

A framed manifold `M` with a twisted symmetry is covered by parts of two models, such as the
manifold cut open along the neck and the infinite neck, with shared cut-offs whose squares have the
sum one.  The operators are a common constant symbol in the derivatives along the frames plus a
part which may be non-local along the slices of the neck.  If the models are invertible, the
cut-offs vary slowly and these parts nearly agree where the cut-offs are, then the operator of `M`
is invertible, with a bound which only depends on the models.

## Main definitions

* `FurtherProofs.PropertyP.HasSymbol`: the operators.
* `FurtherProofs.PropertyP.CommutesUpTo`: operators which agree up to `η` on a cut-off.

## Main results

* `FurtherProofs.PropertyP.exists_equiv_of_twistedCutoffs`: the inverse.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {e' : ι → (x : N) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I E ∞ e' univ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {s : G → W →L[ℝ] W} {W₀ : Submodule ℝ W}

/-- The operator `T` is the constant symbol `σ` in the derivatives along the frame plus the
operator `b`. -/
def HasSymbol (T : ↥(twistedJets r V₀ he) →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e)))
    (σ : (ι → V) →L[ℝ] W)
    (b : ↥(twistedJets r V₀ he) →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e))) : Prop :=
  ∀ J, (T J).1 = jetMap he (σ.comp (.snd ℝ V (ι → V))) J.1 + (b J).1

/-- Operators on `M` and `N` commute with cutting functions on `M` off to `N` by `χ` up to `η`. -/
def CommutesUpTo (j : OpenPartialHomeomorph N M) (χ : N → ℝ)
    (b : ↥(twistedJets r V₀ he) →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e)))
    (b' : ↥(twistedJets r V₀ he') →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e'))) (η : ℝ) : Prop :=
  ∀ (J : ↥(twistedJets r V₀ he)) (J' : ↥(twistedJets r V₀ he'))
    (F' : ↥(twistedLp s W₀ 2 (frameVolume e'))),
    (J'.1.1 : N → V × (ι → V)) =ᵐ[frameVolume e'] (fun x => (χ x • (J.1.1 (j x)).1,
      fun i => χ x • (J.1.1 (j x)).2 i + frameDeriv e' i χ x • (J.1.1 (j x)).1)) →
    F'.1 =ᵐ[frameVolume e'] (fun x => χ x • (b J).1 (j x)) → ‖b' J' - F'‖ ≤ η * ‖J‖

/-- The operator cuts jets on `M` off to jets on `N` by `χ`. -/
def CutsJets (j : OpenPartialHomeomorph N M) (χ : N → ℝ)
    (C : ↥(twistedJets r V₀ he) →L[ℝ] ↥(twistedJets r V₀ he')) : Prop :=
  ∀ J, ((C J).1.1 : N → V × (ι → V)) =ᵐ[frameVolume e'] fun x => (χ x • (J.1.1 (j x)).1,
    fun i => χ x • (J.1.1 (j x)).2 i + frameDeriv e' i χ x • (J.1.1 (j x)).1)

/-- The operator cuts functions on `M` off to functions on `N` by `χ`. -/
def CutsFunctions (j : OpenPartialHomeomorph N M) (χ : N → ℝ)
    (C : ↥(twistedLp s W₀ 2 (frameVolume e)) →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e'))) : Prop :=
  ∀ F, ((C F).1 : N → W) =ᵐ[frameVolume e'] fun x => χ x • F.1 (j x)

variable {j : OpenPartialHomeomorph N M} {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ}

/-- **Operators with one symbol commute with cutting off** up to the derivatives of the cut-off
and the error of the remaining parts. -/
theorem HasSymbol.norm_cut_sub_le [SigmaCompactSpace N]
    {T : ↥(twistedJets r V₀ he) →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e))}
    {T' : ↥(twistedJets r V₀ he') →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e'))}
    {σ : (ι → V) →L[ℝ] W}
    {b : ↥(twistedJets r V₀ he) →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e))}
    {b' : ↥(twistedJets r V₀ he') →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e'))}
    (hT : HasSymbol T σ b)
    (hT' : HasSymbol T' σ b') (h : IsTwistedCutoff G e' e j δ χ χ') {η : ℝ}
    (hb : CommutesUpTo j χ b b' η) (J : ↥(twistedJets r V₀ he))
    {J' : ↥(twistedJets r V₀ he')} {F' : ↥(twistedLp s W₀ 2 (frameVolume e'))}
    (hJ' : (J'.1.1 : N → V × (ι → V)) =ᵐ[frameVolume e'] fun x => (χ x • (J.1.1 (j x)).1,
      fun i => χ x • (J.1.1 (j x)).2 i + frameDeriv e' i χ x • (J.1.1 (j x)).1))
    (hF' : F'.1 =ᵐ[frameVolume e'] fun x => χ x • (T J).1 (j x)) :
    ‖T' J' - F'‖ ≤ (‖σ‖ * δ + η) * ‖J‖ := by
  obtain ⟨C, -, hC⟩ := h.cutoff.exists_cutLp (W := W) h.identification
  obtain ⟨D, -, hD⟩ := h.exists_cutLp (s := s) (W₀ := W₀)
  set S := jetMap he (σ.comp (.snd ℝ V (ι → V))) J.1
  have hF : F'.1 = C S + (D (b J)).1 := by
    refine Lp.ext ?_
    filter_upwards [hF', hC S, hD (b J), Lp.coeFn_add (C S) (D (b J)).1,
      h.identification.ae_eq_comp (Lp.coeFn_add S (b J).1)] with x h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, hT J, ← smul_add]
    by_cases hx : x ∈ j.source
    · rw [h5 hx, Pi.add_apply]
    · rw [h.cutoff.eq_zero hx, zero_smul, zero_smul]
  have h1 := norm_symbol_cut_sub_le h.cutoff h.identification he he' σ J.1 hJ' (hC S)
  have h2 := hb J J' (D (b J)) hJ' (hD (b J))
  have h3 : (T' J' - F').1 = (jetMap he' (σ.comp (.snd ℝ V (ι → V))) J'.1 - C S) +
      (b' J' - D (b J)).1 := by
    rw [Submodule.coe_sub, Submodule.coe_sub, hT' J', hF]
    abel
  calc ‖T' J' - F'‖ = ‖(T' J' - F').1‖ := rfl
    _ ≤ ‖σ‖ * δ * ‖J‖ + η * ‖J‖ := by
        rw [h3]
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = _ := by ring

omit [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] [Fintype ι] in
/-- Squares with sum one have derivatives with sum zero. -/
private theorem frameDeriv_sq_add_sq {φ ψ : M → ℝ} (h₁ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (h₂ : ContMDiff I 𝓘(ℝ) ∞ ψ) (h : ∀ y, φ y * φ y + ψ y * ψ y = 1) (i : ι) (y : M) :
    frameDeriv e i (fun z => φ z * φ z) y + frameDeriv e i (fun z => ψ z * ψ z) y = 0 := by
  have h1 : MDifferentiableAt I 𝓘(ℝ) (fun z => φ z * φ z) y :=
    (h₁.mul h₁).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt I 𝓘(ℝ) (fun z => ψ z * ψ z) y :=
    (h₂.mul h₂).mdifferentiableAt (by simp)
  rw [← frameDeriv_fun_add e i h1 h2, funext h]
  exact frameDeriv_fun_const e i (1 : ℝ) y

variable [T2Space M] [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N]
  {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace H N₂] [IsManifold I ∞ N₂] [MeasurableSpace N₂]
  [BorelSpace N₂] [BoundarylessManifold I N₂] [T2Space N₂] [SigmaCompactSpace N₂]
  [MulAction G N₂] {e₂ : ι → (x : N₂) → TangentSpace I x} {he₂ : IsLocalFrameOn I E ∞ e₂ univ}
  {q : G → ℍ[ℝ]} [SecondCountableTopology V]

/-- One piece: the cut-off and glueing maps of a twisted cut-off. -/
theorem exists_isPiece
    {T : ↥(twistedJets r V₀ he) →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e))}
    {T' : ↥(twistedJets r V₀ he') →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e'))}
    {σ : (ι → V) →L[ℝ] W}
    {b : ↥(twistedJets r V₀ he) →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e))}
    {b' : ↥(twistedJets r V₀ he') →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e'))}
    (hT : HasSymbol T σ b) (hT' : HasSymbol T' σ b') (ht : IsTwist e q) (ht' : IsTwist e' q)
    (h : IsTwistedCutoff G e' e j δ χ χ') {η : ℝ} (hb : CommutesUpTo j χ b b' η)
    (hb' : CommutesUpTo j.symm χ' b' b η) (hδ : δ ≤ 1) :
    ∃ cut cutF glue glueF, IsPiece T T' cut cutF glue glueF (‖σ‖ * δ + η) ∧ CutsJets j χ cut ∧
      CutsFunctions j χ cutF ∧ CutsJets j.symm χ' glue ∧ CutsFunctions j.symm χ' glueF := by
  obtain ⟨cut, -, hc⟩ := h.exists_cutJets (r := r) (V₀ := V₀) ht' he he'
  obtain ⟨glue, hgn, hg⟩ := h.symm.exists_cutJets (r := r) (V₀ := V₀) ht he' he
  obtain ⟨cutF, hcFn, hcF⟩ := h.exists_cutLp (s := s) (W₀ := W₀)
  obtain ⟨glueF, hgFn, hgF⟩ := h.symm.exists_cutLp (s := s) (W₀ := W₀)
  exact ⟨cut, cutF, glue, glueF, ⟨fun v => (hgn v).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)), hcFn, hgFn,
    fun u => hT.norm_cut_sub_le hT' h hb u (hc u) (hcF (T u)),
    fun v => hT'.norm_cut_sub_le hT h.symm hb' v (hg v) (hgF (T' v))⟩, hc, hcF, hg, hgF⟩

variable {j₂ : OpenPartialHomeomorph N₂ M} {χ₂ : N₂ → ℝ} {χ₂' : M → ℝ}

omit [T2Space M] [T2Space N] [SigmaCompactSpace N] [T2Space N₂] [SigmaCompactSpace N₂]
  [SecondCountableTopology V] in
/-- Cut-offs whose squares have the sum one take jets apart. -/
theorem glue_cut_add_jets (h₁ : IsTwistedCutoff G e' e j δ χ χ')
    (h₂ : IsTwistedCutoff G e₂ e j₂ δ χ₂ χ₂') (hsum : ∀ y, χ' y * χ' y + χ₂' y * χ₂' y = 1)
    {cut : ↥(twistedJets r V₀ he) →L[ℝ] ↥(twistedJets r V₀ he')}
    {glue : ↥(twistedJets r V₀ he') →L[ℝ] ↥(twistedJets r V₀ he)}
    {cut₂ : ↥(twistedJets r V₀ he) →L[ℝ] ↥(twistedJets r V₀ he₂)}
    {glue₂ : ↥(twistedJets r V₀ he₂) →L[ℝ] ↥(twistedJets r V₀ he)}
    (hc : CutsJets j χ cut) (hg : CutsJets j.symm χ' glue) (hc₂ : CutsJets j₂ χ₂ cut₂)
    (hg₂ : CutsJets j₂.symm χ₂' glue₂) (J : ↥(twistedJets r V₀ he)) :
    glue (cut J) + glue₂ (cut₂ J) = J := by
  refine Subtype.ext (Subtype.ext (Lp.ext ?_))
  filter_upwards [(hg (cut J)).trans (h₁.cutoff.ae_glue_cutJet h₁.identification
      h₁.cutoff.contMDiff' h₁.cutoff.tsupport_subset' (hc J)),
    (hg₂ (cut₂ J)).trans (h₂.cutoff.ae_glue_cutJet h₂.identification
      h₂.cutoff.contMDiff' h₂.cutoff.tsupport_subset' (hc₂ J)),
    Lp.coeFn_add (glue (cut J)).1.1 (glue₂ (cut₂ J)).1.1] with y h1 h2 h3
  refine h3.trans ?_
  rw [Pi.add_apply, h1, h2]
  refine Prod.ext ?_ (funext fun i => ?_)
  · show _ • (J.1.1 y).1 + _ • (J.1.1 y).1 = _
    rw [← add_smul, hsum, one_smul]
  · show _ • (J.1.1 y).2 i + _ • (J.1.1 y).1 + (_ • (J.1.1 y).2 i + _ • (J.1.1 y).1) = _
    rw [add_add_add_comm, ← add_smul, ← add_smul, hsum,
      frameDeriv_sq_add_sq h₁.cutoff.contMDiff' h₂.cutoff.contMDiff' hsum, one_smul, zero_smul,
      add_zero]

omit [BoundarylessManifold I N] [BoundarylessManifold I N₂] [T2Space M] [T2Space N]
  [SigmaCompactSpace N] [T2Space N₂] [SigmaCompactSpace N₂] in
/-- Cut-offs whose squares have the sum one take functions apart. -/
theorem glue_cut_add_functions (h₁ : IsTwistedCutoff G e' e j δ χ χ')
    (h₂ : IsTwistedCutoff G e₂ e j₂ δ χ₂ χ₂') (hsum : ∀ y, χ' y * χ' y + χ₂' y * χ₂' y = 1)
    {cut : ↥(twistedLp s W₀ 2 (frameVolume e)) →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e'))}
    {glue : ↥(twistedLp s W₀ 2 (frameVolume e')) →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e))}
    {cut₂ : ↥(twistedLp s W₀ 2 (frameVolume e)) →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e₂))}
    {glue₂ : ↥(twistedLp s W₀ 2 (frameVolume e₂)) →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e))}
    (hc : CutsFunctions j χ cut) (hg : CutsFunctions j.symm χ' glue)
    (hc₂ : CutsFunctions j₂ χ₂ cut₂) (hg₂ : CutsFunctions j₂.symm χ₂' glue₂)
    (F : ↥(twistedLp s W₀ 2 (frameVolume e))) : glue (cut F) + glue₂ (cut₂ F) = F := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [(hg (cut F)).trans (h₁.cutoff.ae_glue_cut h₁.identification
      (fun y hy => h₁.cutoff.eq_zero' hy) (hc F)),
    (hg₂ (cut₂ F)).trans (h₂.cutoff.ae_glue_cut h₂.identification
      (fun y hy => h₂.cutoff.eq_zero' hy) (hc₂ F)),
    Lp.coeFn_add (glue (cut F)).1 (glue₂ (cut₂ F)).1] with y h1 h2 h3
  refine h3.trans ?_
  rw [Pi.add_apply, h1, h2, ← add_smul, hsum, one_smul]

/-- **The inverse on a manifold in two pieces.** -/
theorem exists_equiv_of_twistedCutoffs [CompleteSpace W] (hV : IsClosed (V₀ : Set V))
    (hW : IsClosed (W₀ : Set W))
    {T : ↥(twistedJets r V₀ he) →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e))}
    {T₁ : ↥(twistedJets r V₀ he') ≃L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e'))}
    {T₂ : ↥(twistedJets r V₀ he₂) ≃L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e₂))}
    {σ : (ι → V) →L[ℝ] W}
    {b : ↥(twistedJets r V₀ he) →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e))}
    {b₁ : ↥(twistedJets r V₀ he') →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e'))}
    {b₂ : ↥(twistedJets r V₀ he₂) →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e₂))}
    (hT : HasSymbol T σ b)
    (hT₁ : HasSymbol T₁.toContinuousLinearMap σ b₁)
    (hT₂ : HasSymbol T₂.toContinuousLinearMap σ b₂)
    (ht : IsTwist e q) (ht₁ : IsTwist e' q) (ht₂ : IsTwist e₂ q)
    (h₁ : IsTwistedCutoff G e' e j δ χ χ') (h₂ : IsTwistedCutoff G e₂ e j₂ δ χ₂ χ₂')
    (hsum : ∀ y, χ' y * χ' y + χ₂' y * χ₂' y = 1) {η c : ℝ}
    (hb₁ : CommutesUpTo j χ b b₁ η) (hb₁' : CommutesUpTo j.symm χ' b₁ b η)
    (hb₂ : CommutesUpTo j₂ χ₂ b b₂ η) (hb₂' : CommutesUpTo j₂.symm χ₂' b₂ b η)
    (hη : 0 ≤ η) (hδ : δ ≤ 1) (hc0 : 0 ≤ c) (hc₁ : ∀ w, ‖T₁.symm w‖ ≤ c * ‖w‖)
    (hc₂ : ∀ w, ‖T₂.symm w‖ ≤ c * ‖w‖) (hsmall : 8 * (c * (‖σ‖ * δ + η)) ≤ 1) :
    ∃ T' : ↥(twistedJets r V₀ he) ≃L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e)),
      T'.toContinuousLinearMap = T ∧ ∀ w, ‖T'.symm w‖ ≤ 8 * c * ‖w‖ := by
  have := completeSpace_frameSobolevJets (V := V) he
  have : CompleteSpace ↥(twistedJets r V₀ he) :=
    (isClosed_twistedJets he hV).completeSpace_coe
  have : CompleteSpace ↥(twistedLp s W₀ 2 (frameVolume e)) :=
    (isClosed_twistedLp hW).completeSpace_coe
  obtain ⟨cut₁, cutF₁, glue₁, glueF₁, hp₁, hc₁', hcF₁, hg₁, hgF₁⟩ :=
    exists_isPiece hT hT₁ ht ht₁ h₁ hb₁ hb₁' hδ
  obtain ⟨cut₂, cutF₂, glue₂, glueF₂, hp₂, hc₂', hcF₂, hg₂, hgF₂⟩ :=
    exists_isPiece hT hT₂ ht ht₂ h₂ hb₂ hb₂' hδ
  exact exists_equiv_of_pieces hp₁ hp₂ (glue_cut_add_jets h₁ h₂ hsum hc₁' hg₁ hc₂' hg₂)
    (glue_cut_add_functions h₁ h₂ hsum hcF₁ hgF₁ hcF₂ hgF₂)
    (add_nonneg (mul_nonneg (norm_nonneg _) h₁.cutoff.nonneg) hη) hc0 hc₁ hc₂ hsmall

end FurtherProofs.PropertyP
