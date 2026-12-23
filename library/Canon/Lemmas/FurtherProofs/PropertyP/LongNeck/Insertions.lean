/-
Approximate solutions with insertions on manifolds with a long neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.BorderedPieces
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.IndexSum
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Approximate
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Approximate
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ModelTransfer

/-!
# Approximate solutions with insertions on long necks

Approximate solutions with insertions on the halves of a manifold with a long neck, which have the
same limit, give one on the whole manifold, whose insertions are those of both halves.  The
constants do not depend on the length of the neck.

## Main results

* `FurtherProofs.PropertyP.IsLongNeck.exists_isApproximateInsertion`: long necks.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Index

variable {E F E₁ F₁ E₂ F₂ V W ι₁ ι₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [Fintype ι₁] [Fintype ι₂] {D : E →L[ℝ] F} {D₁ : E₁ →L[ℝ] F₁} {D₂ : E₂ →L[ℝ] F₂}
  {cut₁ : E →L[ℝ] E₁} {cutF₁ : F →L[ℝ] F₁} {glue₁ : E₁ →L[ℝ] E} {glueF₁ : F₁ →L[ℝ] F}
  {cut₂ : E →L[ℝ] E₂} {cutF₂ : F →L[ℝ] F₂} {glue₂ : E₂ →L[ℝ] E} {glueF₂ : F₂ →L[ℝ] F}
  {l₁ : E₁ →L[ℝ] ι₁ → V} {m₁ : (ι₁ → W) →L[ℝ] ι₁ → V} {l₂ : E₂ →L[ℝ] ι₂ → V}
  {m₂ : (ι₂ → W) →L[ℝ] ι₂ → V} {m : (ι₁ ⊕ ι₂ → W) →L[ℝ] ι₁ ⊕ ι₂ → V} {ε c : ℝ}

omit [CompleteSpace W] in
/-- Functions on a sum are pairs of functions, with the same norm. -/
theorem norm_sumPiEquivProdPi (w : ι₁ ⊕ ι₂ → W) :
    ‖ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι₁ ι₂ (fun _ => W) w‖ = ‖w‖ := by
  refine le_antisymm (norm_prod_le_iff.2 ⟨?_, ?_⟩) ?_
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun a => norm_le_pi_norm w (.inl a)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun a => norm_le_pi_norm w (.inr a)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (Sum.rec (fun a => ?_) fun a => ?_)
    · exact (norm_le_pi_norm (fun a => w (.inl a)) a).trans (norm_fst_le (
        ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι₁ ι₂ (fun _ => W) w))
    · exact (norm_le_pi_norm (fun a => w (.inr a)) a).trans (norm_snd_le (
        ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι₁ ι₂ (fun _ => W) w))

/-- An operator in two pieces with conditions, which are indexed by a sum. -/
private theorem exists_equiv_border_of_sum
    (h₁ : IsPiece D D₁ cut₁ cutF₁ glue₁ glueF₁ ε) (h₂ : IsPiece D D₂ cut₂ cutF₂ glue₂ glueF₂ ε)
    (hsum : ∀ u, glue₁ (cut₁ u) + glue₂ (cut₂ u) = u)
    (hsumF : ∀ w, glueF₁ (cutF₁ w) + glueF₂ (cutF₂ w) = w)
    (h₁₁ : ∀ x, l₁ (cut₁ (glue₁ x)) = l₁ x) (h₂₁ : ∀ x, l₂ (cut₂ (glue₁ x)) = 0)
    (h₁₂ : ∀ x, l₁ (cut₁ (glue₂ x)) = 0) (h₂₂ : ∀ x, l₂ (cut₂ (glue₂ x)) = l₂ x)
    (hm₁ : ∀ w a, m w (.inl a) = m₁ (fun b => w (.inl b)) a)
    (hm₂ : ∀ w a, m w (.inr a) = m₂ (fun b => w (.inr b)) a)
    {T₁ : (E₁ × (ι₁ → W)) ≃L[ℝ] (F₁ × (ι₁ → V))} {T₂ : (E₂ × (ι₂ → W)) ≃L[ℝ] (F₂ × (ι₂ → V))}
    (hT₁ : (T₁ : (E₁ × (ι₁ → W)) →L[ℝ] (F₁ × (ι₁ → V))) = border D₁ l₁ m₁)
    (hT₂ : (T₂ : (E₂ × (ι₂ → W)) →L[ℝ] (F₂ × (ι₂ → V))) = border D₂ l₂ m₂) (hε : 0 ≤ ε)
    (hc0 : 0 ≤ c) (hc₁ : ∀ w, ‖T₁.symm w‖ ≤ c * ‖w‖) (hc₂ : ∀ w, ‖T₂.symm w‖ ≤ c * ‖w‖)
    (hsmall : 8 * (c * ε) ≤ 1) :
    ∃ (l : E →L[ℝ] ι₁ ⊕ ι₂ → V) (T : (E × (ι₁ ⊕ ι₂ → W)) ≃L[ℝ] (F × (ι₁ ⊕ ι₂ → V))),
      (∀ x, (∀ a, l x (.inl a) = l₁ (cut₁ x) a) ∧ ∀ a, l x (.inr a) = l₂ (cut₂ x) a) ∧
      border D l m = T ∧ (∀ w, ‖T.symm w‖ ≤ 8 * c * ‖w‖) ∧ ∀ y, ‖T.symm (0, y) -
        (glue₁ (T₁.symm (0, fun a => y (.inl a))).1 + glue₂ (T₂.symm (0, fun a => y (.inr a))).1,
          Sum.elim (T₁.symm (0, fun a => y (.inl a))).2 (T₂.symm (0, fun a => y (.inr a))).2)‖ ≤
            16 * c ^ 2 * ε * ‖y‖ := by
  obtain ⟨T, hT, hTc, hTz⟩ := exists_equiv_border_of_pieces h₁ h₂ hsum hsumF h₁₁ h₂₁ h₁₂ h₂₂ hT₁ hT₂
    hε hc0 hc₁ hc₂ hsmall
  set eW := ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι₁ ι₂ (fun _ => W)
  set eV := ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι₁ ι₂ (fun _ => V)
  have heW : ∀ z : E × (ι₁ → W) × (ι₂ → W), ‖(z.1, eW.symm z.2)‖ = ‖z‖ := fun z => by
    rw [Prod.norm_mk, ← norm_sumPiEquivProdPi (eW.symm z.2), eW.apply_symm_apply, ← Prod.norm_def z]
  refine ⟨eV.symm.toContinuousLinearMap ∘L ((l₁ ∘L cut₁).prod (l₂ ∘L cut₂)),
    ((ContinuousLinearEquiv.refl ℝ E).prodCongr eW).trans
      (T.trans ((ContinuousLinearEquiv.refl ℝ F).prodCongr eV.symm)),
    fun x => ⟨fun a => rfl, fun a => rfl⟩, ContinuousLinearMap.ext fun z => ?_, fun w => ?_,
    fun y => ?_⟩
  · have h3 : T (z.1, eW z.2) = border D ((l₁ ∘L cut₁).prod (l₂ ∘L cut₂)) (m₁.prodMap m₂)
        (z.1, eW z.2) := DFunLike.congr_fun hT _
    refine Prod.ext (congrArg Prod.fst h3).symm ?_
    show eV.symm (l₁ (cut₁ z.1), l₂ (cut₂ z.1)) + m z.2 = eV.symm (T (z.1, eW z.2)).2
    rw [h3]
    refine funext (Sum.rec (fun a => ?_) fun a => ?_)
    · exact congrArg (l₁ (cut₁ z.1) a + ·) (hm₁ z.2 a)
    · exact congrArg (l₂ (cut₂ z.1) a + ·) (hm₂ z.2 a)
  · have h3 := hTc (w.1, eV w.2)
    rw [Prod.norm_mk w.1, norm_sumPiEquivProdPi, ← Prod.norm_def w] at h3
    exact (heW _).trans_le h3
  · have h3 := hTz (eV y)
    rw [norm_sumPiEquivProdPi, ← heW, Prod.fst_sub, Prod.snd_sub, map_sub, ← Prod.mk_sub_mk] at h3
    exact h3

omit [CompleteSpace E] [CompleteSpace W] [NormedSpace ℝ W] in
/-- A solution which is nearly glued, cut off again. -/
private theorem exists_cut_sub_mem {ι : Type*} [Fintype ι] {f : ι₁ → ι} (N : Submodule ℝ E₁)
    {x g : E × (ι → W)} {z : E₁ × (ι₁ → W)} {r r' : ℝ} (h : ‖x - g‖ ≤ r)
    (hcut : ∀ x, ‖cut₁ x‖ ≤ 2 * ‖x‖) (hg : cut₁ g.1 - z.1 ∈ N) (hf : ∀ a, g.2 (f a) = z.2 a)
    (hr : 2 * r ≤ r') : ∃ y, ‖y‖ ≤ r' ∧ cut₁ x.1 - z.1 - y ∈ N ∧
      ‖(fun a => x.2 (f a)) - z.2‖ ≤ r' := by
  have h0 := (norm_nonneg _).trans h
  refine ⟨cut₁ (x - g).1, (hcut _).trans (by linarith [norm_fst_le (x - g)]), ?_, ?_⟩
  · convert hg using 1
    rw [Prod.fst_sub, map_sub]
    abel
  · refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun a => ?_
    rw [Pi.sub_apply, ← hf]
    exact (norm_le_pi_norm (x - g).2 (f a)).trans ((norm_snd_le _).trans (by linarith))

end Index

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] [MeasurableSpace L]
  [BorelSpace L] [BoundarylessManifold I L] [SigmaCompactSpace L] [T2Space L]
  {e' : Fin 4 → (x : L) → TangentSpace I x} {he' : IsLocalFrameOn I E ∞ e' univ}
  {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I ∞ R] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I R] [SigmaCompactSpace R] [T2Space R]
  {e'' : Fin 4 → (x : R) → TangentSpace I x} {he'' : IsLocalFrameOn I E ∞ e'' univ}
  {G : Type*} [Group G] [MulAction G M] [MulAction G L] [MulAction G R] [Fintype G] {q : G → ℍ[ℝ]}
  {i : OpenPartialHomeomorph L M} {k : OpenPartialHomeomorph R M} {s : L → ℝ} {s' : R → ℝ}
  {σ : M → ℝ} {T : ℝ} {P : Perturbation (I := I) e q} {P₁ : Perturbation (I := I) e' q}
  {P₂ : Perturbation (I := I) e'' q} {A : Fin 4 → M → ℍ[ℝ]} {B₁ : Fin 4 → L → ℍ[ℝ]}
  {B₂ : Fin 4 → R → ℍ[ℝ]} {K₀ K₁ K₂ K c ε δ : ℝ≥0}
  {ι₁ ι₂ κ Φ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ] [NormedAddCommGroup Φ]
  [NormedSpace ℂ Φ] [CompleteSpace Φ] {C : Insertions e G (ι₁ ⊕ ι₂) κ Φ}
  {C₁ : Insertions e' G ι₁ κ Φ} {C₂ : Insertions e'' G ι₂ κ Φ} {ψ₁ : (ι₁ → ℍ[ℝ]) → ι₁ → L}
  {ψ₂ : (ι₂ → ℍ[ℝ]) → ι₂ → R}
  {l₁ : TwistedJets (twistForm q) imaginaryForms he' →L[ℝ] ι₁ → ℍ[ℝ] × Φ}
  {l₂ : TwistedJets (twistForm q) imaginaryForms he'' →L[ℝ] ι₂ → ℍ[ℝ] × Φ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ L]
  [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I L] [SigmaCompactSpace L] [T2Space L]
  [ChartedSpace H L] in
private theorem eventuallyEq_one (hs : Continuous s) (hT : 0 < T) {x : L} (hx : s x < T / 2) :
    (fun x => neckLeft (s x / T - 1)) =ᶠ[𝓝 x] (fun _ => 1) ∧
      (fun x => neckRight (-(s x / T - 1))) =ᶠ[𝓝 x] fun _ => 1 := by
  refine eventually_and.1 ?_
  filter_upwards [(isOpen_lt hs continuous_const).mem_nhds hx] with y hy
  have h1 : s y / T < 1 / 2 := by
    rw [div_lt_iff₀ hT]
    exact lt_of_lt_of_eq hy (by ring)
  exact ⟨neckLeft_eq_one (by linarith), neckRight_eq_one (by linarith)⟩

omit [SigmaCompactSpace M] [T2Space M] [SigmaCompactSpace L] [T2Space L] [Fintype G]
  [CompleteSpace Φ] in
/-- The conditions on a half. -/
theorem IsApproximateInsertion.of_image {ι : Type*} [Fintype ι] {C : Insertions e G ι κ Φ}
    (h : IsApproximateInsertion he' P₁ C₁ B₁ ψ₁ l₁ K c ε δ) (hj : IsFrameIdentification e' e i)
    (hC : C.IsAdmissible P) (hC₁ : C₁.IsAdmissible P₁)
    (hrun : ∀ a k, ∀ y ∈ (C₁.path a k).source, ∀ s, (C₁.path a k).point (s, y) ∈ C₁.region a)
    {f : ι₁ → ι} (hi : C₁.IsImage i f C) (hsub : (⋃ a, C₁.region a) ⊆ i.source)
    (hA : IsConnection I q A) (hAB : ∀ x ∈ ⋃ a, C₁.region a, ∀ l, A l (i x) = B₁ l x)
    {ψ : (ι → ℍ[ℝ]) → ι → M}
    (hψ : ∀ v a, ψ v (f a) = i (ψ₁ (fun b => v (f b)) a)) (a : ι₁) :
    (∀ x ∈ C.region (f a), ∀ m, selfDualCurvature he A m x = 0) ∧
      (∀ v, ‖v‖ ≤ δ → ψ v (f a) ∈ C.domain (f a)) ∧ C.value q A (ψ 0) (f a) = 0 ∧
        ∀ ξ, C.derivPoints q A (ψ 0) ξ (f a) =
          C₁.derivPoints q B₁ (ψ₁ 0) (fun b => ξ (f b)) a := by
  have := FiniteDimensional.complete ℝ E
  have hab := fun x hx => hAB x (mem_iUnion_of_mem a hx)
  have hsa := (subset_iUnion C₁.region a).trans hsub
  have h0 : ψ₁ 0 a ∈ C₁.region a := hC₁.domain_subset a (h.mem_domain (by simp) a)
  refine ⟨fun x hx m => ?_, fun v hv => ?_, ?_, fun ξ => ?_⟩
  · rw [hi.region_eq] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [← selfDualCurvature_eq_of_identification (he := he) (he' := he') hj (hC₁.isOpen_region a)
      hsa (fun l => (hA l).1) hab hy]
    exact h.selfDualCurvature_eq_zero (mem_iUnion_of_mem a hy) m
  · rw [hψ, hi.domain_eq]
    refine mem_image_of_mem i (h.mem_domain (le_trans ?_ hv) a)
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun b => norm_le_pi_norm v (f b)
  · rw [hi.value_eq hC₁.isTransportWeight hrun hab h0 (hψ 0 a)]
    exact congrFun h.value_eq_zero a
  · exact hi.derivPoints_eq hj hC₁.isTransportWeight hC.isTransportWeight hC.contMDiff_place hrun hA
      hab (hC₁.isOpen_region a) hsa h0 (hψ 0 a) ξ

omit [Fintype G] [CompleteSpace Φ] [T2Space L] [T2Space R] in
/-- **The estimates for the conditions** on a manifold in two pieces, which share the regions. -/
private theorem isConditionModel_of_sum {χ₁ : L → ℝ} {χ₂ : R → ℝ} {χ₁' χ₂' : M → ℝ} {δ₀ r t : ℝ}
    {cut₁ : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedJets (twistForm q) imaginaryForms he'}
    {cut₂ : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedJets (twistForm q) imaginaryForms he''}
    {z₁ : (ι₁ → ℍ[ℝ] × Φ) →L[ℝ] TwistedJets (twistForm q) imaginaryForms he' × (ι₁ → ℍ[ℝ])}
    {z₂ : (ι₂ → ℍ[ℝ] × Φ) →L[ℝ] TwistedJets (twistForm q) imaginaryForms he'' × (ι₂ → ℍ[ℝ])}
    {z : (ι₁ ⊕ ι₂ → ℍ[ℝ] × Φ) →L[ℝ]
      TwistedJets (twistForm q) imaginaryForms he × (ι₁ ⊕ ι₂ → ℍ[ℝ])}
    {ψ : (ι₁ ⊕ ι₂ → ℍ[ℝ]) → ι₁ ⊕ ι₂ → M} (ht : 0 ≤ t)
    (hmod₁ : IsConditionModel he' B₁ C₁ ψ₁ z₁ t r) (hmod₂ : IsConditionModel he'' B₂ C₂ ψ₂ z₂ t r)
    (hj₁ : IsTwistedCutoff G e' e i δ₀ χ₁ χ₁') (hj₂ : IsTwistedCutoff G e'' e k δ₀ χ₂ χ₂')
    (ht₁ : IsTwist e' q) (ht₂ : IsTwist e'' q) (hδ₀ : δ₀ ≤ 1) (hcut₁ : CutsJets i χ₁ cut₁)
    (hcut₂ : CutsJets k χ₂ cut₂) (hi : C₁.IsImage i .inl C) (hk : C₂.IsImage k .inr C)
    (hχ₁ : ∀ x ∈ ⋃ a, C₁.region a, χ₁ =ᶠ[𝓝 x] fun _ => 1)
    (hχ₂ : ∀ x ∈ ⋃ a, C₂.region a, χ₂ =ᶠ[𝓝 x] fun _ => 1)
    (hz₁ : ∀ y, ∃ F, ‖F‖ ≤ r / 4 * ‖y‖ ∧
      cut₁ (z y).1 - (z₁ fun a => y (.inl a)).1 - F ∈ vanishingJets he' (⋃ a, C₁.region a) ∧
        ‖(fun a => (z y).2 (.inl a)) - (z₁ fun a => y (.inl a)).2‖ ≤ r / 4 * ‖y‖)
    (hz₂ : ∀ y, ∃ F, ‖F‖ ≤ r / 4 * ‖y‖ ∧
      cut₂ (z y).1 - (z₂ fun a => y (.inr a)).1 - F ∈ vanishingJets he'' (⋃ a, C₂.region a) ∧
        ‖(fun a => (z y).2 (.inr a)) - (z₂ fun a => y (.inr a)).2‖ ≤ r / 4 * ‖y‖)
    (hC : C.IsAdmissible P) (hC₁ : C₁.IsAdmissible P₁) (hC₂ : C₂.IsAdmissible P₂)
    (hrun₁ : ∀ a k, ∀ y ∈ (C₁.path a k).source, ∀ s, (C₁.path a k).point (s, y) ∈ C₁.region a)
    (hrun₂ : ∀ a k, ∀ y ∈ (C₂.path a k).source, ∀ s, (C₂.path a k).point (s, y) ∈ C₂.region a)
    (hA : IsConnection I q A) (hab₁ : ∀ x ∈ ⋃ a, C₁.region a, ∀ l, A l (i x) = B₁ l x)
    (hab₂ : ∀ x ∈ ⋃ a, C₂.region a, ∀ l, A l (k x) = B₂ l x)
    (hd₁ : ∀ v, ‖v‖ ≤ r → ∀ a, ψ₁ v a ∈ C₁.domain a)
    (hd₂ : ∀ v, ‖v‖ ≤ r → ∀ a, ψ₂ v a ∈ C₂.domain a)
    (hψ₁ : ∀ v a, ψ v (.inl a) = i (ψ₁ (fun b => v (.inl b)) a))
    (hψ₂ : ∀ v a, ψ v (.inr a) = k (ψ₂ (fun b => v (.inr b)) a)) :
    IsConditionModel he A C ψ z t (r / 4) where
  norm_value_sub_le g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg ht g9.le)).2 (Sum.rec
      (hmod₁.norm_value_apply_le hj₁ ht₁ hδ₀ hcut₁ hi hχ₁ hz₁ hC₁ hrun₁ hC hab₁ hd₁ hψ₁ g1 g2 g3 g4
        g5 g6 g7 g8 g9 g10 g11 g12 g13)
      (hmod₂.norm_value_apply_le hj₂ ht₂ hδ₀ hcut₂ hk hχ₂ hz₂ hC₂ hrun₂ hC hab₂ hd₂ hψ₂ g1 g2 g3 g4
        g5 g6 g7 g8 g9 g10 g11 g12 g13))
  norm_deriv_sub_le g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg ht g6.le)).2 (Sum.rec
      (hmod₁.norm_deriv_apply_le hj₁ ht₁ hδ₀ hcut₁ hi hχ₁ hz₁ hC₁ hrun₁ hC hab₁ hd₁ hψ₁ hA g1 g2 g3
        g4 g5 g6 g7 g8 g9 g10)
      (hmod₂.norm_deriv_apply_le hj₂ ht₂ hδ₀ hcut₂ hk hχ₂ hz₂ hC₂ hrun₂ hC hab₂ hd₂ hψ₂ hA g1 g2 g3
        g4 g5 g6 g7 g8 g9 g10))

/-- **Approximate solutions with insertions on a long neck**, from those on both halves. -/
theorem IsLongNeck.exists_isApproximateInsertion (h : IsLongNeck G e' e'' e i k s s' σ T) {D : ℝ}
    (hD : ∀ t, |deriv neckLeft t| ≤ D ∧ |deriv neckRight t| ≤ D)
    (hP : P.IsLocalOver fun y => max (-T) (min T (σ y)))
    (hP₁ : P₁.IsLocalOver fun x => max 0 (s x)) (hP₂ : P₂.IsLocalOver fun x => max 0 (s' x))
    (h₁ : P₁.IsCarriedBy P (fun x => max 0 (s x)) i)
    (h₂ : P₂.IsCarriedBy P (fun x => max 0 (s' x)) k) (hPK : P.majorant.bound ≤ 4 * K)
    (ht : IsTwist e q) (ht₁ : IsTwist e' q) (ht₂ : IsTwist e'' q) (hK₀ : IsEmbedded he q K₀)
    (hK₁ : IsEmbedded he' q K₁) (hK₂ : IsEmbedded he'' q K₂)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (hd₁ : DenseRange (smoothJet (twistForm q) imaginaryForms he'))
    (hd₂ : DenseRange (smoothJet (twistForm q) imaginaryForms he'')) (hA : IsConnection I q A)
    (hC : C.IsAdmissible P) (hC₁ : C₁.IsAdmissible P₁) (hC₂ : C₂.IsAdmissible P₂)
    (hrun₁ : ∀ a k, ∀ y ∈ (C₁.path a k).source, ∀ s, (C₁.path a k).point (s, y) ∈ C₁.region a)
    (hrun₂ : ∀ a k, ∀ y ∈ (C₂.path a k).source, ∀ s, (C₂.path a k).point (s, y) ∈ C₂.region a)
    (hi : C₁.IsImage i .inl C) (hk : C₂.IsImage k .inr C)
    (hs₁ : ∀ x ∈ ⋃ a, C₁.region a, s x < T / 2) (hs₂ : ∀ x ∈ ⋃ a, C₂.region a, s' x < T / 2)
    (hB₁ : IsApproximateInsertion he' P₁ C₁ B₁ ψ₁ l₁ K c ε δ)
    (hB₂ : IsApproximateInsertion he'' P₂ C₂ B₂ ψ₂ l₂ K c ε δ)
    (hAB₁ : ∀ x, s x < 3 / 2 * T → ∀ l, A l (i x) = B₁ l x)
    (hAB₂ : ∀ x, s' x < 3 / 2 * T → ∀ l, A l (k x) = B₂ l x)
    {ψ : (ι₁ ⊕ ι₂ → ℍ[ℝ]) → ι₁ ⊕ ι₂ → M}
    (hψ₁ : ∀ v a, ψ v (.inl a) = i (ψ₁ (fun b => v (.inl b)) a))
    (hψ₂ : ∀ v a, ψ v (.inr a) = k (ψ₂ (fun b => v (.inr b)) a))
    (hT : 1 + D + 16 * D * K + 8 * (c * (‖symbolSum‖ * D)) < T)
    (hTδ : 128 * (c ^ 2 * (‖symbolSum‖ * D)) ≤ δ * T) :
    ∃ cut₁ cut₂ l, CutsJets i (fun x => neckLeft (s x / T - 1)) cut₁ ∧
      CutsJets k (fun x => neckRight (-(s' x / T - 1))) cut₂ ∧
      (∀ J, (∀ a, l J (.inl a) = l₁ (cut₁ J) a) ∧ ∀ a, l J (.inr a) = l₂ (cut₂ J) a) ∧
      IsApproximateInsertion he P C A ψ l (4 * K) (8 * c) (ε + ε) (δ / 4) := by
  have := FiniteDimensional.complete ℝ E
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0).1
  have hT1 : 0 ≤ 16 * D * K := by positivity
  have hT2 : 0 ≤ 8 * (c * (‖symbolSum‖ * D)) := by positivity
  have hT0 : 0 < T := by linarith
  have hDT : D ≤ T := by linarith
  have hbound := h.isSliceBound_and_eLpNorm_le (he := he) hD h₁ h₂ hPK hA hB₁.isConnection
    hB₂.isConnection hB₁.isSliceBound hB₂.isSliceBound hB₁.eLpNorm_le hB₂.eLpNorm_le hAB₁ hAB₂
    (by linarith)
  have hm := hbound.1.memLp_deformationPotential hA
  have hm₁ := hB₁.isSliceBound.memLp_deformationPotential hB₁.isConnection
  have hm₂ := hB₂.isSliceBound.memLp_deformationPotential hB₂.isConnection
  have hpieces := h.exists_pieces hT0 hD hP hP₁ hP₂ h₁ h₂ ht hA hm hK₀ hd
    ht₁ hB₁.isConnection hm₁ hK₁ hd₁ ht₂ hB₂.isConnection hm₂ hK₂ hd₂ hAB₁ hAB₂ hDT
  obtain ⟨cut₁, cutF₁, glue₁, glueF₁, cut₂, cutF₂, glue₂, glueF₂, ⟨hp₁, hp₂⟩, ⟨hsum, hsumF⟩,
    ⟨hcut₁, hglue₁⟩, hcut₂, hglue₂⟩ := hpieces
  have h3 := hB₁.exists_equiv
  obtain ⟨D₁, S₁, hD₁, hS₁, hc₁, hmod₁⟩ := h3
  have h4 := hB₂.exists_equiv
  obtain ⟨D₂, S₂, hD₂, hS₂, hc₂, hmod₂⟩ := h4
  rw [← hD₁.eq hd₁ (isLinearization_sliceDeriv ht₁ hB₁.isConnection hm₁ hK₁ hd₁)] at hp₁
  rw [← hD₂.eq hd₂ (isLinearization_sliceDeriv ht₂ hB₂.isConnection hm₂ hK₂ hd₂)] at hp₂
  have hj₁ := h.isTwistedCutoff_left hT0 hD
  have hj₂ := h.isTwistedCutoff_right hT0 hD
  have hχ₁ := fun x hx => (eventuallyEq_one h.time_left.contMDiff.continuous hT0 (hs₁ x hx)).1
  have hχ₂ := fun x hx => (eventuallyEq_one h.time_right.contMDiff.continuous hT0 (hs₂ x hx)).2
  have hsq := fun y => neckLeft_mul_self_add (σ y / T)
  have h₁₁ := cut_glue_jet_eq hj₁ hcut₁ hglue₁ hχ₁
  have h₂₂ := cut_glue_jet_eq hj₂ hcut₂ hglue₂ hχ₂
  have h₁₂ := cut_glue_jet_eq_zero hj₁ hsq hcut₁ hglue₂ hχ₁
  have h₂₁ := cut_glue_jet_eq_zero hj₂ (fun y => (add_comm _ _).trans (hsq y)) hcut₂ hglue₁ hχ₂
  have hab₁ := fun x hx => hAB₁ x (lt_trans (hs₁ x hx) (by linarith))
  have hab₂ := fun x hx => hAB₂ x (lt_trans (hs₂ x hx) (by linarith))
  have hside₁ := hB₁.of_image (he := he) h.left.identification hC hC₁ hrun₁ hi (fun x hx => by
    rw [h.left.source_eq]
    exact lt_trans (hs₁ x hx) (by linarith)) hA hab₁ hψ₁
  have hside₂ := hB₂.of_image (he := he) h.right.identification hC hC₂ hrun₂ hk (fun x hx => by
    rw [h.right.source_eq]
    exact lt_trans (hs₂ x hx) (by linarith)) hA hab₂ hψ₂
  have hglued := exists_equiv_border_of_sum (m := C.derivPoints q A (ψ 0)) hp₁ hp₂ hsum hsumF
    (fun x => sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hB₁.eq_zero (h₁₁ x))))
    (fun x => hB₂.eq_zero (h₂₁ x)) (fun x => hB₁.eq_zero (h₁₂ x))
    (fun x => sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hB₂.eq_zero (h₂₂ x))))
    (fun w a => (hside₁ a).2.2.2 w) (fun w a => (hside₂ a).2.2.2 w) hS₁.symm hS₂.symm
    (by positivity) c.coe_nonneg hc₁ hc₂ (by
      rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, div_le_one hT0]
      linarith)
  obtain ⟨l, S, hl, hS, hSc, hSz⟩ := hglued
  refine ⟨cut₁, cut₂, l, hcut₁, hcut₂, hl, hA, hbound.1, hbound.2, fun {x} hx => ?_,
    fun {v} hv => ?_, funext (Sum.rec (fun a => (hside₁ a).2.2.1) fun a => (hside₂ a).2.2.1),
    fun {J} hJ => ?_, sliceDeriv P ht hA hm hK₀ hd 0, S,
    isLinearization_sliceDeriv ht hA hm hK₀ hd, hS, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hx
    exact Sum.rec (motive := fun a => x ∈ C.region a → ∀ m, selfDualCurvature he A m x = 0)
      (fun a => (hside₁ a).1 x) (fun a => (hside₂ a).1 x) a ha
  · have hv' : ‖v‖ ≤ δ := hv.trans (by push_cast; linarith [δ.coe_nonneg])
    exact Sum.rec (fun a => (hside₁ a).2.1 v hv') fun a => (hside₂ a).2.1 v hv'
  · refine funext (Sum.rec (fun a => ?_) fun a => ?_)
    · rw [(hl J).1, hB₁.eq_zero (hcut₁.mem_vanishingJets h.left.identification hχ₁
        (hj₁.subset_source hχ₁) hi.mapsTo hJ)]
      rfl
    · rw [(hl J).2, hB₂.eq_zero (hcut₂.mem_vanishingJets h.right.identification hχ₂
        (hj₂.subset_source hχ₂) hk.mapsTo hJ)]
      rfl
  · exact_mod_cast hSc
  · have hδ4 : ((δ / 4 : ℝ≥0) : ℝ) = δ / 4 := by push_cast; rfl
    have hD2 : D / T ≤ 1 := (div_le_one hT0).2 hDT
    have hr : ∀ t : ℝ, 0 ≤ t → 2 * (16 * c ^ 2 * (‖symbolSum‖ * (D / T)) * t) ≤ δ / 4 * t :=
      fun t ht => by
        have h5 : 32 * (c ^ 2 * (‖symbolSum‖ * D)) / T ≤ δ / 4 := by
          rw [div_le_iff₀ hT0]
          linarith
        calc _ = 32 * (c ^ 2 * (‖symbolSum‖ * D)) / T * t := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h5 ht
    rw [hδ4]
    have hz₁ := fun y => exists_cut_sub_mem (f := .inl) (vanishingJets he' (⋃ a, C₁.region a))
      (hSz y) (hcut₁.norm_le_two hj₁ ht₁ hD2) (by
        rw [map_add, add_sub_right_comm]
        exact add_mem (h₁₁ _) (h₁₂ _)) (fun _ => rfl) (hr _ (norm_nonneg y))
    have hz₂ := fun y => exists_cut_sub_mem (f := .inr) (vanishingJets he'' (⋃ a, C₂.region a))
      (hSz y) (hcut₂.norm_le_two hj₂ ht₂ hD2) (by
        rw [map_add, add_sub_assoc]
        exact add_mem (h₂₁ _) (h₂₂ _)) (fun _ => rfl) (hr _ (norm_nonneg y))
    exact isConditionModel_of_sum (by norm_num) hmod₁ hmod₂ hj₁ hj₂ ht₁ ht₂ hD2 hcut₁ hcut₂ hi hk
      hχ₁ hχ₂ hz₁ hz₂ hC hC₁ hC₂ hrun₁ hrun₂ hA hab₁ hab₂ (fun v hv => hB₁.mem_domain hv)
      (fun v hv => hB₂.mem_domain hv) hψ₁ hψ₂

end FurtherProofs.PropertyP
