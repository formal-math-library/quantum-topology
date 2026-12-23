/-
Operators over a manifold whose form on the ends is known.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndFredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.TestOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.AttachedTerms

/-!
# Operators with given limits at the ends

On the ends of a manifold an operator of Dirac type has the form `d/dt + D k` with operators `D k`
on the sections over the slices.  It belongs to the operators whose limits at the ends are given by
the parts of order zero of the `D k`.

## Main result

* `FurtherProofs.InstantonKnot.IsEndSystem.diracOperator_mem_endClass`: the limits.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

section Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {f g : Lp V 2 T.cylinder.volume} {s : ℝ → SmoothSection F}

/-- A square integrable section with smooth slices as a function of the time. -/
private theorem eq_of_slices (hf : ∀ᵐ p ∂T.cylinder.volume, f p = s p.1 p.2)
    (hg : F.sliceEquiv g =ᵐ[volume] fun t => (s t : Completion (SmoothSection F))) : f = g := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  refine sub_eq_zero.1 (((MetricBundle.denseRange_jetValue F.cylinder).comp
    MetricBundle.denseRange_smoothJet F.cylinder.jetValue.continuous).eq_zero_of_inner_right ℝ
      fun w => ?_)
  have hw := MetricBundle.isJet_smoothJet w
  set q := F.cylinder.jetValue (F.cylinder.smoothJet w)
  have hq : q =ᵐ[T.cylinder.volume] w.1 := hw.fst_ae_eq
  have h1 : Integrable (fun p => ⟪q p, f p⟫) (Measure.prod volume T.volume) :=
    T.volume_cylinder ▸ L2.integrable_inner q f
  have h2 : ∀ᵐ p ∂Measure.prod volume T.volume, ⟪q p, f p⟫ = ⟪w.1 p, s p.1 p.2⟫ := by
    rw [← T.volume_cylinder]
    filter_upwards [hq, hf] with p h3 h4
    rw [h3, h4]
  show ⟪q, f - g⟫ = 0
  rw [inner_sub_right, sub_eq_zero, ← F.sliceEquiv.inner_map_map q g, L2.inner_def, L2.inner_def]
  refine (congrArg (fun μ => ∫ p, ⟪q p, f p⟫ ∂μ) T.volume_cylinder).trans
    ((integral_prod _ h1).trans (integral_congr_ae ?_))
  filter_upwards [Measure.ae_ae_of_ae_prod h2, hg, hw.isSmooth.coeFn_sliceEquiv hq] with t h3 h4 h5
  rw [h4, h5, Completion.inner_coe, SmoothSection.inner_def]
  exact integral_congr_ae h3

end Slices

namespace IsEndSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [T2Space M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {κ : Type*}
  {τ : M → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ)

section Pull

variable {Y : Type*} [NormedAddCommGroup Y] {k : κ} {R : ℝ} {u : M → Y}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] in
include h in
private theorem pull_eq_zero {p : ℝ × (Φ k).Slice} (hp : (Φ k).sign * p.1 ≤ R)
    (hu : p ∈ (Φ k).map.source → τ ((Φ k).map p) ≤ R → u ((Φ k).map p) = 0) :
    (Φ k).pull u p = 0 := by
  by_cases h1 : p ∈ (Φ k).map.source
  · exact (MetricFrame.End.pull_apply _ h1).trans (hu h1 ((h.apply_map k p h1).trans_le hp))
  · exact indicator_of_notMem h1 _

variable [NormedSpace ℝ Y]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] in
/-- Late functions are only translated if they are cut off. -/
private theorem neckLeft_smul_right (a : Ioi (0 : ℝ)) (hR : 3 * a + 3 ≤ R) {p : ℝ × (Φ k).Slice}
    (hu : translate (Φ k).Slice ((Φ k).sign * (2 * a + 3)) p ∈ (Φ k).map.source →
      τ ((Φ k).map (translate (Φ k).Slice ((Φ k).sign * (2 * a + 3)) p)) ≤ R →
        u ((Φ k).map (translate (Φ k).Slice ((Φ k).sign * (2 * a + 3)) p)) = 0) :
    neckLeft (-(Φ k).sign * p.1 / a - 1) • u ((h.neck k a.2).right p) =
      (Φ k).pull u (translate (Φ k).Slice ((Φ k).sign * (2 * a + 3)) p) := by
  have ha : 0 < (a : ℝ) := a.2
  have h1 : (Φ k).sign * (translate (Φ k).Slice ((Φ k).sign * (2 * a + 3)) p).1 =
      (Φ k).sign * p.1 + (2 * a + 3) := by
    show (Φ k).sign * (p.1 + (Φ k).sign * (2 * a + 3)) = _
    rw [mul_add, ← mul_assoc, (Φ k).sign_mul_self, one_mul]
  rcases le_or_gt ((Φ k).sign * p.1 + (2 * a + 3)) 0 with hp | hp
  · have h3 : 1 / 2 ≤ -(Φ k).sign * p.1 / a - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ ha]
      linarith
    rw [neckLeft_eq_zero h3, zero_smul]
    exact (indicator_of_notMem (fun h3 => (((Φ k).mem_source_map _).1 h3).not_ge (h1.trans_le hp))
      _).symm
  · have h2 := ((Φ k).mem_source_map _).2 (hp.trans_eq h1.symm)
    rw [MetricFrame.End.pull_apply _ h2]
    show _ • u ((Φ k).map (translate (Φ k).Slice ((Φ k).sign * (2 * a + 3)) p)) = _
    rcases le_or_gt ((Φ k).sign * p.1 + (2 * a + 3)) R with hpR | hpR
    · rw [hu h2 ((h.apply_map k _ h2).trans_le (h1.trans_le hpR)), smul_zero]
    · have h3 : -(Φ k).sign * p.1 / a - 1 ≤ -1 / 2 := by
        rw [sub_le_iff_le_add, div_le_iff₀ ha]
        linarith
      rw [neckLeft_eq_one h3, one_smul]

end Pull

section Label

variable {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {k : κ} {R : ℝ} {F₁ : MetricBundle (Φ k).frame S} {ρ : V' ≃ₗᵢ[ℝ] S} {σ : W ≃ₗᵢ[ℝ] S}
  {β : Completion (SmoothSection F₁) →L[ℝ] Completion (SmoothSection F₁)}
  {Z : SmoothSection F₁ → SmoothSection F₁} {f : Lp V' 2 T.volume} {g : Lp W 2 T.volume}
  {u : M → V'}

set_option maxSynthPendingDepth 3

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ V'] in
/-- On late smooth sections the slice term is the given part of order zero. -/
private theorem sliceTerm_cutLp (a : Ioi (0 : ℝ)) (hR : 3 * a + 3 ≤ R) (hf : f =ᵐ[T.volume] u)
    (hu : ∀ x, τ x ≤ R → u x = 0) (hv : F₁.cylinder.IsSmooth fun p => ρ ((Φ k).pull u p))
    (hg : ∀ᵐ x ∂T.volume, τ x ≤ R → g x = 0)
    (hgZ : ∀ᵐ p ∂(Φ k).frame.cylinder.volume, R < (Φ k).sign * p.1 →
      σ ((Φ k).pull g p) = Z (hv.path p.1) p.2) (hZ : Z 0 = 0)
    (hβ : ∀ v : SmoothSection F₁, β v = (Z v : SmoothSection F₁)) :
    (σ : W →L[ℝ] S).compLpL 2 _ ((h.neck k a.2).swap.isSharedCutoff.cutLp W g) =
      F₁.sliceTerm (.const ℝ β) ((ρ : V' →L[ℝ] S).compLpL 2 _
        ((h.neck k a.2).swap.isSharedCutoff.cutLp V' f)) := by
  let j := translate (Φ k).Slice ((Φ k).sign * (2 * a + 3))
  have hj := (Φ k).frame.isIdentification_translate ((Φ k).sign * (2 * a + 3))
  have hχ := (h.neck k a.2).swap.isSharedCutoff
  have h1 : F₁.cylinder.IsSmooth fun p => ρ ((Φ k).pull u (j p)) := MetricBundle.isSmooth_iff.2
    fun p => ((F₁.isIdentification_translate ((Φ k).sign * (2 * a + 3))).isSmoothAt_comp_iff
      (mem_univ p)).2 (hv.isSmoothAt _)
  refine eq_of_slices (s := fun t => Z (h1.path t)) ?_ ?_
  · filter_upwards [(σ : W →L[ℝ] S).coeFn_compLpL (p := 2) (hχ.cutLp W g), hχ.coeFn_cutLp g,
      hj.ae_comp ((Φ k).isIdentification.ae_comp hg), hj.ae_comp hgZ] with p h3 h4 h5 h6
    refine h3.trans ((congrArg σ (h4.trans (h.neckLeft_smul_right a hR (u := g)
      (h5 (mem_univ p))))).trans ?_)
    rcases lt_or_ge R ((Φ k).sign * (j p).1) with hp | hp
    · exact h6 (mem_univ p) hp
    · have h8 : h1.path p.1 = 0 := DFunLike.ext _ _ fun y =>
        (congrArg ρ (h.pull_eq_zero (p := j (p.1, y)) hp fun _ => hu _)).trans (map_zero ρ)
      rw [h.pull_eq_zero hp (h5 (mem_univ p)), h8, hZ, map_zero]
      rfl
  · have h2 : (ρ : V' →L[ℝ] S).compLpL 2 _ (hχ.cutLp V' f) =ᵐ[(Φ k).frame.cylinder.volume]
        fun p => ρ ((Φ k).pull u (j p)) := by
      filter_upwards [(ρ : V' →L[ℝ] S).coeFn_compLpL (p := 2) (hχ.cutLp V' f), hχ.coeFn_cutLp f,
        hj.ae_comp ((Φ k).isIdentification.ae_comp hf)] with p h3 h4 h5
      refine h3.trans (congrArg ρ (h4.trans ((h.neckLeft_smul_right a hR (u := f)
        fun h6 h7 => (h5 (mem_univ p) h6).trans (hu _ h7)).trans ?_)))
      by_cases h6 : j p ∈ (Φ k).map.source
      · exact (MetricFrame.End.pull_apply _ h6).trans
          ((h5 (mem_univ p) h6).trans (MetricFrame.End.pull_apply _ h6).symm)
      · exact (indicator_of_notMem h6 _).trans (indicator_of_notMem h6 _).symm
    filter_upwards [MetricBundle.coeFn_sliceEquiv_sliceTerm (.const ℝ β)
      ((ρ : V' →L[ℝ] S).compLpL 2 _ (hχ.cutLp V' f)), h1.coeFn_sliceEquiv h2] with t h3 h4
    rw [h3, h4]
    exact hβ _

omit [T2Space M] in
/-- A late function is the sum of its parts on the ends. -/
private theorem sum_cutLp_cutLp [Fintype κ] (a : Ioi (0 : ℝ)) (hR : 3 * a + 3 ≤ R)
    (hg : ∀ᵐ x ∂T.volume, τ x ≤ R → g x = 0) :
    ∑ k, (h.neck k a.2).swap.isSharedCutoff.symm.cutLp W
      ((h.neck k a.2).swap.isSharedCutoff.cutLp W g) = g := by
  have ha : 0 < (a : ℝ) := a.2
  refine Lp.ext ?_
  filter_upwards [hg, Lp.coeFn_finsetSum Finset.univ fun k =>
    (h.neck k a.2).swap.isSharedCutoff.symm.cutLp W
      ((h.neck k a.2).swap.isSharedCutoff.cutLp W g), ae_all_iff.2 fun k =>
        (h.neck k a.2).swap.isSharedCutoff.coeFn_cutLp_symm_cutLp g] with x h1 h2 h3
  rw [h2, Finset.sum_apply]
  simp only [h3]
  rcases le_or_gt (τ x) R with hx | hx
  · simp only [h1 hx, smul_zero, Finset.sum_const_zero]
  obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (x := x) (by linarith)
  rw [h.apply_map k p hp] at hx
  rw [Finset.sum_eq_single k (fun j _ hjk => ?_) fun hk => absurd (Finset.mem_univ k) hk]
  · have h4 : (h.neck k a.2).swap.time ((Φ k).map p) / a ≤ -1 / 2 := by
      show -(lateTimeOn τ Φ {k} ((Φ k).map p) - a) / a ≤ _
      rw [h.lateTimeOn_map (mem_singleton k) hp, lateTime_of_ge (by linarith), div_le_iff₀ ha]
      linarith
    rw [neckLeft_eq_one h4, one_pow, one_smul]
  · have h4 : 1 / 2 ≤ (h.neck j a.2).swap.time ((Φ k).map p) / a := by
      show _ ≤ -(lateTimeOn τ Φ {j} ((Φ k).map p) - a) / a
      have h5 : lateTimeOn τ Φ {j} ((Φ k).map p) ≤ 0 := not_lt.1 fun h6 => by
        obtain ⟨_, rfl, q, hq, e⟩ := h.lateTimeOn_pos_iff.1 h6
        exact disjoint_left.1 (h.disjoint hjk) (e ▸ (Φ _).map.map_source
          (((Φ _).mem_source_map q).2 (by linarith))) ((Φ k).map.map_source hp)
      rw [le_div_iff₀ ha]
      linarith
    rw [neckLeft_eq_zero h4, zero_pow two_ne_zero, zero_smul]

end Label

section Main

variable {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {G : MetricBundle T V'} {F' : ∀ k, MetricBundle (Φ k).frame.cylinder V'}
  (hF' : ∀ k c, (F' k).IsIdentification (F' k) (translate (Φ k).Slice c))
  (hG : ∀ k, (F' k).IsIdentification G (Φ k).map) {F : ∀ k, MetricBundle (Φ k).frame S}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {R : ℝ} {ρ : V' ≃ₗᵢ[ℝ] S} {σ : W ≃ₗᵢ[ℝ] S}
  {β : ∀ k, Completion (SmoothSection (F k)) →L[ℝ] Completion (SmoothSection (F k))}
  {D D₀ : ∀ k, Module.End ℝ (SmoothSection (F k))} {B : Lp V' 2 T.volume →L[ℝ] Lp W 2 T.volume}

set_option maxSynthPendingDepth 3

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] in
include h in
/-- An operator which commutes with late functions of the time takes late sections to such. -/
private theorem ae_eq_zero_of_layered {R₁ R₂ : ℝ} (hB : ∀ (ψ : ℝ → ℝ)
    (hψ : IsBoundedCutoff T.frame fun x => ψ (τ x)), (∀ t ≤ R₁, ψ t = 0) →
      ∀ f : Lp V' 2 T.volume, B (lpSmul V' hψ f) = lpSmul W hψ (B f)) (hR : R₁ ≤ R₂)
    {f : Lp V' 2 T.volume} {u : M → V'} (hf : f =ᵐ[T.volume] u) (hu : ∀ x, τ x ≤ R₂ + 1 → u x = 0) :
    ∀ᵐ x ∂T.volume, τ x ≤ R₂ → B f x = 0 := by
  have hψ := h.isExhaustion.isBoundedCutoff_one_sub_step R₂
  have h1 : lpSmul V' hψ f = f := by
    refine Lp.ext ?_
    filter_upwards [coeFn_lpSmul hψ f, hf] with x h1 h2
    rw [h1]
    rcases le_or_gt (τ x) (R₂ + 1) with hx | hx
    · rw [h2, hu x hx, smul_zero]
    · rw [stepCutoff_eq_zero hx.le, sub_zero, one_smul]
  have h2 := hB (fun t => 1 - stepCutoff R₂ t) hψ
    (fun t ht => sub_eq_zero.2 (stepCutoff_eq_one (ht.trans hR)).symm) f
  rw [h1] at h2
  rw [h2]
  filter_upwards [coeFn_lpSmul hψ (B f)] with x h3 hx
  rw [h3, stepCutoff_eq_one hx, sub_self, zero_smul]

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ W] in
/-- The part of order zero on the ends. -/
private theorem pull_comp_jetValue (hR : 0 < R) {K : G.jets} {u : M → V'} (hK : G.IsJet K.1 u)
    (hc : HasCompactSupport u) (hu : tsupport u ⊆ {x | R < τ x})
    (hL : IsEndOperator τ Φ D R ρ σ (G.diracOperator γ B))
    (hL₀ : IsEndOperator τ Φ D₀ R ρ σ (G.diracOperator γ 0)) (k : κ)
    (hv : (F k).cylinder.IsSmooth fun p => ρ ((Φ k).pull u p)) :
    ∀ᵐ p ∂(Φ k).frame.cylinder.volume, R < (Φ k).sign * p.1 →
      σ ((Φ k).pull (B (G.jetValue K)) p) = (D k (hv.path p.1) - D₀ k (hv.path p.1)) p.2 := by
  have h1 : ∀ᵐ x ∂T.volume, G.diracOperator γ B K x =
      G.diracOperator γ 0 K x + B (G.jetValue K) x := by
    rw [G.diracOperator_eq_add]
    exact Lp.coeFn_add _ _
  filter_upwards [hL K u hK hc hu k hv, hL₀ K u hK hc hu k hv,
    (Φ k).isIdentification.ae_comp h1] with p h2 h3 h4 hp
  have hp' := ((Φ k).mem_source_map p).2 (hR.trans hp)
  have h5 := h2 hp
  have h6 := h3 hp
  rw [MetricFrame.End.pull_apply _ hp'] at h5 h6 ⊢
  rw [h4 hp', map_add, h6, add_assoc, add_right_inj] at h5
  exact eq_sub_of_add_eq' h5

omit [T2Space M] [FiniteDimensional ℝ W] in
include hG in
/-- On late smooth sections the part of order zero is the sum of the slice terms. -/
private theorem sub_sum_endTerm_apply [Fintype κ] (a : Ioi (0 : ℝ)) {R₂ : ℝ}
    (hR₂ : 3 * a + 3 ≤ R₂) (hRR₂ : R ≤ R₂) (hR : 0 < R)
    (hρ : ∀ k, IsParallel (F' k) (F k).cylinder ρ.toLinearEquiv.toLinearMap)
    (hL : IsEndOperator τ Φ D R ρ σ (G.diracOperator γ B))
    (hL₀ : IsEndOperator τ Φ D₀ R ρ σ (G.diracOperator γ 0))
    (hβ : ∀ k (v : SmoothSection (F k)), β k v = (D k v - D₀ k v : SmoothSection (F k)))
    {K : G.jets} {u : M → V'} (hK : G.IsJet K.1 u) (hc : HasCompactSupport u)
    (hu : ∀ x, τ x ≤ R₂ + 1 → u x = 0) (h0 : ∀ᵐ x ∂T.volume, τ x ≤ R₂ → B (G.jetValue K) x = 0) :
    (B - ∑ k, h.endTerm F (ρ : V' →L[ℝ] S) (σ.symm : S →L[ℝ] W) a k (β k)) (G.jetValue K) = 0 := by
  have hu' : tsupport u ⊆ {x | R < τ x} := by
    refine (closure_minimal (t := {x | R₂ + 1 ≤ τ x}) (fun x hx => ?_)
      (isClosed_le continuous_const h.contMDiff.continuous)).trans fun x hx => ?_
    · exact le_of_lt (not_le.1 fun h1 => hx (hu x h1))
    · exact (by linarith : R < R₂ + 1).trans_le hx
  have h1 (k : κ) : (F k).cylinder.IsSmooth fun p => ρ ((Φ k).pull u p) :=
    (hρ k).isSmooth (MetricFrame.End.isSmooth_pull (hG k) hK.isSmooth (δ := R₂ + 1) (by linarith)
      fun p hp hpR => hu _ ((h.apply_map k p hp).trans_le hpR))
  have h2 (k : κ) : h.endTerm F (ρ : V' →L[ℝ] S) (σ.symm : S →L[ℝ] W) a k (β k) (G.jetValue K) =
      (h.neck k a.2).swap.isSharedCutoff.symm.cutLp W
        ((h.neck k a.2).swap.isSharedCutoff.cutLp W (B (G.jetValue K))) := by
    have h3 := h.sliceTerm_cutLp (σ := σ) (ρ := ρ) a hR₂ hK.fst_ae_eq
      (fun x hx => hu x (by linarith)) (h1 k) h0
        ((pull_comp_jetValue hR hK hc hu' hL hL₀ k (h1 k)).mono fun p hp hpR =>
          hp (hRR₂.trans_lt hpR)) (by rw [map_zero, map_zero, sub_zero]) (hβ k)
    refine congrArg ((h.neck k a.2).swap.isSharedCutoff.symm.cutLp W)
      ((congrArg ((σ.symm : S →L[ℝ] W).compLpL 2 _) h3.symm).trans (Lp.ext ?_))
    filter_upwards [(σ : W →L[ℝ] S).coeFn_compLpL (p := 2)
      ((h.neck k a.2).swap.isSharedCutoff.cutLp W (B (G.jetValue K))),
      (σ.symm : S →L[ℝ] W).coeFn_compLpL (p := 2) ((σ : W →L[ℝ] S).compLpL 2 _
        ((h.neck k a.2).swap.isSharedCutoff.cutLp W (B (G.jetValue K))))] with p h4 h5
    exact h5.trans ((congrArg σ.symm h4).trans (σ.symm_apply_apply _))
  rw [sub_apply, sum_apply, Finset.sum_congr rfl fun k _ => h2 k, h.sum_cutLp_cutLp a hR₂ h0,
    sub_self]

/-- **The operators over a manifold** with the form `d/dt + D` on the ends have the limits at the
ends which are given by `D`. -/
theorem diracOperator_mem_endClass [Fintype κ]
    (hρ : ∀ k, IsParallel (F' k) (F k).cylinder ρ.toLinearEquiv.toLinearMap) (hR : 0 < R)
    (hB : IsLayered τ B) (hL : IsEndOperator τ Φ D R ρ σ (G.diracOperator γ B))
    (hL₀ : IsEndOperator τ Φ D₀ R ρ σ (G.diracOperator γ 0))
    (hβ : ∀ k (v : SmoothSection (F k)), β k v = (D k v - D₀ k v : SmoothSection (F k))) :
    G.diracOperator γ B ∈ endClass atTop (fun k => h.pieces k W (hF' k) (hG k))
      (G.diracOperator γ 0) fun k =>
        (F k).lineOperator (F' k) γ ρ σ.symm (.const ℝ (β k)) := by
  obtain ⟨R₁, hR₁⟩ := hB
  refine h.mem_endClass_of_isCompactOperator hF' hG (Eventually.frequently (.of_forall fun a => ?_))
  refine G.isCompactOperator_of_testSections h.contMDiff h.isCompact_le fun ε hε =>
    ⟨max (max R R₁) (3 * a + 3) + 1, fun w hw => ?_⟩
  have hR₂ : 3 * a + 3 ≤ max (max R R₁) (3 * a + 3) := le_max_right _ _
  have hRR₂ : R ≤ max (max R R₁) (3 * a + 3) := (le_max_left _ _).trans (le_max_left _ _)
  have hw1 : G.IsJet (G.toJet (G.testJet w)).1 w.1 := (MetricBundle.isSecondJet_testJet w).fst
  have h1 : (B - ∑ k, h.endTerm F (ρ : V' →L[ℝ] S) (σ.symm : S →L[ℝ] W) a k (β k))
      (G.jetValue (G.toJet (G.testJet w))) = 0 :=
    h.sub_sum_endTerm_apply hG a hR₂ hRR₂ hR hρ hL hL₀ hβ hw1 w.2.2 hw
      (h.ae_eq_zero_of_layered hR₁ ((le_max_right _ _).trans (le_max_left _ _)) hw1.fst_ae_eq hw)
  rw [h1, norm_zero]
  positivity

end Main

end IsEndSystem

end FurtherProofs.InstantonKnot
