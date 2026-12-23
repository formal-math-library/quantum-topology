/-
Signed counts with insertions along a path which is transverse between two times.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.InsertionPath
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.TransverseIndex

/-!
# Signed counts with insertions between two times

The numbers of solutions with insertions at two times of a path of equations and conditions agree if
the solutions with insertions are transverse and compact modulo gauge transformations between these
times, and regular at the two times.

## Main result

* `FurtherProofs.PropertyP.IsFredholmFamily.insertionCount_eq`: the numbers agree.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Function Module

noncomputable section

namespace FurtherProofs.PropertyP

section Swing

variable {a b : ℝ}

/-- The time which swings between `a` and `b`. -/
private def swing (a b t : ℝ) : ℝ := (a + b) / 2 - (b - a) / 2 * Real.cos (Real.pi * t)

private theorem contDiff_swing {n : WithTop ℕ∞} : ContDiff ℝ n (swing a b) :=
  contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

private theorem swing_zero : swing a b 0 = a := by
  simp [swing]
  ring

private theorem swing_one : swing a b 1 = b := by
  simp [swing]
  ring

private theorem swing_mem (hab : a ≤ b) (t : ℝ) : swing a b t ∈ Icc a b := by
  have h1 := Real.neg_one_le_cos (Real.pi * t)
  have h2 := Real.cos_le_one (Real.pi * t)
  constructor <;> simp only [swing] <;> nlinarith

/-- The time only stops at the ends. -/
private theorem swing_eq_of_fderiv_eq_zero (hab : a < b) {t : ℝ}
    (h : fderiv ℝ (swing a b) t = 0) : swing a b t = a ∨ swing a b t = b := by
  have h1 : HasDerivAt (swing a b) ((b - a) / 2 * (Real.sin (Real.pi * t) * Real.pi)) t := by
    have h2 := ((((hasDerivAt_id t).const_mul Real.pi).cos).const_mul ((b - a) / 2)).const_sub
      ((a + b) / 2)
    refine h2.congr_deriv ?_
    simp
  have h2 : Real.sin (Real.pi * t) = 0 := by
    have h3 := h1.deriv
    rw [← fderiv_apply_one_eq_deriv, h] at h3
    have h4 := sub_pos.2 hab
    have h5 : 0 = (b - a) / 2 * (Real.sin (Real.pi * t) * Real.pi) := h3
    have h6 := Real.pi_pos.ne'
    rcases mul_eq_zero.1 h5.symm with h7 | h7
    · linarith
    · exact (mul_eq_zero.1 h7).resolve_right h6
  rcases Real.sin_eq_zero_iff_cos_eq.1 h2 with h3 | h3
  · left
    rw [swing, h3]
    ring
  · right
    rw [swing, h3]
    ring

end Swing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] {κ : Type*}
  [Fintype κ] {Q : κ → Perturbation (I := I) e q}
  {hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N} {A₀ : Fin 4 → M → ℍ[ℝ]}
  {hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K} {C₁ : ℝ≥0} [ht : Fact (IsTwist e q)] {hC₁ : IsEmbedded he q C₁}
  {hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)}
  {ι κ' Φ : Type*} [Fintype ι] [Fintype κ'] [NormedAddCommGroup Φ]
  {C : Insertions e G ι κ' Φ} {F : ι → κ' → Set M}

omit [Fintype ι] in
/-- Transverse insertions with parameters which give all directions. -/
theorem SolutionSpace.IsTransverse.comp_surjective [NormedSpace ℝ Φ] {Λ T T' : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup T'] [NormedSpace ℝ T'] {P : Λ → Perturbation (I := I) e q}
    {c : κ → Λ → ℝ} {hP : IsPerturbationPath P Q c} {W : Λ → ι → κ' → M → ℝ} {φ : Λ → ι → M → Φ}
    {y : SolutionSpace he P A₀} {a : T →L[ℝ] Λ} {x : ι → M}
    (h : y.IsTransverse hP hN hA₀ hC₁ hd C W φ a x) {b : T' →L[ℝ] T} (hb : Surjective b) :
    y.IsTransverse hP hN hA₀ hC₁ hd C W φ (a ∘L b) x where
  surjective_linearisation z := by
    obtain ⟨⟨t, J⟩, hJ⟩ := h.surjective_linearisation z
    obtain ⟨t', rfl⟩ := hb t
    exact ⟨(t', J), hJ⟩
  exists_eq v := by
    obtain ⟨t, J, w, ξ, h1, h2, h3⟩ := h.exists_eq v
    obtain ⟨t', rfl⟩ := hb t
    exact ⟨t', J, w, ξ, h1, h2, h3⟩

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] ht in
/-- **Convergence of solutions with other parameters.** -/
theorem SolutionSpace.tendsto_of_reindex {Λ T α : Type*} [NormedAddCommGroup Λ]
    [NormedAddCommGroup T] {P : Λ → Perturbation (I := I) e q} {f : T → Λ} {l : Filter α}
    {u : α → SolutionSpace he (P ∘ f) A₀} {z : SolutionSpace he (P ∘ f) A₀}
    (h : Tendsto (fun n => (u n).time) l (𝓝 z.time))
    (h' : Tendsto (fun n => (u n).reindex f) l (𝓝 (z.reindex f))) : Tendsto u l (𝓝 z) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have h1 : Topology.IsInducing fun z : SolutionSpace he P A₀ =>
      (z.time, z.isNear.memLp_two.toLp, z.isNear.memLp_four.toLp) := ⟨rfl⟩
  have h2 : Topology.IsInducing fun z : SolutionSpace he (P ∘ f) A₀ =>
      (z.time, z.isNear.memLp_two.toLp, z.isNear.memLp_four.toLp) := ⟨rfl⟩
  exact h2.tendsto_nhds_iff.2 (h.prodMk_nhds ((continuous_snd.tendsto _).comp
    (h1.tendsto_nhds_iff.1 h')))

variable [NormedSpace ℂ Φ] [FiniteDimensional ℂ Φ] {P : ℝ → Perturbation (I := I) e q}
  {c : κ → ℝ → ℝ} {hP : IsPerturbationPath P Q c} {W : ℝ → ι → κ' → M → ℝ} {φ : ℝ → ι → M → Φ}

/-- **The number of solutions with insertions does not change between two times**, if the solutions
with insertions are transverse and compact modulo gauge transformations between them. -/
theorem IsFredholmFamily.insertionCount_eq
    (h : IsFredholmFamily hP hN hA₀ ht.out hC₁ hd (Fintype.card ι * finrank ℝ Φ))
    (hc : ∀ m, ContDiff ℝ 2 (c m)) (hC : C.IsFamily 2 F W φ) {τ : M → ℝ} (hτ : IsExhaustion e τ)
    {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) {S : ℝ≥0} (hS : IsSobolevPiece I e univ S)
    {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) (hdom : ∀ t, (P t).HasCompactDomain)
    (hCP : ∀ i t, Disjoint (C.region i) (P t).support)
    (hCd : ∀ i, IsOpen (C.domain i) ∧ C.domain i ⊆ C.region i) {a b : ℝ} (hab : a ≤ b)
    (hreg : ∀ (z : SolutionSpace he P A₀) x, z.time ∈ Icc a b → z.Meets C W φ x →
      z.IsTransverse hP hN hA₀ hC₁ hd C W φ (.id ℝ ℝ) x)
    (hcompact : ∀ (z : ℕ → SolutionSpace he P A₀) (x : ℕ → ι → M), (∀ n, (z n).time ∈ Icc a b) →
      (∀ n, (z n).Meets C W φ (x n)) → ∃ (z' : SolutionSpace he P A₀) (x' : ι → M) (ψ : ℕ → ℕ)
        (g : ℕ → nearGauge e q A₀), z'.Meets C W φ x' ∧ StrictMono ψ ∧
          Tendsto (fun n => (g n • z (ψ n), x (ψ n))) atTop (𝓝 (z', x')))
    (hadm : ∀ t, t = a ∨ t = b → (C.vary (W t) (φ t)).IsAdmissible (P t))
    (hend : ∀ (z : SolutionSpace he P A₀) x, z.time = a ∨ z.time = b → z.Meets C W φ x →
      IsRegularInsertion he (P z.time) (C.vary (W z.time) (φ z.time)) z.form x) :
    insertionCount (P a) (C.vary (W a) (φ a)) A₀ ht.out hs =
      insertionCount (P b) (C.vary (W b) (φ b)) A₀ ht.out hs := by
  obtain rfl | hab := hab.eq_or_lt
  · rfl
  have := FiniteDimensional.complexToReal Φ
  set θ := swing a b
  have hθ : ∀ t, θ t ∈ Icc a b := swing_mem hab.le
  have hθ0 : θ 0 = a := swing_zero
  have hθ1 : θ 1 = b := swing_one
  have hC' : C.IsFamily 1 F (W ∘ θ) (φ ∘ θ) :=
    { isOpen_region := hC.isOpen_region
      isWeightFamily := fun i => ((hC.isWeightFamily i).comp contDiff_swing).of_le one_le_two
      contMDiff_place := fun i => ((hC.comp contDiff_swing).contMDiff_place i).of_le (by norm_num)
      point_mem := hC.point_mem }
  have h' := h.comp (f := θ) contDiff_swing
  have hm : ∀ z : InsertionSpace he (P ∘ θ) A₀ hC',
      (z.solution.reindex θ).Meets C W φ z.point := fun z => ⟨z.mem_domain, z.value_eq_zero⟩
  have key := InsertionSpace.insertionCount_eq (hP.comp contDiff_swing) hN hA₀ hC₁ hd (hC := hC') hτ
    hχ hS hs (fun t => hdom _) (fun i t => hCP i _) hCd h'.exists_hasGap h'.exists_isSmoothJet
    (fun z => ⟨h'.isFredholm z, h'.index_eq z⟩) (fun z => ?_) one_pos (fun y hy => ?_)
    (fun t h0 => ?_) fun z hz => ?_
  · simpa only [comp_apply, hθ0, hθ1, swing_zero, swing_one] using key
  · refine (hC.isTransverse_comp_iff hP hN hA₀ hC₁ hd two_ne_zero contDiff_swing).2 ?_
    by_cases h0 : fderiv ℝ θ z.solution.time = 0
    · rw [h0, ContinuousLinearMap.zero_comp]
      exact (h.isRegularInsertion_iff_isTransverse rfl hc hC (fun i => .of_forall (hCP i))
        fun i => (hCd i).2 (z.mem_domain i)).1 (hend _ _ (swing_eq_of_fderiv_eq_zero hab h0) (hm z))
    · refine (hreg _ _ (hθ _) (hm z)).comp_surjective (b := fderiv ℝ θ z.solution.time) fun r => ?_
      have h1 : fderiv ℝ θ z.solution.time 1 ≠ 0 := fun h1 =>
        h0 (ContinuousLinearMap.ext_ring (by rw [h1, zero_apply]))
      refine ⟨r / fderiv ℝ θ z.solution.time 1, ?_⟩
      have h2 := map_smul (fderiv ℝ θ z.solution.time) (r / fderiv ℝ θ z.solution.time 1) 1
      rw [smul_eq_mul, mul_one, smul_eq_mul, div_mul_cancel₀ _ h1] at h2
      exact h2
  · obtain ⟨z', x', ψ, g, hz', hψ, hlim⟩ := hcompact (fun n => (y n).solution.reindex θ)
      (fun n => (y n).point) (fun n => hθ _) fun n => hm _
    obtain ⟨t, -, ψ', hψ', hψt⟩ := isCompact_Icc.tendsto_subseq fun n => hy (ψ n)
    have h1 := Prod.tendsto_iff _ _ |>.1 (hlim.comp hψ'.tendsto_atTop)
    have h2 : θ t = z'.time := tendsto_nhds_unique
      (((contDiff_swing (n := 1)).continuous.tendsto t).comp hψt)
        ((SolutionSpace.continuous_time.tendsto z').comp h1.1)
    let z'' : SolutionSpace he (P ∘ θ) A₀ :=
      ⟨t, z'.form, by rw [comp_apply, h2]; exact z'.isSolution, z'.isNear⟩
    have h3 : z''.reindex θ = z' := SolutionSpace.ext h2 rfl
    have h4 : (z''.reindex θ).Meets C W φ x' := h3 ▸ hz'
    refine ⟨⟨z'', x', h4.1, h4.2⟩, ψ ∘ ψ', g ∘ ψ', hψ.comp hψ',
      InsertionSpace.isInducing.tendsto_nhds_iff.2 (.prodMk_nhds
        (SolutionSpace.tendsto_of_reindex hψt ?_) h1.2)⟩
    rw [h3]
    exact h1.1
  · exact hadm (θ t) (h0.imp (fun h => (congrArg θ h).trans hθ0) fun h => (congrArg θ h).trans hθ1)
  · exact hend (z.solution.reindex θ) z.point (hz.imp (fun h => (congrArg θ h).trans hθ0)
      fun h => (congrArg θ h).trans hθ1) (hm z)

end FurtherProofs.PropertyP
