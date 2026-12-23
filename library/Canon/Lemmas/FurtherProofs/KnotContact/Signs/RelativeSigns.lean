/-
The relative sign of two framings of a linear problem survives when operators are glued in.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StableSigns

/-!
# Relative signs of glued problems

Two framings of the linear problem of a disc may have different equations.  When these read
different points, both framings are compared with one that has the equations of both, by cut-off
solutions.  In general the points of one of them are moved.  So relative signs survive when
operators are glued in, and the sign of a disc changes by the relative sign when its framing does.

## Main results

* `KnotContact.DiscProblem.hasStableSign`: all relative signs are stable.
* `KnotContact.DiscProblem.HasSign.mul_relSign`: the sign for another framing.
-/

open Set Filter Topology SingularInstanton FloerAnalysis.Orientation

noncomputable section

namespace KnotContact.DiscProblem

variable {P : DiscProblem} {k : ℤ} {top : EndOperator} {C : Fin P.arity → EndOperator}
  {r : Fin P.arity → Vec} {m n m' n' : ℕ} {ψ : Fin m → ℂ → Vec} {ψ' : Fin m' → ℂ → Vec}
  {Q : (ℂ → Vec) → Fin n → ℝ} {Q' : (ℂ → Vec) → Fin n' → ℝ}

/-- Local sections that are dual to the equations of a framing and vanish at other points. -/
theorem exists_dual (h : P.Frames ψ Q) {A S : Set ℂ} (hA : A.Finite)
    (hAx : A ⊆ puncturedHalf P.puncture) (hAQ : ∀ ξ ξ' : ℂ → Vec, EqOn ξ ξ' A → Q ξ = Q ξ')
    (hS : S.Finite) (hAS : Disjoint A S) (j : Fin n) :
    ∃ η ∈ P.sections, η ∈ localMaps P.puncture ∧ EqOn η 0 S ∧ Q η = Pi.single j 1 := by
  obtain ⟨⟨u, p⟩, hu, -, hQu⟩ := (existsUnique_solution
    (U0 := discSectionSpace P.puncture P.frame P.radial) (T0 := discTargetSpace P.puncture) h
    (zero_mem _) (Pi.single j 1)).exists
  obtain ⟨χ, hχ, hχ1, hχ0, hχ'⟩ := exists_cutOff hA.isCompact
    (hS.union (finite_range fun i => (P.puncture i : ℂ)))
    (hAS.union_right (disjoint_left.2 fun z hz ⟨i, hi⟩ => (hAx hz).2 i hi.symm))
  obtain ⟨h1, h2⟩ := smul_mem_discSections hu hχ (fun i => hχ0 _ (.inr (mem_range_self i))) hχ'
  exact ⟨_, h2, h1, fun z hz => by simp [(hχ0 z (.inl hz)).eq_of_nhds], (hAQ _ _ fun z hz => by
    simp [(hχ1 z hz).eq_of_nhds]).trans hQu⟩

/-- Framings whose equations read different points have stable relative signs. -/
theorem hasStableSign_of_disjoint (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C) (hψ : ∀ j, ψ j ∈ localMaps P.puncture)
    (hψ' : ∀ j, ψ' j ∈ localMaps P.puncture) (h : P.Frames ψ Q) (h' : P.Frames ψ' Q')
    {A A' : Set ℂ} (hA : A.Finite) (hAx : A ⊆ puncturedHalf P.puncture)
    (hAQ : ∀ ξ ξ' : ℂ → Vec, EqOn ξ ξ' A → Q ξ = Q ξ') (hA' : A'.Finite)
    (hAx' : A' ⊆ puncturedHalf P.puncture)
    (hAQ' : ∀ ξ ξ' : ℂ → Vec, EqOn ξ ξ' A' → Q' ξ = Q' ξ') (hAA' : Disjoint A A') :
    P.HasStableSign top hC ⟨m', n', ψ', Q', 0⟩ ⟨m, n, ψ, Q, 0⟩ := by
  obtain ⟨-, -, Φ, T, -, hΦ, -, -⟩ := id hP
  let U0 := discSectionSpace P.puncture P.frame P.radial
  let T0 := discTargetSpace P.puncture
  have hD := P.isLinearMap_operator
  have h0 {k : ℕ} (x : Fin k → ℝ) : (fun _ => (0 : ℝ)) ∈ discForms x := Submodule.zero_mem _
  choose η hη1 hη2 hη3 hη4 using exists_dual h hA hAx hAQ hA' hAA'
  choose η' hη1' hη2' hη3' hη4' using exists_dual h' hA' hAx' hAQ' hA hAA'.symm
  have hμ : n + m' = m + n' := by
    have h1 : n + m' = n' + m := Border.IsFraming.index_eq (T0 := T0) hD h h'
    omega
  have hT {f : ℂ → Vec} (hf : f ∈ P.sections) (hfx : f ∈ localMaps P.puncture) :
      P.operator f ∈ T0 := dbarOperator_mem_discTargets hfx hf.2.1 hΦ.contDiffOn_potential
  have hQ0 : Q 0 = 0 := h.Q_zero U0.zero_mem
  have hQ0' : Q' 0 = 0 := h'.Q_zero U0.zero_mem
  have hQη' (j) : Q (η' j) = 0 := (hAQ _ 0 (hη3' j)).trans hQ0
  have hQη (j) : Q' (η j) = 0 := (hAQ' _ 0 (hη3 j)).trans hQ0'
  obtain ⟨hg, hg', hs⟩ := relSign_eq_mul_of_dual (T0 := T0) hD (h0 _) h h'
    (fun j => ⟨hη1 j, hT (hη1 j) (hη2 j), hQη j, hη4 j⟩)
    (fun j => ⟨hη1' j, hT (hη1' j) (hη2' j), hQη' j, hη4' j⟩) hμ
  have happ {a b : ℕ} {u : Fin a → ℂ → Vec} {v : Fin b → ℂ → Vec}
      (hu : ∀ i, u i ∈ localMaps P.puncture) (hv : ∀ i, v i ∈ localMaps P.puncture) (j) :
      Fin.append u v j ∈ localMaps P.puncture := by
    induction j using Fin.addCases <;> simp [hu, hv]
  have hst := hasStableSign_of_equations hP htop hC hends
    (happ hψ fun j => dbarOperator_mem_localMaps (hη2' j) _)
    (fun j => happ (fun j => dbarOperator_mem_localMaps (hη2 j) _) hψ' _) hg hg'
  have hglue := fun f => eventually_mem_gluedSections (P := P) (top := top) (f := f) hC
    hΦ.injective_puncture
  filter_upwards [hst, eventually_framesGlued hP htop hC hends hψ h,
    eventually_framesGlued hP htop hC hends hψ' h',
    eventually_all.2 fun j => hglue _ (hη1 j) (hη2 j),
    eventually_all.2 fun j => hglue _ (hη1' j) (hη2' j)] with ε h1 h2 h3 h4 h5
  let T1 := discTargetSpace (Fin.elim0 : Fin 0 → ℝ)
  have hT' {f : ℂ → Vec} (hf : f ∈ P.sections) (hfx : f ∈ localMaps P.puncture)
      (hε : dbarOperator (Fin.elim0 : Fin 0 → ℝ) (P.cappedPotential top C ε) f = P.operator f) :
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) (P.cappedPotential top C ε) f ∈ T1 :=
    hε ▸ mem_discTargets_of_mem_localMaps (hT hf hfx) (dbarOperator_mem_localMaps hfx _)
  have hs' := (relSign_eq_mul_of_dual (T0 := T1) (isLinearMap_glued top hC ε) (h0 _) h2 h3
    (fun j => ⟨(h4 j).1, hT' (hη1 j) (hη2 j) (h4 j).2, hQη j, hη4 j⟩)
    (fun j => ⟨(h5 j).1, hT' (hη1' j) (hη2' j) (h5 j).2, hQη' j, hη4' j⟩) hμ).2.2
  simp only [(h4 _).2, (h5 _).2] at hs'
  exact hs'.trans ((congrArg _ h1).trans hs.symm)

/-- The vectors of a framing form a framing also with equations that read other points. -/
theorem exists_frames_disjoint (h : P.Frames ψ Q) {S : Set ℂ} (hS : S.Finite) :
    ∃ R : (ℂ → Vec) → Fin n → ℝ, P.Frames ψ R ∧ ∃ A : Set ℂ, A.Finite ∧
      A ⊆ puncturedHalf P.puncture ∧ (∀ ξ ξ' : ℂ → Vec, EqOn ξ ξ' A → R ξ = R ξ') ∧
        Disjoint A S := by
  let U0 := discSectionSpace P.puncture P.frame P.radial
  let T0 := discTargetSpace P.puncture
  choose f hf hQf using fun i => exists_finsupp_eq (h.2.1 i)
  choose x hx hDx hQx using fun j : Fin n => (existsUnique_solution (U0 := U0) (T0 := T0) h
    (zero_mem _) (Pi.single j 1)).exists
  let g : ℝ → Fin n → ℂ →₀ (Vec →L[ℝ] ℝ) := fun δ i => (f i).mapDomain fun z => z + δ * Complex.I
  let R : ℝ → (ℂ → Vec) → Fin n → ℝ := fun δ ξ i => (g δ i).sum fun z ℓ => ℓ (ξ z)
  have hg : ∀ δ i, ∀ z ∈ (g δ i).support, ∃ w ∈ (f i).support, w + δ * Complex.I = z :=
    fun δ i z hz => by
      classical
      exact Finset.mem_image.1 (Finsupp.mapDomain_support hz)
  have hmem : ∀ δ : ℝ, 0 < δ → ∀ w ∈ puncturedHalf P.puncture,
      w + δ * Complex.I ∈ puncturedHalf P.puncture := fun δ hδ w hw => by
    have h1 : 0 < (w + δ * Complex.I).im := by simpa using add_pos_of_nonneg_of_pos hw.1 hδ
    exact ⟨h1.le, fun i hi => h1.ne' (by rw [hi, Complex.ofReal_im])⟩
  have hlim : ∀ w : ℂ, Tendsto (fun δ : ℝ => w + δ * Complex.I) (𝓝[>] 0) (𝓝 w) := fun w =>
    ((by fun_prop : Continuous fun δ : ℝ => w + δ * Complex.I).tendsto' 0 w (by simp)).mono_left
      nhdsWithin_le_nhds
  have hdet : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (Matrix.of fun i j => R δ (x j).1 i).det ≠ 0 := by
    have h1 : Tendsto (fun δ => (Matrix.of fun i j => R δ (x j).1 i)) (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
      have h2 : (1 : Matrix (Fin n) (Fin n) ℝ) i j = (f i).sum fun z ℓ => ℓ ((x j).1 z) := by
        have h3 : Q (x j).1 i = (f i).sum fun z ℓ => ℓ ((x j).1 z) := congrFun (hQf i) (x j).1
        rw [← h3, hQx, Matrix.one_apply, Pi.single_apply]
      have h4 : ∀ δ, R δ (x j).1 i = (f i).sum fun z ℓ => ℓ ((x j).1 (z + δ * Complex.I)) :=
        fun δ => Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl
      simp only [Matrix.of_apply, h4, h2]
      exact tendsto_finsetSum _ fun w hw => ((f i w).continuous.tendsto _).comp
        (((hx j).2.1 w (hf i w hw)).continuousWithinAt.tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨hlim w, eventually_mem_nhdsWithin.mono fun δ hδ => hmem δ hδ w (hf i w hw)⟩))
    exact ((by fun_prop : Continuous fun A : Matrix (Fin n) (Fin n) ℝ => A.det).tendsto' 1 1
      Matrix.det_one |>.comp h1).eventually_ne one_ne_zero
  have hdis : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, ∀ w ∈ (f i).support, ∀ s ∈ S, w + δ * Complex.I ≠ s :=
    eventually_all.2 fun i => (eventually_all_finset _).2 fun w _ => (eventually_all_finite hS).2
      fun s _ => by
        by_cases hws : w = s
        · filter_upwards [self_mem_nhdsWithin] with δ hδ
          simpa [hws] using (mem_Ioi.1 hδ).ne'
        · exact (hlim w).eventually_ne hws
  obtain ⟨δ, h1, h2, h3⟩ := (hdet.and (hdis.and self_mem_nhdsWithin)).exists
  have hgx : ∀ i, ∀ z ∈ (g δ i).support, z ∈ puncturedHalf P.puncture := fun i z hz => by
    obtain ⟨w, hw, rfl⟩ := hg δ i z hz
    exact hmem δ h3 w (hf i w hw)
  have hRm := fun i => sum_mem_discForms (hgx i)
  refine ⟨R δ, isFraming_of_equations (U0 := U0) (T0 := T0) P.isLinearMap_operator h hRm
    ⟨fun u v => funext fun i => (isLinearMap_discForm (hRm i)).map_add u v,
      fun c u => funext fun i => (isLinearMap_discForm (hRm i)).map_smul c u⟩
    (fun j => ⟨hx j, hDx j, hQx j⟩) h1, ⋃ i, (g δ i).support,
    finite_iUnion fun i => (g δ i).support.finite_toSet, iUnion_subset hgx,
    fun ξ ξ' hξ => funext fun i => Finset.sum_congr rfl fun z hz =>
      congrArg (g δ i z) (hξ (mem_iUnion.2 ⟨i, hz⟩)), disjoint_left.2 fun z hz hzS => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hz
  obtain ⟨w, hw, rfl⟩ := hg δ i z hi
  exact h2 i w hw _ hzS rfl

/-- **Relative signs are stable** when operators are glued in. -/
theorem hasStableSign (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C) (hψ : ∀ j, ψ j ∈ localMaps P.puncture)
    (hψ' : ∀ j, ψ' j ∈ localMaps P.puncture) (h : P.Frames ψ Q) (h' : P.Frames ψ' Q') :
    P.HasStableSign top hC ⟨m', n', ψ', Q', 0⟩ ⟨m, n, ψ, Q, 0⟩ := by
  obtain ⟨A, hA, hAx, hAQ⟩ := exists_finite_of_mem_discForms h.2.1
  obtain ⟨A', hA', hAx', hAQ'⟩ := exists_finite_of_mem_discForms h'.2.1
  obtain ⟨R, hR, B, hB, hBx, hBR, hd⟩ := exists_frames_disjoint h (hA.union hA')
  filter_upwards [hasStableSign_of_disjoint hP htop hC hends hψ hψ h hR hA hAx hAQ hB hBx hBR
      (disjoint_union_right.1 hd).1.symm,
    hasStableSign_of_disjoint hP htop hC hends hψ hψ' hR h' hB hBx hBR hA' hAx' hAQ'
      (disjoint_union_right.1 hd).2, eventually_framesGlued hP htop hC hends hψ h,
    eventually_framesGlued hP htop hC hends hψ hR, eventually_framesGlued hP htop hC hends hψ' h']
    with ε h1 h2 h3 h4 h5
  have h6 := relSign_trans (T0 := discTargetSpace _) (isLinearMap_glued top hC ε) h5 h4 h3
  exact h6.symm.trans ((congrArg₂ _ h2 h1).trans
    (relSign_trans (T0 := discTargetSpace _) P.isLinearMap_operator h' hR h))

/-- **Relative signs survive** when operators are glued in at the punctures. -/
theorem HasSign.mul_relSign (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C) {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ}
    (hQ : P.IsFramedBy Q) (he : Even P.unknowns) {m' n' : ℕ} {ψ : Fin m' → ℂ → Vec}
    {Q' : Fin n' → (ℂ → Vec) → ℝ} (he' : Even m') {σ τ : ℤˣ} (h : P.HasSign top C Q σ) :
    let P' : DiscProblem := { P with unknowns := m', image := ψ }
    P'.HasEnds top C → P'.IsFramedBy Q' →
      relSign P.operator P.sections (discTargets P.puncture) (discForms P.puncture)
        ⟨m', n', ψ, fun ξ i => Q' i ξ, 0⟩ ⟨P.unknowns, n, P.image, fun ξ i => Q i ξ, 0⟩ = (τ : ℤ) →
      P'.HasSign top C Q' (τ * σ) := by
  intro P' hends' hQ' hτ
  have hψ : ∀ j, P.image j ∈ localMaps P.puncture := by
    obtain ⟨η, hη, h0⟩ := hends.image_eq_zero
    exact fun j => mem_localMaps_of_forall hη (h0 j)
  have hψ' : ∀ j, ψ j ∈ localMaps P.puncture := by
    obtain ⟨η, hη, h0⟩ := hends'.image_eq_zero
    exact fun j => mem_localMaps_of_forall hη (h0 j)
  obtain ⟨k', hP'⟩ := hP.exists_of_image hQ'.1
  obtain ⟨W, E, _, _, _, _, hW, hE, ⟨R⟩⟩ := htop.exists_realisation
  obtain ⟨X, hX⟩ := P.exists_isMarkedBy
  obtain ⟨ε₁, hε₁, h1⟩ := (hasSign_iff_filled Q σ).1 h
  obtain ⟨ε₂, hε₂, h2⟩ := exists_isStar_filled hP hends htop.isFramed (fun i => (hC i).isFramed) hX
    Q 0 0 one_pos
  obtain ⟨η, hη, h3⟩ := exists_isFramed_glued hP htop hC hends hQ
  obtain ⟨η', hη', h4⟩ := exists_isFramed_glued hP' htop hC hends' hQ'
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (P'.filled top Q' (fun i => (C i).toProblem) ε).HasSign top P.radial (τ * σ) := by
    filter_upwards [Ioo_mem_nhdsGT hε₁, Ioo_mem_nhdsGT hε₂, h3, h4,
      hasStableSign hP htop hC hends hψ hψ' hQ hQ'] with ε hε hε' h5 h6 h7
    have hf := h5 P.image hQ.1 (fun j z => (norm_eq_zero.2 (sub_self _)).trans_le hη.le)
      fun j z hz => hz.eq_of_nhds
    have hf' := h6 ψ hQ'.1 (fun j z => (norm_eq_zero.2 (sub_self _)).trans_le hη'.le)
      fun j z hz => hz.eq_of_nhds
    obtain ⟨c, hc, hK, hb⟩ := exists_border_eq (P := P) top hC ε
    refine EndProblem.HasSign.of_eq_operator R htop.isFramed (h2 ε hε' _ fun i =>
      ⟨(hC i).isFramed.isComparable.isOver, fun j => j.elim0, fun _ _ => rfl,
        fun _ _ _ => rfl⟩).1 hf hf' rfl rfl (h1 ε hε) ?_
    have e : (P.filled top Q (fun i => (C i).toProblem) ε).border = _ := hb P.image Q
    have e' : (P'.filled top Q' (fun i => (C i).toProblem) ε).border = _ := hb ψ Q'
    rw [EndProblem.IsFramed, e] at hf
    rw [EndProblem.IsFramed, e'] at hf'
    rw [e, e']
    exact (relSign_append_eq_restrict (T0 := discTargetSpace _) isLinearMap_dbarOperator
      (Submodule.zero_mem _) hc hK he' he hf' hf).trans (h7.trans hτ)
  obtain ⟨ε₀, hε₀, H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 key
  exact (hasSign_iff_filled Q' (τ * σ)).2 ⟨ε₀, hε₀, fun ε hε => H hε⟩

end KnotContact.DiscProblem

end
