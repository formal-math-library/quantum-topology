/-
The number of solutions on twisted spaces along paths of equations and insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.TorusCount
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Analysis
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Finite
import Canon.Lemmas.FurtherProofs.PropertyP.Count.LoopAdjustable
import Canon.Lemmas.FurtherProofs.PropertyP.Count.LoopAdjustment
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Number
import Canon.Lemmas.FurtherProofs.PropertyP.Count.SamePlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Count.StrataRegular
import Canon.Lemmas.FurtherProofs.PropertyP.Count.TubeFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SpaceIndex

/-!
# Numbers of solutions along paths

The number of solutions on a twisted space with insertions does not change along paths of equations
and insertions with general position at the ends, if the regions of the insertions contain enough
loops.

## Main results

* `FurtherProofs.PropertyP.Adjustment.isSimilar_insertions`
* `FurtherProofs.PropertyP.exists_insertionCount_eq`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Function MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Similar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ} {ι κ ν T : Type*} [Fintype ι] [Fintype κ]
  [Fintype ν] {C : Insertions e G ι κ ℂ}

/-- Where the factor vanishes, the changed insertions are similar to the given ones. -/
theorem Adjustment.isSimilar_insertions (L : Adjustment C ν) {W : T → ι → κ → M → ℝ}
    {φ : T → ι → M → ℂ} {ρ : T → ℝ} {t : T} (ht : ρ t = 0)
    (hφ : ∀ i, MDifferentiable I 𝓘(ℝ, ℂ) (φ t i)) (p : (ι → ν → ℝ) × (ι → ℂ)) :
    (C.vary (W t) (φ t)).IsSimilar he (L.insertions W φ ρ (p, t)) q := by
  have h1 : ∀ i, (L.insertions W φ ρ (p, t)).place i = φ t i := fun i =>
    funext fun x => by simp [insertions, Insertions.vary, Insertions.addShifts, ht]
  refine Insertions.isSimilar_of_eq (u := fun _ _ => 1) (fun i x => ?_) (fun i x _ _ A => ?_)
    (fun i x _ _ => ⟨mdifferentiableAt_const, one_ne_zero, ?_⟩) hφ
  · rw [h1]
    rfl
  · have h2 : ∀ (v : κ ⊕ ν → M → ℍ[ℝ]) y,
        ∑ k, (L.insertions W φ ρ (p, t)).weight i k y • v k y = ∑ k, W t i k y • v (.inl k) y :=
      fun v y => (Fintype.sum_sum_type _).trans (by
        simp [insertions, Insertions.vary, Insertions.addWeights, ht])
    exact ⟨.of_forall fun y => h2 _ y, fun a => h2 _ x⟩
  · simp [h1, Insertions.vary]

end Similar

variable (X : TwistedSpace)

/-- **The number of solutions** does not change along paths of equations and insertions. -/
theorem exists_insertionCount_eq (hX : X.IsConnected) (B : ℝ) (m : ℕ) :
    ∃ E₀, ∀ {P P' : Perturbation (I := 𝓡 4) X.frame pairTwist} {r T T' : ℝ}
      {S : Slicing (Fin 2 → ℤˣ) X.isLocalFrameOn X.time r} {ι κ : Type} [Fintype ι] [Fintype κ]
      {J : Insertions X.frame (Fin 2 → ℤˣ) ι κ ℂ} {F : ι → κ → Set X} {W : ℝ → ι → κ → X → ℝ}
      {φ : ℝ → ι → X → ℂ} {O L : ι → Set X} {A₀ : Fin 4 → X → ℍ[ℝ]},
      P.HasCompactDomain → P'.HasCompactDomain → P.IsNearTo 0 B → P'.IsNearTo 0 B →
      P.IsSlicedBy S → P'.IsSlicedBy S → (∀ x ∈ P.support ∪ P'.support, X.time x ∉ Icc T T') →
      Fintype.card ι = m → (∀ n : ℕ, J.IsFamily n F W φ) →
      (J.vary (W 0) (φ 0)).IsAdmissible P → (J.vary (W 1) (φ 1)).IsAdmissible P' →
      (∀ i, Disjoint (J.region i) (P.support ∪ P'.support)) →
      IsInGeneralPosition X.isLocalFrameOn P (J.vary (W 0) (φ 0)) →
      IsInGeneralPosition X.isLocalFrameOn P' (J.vary (W 1) (φ 1)) →
      J.HasTubes O L E₀ T T' →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ x ∈ J.domain i, φ t i x = 0 → x ∈ L i) →
      IsTrivialFarOut X A₀ →
      (∃ D, IsLinearization X.isLocalFrameOn
        (0 : Perturbation (I := 𝓡 4) X.frame pairTwist) A₀ D ∧ D.toLinearMap.index = 2 * m) →
      insertionCount P (J.vary (W 0) (φ 0)) A₀ X.isTwist X.isComplexField =
        insertionCount P' (J.vary (W 1) (φ 1)) A₀ X.isTwist X.isComplexField := by
  obtain ⟨c₀, hc₀⟩ := X.exists_index_solution_eq hX.1
  set b : ℝ≥0 := 3 * (max B 0).toNNReal + 1
  refine ⟨2 * Real.pi ^ 2 * (2 * m - c₀) + b ^ 2, fun {P₀ P₁ r T T' S ι κ _ _ J F W φ O L A₀}
    hd₀ hd₁ hB₀ hB₁ hS₀ hS₁ hT hm hJ hJ₀ hJ₁ hJP hG₀ hG₁ hO hL hA₀ ⟨D, hD, hDι⟩ => ?_⟩
  subst hm
  have := hX.preconnectedSpace
  have : Nonempty (Fin X.card) := ⟨0, hX.1⟩
  have : Fact (IsTwist X.frame pairTwist) := ⟨X.isTwist⟩
  obtain ⟨C₁, hC₁⟩ := X.exists_isEmbedded
  have hd := X.denseRange_smoothJet
  have hN := X.exists_structureFunction_le
  have hτ := X.isEndSystem.toIsTorusTime
  obtain ⟨V, hV⟩ := X.isEndSystem.exists_frameVolume_le X.isLocalFrameOn
  obtain ⟨χ, hχ⟩ := X.isExhaustion.exists_isSlowCutoff X.isEndSystem.smul hV
  set P : ℝ → Perturbation (I := 𝓡 4) X.frame pairTwist := fun t => (1 - t) • P₀ + t • P₁
  have hPt : ∀ t A, (P t).toFun A = (1 - t) • P₀.toFun A + t • P₁.toFun A := fun t A => by
    rw [Perturbation.add_toFun, Perturbation.smul_toFun, Perturbation.smul_toFun]
  have hQS : ∀ i, (![P₀, P₁] i).IsSlicedBy S := Fin.forall_fin_two.2 ⟨hS₀, hS₁⟩
  have hc : ∀ i, ContDiff ℝ 2 ((![fun t => 1 - t, fun t => t] : Fin 2 → ℝ → ℝ) i) :=
    Fin.forall_fin_two.2 ⟨contDiff_const.sub contDiff_id, contDiff_id⟩
  have := isLocallyFiniteMeasure_frameVolume X.isLocalFrameOn
  have hP : IsPerturbationPath P ![P₀, P₁] ![fun t => 1 - t, fun t => t] :=
    { toFun_eq := fun t t' A _ => by
        simp only [hPt, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        module
      contDiff := fun i => (hc i).of_le one_le_two
      support_ne_top := fun i => ((measure_mono (hQS i).le_of_mem).trans_lt
        (X.isEndSystem.isCompact_le r).measure_lt_top).ne }
  have hPS : ∀ t, (P t).IsSlicedBy S := fun t => (hS₀.smul _).add (hS₁.smul _)
  have hPB : ∀ t ∈ Icc (0 : ℝ) 1, (P t).IsNearTo 0 (max B 0) := fun t ht => by
    have h1 := (((hB₀.mono (le_max_left B 0)).smul (1 - t)).add (P := t • P₁)).trans
      ((hB₁.mono (le_max_left B 0)).smul t) (by positivity) (by positivity)
    rwa [abs_of_nonneg (sub_nonneg.2 ht.2), abs_of_nonneg ht.1, ← add_mul, sub_add_cancel,
      one_mul] at h1
  have hPd : ∀ t, (P t).HasCompactDomain := fun t => (hd₀.smul _).add (hd₁.smul _)
  have hPb : ∃ a < b, ∀ t ∈ Icc (0 : ℝ) 1, (P t).IsBoundedBy a :=
    ⟨_, lt_add_one _, fun t ht => (hPB t ht).isBoundedBy⟩
  have hfam := hO.isLoopFamily (K := Icc (0 : ℝ) 1) hP hc hQS hPS hPd hPb (fun t => hT) (hJ 2)
    hJ₀.isOpen_domain hJ₀.domain_subset (fun i t => hJP i) hL
  obtain ⟨n, Λ, -, -, hΛ1, hΛs⟩ := hO.exists_adjustment hJ₀.isOpen_domain
  set T₀ := max T' (max r 0) + 1
  have hT₁ : T' < T₀ := (le_max_left _ _).trans_lt (lt_add_one _)
  have hrT : max r 0 < T₀ := (le_max_right _ _).trans_lt (lt_add_one _)
  have hT₀ := (le_max_right r 0).trans_lt hrT
  set ρ : ℝ → ℝ := fun t => t * (1 - t)
  have hρ : ContDiff ℝ 2 ρ := by fun_prop
  have h1 := hfam.isAdjustable (T₀ := T₀) (ρ := ρ) (L := Λ) (hN := hN)
    (hC₁ := hC₁) (hd := hd) X.isEndSystem ⟨0, hX.1⟩ hasNoInvariants_pairTwist
    X.isComplexField (fun _ _ _ _ => hc₀) le_rfl
    (fun t => (hPS t).later (le_max_left r 0)) (le_max_right r 0) hrT hT₁
    hρ isCompact_Icc (fun t ht h0 => ?_)
    (fun t ht i x hx h0 => (hΛ1 i).filter_mono (nhds_le_nhdsSet (hL t ht i x hx h0)))
    fun A hA hE hE' hA' => hΛs A ⟨hA, hE, hE', hA'⟩
  swap
  · rcases mul_eq_zero.1 h0 with rfl | h0
    · exact hG₀.congr (fun _ => by simp [hPt]) X.isTwist hC₁ hd hN.choose_spec
    · obtain rfl : t = 1 := (sub_eq_zero.1 h0).symm
      exact hG₁.congr (fun _ => by simp [hPt]) X.isTwist hC₁ hd hN.choose_spec
  have hm : MemLp (deformationPotential X.isLocalFrameOn A₀) ∞ (frameVolume X.frame) :=
    memLp_top_deformationPotential (fun i => (hA₀.isConnection i).1.continuous) hN.choose_spec
      hA₀.exists_norm_le.choose_spec
  have key : ∀ {P'}, IsTermChange ((X.ends ⟨0, hX.1⟩).terms pairTwist T₀) P ρ (Icc 0 1) b P' →
      ∃ (n : ℕ) (Q : Fin n → Perturbation (I := 𝓡 4) X.frame pairTwist) (c : Fin n → ℝ → ℝ)
        (hPQ : IsPerturbationPath P' Q c) (R : ℝ), (∀ m, ContDiff ℝ 2 (c m)) ∧
          (∀ m, (Q m).support ⊆ {x | X.time x ≤ R}) ∧ (∀ t, (P' t).support ⊆ {x | X.time x ≤ R}) ∧
            IsFredholmFamily hPQ hN hA₀.exists_norm_le X.isTwist hC₁ hd (2 * Fintype.card ι) :=
    fun {P'} hP' => by
      obtain ⟨n, Q, c, hPQ, hc, R₁, hR₁⟩ :=
        hfam.exists_isPerturbationPath_of_isTermChange hτ hT₀ hρ hP'
      obtain ⟨R₂, hR₂⟩ := hP'.exists_forall_support_le hτ hT₀ fun t => (hPS t).le_of_mem
      have hF := X.isEndSystem.isFredholmFamily hPQ hP'.hasCompactDomain hN hA₀.exists_norm_le
        X.isTwist hC₁ hd hA₀.isConnection hm (by simp) hasNoInvariants_pairTwist hR₂
      rw [← hD.eq hd (isLinearization_deformationOperator X.isTwist hA₀.isConnection hm), hDι] at hF
      exact ⟨n, Q, c, hPQ, max R₁ R₂, hc, fun m => (hR₁ m).trans fun x (hx : X.time x ≤ R₁) =>
        hx.trans (le_max_left _ _), fun t => (hR₂ t).trans fun x (hx : X.time x ≤ R₂) =>
        hx.trans (le_max_right _ _), hF⟩
  have hdim : ∀ {P'}, IsTermChange ((X.ends ⟨0, hX.1⟩).terms pairTwist T₀) P ρ (Icc 0 1) b P' →
      ∀ z : SolutionSpace X.isLocalFrameOn P' A₀,
        c₀ + 2 * charge X.isLocalFrameOn z.form = (2 * Fintype.card ι : ℤ) := fun {P'} hP' z => by
    obtain ⟨n, Q, c, hPQ, R, -, -, hR, hF⟩ := key hP'
    rw [← hF.index_eq z]
    exact (hc₀ (hP'.hasCompactDomain z.time) (hR z.time) z.isSolution
      (z.exists_norm_form_le hA₀.exists_norm_le)
      (z.isLinearization_linearisation hPQ hN hA₀.exists_norm_le hC₁ hd X.isTwist)).2.symm
  obtain ⟨P', hP', p, -, hle, htr⟩ := h1.exists_isTransverse (P := P) (.refl hPd hPb) hχ
    X.isExhaustion (A₀ := A₀) (hA₀ := hA₀.exists_norm_le) (by simp)
    (fun A ⟨hb, P', hP', t, ht, hA⟩ hn => by
      simp only [hdim hP' ⟨t, A, hA, hn⟩, Int.floor_intCast]) univ_mem
  obtain ⟨n', Q, c, hPQ, R, hc, hQ, hR, hF⟩ := key hP'
  have hadm : ∀ {t}, t = 0 ∨ t = 1 → (J.vary (W t) (φ t)).IsAdmissible (P' t) := fun {t} ht => by
    rcases ht with rfl | rfl
    · exact { hJ₀ with disjoint_support := fun i => h1.disjoint_support i 0 hP' }
    · exact { hJ₁ with disjoint_support := fun i => h1.disjoint_support i 1 hP' }
  have hρ0 : ∀ {t}, t = 0 ∨ t = 1 → ρ t = 0 := fun {t} ht => by
    rcases ht with rfl | rfl <;> simp [ρ]
  have hsim : ∀ {t}, t = 0 ∨ t = 1 → (J.vary (W t) (φ t)).IsSimilar X.isLocalFrameOn
      (Λ.insertions W φ ρ (p, t)) pairTwist := fun {t} ht => Λ.isSimilar_insertions (hρ0 ht)
    (fun i => ((hadm ht).contMDiff_place i).mdifferentiable (by simp)) p
  have hend : ∀ {t} {Q : Perturbation (I := 𝓡 4) X.frame pairTwist}, t = 0 ∨ t = 1 →
      (∀ {A}, IsConnection (𝓡 4) pairTwist A → (P t).toFun A = Q.toFun A) →
        insertionCount (P' t) (Λ.insertions W φ ρ (p, t)) A₀ X.isTwist X.isComplexField =
          insertionCount Q (J.vary (W t) (φ t)) A₀ X.isTwist X.isComplexField :=
    fun {t Q} ht h => by
      obtain ⟨w, -, hw⟩ := hP'.exists_toFun_eq
      rw [insertionCount_congr X.isTwist hC₁ hd (hadm ht) (Λ.isAdmissible (hadm ht) p)
        X.isComplexField (hP'.hasCompactDomain t) X.isExhaustion hN.choose_spec hA₀.exists_norm_le
        (hsim ht)]
      refine insertionCount_congr_perturbation (fun {A} hA => ?_) X.isTwist hC₁ hd X.isComplexField
        hN.choose_spec hA₀.exists_norm_le
      rw [hw t hA, hρ0 ht, ← h hA]
      simp [Perturbation.addSum_toFun]
  have hfam' := (Λ.isFamily (hJ 2) hρ).comp
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ (2 : ℕ) fun t : ℝ => (p, t))
  rw [← hend (.inl rfl) fun _ => by simp [hPt], ← hend (.inr rfl) fun _ => by simp [hPt]]
  refine X.isEndSystem.insertionCount_eq hasNoInvariants_pairTwist (hP := hPQ) (hN := hN)
    (hA₀ := hA₀.exists_norm_le) (hC₁ := hC₁) (hd := hd) ?_ hc hfam' X.isComplexField
    hP'.hasCompactDomain hR hQ (fun i t => h1.disjoint_support i t hP')
    (fun i => ⟨hJ₀.isOpen_domain i, hJ₀.domain_subset i⟩) zero_le_one
    (fun i => (hO.isCompact i).union (Λ.hasCompactSupport_cutoff i))
    (fun i => union_subset ((hO.subset_inter i).trans inter_subset_right)
      (Λ.tsupport_cutoff_subset i)) (fun t ht i x hx h0 => ?_)
    (T := J.region) (fun i k x hx hk s hs => hfam'.point_mem i k ?_ hk s hs) hfam.ncard_lt
    (fun t ht B' K x hB hb hK z => ?_) (fun z x hz hx => htr hPQ z x hz hx)
    (fun t ht => Λ.isAdmissible (hadm ht) p) fun z x hz hx => ?_
  · rw [Complex.finrank_real_complex, mul_comm]
    exact hF
  · by_cases hx' : x ∈ tsupport (Λ.cutoff i)
    · exact .inr hx'
    · refine .inl (hL t ht i x hx ?_)
      simpa [Insertions.addShifts, image_eq_zero_of_notMem_tsupport hx'] using h0
  · exact hJ₀.domain_subset i (union_subset ((hO.subset_inter i).trans inter_subset_right)
      (Λ.tsupport_cutoff_subset i) hx)
  · have h2 := (Int.cast_le (R := ℝ)).2 (hle t ht hB hb K x hK)
    have h3 := Int.floor_le (c₀ + 2 * charge X.isLocalFrameOn B')
    have h4 := hdim hP' z
    push_cast at h2 h4
    linarith
  · have h2 := (hsim hz).isInGeneralPosition X.isTwist hC₁ hd (hadm hz)
      (Λ.isAdmissible (hadm hz) p) X.isComplexField (hP'.hasCompactDomain _) X.isExhaustion
      hN.choose_spec (h1.isInGeneralPosition hP' (by rcases hz with h | h <;> simp [h]) (hρ0 hz))
    exact h2.isRegularInsertion z.isSolution (z.exists_norm_form_le hA₀.exists_norm_le)
      (z.isLinearization_linearisation hPQ hN hA₀.exists_norm_le hC₁ hd X.isTwist) hx.1 hx.2
      (hF.index_eq z)

end FurtherProofs.PropertyP
