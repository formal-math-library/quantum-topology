/-
Crossings of a moving link with fixed circles at distinct times.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Regular
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Distinct times of crossing

When the crossings of a moving link with fixed circles are transverse they are finitely many in a
compact interval of time.  Retarding each point of the link by a small amount which depends on it
then makes their times distinct.

## Main results

* `HandleCalculus.Cerf.exists_family_separated`.
-/

noncomputable section

open Set Filter Metric Function Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {m k : ℕ} {τ : Fin k → ℝ × ℂ → N}
  {K : ℝ → Fin m → ℝ × ℂ → N}

omit [IsManifold (𝓡 3) ∞ N] in
/-- A transverse crossing is isolated. -/
theorem IsTransverseCrossing.eventually_eq (hτ : IsTubes τ) {i : Fin m} {a : Fin k} {p₀ : ℝ × ℝ}
    (h : IsTransverseCrossing τ K i a p₀) :
    ∀ᶠ p in 𝓝 p₀, ∀ b t, K p.1 i (p.2, 0) = τ b (t, 0) → p = p₀ := by
  obtain ⟨γ, hγ, h0, hev, hb⟩ := h
  set z : ℝ × ℝ → ℂ := fun q => (γ q).2
  set A : (ℝ × ℝ) ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ z p₀).toLinearMap hb).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt z (A : ℝ × ℝ →L[ℝ] ℂ) p₀ := hγ.snd.hasStrictFDerivAt (by simp)
  filter_upwards [hs.eventually_left_inverse, hev] with p hp hp' b t hbt
  have hz : z p = z p₀ := by
    show (γ p).2 = (γ p₀).2
    rw [h0]
    exact (hτ.injective a b _ _ _ _ (hp'.trans hbt)).2.1
  exact hp.symm.trans ((congrArg _ hz).trans hs.eventually_left_inverse.self_of_nhds)

variable [T2Space N]

/-- A link whose crossings with the circles are transverse is joined, at its ends, to one with
finitely many times of crossing and one transverse crossing at each. -/
theorem exists_family_separated (hτ : IsTubes τ)
    (hK : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => K q.1 i q.2)
    (hper : ∀ u i t w, K u i (t + 2 * π, w) = K u i (t, w))
    (hcores : ∀ u ∈ Icc (0 : ℝ) 1, IsCores (K u))
    (hoff : ∀ u ∈ ({0, 1} : Set ℝ), ∀ i a s t, K u i (s, 0) ≠ τ a (t, 0))
    (htrans : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i a s t, K u i (s, 0) = τ a (t, 0) →
      IsTransverseCrossing τ K i a (u, s)) :
    ∃ K' : ℝ → Fin m → ℝ × ℂ → N,
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
        fun q : ℝ × ℝ × ℂ => K' q.1 i q.2) ∧
      (∀ u i t w, K' u i (t + 2 * π, w) = K' u i (t, w)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsCores (K' u)) ∧
      (∀ u ∈ ({0, 1} : Set ℝ), ∀ i a s t, K' u i (s, 0) ≠ τ a (t, 0)) ∧
      (∀ u ∈ ({0, 1} : Set ℝ), IsGermJoined τ (K u) (K' u)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ i a s t, K' u i (s, 0) = τ a (t, 0) →
        IsTransverseCrossing τ K' i a (u, s)) ∧
      {u ∈ Icc (0 : ℝ) 1 | ∃ i a s t, K' u i (s, 0) = τ a (t, 0)}.Finite ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j a b s s' t t', K' u i (s, 0) = τ a (t, 0) →
        K' u j (s', 0) = τ b (t', 0) → i = j ∧ ∃ n : ℤ, s - s' = n * (2 * π) := by
  -- finitely many crossings in one period
  set C : Fin m → Set (ℝ × ℝ) := fun i =>
    {p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * π) | ∃ a t, K p.1 i (p.2, 0) = τ a (t, 0)}
  have hcoreA := isCompact_circles hτ
  have hC : ∀ i, IsCompact (C i) := fun i => by
    have he : C i = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * π) ∩
        (fun p : ℝ × ℝ => K p.1 i (p.2, 0)) ⁻¹' ⋃ a, range fun t : ℝ => τ a (t, 0) := by
      ext p
      simp only [C, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iUnion, mem_range]
      exact and_congr_right fun _ => exists_congr fun a => exists_congr fun t => eq_comm
    rw [he]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right
      (hcoreA.isClosed.preimage (contMDiff_coreTrack (hK i)).continuous)
  have hfin : ∀ i, (C i).Finite := fun i => by
    obtain ⟨F, hF, hcov⟩ := (hC i).elim_nhds_subcover
      (fun p₀ => {p | ∀ b t, K p.1 i (p.2, 0) = τ b (t, 0) → p = p₀})
      (fun p₀ hp => by
        obtain ⟨a, t, h⟩ := hp.2
        exact (htrans _ hp.1.1 i a _ t h).eventually_eq hτ)
    refine F.finite_toSet.subset fun p hp => ?_
    obtain ⟨p₀, hp₀, h⟩ := mem_iUnion₂.1 (hcov hp)
    obtain ⟨a, t, he⟩ := hp.2
    exact (h a t he).symm ▸ hp₀
  have hred : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i a s t, K u i (s, 0) = τ a (t, 0) →
      ∃ n : ℤ, (u, s + n * (2 * π)) ∈ C i := fun u hu i a s t h => by
    obtain ⟨n, hn⟩ := exists_add_int_mem_Icc s
    exact ⟨n, ⟨hu, hn⟩, a, t, (apply_add_int (hper u i) n s 0).trans h⟩
  -- the retardation
  obtain ⟨l, hl⟩ : ∃ l : ℝ, ∀ i, ∀ p ∈ C i, ∀ q ∈ C i, ∀ n : ℤ, l ≠ (p.2 + q.2) / 2 - n * π := by
    have hc : (⋃ i, ⋃ p ∈ C i, ⋃ q ∈ C i,
        range fun n : ℤ => (p.2 + q.2) / 2 - n * π).Countable :=
      countable_iUnion fun i => (hfin i).countable.biUnion fun p _ =>
        (hfin i).countable.biUnion fun q _ => countable_range _
    obtain ⟨l, hl⟩ := (Set.Countable.dense_compl ℝ hc).nonempty
    refine ⟨l, fun i p hp q hq n h => hl ?_⟩
    simp only [mem_iUnion, mem_range]
    exact ⟨i, p, hp, q, hq, n, h.symm⟩
  set ψ : Fin m → ℝ → ℝ := fun i s => 4 * (i : ℝ) + cos (s - l)
  have hψc : ∀ i, ContDiff ℝ ∞ (ψ i) := fun i => by fun_prop
  have hψp : ∀ i (s : ℝ) (n : ℤ), ψ i (s + n * (2 * π)) = ψ i s := fun i s n => by
    simp only [ψ, show s + n * (2 * π) - l = s - l + n * (2 * π) by ring, cos_add_int_mul_two_pi]
  set M : ℝ := 4 * m + 1
  have hψM : ∀ i s, |ψ i s| ≤ M := fun i s => by
    have hi : (i : ℝ) ≤ m := by exact_mod_cast i.2.le
    refine (abs_add_le _ _).trans (add_le_add ?_ (abs_cos_le_one _))
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hψinj : ∀ i j, ∀ p ∈ C i, ∀ q ∈ C j, ψ i p.2 = ψ j q.2 →
      i = j ∧ ∃ n : ℤ, p.2 - q.2 = n * (2 * π) := fun i j p hp q hq h => by
    have hij : i = j := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        linarith [h, abs_le.1 (abs_cos_le_one (p.2 - l)), abs_le.1 (abs_cos_le_one (q.2 - l))]
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
        linarith [h, abs_le.1 (abs_cos_le_one (p.2 - l)), abs_le.1 (abs_cos_le_one (q.2 - l))]
    subst hij
    obtain ⟨n, hn | hn⟩ := cos_eq_cos_iff.1 (add_left_cancel h)
    · exact ⟨rfl, -n, by push_cast; linarith⟩
    · exact absurd (by linarith) (hl i p hp q hq n)
  set G : ℝ × ℝ → Fin m → ℝ × ℂ → N := fun eu i p => K (eu.2 + eu.1 * ψ i p.1) i p
  have hG : ∀ i, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : (ℝ × ℝ) × ℝ × ℂ => G q.1 i q.2 := fun i =>
    (hK i).comp (((contDiff_snd.contMDiff.comp contMDiff_fst).add
      ((contDiff_fst.contMDiff.comp contMDiff_fst).mul
        ((hψc i).contMDiff.comp (contMDiff_fst.comp contMDiff_snd)))).prodMk contMDiff_snd)
  have hGper : ∀ eu i t w, G eu i (t + 2 * π, w) = G eu i (t, w) := fun eu i t w => by
    show K (eu.2 + eu.1 * ψ i (t + 2 * π)) i (t + 2 * π, w) = K (eu.2 + eu.1 * ψ i t) i (t, w)
    rw [hper, show t + 2 * π = t + ((1 : ℤ) : ℝ) * (2 * π) by simp, hψp]
  obtain ⟨U, hU, hSU, hUc⟩ := exists_isCores hG hGper
    ((isCompact_singleton (x := (0 : ℝ))).prod isCompact_Icc) (by
      rintro ⟨e, u⟩ ⟨rfl : e = 0, hu⟩
      simpa [G] using hcores u hu)
  obtain ⟨W, hW, hSW, r, hr, hWoff⟩ := exists_radius_off (τ := τ)
    (fun a => (hτ.contMDiff a).continuous.comp (continuous_id.prodMk continuous_const))
    (fun a t => hτ.periodic a t 0) (fun i => (hK i).continuous) hper
    (toFinite ({0, 1} : Set ℝ)).isCompact hoff
  obtain ⟨A, B, hA, -, hA0, hB, hAB⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hU hSU
  obtain ⟨e, he, heA⟩ := Metric.mem_nhds_iff.1 (hA.mem_nhds (hA0 rfl))
  obtain ⟨d₀, hd₀, hd₀W⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds (hSW (Or.inl rfl)))
  obtain ⟨d₁, hd₁, hd₁W⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds (hSW (Or.inr rfl)))
  obtain ⟨d, hdW, hd, hde⟩ : ∃ d, (∀ u ∈ ({0, 1} : Set ℝ), ball u d ⊆ W) ∧ 0 < d ∧ d ≤ e := by
    refine ⟨min e (min d₀ d₁), fun u hu => ?_, lt_min he (lt_min hd₀ hd₁), min_le_left _ _⟩
    rcases hu with rfl | rfl
    · exact (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hd₀W
    · exact (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hd₁W
  have hM1 : 1 ≤ M := le_add_of_nonneg_left (by positivity)
  obtain ⟨η, ⟨hη0, hηd⟩, hη⟩ : ∃ η ∈ Ioo 0 (d / M), ∀ i j, ∀ p ∈ C i, ∀ q ∈ C j,
      η ≠ (p.1 - q.1) / (ψ i p.2 - ψ j q.2) := by
    have hb : (⋃ i, ⋃ j, ⋃ p ∈ C i, ⋃ q ∈ C j,
        {(p.1 - q.1) / (ψ i p.2 - ψ j q.2)}).Finite :=
      finite_iUnion fun i => finite_iUnion fun j => (hfin i).biUnion fun p _ =>
        (hfin j).biUnion fun q _ => finite_singleton _
    obtain ⟨η, hη, hη'⟩ :=
      ((Ioo_infinite (show (0 : ℝ) < d / M by positivity)).sdiff hb).nonempty
    refine ⟨η, hη, fun i j p hp q hq h => hη' ?_⟩
    simp only [mem_iUnion, mem_singleton_iff]
    exact ⟨i, j, p, hp, q, hq, h⟩
  have hηM : η * M < d := (lt_div_iff₀ (by linarith)).1 hηd
  have hshift : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i s, |v * η * ψ i s| < d := fun v hv i s => by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hv.1 hη0.le)]
    exact (mul_le_mul (mul_le_of_le_one_left hη0.le hv.2) (hψM i s) (abs_nonneg _) hη0.le).trans_lt
      hηM
  have hηA : ∀ v ∈ Icc (0 : ℝ) 1, v * η ∈ A := fun v hv => heA (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hv.1 hη0.le)]
    nlinarith [hv.2, hηM, hde, hM1])
  have hends : ∀ v ∈ Icc (0 : ℝ) 1, ∀ u ∈ ({0, 1} : Set ℝ), ∀ i a s t,
      G (v * η, u) i (s, 0) ≠ τ a (t, 0) := fun v hv u hu i a s t =>
    hWoff _ (hdW u hu (by simpa [mem_ball, Real.dist_eq] using hshift v hv i s)) i a s t 0
      (mem_ball_self hr)
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i a s t, G (η, u) i (s, 0) = τ a (t, 0) →
      u + η * ψ i s ∈ Icc (0 : ℝ) 1 := fun u hu i a s t h => by
    have hb := abs_lt.1 (by simpa using hshift 1 ⟨zero_le_one, le_rfl⟩ i s : |η * ψ i s| < d)
    have h' : K (u + η * ψ i s) i (s, 0) = τ a (t, 0) := h
    refine ⟨not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_⟩
    · refine hWoff _ (hdW 0 (Or.inl rfl) ?_) i a s t 0 (mem_ball_self hr) h'
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1], by linarith⟩
    · refine hWoff _ (hdW 1 (Or.inr rfl) ?_) i a s t 0 (mem_ball_self hr) h'
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith [hu.2]⟩
  have hη1 : η ∈ A := by simpa using hηA 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨fun u => G (η, u), fun i => (hG i).comp
      (((contDiff_const.prodMk contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
    fun u => hGper _, fun u hu => hUc _ (hAB (mk_mem_prod hη1 (hB hu))),
    fun u hu i a s t => by simpa using hends 1 ⟨zero_le_one, le_rfl⟩ u hu i a s t,
    fun u hu => ?_, fun u hu i a s t h => ?_, ?_, fun u hu i j a b s s' t t' h h' => ?_⟩
  · have h := isGermJoined_of_family hτ (K := fun v => G (v * η, u))
      (fun i => (hG i).comp ((((contDiff_id.mul contDiff_const).prodMk contDiff_const).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd))
      (fun v => hGper _)
      (fun v hv => hUc _ (hAB (mk_mem_prod (hηA v hv) (hB (by rcases hu with rfl | rfl <;> simp)))))
      (fun v hv => hends v hv u hu)
    have e0 : G ((0 : ℝ) * η, u) = K u := by
      funext i p
      simp [G]
    simpa only [e0, one_mul] using h
  · obtain ⟨γ, hγ, h0, hev, hb⟩ := htrans _ (hmem u hu i a s t h) i a s t h
    set σ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + η * ψ i p.2, p.2)
    have hσ : ContDiff ℝ ∞ σ :=
      (contDiff_fst.add (contDiff_const.mul ((hψc i).comp contDiff_snd))).prodMk contDiff_snd
    refine ⟨γ ∘ σ, hγ.comp (u, s) hσ.contDiffAt, h0, ?_, ?_⟩
    · exact (hσ.continuous.tendsto (u, s)).eventually hev
    · have hψd : HasFDerivAt (fun p : ℝ × ℝ => ψ i p.2)
          ((fderiv ℝ (ψ i) s).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) (u, s) :=
        HasFDerivAt.comp (g := ψ i) (u, s) ((hψc i).differentiable (by simp) s).hasFDerivAt
          hasFDerivAt_snd
      have hd : HasFDerivAt σ ((ContinuousLinearMap.fst ℝ ℝ ℝ +
          η • ((fderiv ℝ (ψ i) s).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))).prod
            (ContinuousLinearMap.snd ℝ ℝ ℝ)) (u, s) :=
        (hasFDerivAt_fst.add (hψd.const_mul η)).prodMk hasFDerivAt_snd
      have hz : HasFDerivAt (fun q => (γ q).2) (fderiv ℝ (fun q => (γ q).2) (σ (u, s))) (σ (u, s)) :=
        (hγ.snd.differentiableAt (by simp)).hasFDerivAt
      have hc : HasFDerivAt (fun q => ((γ ∘ σ) q).2) _ (u, s) := hz.comp (u, s) hd
      rw [hc.fderiv, ContinuousLinearMap.coe_comp]
      refine hb.comp ⟨fun v v' e => ?_, fun b => ?_⟩
      · have e2 : v.2 = v'.2 := (congrArg Prod.snd e :)
        have e1 := congrArg Prod.fst e
        simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd', comp_apply, smul_apply,
          smul_eq_mul, e2, add_left_inj] at e1
        exact Prod.ext e1 e2
      · exact ⟨(b.1 - η * fderiv ℝ (ψ i) s b.2, b.2), by simp⟩
  · refine (finite_iUnion fun i => (hfin i).image fun p => p.1 - η * ψ i p.2).subset ?_
    rintro u ⟨hu, i, a, s, t, h⟩
    obtain ⟨n, hn⟩ := hred _ (hmem u hu i a s t h) i a s t h
    exact mem_iUnion.2 ⟨i, _, hn, by simp [hψp]⟩
  · obtain ⟨n, hn⟩ := hred _ (hmem u hu i a s t h) i a s t h
    obtain ⟨n', hn'⟩ := hred _ (hmem u hu j b s' t' h') j b s' t' h'
    have hψe : ψ i s = ψ j s' := by
      by_contra hne
      refine hη i j _ hn _ hn' ?_
      simp only [hψp]
      rw [eq_div_iff (sub_ne_zero.2 hne)]
      ring
    obtain ⟨hij, q, hq⟩ := hψinj i j _ hn _ hn' (by simpa [hψp] using hψe)
    exact ⟨hij, q - n + n', by push_cast; linarith [hq]⟩

end HandleCalculus.Cerf

end
