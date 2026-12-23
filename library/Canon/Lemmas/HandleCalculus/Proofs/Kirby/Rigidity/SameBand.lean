/-
Tubes with the same framed cores.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Germs
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.NormalForm

/-!
# Tubes with the same framed cores

Two systems of tubes in a three-manifold with the same cores and the same first normal directions
along them differ near the cores by changes of the source, which move straight to the identity or
to the conjugation of the discs.  So their germs are joined up to these conjugations.

## Main results

* `HandleCalculus.exists_coreCoord`: the change of the source near one core.
* `HandleCalculus.exists_isGermJoined_of_core_eq`: the germs are joined.
-/

noncomputable section

open Set Filter Function Metric Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Cerf

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {m k : ℕ} {S S' : Fin m → ℝ × ℂ → N}

omit [T2Space N] in
/-- Near the common core one tube is the other after a smooth periodic change of the source, which
fixes the core. -/
theorem exists_coreCoord (hS : IsTubes S) (hS' : IsTubes S') {i : Fin m}
    (hc : ∀ s, S i (s, 0) = S' i (s, 0)) :
    ∃ Γ : ℝ × ℂ → ℝ × ℂ, ∃ r > (0 : ℝ), ContDiff ℝ ∞ Γ ∧
      (∀ t w, Γ (t + 2 * π, w) = Γ (t, w) + (2 * π, 0)) ∧ (∀ s, Γ (s, 0) = (s, 0)) ∧
      ∀ s w, ‖w‖ < r → S' i (Γ (s, w)) = S i (s, w) := by
  classical
  set P : ℝ × ℂ → ℝ × ℂ → Prop := fun q p => S' i p = S i q ∧ |p.1 - q.1| < π
  have huniq : ∀ q p p', P q p → P q p' → p = p' := by
    rintro q ⟨a, v⟩ ⟨b, v'⟩ ⟨h1, h2⟩ ⟨h1', h2'⟩
    obtain ⟨-, hv, n, hn⟩ := hS'.injective i i a b v v' (h1.trans h1'.symm)
    obtain rfl : n = 0 := by
      simp only [abs_lt] at h2 h2'
      have h : |(n : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith [pi_pos]
      exact_mod_cast (Int.abs_lt_one_iff).1 (by exact_mod_cast h)
    simp only [Int.cast_zero, zero_mul, sub_eq_zero] at hn
    rw [hn, hv]
  set G : ℝ × ℂ → ℝ × ℂ := fun q => if h : ∃ p, P q p then h.choose else q
  have hG : ∀ {q p}, P q p → G q = p := fun {q p} h => by
    have he : ∃ p, P q p := ⟨p, h⟩
    simp only [G, dif_pos he]
    exact huniq _ _ _ he.choose_spec h
  -- the points with a coordinate form an open periodic set, on which the choice is smooth
  set U : Set (ℝ × ℂ) := {q | ∃ p, P q p}
  have hsmooth : ∀ q ∈ U, ContDiffAt ℝ ∞ G q ∧ U ∈ 𝓝 q := by
    rintro q ⟨p, h1, h2⟩
    obtain ⟨γ, hγ, hγ0, hev⟩ := hS'.exists_coord (hS.contMDiff i) h1.symm
    have hd : ∀ᶠ z in 𝓝 q, |(γ z).1 - z.1| < π :=
      ((hγ.self_of_nhds.continuousAt.fst.sub continuous_fst.continuousAt).abs).eventually_lt_const
        (by simpa [hγ0] using h2)
    have hP : ∀ᶠ z in 𝓝 q, P z (γ z) := hev.and hd
    exact ⟨(Cerf.contDiffAt_of_contMDiffAt_prodModels hγ.self_of_nhds).congr_of_eventuallyEq
      (hP.mono fun z hz => hG hz), hP.mono fun z hz => ⟨_, hz⟩⟩
  have hshift : ∀ (n : ℤ) q, q ∈ U →
      (q.1 + n * (2 * π), q.2) ∈ U ∧
        G (q.1 + n * (2 * π), q.2) = G q + ((n : ℝ) * (2 * π), 0) := by
    rintro n q ⟨p, h1, h2⟩
    have h : P (q.1 + n * (2 * π), q.2) (p + ((n : ℝ) * (2 * π), 0)) := by
      refine ⟨?_, by simpa using h2⟩
      rw [apply_add_int (hS.periodic i) n]
      simpa [show p + (((n : ℝ) * (2 * π), 0) : ℝ × ℂ) = (p.1 + n * (2 * π), p.2) from
        Prod.ext rfl (add_zero _), apply_add_int (hS'.periodic i) n] using h1
    exact ⟨⟨_, h⟩, by rw [hG h, hG ⟨h1, h2⟩]⟩
  obtain ⟨r, hr, hU⟩ : ∃ r > (0 : ℝ), ∀ t w, ‖w‖ < r → (t, w) ∈ U := by
    have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ s ∈ Icc (0 : ℝ) (2 * π), (s, w) ∈ U :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun s _ =>
        ((continuous_snd.prodMk continuous_fst).tendsto ((0 : ℂ), s)).eventually
          (hsmooth (s, 0) ⟨(s, 0), (hc s).symm, by simp [pi_pos]⟩).2
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨r, hr, fun t w hw => ?_⟩
    obtain ⟨n, hn⟩ := exists_add_int_mem_Icc t
    simpa using (hshift (-n) _ (hb (by rwa [dist_zero_right]) _ hn)).1
  have hall : ∀ t w, ‖w‖ < r → ContDiffAt ℝ ∞ G (t, w) ∧ S' i (G (t, w)) = S i (t, w) ∧
      G (t + 2 * π, w) = G (t, w) + (2 * π, 0) := fun t w hw => by
    obtain ⟨p, hp⟩ := hU t w hw
    refine ⟨(hsmooth _ (hU t w hw)).1, by rw [hG hp]; exact hp.1, ?_⟩
    simpa using (hshift 1 _ (hU t w hw)).2
  set χ : ℂ → ℝ := fun w => smoothTransition (2 - 4 * ‖w‖ ^ 2 / r ^ 2)
  have hχ : ContDiff ℝ ∞ χ :=
    smoothTransition.contDiff.comp (contDiff_const.sub
      ((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const _))
  have hχ0 : ∀ w, r ≤ ‖w‖ → χ w = 0 := fun w hw => smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ hr.le hw 2])
  have hχ1 : ∀ w, ‖w‖ < r / 2 → χ w = 1 := fun w hw => smoothTransition.one_of_one_le (by
    rw [le_sub_comm, div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (norm_nonneg w) hw.le 2])
  refine ⟨fun q => q + χ q.2 • (G q - q), r / 2, half_pos hr, contDiff_iff_contDiffAt.2 fun q => ?_,
    fun t w => ?_, fun s => ?_, fun s w hw => ?_⟩
  · rcases lt_or_ge ‖q.2‖ r with hlt | hge
    · exact contDiffAt_id.add (((hχ.comp contDiff_snd).contDiffAt).smul
        ((hall q.1 q.2 hlt).1.sub contDiffAt_id))
    · by_cases hout : r < ‖q.2‖
      · refine contDiffAt_id.congr_of_eventuallyEq ?_
        filter_upwards [(continuous_snd.norm.tendsto q).eventually (eventually_gt_nhds hout)]
          with z hz
        simp [hχ0 _ hz.le]
      · have he : ‖q.2‖ = r := le_antisymm (not_lt.1 hout) hge
        refine contDiffAt_id.congr_of_eventuallyEq ?_
        filter_upwards [(continuous_snd.norm.tendsto q).eventually
          (eventually_gt_nhds (show r * (3 / 4) < ‖q.2‖ by linarith))] with z hz
        have : χ z.2 = 0 := smoothTransition.zero_of_nonpos (by
          rw [sub_nonpos, le_div_iff₀ (by positivity)]
          nlinarith [pow_le_pow_left₀ (by positivity) hz.le 2])
        simp [this]
  · rcases lt_or_ge ‖w‖ r with hlt | hge
    · simp only [(hall t w hlt).2.2]
      rw [show ((t + 2 * π, w) : ℝ × ℂ) = (t, w) + (2 * π, 0) from Prod.ext rfl (add_zero w).symm,
        add_sub_add_right_eq_sub, add_right_comm]
    · simp [hχ0 w hge]
  · have h : G (s, 0) = (s, 0) := hG ⟨(hc s).symm, by simp [pi_pos]⟩
    simp [h]
  · simp only [hχ1 w hw, one_smul, add_sub_cancel]
    exact (hall s w (hw.trans (half_lt_self hr))).2.1

/-- **Tubes with the same cores and first normal directions have joined germs**, up to
conjugations of the discs. -/
theorem exists_isGermJoined_of_core_eq {τ : Fin k → ℝ × ℂ → N} (hτ : IsTubes τ) (hS : IsTubes S)
    (hS' : IsTubes S') (hc : ∀ i s, S i (s, 0) = S' i (s, 0))
    (hd : ∀ i s, (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S i) (s, 0) ((0 : ℝ), (1 : ℂ)) :
        EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S' i) (s, 0) ((0 : ℝ), (1 : ℂ)))
    (hoff : ∀ i a s t, S i (s, 0) ≠ τ a (t, 0)) :
    ∃ σ : Fin m → ℂ → ℂ, (∀ i, σ i = id ∨ σ i = starRingEnd ℂ) ∧
      IsGermJoined τ S fun i p => S' i (p.1, σ i p.2) := by
  classical
  choose Γ r hr hΓ hper hΓ0 hΓe using fun i => exists_coreCoord hS hS' (hc i)
  -- the derivative along the core
  have hD : ∀ i s, fderiv ℝ (Γ i) (s, 0) (1, 0) = (1, 0) ∧
      fderiv ℝ (Γ i) (s, 0) (0, 1) = (0, 1) ∧ Bijective (fderiv ℝ (Γ i) (s, 0)) := fun i s => by
    have hev : ∀ᶠ q in 𝓝 ((s, (0 : ℂ)) : ℝ × ℂ), S' i (Γ i q) = S i q :=
      ((continuous_snd.norm.tendsto' _ (0 : ℝ) (by simp)).eventually
        (eventually_lt_nhds (hr i))).mono fun q hq => hΓe i q.1 q.2 hq
    have hb := bijective_fderiv_coord hS' (hS.mfderiv_bijective i (s, 0)) (hΓ i).contDiffAt hev
    refine ⟨?_, ?_, hb⟩
    · have h1 : HasDerivAt (fun u : ℝ => Γ i (u, 0)) (fderiv ℝ (Γ i) (s, 0) (1, 0)) s :=
        (((hΓ i).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℂ)))
      simp only [hΓ0] at h1
      exact h1.unique ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℂ)))
    · have hm : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (Γ i)
          (s, 0) := (contMDiff_prod_of_contDiff (hΓ i)).mdifferentiableAt (by simp)
      have e : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S i) (s, 0) =
          (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (S' i) (Γ i (s, 0))).comp
            (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (Γ i) (s, 0)) := by
        have he : S i =ᶠ[𝓝 ((s, (0 : ℂ)) : ℝ × ℂ)] S' i ∘ Γ i := hev.mono fun q hq => hq.symm
        rw [he.mfderiv_eq,
          mfderiv_comp _ ((hS'.contMDiff i).mdifferentiable (by simp) _) hm]
      have e1 := DFunLike.congr_fun e ((0 : ℝ), (1 : ℂ))
      rw [hΓ0] at e1
      have e2 := DFunLike.congr_fun (mfderiv_prod_eq_fderiv (Γ i) (s, 0)) ((0 : ℝ), (1 : ℂ))
      exact e2.symm.trans ((hS'.mfderiv_bijective i (s, 0)).injective (e1.symm.trans (hd i s)))
  set a : Fin m → ℝ → ℝ := fun i s => (fderiv ℝ (Γ i) (s, 0) (0, Complex.I)).2.im
  have ha : ∀ i s, a i s ≠ 0 := fun i s h => by
    obtain ⟨h1, h2, hb⟩ := hD i s
    set v := fderiv ℝ (Γ i) (s, 0) (0, Complex.I)
    have e : fderiv ℝ (Γ i) (s, 0) (v.1, (v.2.re : ℂ)) = v := by
      rw [show ((v.1, (v.2.re : ℂ)) : ℝ × ℂ) =
          v.1 • ((1 : ℝ), (0 : ℂ)) + v.2.re • ((0 : ℝ), (1 : ℂ))
        by ext <;> simp, map_add, map_smul, map_smul, h1, h2]
      exact Prod.ext (by simp) (Complex.ext (by simp) (by simpa using h.symm))
    simpa using congrArg (fun q : ℝ × ℂ => q.2.im) (hb.injective e)
  have hac : ∀ i, Continuous (a i) := fun i => Complex.continuous_im.comp (continuous_snd.comp
    ((((hΓ i).continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const))
  have hsign : ∀ i s, 0 < a i 0 * a i s := fun i s => by
    refine lt_of_not_ge fun hle => ?_
    obtain ⟨t, ht⟩ : (0 : ℝ) ∈ range (a i) := by
      rcases mul_nonpos_iff.1 hle with h | h
      · exact mem_range_of_exists_le_of_exists_ge (hac i) ⟨s, h.2⟩ ⟨0, h.1⟩
      · exact mem_range_of_exists_le_of_exists_ge (hac i) ⟨0, h.1⟩ ⟨s, h.2⟩
    exact ha i t ht
  set σ : Fin m → ℂ →L[ℝ] ℂ := fun i =>
    if 0 < a i 0 then ContinuousLinearMap.id ℝ ℂ else (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hσc : ∀ i, (⇑(σ i) = id ∨ ⇑(σ i) = starRingEnd ℂ) ∧ σ i 1 = 1 ∧
      0 < a i 0 * (σ i Complex.I).im ∧ (σ i Complex.I).re = 0 := fun i => by
    by_cases h : 0 < a i 0
    · simp [σ, if_pos h, h]
    · have h' : a i 0 < 0 := (not_lt.1 h).lt_of_ne (ha i 0)
      refine ⟨.inr (funext fun z => ?_), ?_, ?_, ?_⟩ <;> simp [σ, if_neg h, h']
  refine ⟨fun i => σ i, fun i => (hσc i).1, ?_⟩
  set L : Fin m → ℝ × ℂ →L[ℝ] ℝ × ℂ := fun i => (ContinuousLinearMap.id ℝ ℝ).prodMap (σ i)
  set Ψ : ℝ → Fin m → ℝ × ℂ → ℝ × ℂ := fun v i q => (1 - v) • L i q + v • Γ i q
  have hLper : ∀ i t w, L i (t + 2 * π, w) = L i (t, w) + (2 * π, 0) := fun i t w => by simp [L]
  have hΨd : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i s, Bijective (fderiv ℝ (Ψ v i) (s, 0)) := by
    intro v hv i s
    obtain ⟨h1, h2, -⟩ := hD i s
    have e : fderiv ℝ (Ψ v i) (s, 0) = (1 - v) • L i + v • fderiv ℝ (Γ i) (s, 0) :=
      (((L i).hasFDerivAt.const_smul (1 - v)).add
        (((hΓ i).differentiable (by simp) _).hasFDerivAt.const_smul v)).fderiv
    rw [e]
    set A := (1 - v) • L i + v • fderiv ℝ (Γ i) (s, 0)
    have hA1 : A (1, 0) = (1, 0) := by simp [A, L, h1]
    have hA2 : A (0, 1) = (0, 1) := by simp [A, L, h2, (hσc i).2.1]
    have him : (A (0, Complex.I)).2.im ≠ 0 := fun h => by
      have h' : (1 - v) * (σ i Complex.I).im + v * a i s = 0 := by simpa [A, L, a] using h
      have p1 := (hσc i).2.2.1
      have p2 := hsign i s
      rcases hv.1.eq_or_lt with rfl | hv0
      · simp only [sub_zero, one_mul, zero_mul, add_zero] at h'
        rw [h', mul_zero] at p1
        exact lt_irrefl 0 p1
      · have h0 := congrArg (a i 0 * ·) h'
        simp only [mul_zero] at h0
        nlinarith [mul_nonneg (sub_nonneg.2 hv.2) p1.le, mul_pos hv0 p2]
    have hinj : Injective A := (injective_iff_map_eq_zero A).2 fun ⟨t, w⟩ h => by
      have hdec : ((t, w) : ℝ × ℂ) = t • ((1 : ℝ), (0 : ℂ)) + w.re • ((0 : ℝ), (1 : ℂ)) +
          w.im • ((0 : ℝ), Complex.I) := by ext <;> simp
      rw [hdec, map_add, map_add, map_smul, map_smul, map_smul, hA1, hA2] at h
      have hw : w.im = 0 := by
        simpa [him] using congrArg (fun q : ℝ × ℂ => q.2.im) h
      rw [hw, zero_smul, add_zero] at h
      exact Prod.ext (by simpa using congrArg Prod.fst h)
        (Complex.ext (by simpa using congrArg (fun q : ℝ × ℂ => q.2.re) h) hw)
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 hinj⟩
  have hcore : ∀ v i s, Ψ v i (s, 0) = (s, 0) := fun v i s => by
    simp [Ψ, L, hΓ0, ← add_mul]
  have h := isGermJoined_comp hτ hS'.contMDiff hS'.periodic (S := univ)
    (fun i s w _ => hS'.mfderiv_bijective i (s, w))
    (fun i j s t w _ w' _ => hS'.injective i j s t w w') (Ψ := Ψ)
    (fun i => ((contDiff_const.sub contDiff_fst).smul ((L i).contDiff.comp contDiff_snd)).add
      (contDiff_fst.smul ((hΓ i).comp contDiff_snd)))
    (fun v i t w => by
      simp only [Ψ, hper, hLper, smul_add]
      rw [add_add_add_comm, ← add_smul, sub_add_cancel, one_smul])
    (fun v _ i s t e => by simpa [hcore] using e) hΨd (fun _ _ _ _ => mem_univ _)
    (fun v _ i b s t => by rw [hcore, ← hc]; exact hoff i b s t)
  have h0 : (fun i => S' i ∘ Ψ 0 i) = fun i (p : ℝ × ℂ) => S' i (p.1, σ i p.2) :=
    funext fun i => funext fun p => by simp [Ψ, L, Prod.map]
  rw [h0] at h
  refine IsGermJoined.trans ?_ h.symm
  obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ > (0 : ℝ), ∀ i, ρ ≤ r i := by
    have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, ρ ≤ r i :=
      eventually_all.2 fun i => nhdsWithin_le_nhds (Iic_mem_nhds (hr i))
    obtain ⟨ρ, h1, h2⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨ρ, h2, h1⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos hρ)] with δ hδ
  have e : shrink δ S = shrink δ fun i => S' i ∘ Ψ 1 i := funext fun i => funext fun p => by
    simp only [shrink, comp_apply, Ψ, sub_self, zero_smul, one_smul, zero_add]
    exact (hΓe i _ _ ((norm_squeezeMix_zero_lt hδ.1 _).trans (by linarith [hρr i, hδ.2]))).symm
  rw [e]
  exact Relation.EqvGen.refl _

end HandleCalculus

end
