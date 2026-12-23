/-
Lemmas only: the collapse of a collar on an open set exhausted by invariant compact sets.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Projection

/-!
# Collar retractions

Let a function and a field be smooth on an open set that is exhausted by compact sets which the
curves along the field do not leave, and let the field raise the function where it is at most
`c`.  The collar flows of the compact sets agree as long as they are used, so together they give
one map of the open set: it moves each point along a curve of the field in the open set to the level
given by a profile.

## Main results

* `FloerLinks.Detection.IsCollarFlow.eq_of_agree`: two collar flows agree in the collar.
* `FloerLinks.Detection.exists_collarRetraction`: the retraction of the open set.
-/

open Set Filter Topology
open scoped ContDiff Manifold

namespace FloerLinks.Detection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace IsCollarFlow

variable {f f' : E → ℝ} {W W' : E → E} {O K O' K' : Set E} {c₀ c c' : ℝ} {Θ Θ' : ℝ → E → E}

/-- **Two collar flows agree in the collar**, if their data agree there. -/
theorem eq_of_agree (h : IsCollarFlow f W O K c₀ c Θ) (h' : IsCollarFlow f' W' O' K' c₀ c' Θ')
    (hf : Differentiable ℝ f) (hKO : K ⊆ O') (hagree : ∀ y ∈ K, f' =ᶠ[𝓝 y] f ∧ W' y = W y)
    {x : E} (hx : x ∈ O) {t : ℝ} (ht : 0 ≤ t) (hle : f x + t ≤ c₀) : Θ' t x = Θ t x := by
  have hd : ∀ y, HasFDerivAt (fun p : ℝ × E => Θ' p.1 p.2)
      (fderiv ℝ (fun p : ℝ × E => Θ' p.1 p.2) ((0 : ℝ), y)) ((0 : ℝ), y) := fun y =>
    (h'.contDiff.differentiable (by simp) _).hasFDerivAt
  -- pulled back by the second flow, the first curve stands still
  have hzero : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun r => Θ' (-r) (Θ r x)) 0 (Ici s) s := by
    intro s hs
    set y := Θ s x with hy
    have hyK : y ∈ K := h.mem x hx s hs.1
    have hfy : f y = f x + s := h.level x hx s hs.1 (by linarith [hs.2])
    obtain ⟨hff, hWW⟩ := hagree y hyK
    obtain ⟨k, -, -, hk⟩ := h.velocity y
    -- the first velocity is the field divided by its slope
    have hvel : HasDerivWithinAt (fun r => Θ r x) ((fderiv ℝ f y (W y))⁻¹ • W y) (Ici s) s := by
      have hγ := hk s x rfl
      have h₁ : HasDerivAt (fun r => f (Θ r x)) (k * fderiv ℝ f y (W y)) s :=
        ((hf y).hasFDerivAt.comp_hasDerivAt_of_eq s hγ hy).congr_deriv (by simp)
      rcases hs.2.lt_or_eq with hst | hst
      · have h₂ : HasDerivWithinAt (fun r => f (Θ r x)) 1 (Ici s) s := by
          refine ((hasDerivWithinAt_id s _).const_add (f x)).congr_of_eventuallyEq ?_
            (by simpa using hfy)
          filter_upwards [inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hst)] with r hr
          simpa using h.level x hx r (hs.1.trans hr.1) (by linarith [mem_Iio.1 hr.2])
        have e := (uniqueDiffWithinAt_Ici s).eq_deriv _ h₁.hasDerivWithinAt h₂
        rw [← eq_inv_of_mul_eq_one_left e]
        exact hγ.hasDerivWithinAt
      · rcases hs.1.lt_or_eq with h0s | h0s
        · have h₂ : HasDerivWithinAt (fun r => f (Θ r x)) 1 (Icc 0 s) s := by
            refine ((hasDerivWithinAt_id s _).const_add (f x)).congr (fun r hr => ?_)
              (by simpa using hfy)
            simpa using h.level x hx r hr.1 (by linarith [hr.2])
          have e := (uniqueDiffOn_Icc h0s s (right_mem_Icc.2 h0s.le)).eq_deriv _
            h₁.hasDerivWithinAt h₂
          rw [← eq_inv_of_mul_eq_one_left e]
          exact hγ.hasDerivWithinAt
        · subst h0s
          have := h.velocity_eq x hx (by linarith)
          rw [show y = x from h.zero x]
          exact this.hasDerivWithinAt
    have hvel' : HasDerivAt (fun r => Θ' r y) ((fderiv ℝ f y (W y))⁻¹ • W y) 0 := by
      have := h'.velocity_eq y (hKO hyK)
        (by rw [hff.self_of_nhds, hfy]; linarith [hs.2])
      rwa [hff.fderiv_eq, hWW] at this
    set n := (fderiv ℝ f y (W y))⁻¹ • W y
    set D := fderiv ℝ (fun p : ℝ × E => Θ' p.1 p.2) ((0 : ℝ), y)
    have hD1 : D (1, 0) = n :=
      (HasFDerivAt.comp_hasDerivAt_of_eq (f := fun r : ℝ => (r, y)) (0 : ℝ) (hd y)
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y)) rfl).unique hvel'
    have hD2 : D (0, n) = n := by
      have h₁ := (hd y).comp y ((hasFDerivAt_const (0 : ℝ) y).prodMk (hasFDerivAt_id y))
      have h₂ : HasFDerivAt (fun z => Θ' 0 z) (ContinuousLinearMap.id ℝ E) y :=
        (hasFDerivAt_id y).congr_of_eventuallyEq (Eventually.of_forall h'.zero)
      simpa using congrArg (fun L => L n) (h₁.unique h₂)
    have hH : HasDerivWithinAt (fun r => Θ' (s - r) (Θ r x)) 0 (Ici s) s := by
      have hpair : HasDerivWithinAt (fun r => (s - r, Θ r x)) ((-1 : ℝ), n) (Ici s) s :=
        ((hasDerivWithinAt_id s _).const_sub s).prodMk hvel
      refine ((hd y).comp_hasDerivWithinAt_of_eq s hpair (by simp [hy])).congr_deriv ?_
      rw [show ((-1 : ℝ), n) = (-1 : ℝ) • ((1 : ℝ), (0 : E)) + ((0 : ℝ), n) by simp, map_add,
        map_smul, hD1, hD2]
      simp
    have hout : HasFDerivAt (Θ' (-s)) (fderiv ℝ (Θ' (-s)) (Θ' (s - s) y)) (Θ' (s - s) y) :=
      ((h'.contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
          _).hasFDerivAt
    refine ((hout.comp_hasDerivWithinAt s hH).congr_deriv (by simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun r => ?_) ?_
    · show Θ' (-r) (Θ r x) = Θ' (-s) (Θ' (s - r) (Θ r x))
      rw [← h'.add]; ring_nf
    · show Θ' (-s) (Θ s x) = Θ' (-s) (Θ' (s - s) (Θ s x))
      rw [sub_self, h'.zero]
  have hcont : ContinuousOn (fun r => Θ' (-r) (Θ r x)) (Icc 0 t) :=
    (h'.contDiff.continuous.comp ((continuous_neg).prodMk
      (h.contDiff.continuous.comp (continuous_id.prodMk continuous_const)))).continuousOn
  have e := constant_of_has_deriv_right_zero hcont
    (fun s hs => hzero s (Ico_subset_Icc_self hs)) t (right_mem_Icc.2 ht)
  simp only [neg_zero, h.zero, h'.zero] at e
  conv_lhs => rw [← e]
  rw [← h'.add, add_neg_cancel, h'.zero]

end IsCollarFlow

variable [FiniteDimensional ℝ E]

/-- A function that is smooth on an open set agrees near a compact subset with a smooth one. -/
theorem exists_contDiff_eq_near {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {U K : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hK : IsCompact K)
    (hKU : K ⊆ U) : ∃ f' : E → F, ContDiff ℝ ∞ f' ∧ (∀ y ∈ K, f' =ᶠ[𝓝 y] f) ∧
      ∃ σ : E → ℝ, Continuous σ ∧ (∀ y, 0 ≤ σ y) ∧ ∀ y, f' y = σ y • f y := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨T, hT, hKT, hTU⟩ := exists_compact_between hK hU hKU
  obtain ⟨σ, hσ1, hσ0, hσI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ, E)) (n := (⊤ : ℕ∞)) hK.isClosed hKT
  refine ⟨fun y => σ y • f y, contDiff_iff_contDiffAt.2 fun y => ?_, fun y hy => ?_,
    σ, σ.contMDiff.continuous, fun y => (hσI y).1, fun y => rfl⟩
  · by_cases hy : y ∈ U
    · exact σ.contMDiff.contDiff.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hy))
    · exact (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
        (eventually_of_mem (hT.isClosed.isOpen_compl.mem_nhds fun h => hy (hTU h)) fun z hz => by
          simp [hσ0 z hz])
  · exact (hσ1.filter_mono (nhds_le_nhdsSet hy)).mono fun z hz => by simp [hz]

/-- **The retraction of a collar.** -/
theorem exists_collarRetraction {f : E → ℝ} {W : E → E} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hW : ContDiffOn ℝ ∞ W U) {K : ℕ → Set E}
    (hK : ∀ n, IsCompact (K n)) (hKU : ∀ n, K n ⊆ U) (hnest : ∀ n, K n ⊆ interior (K (n + 1)))
    {V : Set E} (hV : IsOpen V) (hcover : ∀ x ∈ V, ∃ n, x ∈ interior (K n))
    {b c₀ c : ℝ} (hb : b < c₀) (hc : c₀ < c) (hfix : ∀ x ∈ U, x ∉ V → c ≤ f x)
    (hpos : ∀ n, ∀ x ∈ K n, f x ≤ c → 0 < fderiv ℝ f x (W x))
    (hstay : ∀ (n : ℕ) (γ : ℝ → E) (k : ℝ → ℝ), Continuous k → (∀ t, 0 ≤ k t) →
      (∀ t, HasDerivAt γ (k t • W (γ t)) t) → γ 0 ∈ K n → ∀ t, 0 ≤ t → γ t ∈ K n) :
    ∃ (ψ : ℝ → ℝ) (r : E → E), Monotone ψ ∧ (∀ y, b < y → 0 < deriv ψ y) ∧
      (∀ y, y ≤ b → ψ y = ψ b) ∧ b < ψ b ∧ ψ b < c₀ ∧ ContDiffOn ℝ ∞ r U ∧
      (∀ x ∈ U, c₀ ≤ f x → r x = x) ∧
      ∀ x ∈ U, f x < c₀ → r x ∈ U ∧ f (r x) = ψ (f x) ∧ ψ (f x) < c₀ ∧
        (∀ u, fderiv ℝ f (r x) u = 0 → ∃ w, fderiv ℝ f x w = 0 ∧ fderiv ℝ r x w = u) ∧
        (f x ≤ b → fderiv ℝ r x (W x) = 0) ∧
        (b < f x → Function.Injective (fderiv ℝ r x)) ∧
        ∃ (τ : ℝ) (γ : ℝ → E), 0 ≤ τ ∧ γ 0 = x ∧ γ τ = r x ∧
          ∀ t ∈ Icc 0 τ, γ t ∈ U ∧ ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • W (γ t)) t := by
  classical
  obtain ⟨ψ, hψ, hmono, hle, hid, hflat, hinc, hbψ, hψc⟩ := exists_collarProfile hb
  have hψlt : ∀ y, y < c₀ → ψ y < c₀ := fun y hy => by
    rcases le_or_gt y b with h | h
    · rw [(hflat y h).2]; exact hψc
    · refine ((strictMonoOn_of_deriv_pos (convex_Ici y) hψ.continuous.continuousOn fun z hz => ?_)
        self_mem_Ici (mem_Ici.2 hy.le) hy).trans_eq (hid c₀ le_rfl)
      rw [interior_Ici] at hz
      exact hinc z (h.trans hz)
  choose f' hf' hff' _ using fun n => exists_contDiff_eq_near hU hf (hK n) (hKU n)
  choose W' hW' hWW' σ hσ hσ0 hWσ using fun n => exists_contDiff_eq_near hU hW (hK n) (hKU n)
  have hflow : ∀ n, ∃ Θ, IsCollarFlow (f' n) (W' n) (interior (K n)) (K n) c₀ c Θ := fun n =>
    exists_isCollarFlow (hf' n) (hW' n) (hK n) hc (fun x hx hxc => by
        rw [(hff' n x hx).fderiv_eq, (hWW' n x hx).self_of_nhds]
        exact hpos n x hx ((hff' n x hx).self_of_nhds ▸ hxc))
      fun γ k hk hk0 hγ hγ0 => hstay n γ (fun t => k t * σ n (γ t))
        (hk.mul ((hσ n).comp (continuous_iff_continuousAt.2 fun s => (hγ s).continuousAt)))
        (fun t => mul_nonneg (hk0 t) (hσ0 n _))
        (fun t => (hγ t).congr_deriv (by rw [hWσ, smul_smul])) (interior_subset hγ0)
  choose Θ hΘ using hflow
  have hval : ∀ n, ∀ x ∈ K n, f' n x = f x := fun n x hx => (hff' n x hx).self_of_nhds
  have hmono' : ∀ m n, n < m → K n ⊆ interior (K m) := fun m n hnm => by
    induction m with
    | zero => omega
    | succ m ih =>
      rcases (Nat.lt_succ_iff.1 hnm).lt_or_eq with h | h
      · exact ((ih h).trans interior_subset).trans (hnest m)
      · exact h ▸ hnest m
  have hagree : ∀ n m, n < m → ∀ x ∈ interior (K n), ∀ t, 0 ≤ t → f x + t ≤ c₀ →
      Θ m t x = Θ n t x := fun n m hnm x hx t ht hle => by
    refine (hΘ n).eq_of_agree (hΘ m) ((hf' n).differentiable (by simp)) (hmono' m n hnm)
      (fun y hy => ?_) hx ht (by rwa [hval n x (interior_subset hx)])
    have hy' := interior_subset (hmono' m n hnm hy)
    exact ⟨(hff' m y hy').trans (hff' n y hy).symm,
      (hWW' m y hy').self_of_nhds.trans (hWW' n y hy).self_of_nhds.symm⟩
  let r : E → E := fun x =>
    if hx : x ∈ V then Θ (Nat.find (hcover x hx)) (ψ (f x) - f x) x else x
  have hrfix : ∀ x, c₀ ≤ f x → r x = x := fun x hx => by
    simp only [r]
    split_ifs
    · rw [hid _ hx, sub_self, (hΘ _).zero]
    · rfl
  have hloc : ∀ x ∈ V, ∀ n, x ∈ interior (K n) →
      r x = Θ n (ψ (f' n x) - f' n x) x := fun x hxV n hn => by
    rw [hval n x (interior_subset hn)]
    simp only [r, dif_pos hxV]
    set m := Nat.find (hcover x hxV)
    have hm : x ∈ interior (K m) := Nat.find_spec (hcover x hxV)
    rcases le_or_gt c₀ (f x) with h | h
    · rw [hid _ h, sub_self, (hΘ _).zero, (hΘ _).zero]
    have ht : 0 ≤ ψ (f x) - f x := sub_nonneg.2 (hle _)
    have hle' : f x + (ψ (f x) - f x) ≤ c₀ := by linarith [hψlt _ h]
    rcases lt_trichotomy m n with h' | h' | h'
    · exact (hagree m n h' x hm _ ht hle').symm
    · rw [h']
    · exact hagree n m h' x hn _ ht hle'
  have hnear : ∀ x ∈ V, ∀ n, x ∈ interior (K n) →
      r =ᶠ[𝓝 x] fun y => Θ n (ψ (f' n y) - f' n y) y := fun x hxV n hn =>
    eventually_of_mem ((hV.inter isOpen_interior).mem_nhds ⟨hxV, hn⟩)
      fun y hy => hloc y hy.1 n hy.2
  have hsmooth : ContDiffOn ℝ ∞ r U := fun x hx => by
    by_cases hxV : x ∈ V
    · obtain ⟨n, hn⟩ := hcover x hxV
      exact (((hΘ n).contDiff_collarMap (hf' n) hψ).contDiffAt.congr_of_eventuallyEq
        (hnear x hxV n hn)).contDiffWithinAt
    · refine (contDiffAt_id.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [(hf.continuousOn.continuousAt (hU.mem_nhds hx)).eventually
        (lt_mem_nhds (hc.trans_le (hfix x hx hxV)))] with y hy
      exact hrfix y hy.le
  refine ⟨ψ, r, hmono, hinc, fun y hy => (hflat y hy).2, hbψ, hψc, hsmooth,
    fun x _ hx => hrfix x hx, fun x hx hlt => ?_⟩
  have hxV : x ∈ V := by_contra fun h => by linarith [hfix x hx h]
  obtain ⟨n, hn⟩ := hcover x hxV
  have hxK := interior_subset hn
  have hfd : Differentiable ℝ (f' n) := (hf' n).differentiable (by simp)
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hlt' : ψ (f' n x) < c₀ := by rw [hval n x hxK]; exact hψlt _ hlt
  have hrK : r x ∈ K n := by
    rw [hloc x hxV n hn]; exact (hΘ n).collarMap_mem (hle _) hn
  have hfr : fderiv ℝ r x = fderiv ℝ (fun y => Θ n (ψ (f' n y) - f' n y) y) x :=
    (hnear x hxV n hn).fderiv_eq
  refine ⟨hKU n hrK, ?_, hψlt _ hlt, fun u hu => ?_, fun hxb => ?_, fun hbx => ?_,
    ψ (f' n x) - f' n x, fun t => Θ n t x, sub_nonneg.2 (hle _), (hΘ n).zero x,
    (hloc x hxV n hn).symm, fun t ht => ⟨hKU n ((hΘ n).mem x hn t ht.1), ?_⟩⟩
  · rw [← hval n _ hrK, hloc x hxV n hn, (hΘ n).apply_collarMap (hle _) hn hlt'.le, hval n x hxK]
  · rw [← (hff' n _ hrK).fderiv_eq, hloc x hxV n hn] at hu
    obtain ⟨w, hw, hwu⟩ := (hΘ n).collarMap_tangent hfd hψd hle isOpen_interior hn hlt' hu
    exact ⟨w, by rwa [(hff' n x hxK).fderiv_eq] at hw, by rw [hfr, hwu]⟩
  · rw [hfr, ← (hWW' n x hxK).self_of_nhds]
    exact (hΘ n).collarMap_field hfd hψd hle isOpen_interior hn hlt'
      (by rw [hval n x hxK]; exact (hflat _ hxb).1)
  · rw [hfr]
    exact (hΘ n).collarMap_injective hfd hψd hle isOpen_interior hn hlt'
      (by rw [hval n x hxK]; exact (hinc _ hbx).ne')
  · obtain ⟨k, hk, -, hk'⟩ := (hΘ n).velocity (Θ n t x)
    exact ⟨k * σ n (Θ n t x), mul_nonneg hk (hσ0 n _),
      (hk' t x rfl).congr_deriv (by rw [hWσ, smul_smul])⟩

end FloerLinks.Detection
