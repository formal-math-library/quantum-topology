/-
Problems with pieces put in at their punctures are stars of these pieces.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.AffineTargets
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Spaces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Planted
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StarCalculus

/-!
# Problems with inserted pieces

Problems with one end are put in at the punctures of a problem at a small scale `ε`.  The result is
a problem with one end, and a star with these pieces.

## Main results

* `KnotContact.DiscProblem.HasEnds.image_planted_mem`,
  `KnotContact.DiscProblem.HasEnds.isOver_planted`: planted problems have one end.
* `KnotContact.DiscProblem.exists_isStar_filled`: problems with inserted pieces are stars.
* `KnotContact.DiscProblem.hasSign_iff_filled`: the sign of a disc is that of the problem with the
  inserted operators as pieces.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- A patched map is smooth if its parts are. -/
private theorem IsApart.contDiffOn {ι E V : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : E → V} {x : ι → E}
    {F : ι → E → V} {κ : ι → ℝ} {r : ℝ} {S : Set E} (h : IsApart x κ r)
    (hf : ContDiffOn ℝ ∞ f (S \ range x)) (hg : ContDiffOn ℝ ∞ g S)
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) S) : ContDiffOn ℝ ∞ (patched f x F g κ r) S :=
  (contDiffOn_patched (Y := ℝ) (F := fun i _ => F i) (κ := fun i _ => κ i) (r := fun _ => r) hf hg
    (fun i => (hF i).comp contDiffOn_snd fun _ hp => hp.2) (fun _ => contDiff_const) contDiff_const
    fun _ => h).comp (contDiff_prodMk_right (0 : ℝ)).contDiffOn fun _ hs => ⟨mem_univ _, hs⟩

/-- The blocks of a list, one after the other. -/
theorem ofFn_finSigmaFinEquiv {α : Type*} {m : ℕ} {b : Fin m → ℕ} (f : ∀ i, Fin (b i) → α) :
    (List.ofFn fun j => f (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2) =
      (List.ofFn fun i => List.ofFn (f i)).flatten := by
  induction m with
  | zero => exact (List.length_eq_zero_iff.1 (by simp)).trans (by simp)
  | succ m ih =>
    have h1 (i : Fin m) (l : Fin (b i.castSucc)) : finSigmaFinEquiv.symm
        (Fin.cast (Fin.sum_univ_castSucc b).symm (Fin.castAdd _ (finSigmaFinEquiv ⟨i, l⟩))) =
          ⟨i.castSucc, l⟩ := by
      rw [Equiv.symm_apply_eq]
      ext
      rw [Fin.val_cast, Fin.val_castAdd, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
      rfl
    have h2 (l : Fin (b (Fin.last m))) : finSigmaFinEquiv.symm
        (Fin.cast (Fin.sum_univ_castSucc b).symm (Fin.natAdd _ l)) = ⟨Fin.last m, l⟩ := by
      rw [Equiv.symm_apply_eq]
      ext
      rw [Fin.val_cast, Fin.val_natAdd, finSigmaFinEquiv_apply]
      rfl
    rw [List.ofFn_succ_last, List.flatten_concat, ← ih, ← List.ofFn_fin_append,
      List.ofFn_congr (Fin.sum_univ_castSucc b)]
    congr 1
    funext j
    refine Fin.addCases (fun j => ?_) (fun l => ?_) j
    · obtain ⟨a, rfl⟩ := finSigmaFinEquiv.surjective j
      rw [Fin.append_left, h1, Equiv.symm_apply_apply]
    · rw [Fin.append_right, h2]

namespace DiscProblem

variable {P : DiscProblem} {k : ℤ} {top : EndOperator} {C : Fin P.arity → EndOperator} {n : ℕ}
  {Q : Fin n → (ℂ → Vec) → ℝ} {Z : Fin P.arity → EndProblem} {y lam κ : Fin P.arity → ℝ} {r : ℝ}

/-- Images that vanish near the ends are admitted right-hand sides without punctures. -/
theorem HasEnds.image_mem (h : P.HasEnds top C) {j : Fin P.unknowns}
    (hj : P.image j ∈ discTargets P.puncture) :
    P.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) := by
  obtain ⟨η, hη, h0⟩ := h.image_eq_zero
  obtain ⟨h1, h2, -, h3⟩ := hj
  refine ⟨fun z hz => h1 z fun h => hz ?_, fun z hz => ?_, fun i => i.elim0, h3⟩
  · exact ⟨h.1, fun i => i.elim0⟩
  · rw [puncturedHalf_elim0] at hz ⊢
    by_cases hi : ∃ i, z = P.puncture i
    · obtain ⟨i, rfl⟩ := hi
      refine (contDiffWithinAt_const (c := (0 : Vec))).congr_of_eventuallyEq ?_
        (h0 j _ (.inr ⟨i, by simp [hη.le]⟩))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (P.puncture i : ℂ) hη)]
        with w hw using h0 j w (.inr ⟨i, by rwa [← dist_eq_norm]⟩)
    · have hz' : z ∈ puncturedHalf P.puncture := ⟨hz, not_exists.1 hi⟩
      exact (h2 z hz').mono_of_mem_nhdsWithin (puncturedHalf_mem_nhdsWithin hz')

/-- The images of planted problems are admitted right-hand sides. -/
theorem HasEnds.image_planted_mem (h : P.HasEnds top C)
    (hP : ∀ j, P.image j ∈ discTargets P.puncture) (hlam : ∀ i, 0 < lam i)
    (hZ : ∀ i j, (Z i).image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ))
    (j : Fin (P.planted top Q Z y lam κ r).unknowns) :
    (P.planted top Q Z y lam κ r).image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) := by
  dsimp only [planted]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.append_left]
    exact h.image_mem (hP j)
  · rw [Fin.append_right]
    set x := finSigmaFinEquiv.symm j
    have h1 (z : ℂ) : (z - y x.1) / lam x.1 =
        (-(lam x.1)⁻¹ * y x.1 : ℝ) + ((lam x.1)⁻¹ : ℝ) * z := by
      push_cast
      ring
    simp only [h1]
    exact (discTargetSpace _).smul_mem _
      (affine_mem_discTargets (hZ x.1 x.2) (inv_pos.2 (hlam x.1)) _)

/-- Planted problems have one end, if their boundary condition is totally real. -/
theorem HasEnds.isOver_planted (h : P.HasEnds top C)
    (hP : ContDiffOn ℝ ∞ P.potential (puncturedHalf P.puncture)) (htop : top.toProblem.IsOver top)
    (hZ : ∀ i, (Z i).IsOver (C i)) (hlam : ∀ i, 0 < lam i) (hκ : IsApart P.puncture κ r)
    (hr : 0 < r) (hR : ∀ s, LinearIndependent ℂ fun j =>
      (P.planted top Q Z y lam κ r).frame s (Pi.single j 1)) :
    (P.planted top Q Z y lam κ r).IsOver top := by
  have hF : (P.planted top Q Z y lam κ r).frame = patched P.frame P.puncture
    (fun i s => (Z i).frame ((s - y i) / lam i)) top.frame κ r := rfl
  have hB : (P.planted top Q Z y lam κ r).potential =
    patched P.potential (fun i => (P.puncture i : ℂ))
      (fun i z => (lam i)⁻¹ • (Z i).potential ((z - y i) / lam i)) top.potential κ r := rfl
  refine ⟨?_, hR, ?_, r⁻¹, fun s hs => ?_, fun z hz hz' => ?_⟩
  · rw [hF]
    exact contDiffOn_univ.1 (hκ.contDiffOn
      (h.contDiffOn_frame.mono fun s hs i h => hs.2 ⟨i, h.symm⟩)
      htop.contDiff_frame.contDiffOn fun i => ((hZ i).contDiff_frame.comp (by fun_prop)).contDiffOn)
  · rw [hB]
    refine hκ.ofReal.contDiffOn (hP.mono fun z hz => ⟨hz.1, fun i h => hz.2 ⟨i, h.symm⟩⟩)
      htop.contDiffOn_potential fun i => ?_
    refine ContDiffOn.const_smul _ ((hZ i).contDiffOn_potential.comp (by fun_prop) fun z hz => ?_)
    show 0 ≤ ((z - y i) / lam i).im
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact div_nonneg hz (hlam i).le
  · rw [hF]
    exact hκ.patched_eq_top (by rwa [Real.norm_eq_abs, ← div_le_iff₀ hr, one_div])
  · rw [hB]
    exact hκ.ofReal.patched_eq_top (by rwa [← div_le_iff₀ hr, one_div])

/-- Pieces that are put in at a small scale are planted. -/
private theorem exists_isPlanting (C : Fin P.arity → EndOperator) (A L : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ Z : Fin P.arity → EndProblem,
      (∀ i, (∀ s : ℝ, A ≤ |s| → (Z i).frame s = (C i).frame s) ∧
        ∀ z ∈ upperHalf, A ≤ ‖z‖ → (Z i).potential z = (C i).potential z) →
      P.IsPlanting C Z P.puncture (fun _ => ε ^ 2) (fun _ => ε * √ε) (fun _ => ε) ε L c := by
  have h2 (b : ℝ) {c : ℝ} (hc : 0 < c) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), b * √ε < c := by
    have h : Tendsto (fun ε : ℝ => b * √ε) (𝓝 0) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0).const_mul b
    exact (h.mono_left nhdsWithin_le_nhds).eventually_lt_const hc
  refine mem_nhdsGT_iff_exists_Ioo_subset.1 ?_
  filter_upwards [Ioo_mem_nhdsGT hc, h2 1 hc, h2 (Real.exp L) one_pos,
    h2 (2 * A * Real.exp L) one_pos] with ε h1 h3 h4 h5 Z hZ
  have h0 : 0 < ε := h1.1
  have hq := Real.mul_self_sqrt h0.le
  have hsq : 0 < √ε := Real.sqrt_pos.2 h0
  have hsq' : ε ^ 2 = √ε * (ε * √ε) := by linear_combination -ε * hq
  have hfar {z : ℂ} (hz : Real.exp (-L) * (ε * √ε) ≤ 2 * ε ^ 2 * ‖z‖) : A < ‖z‖ := by
    have h6 := mul_le_mul_of_nonneg_left hz (Real.exp_pos L).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, hsq'] at h6
    have h7 : 1 ≤ 2 * ‖z‖ * Real.exp L * √ε :=
      le_of_mul_le_mul_right (by linarith) (mul_pos h0 hsq)
    have h8 : 0 < Real.exp L * √ε := by positivity
    by_contra h
    nlinarith
  refine ⟨fun _ => pow_pos h0 2, fun _ => ?_, fun i => ?_, fun _ => by nlinarith, fun _ => h1.2.le,
    h0, h1.2.le, fun i => ⟨fun s hs => ?_, fun s hs => ?_, fun z hz => ?_⟩⟩
  · rw [hsq']
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rw [sub_self, abs_zero]
    positivity
  · rw [(hZ i).1 s (by simpa using (hfar hs.1).le), sub_self, norm_zero]
    exact hc.le
  · have h6 : (Z i).frame =ᶠ[𝓝 s] (C i).frame := by
      have h7 : A < |s| := by simpa using hfar hs.1
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h7)] with t ht
        using (hZ i).1 t ht.le
    rw [h6.deriv_eq, sub_self, norm_zero, mul_zero]
    exact hc.le
  · rw [(hZ i).2 z hz.1.2 (hfar hz.1.1).le, sub_self, norm_zero, mul_zero]
    exact hc.le

/-- **Problems with inserted pieces are stars** at small scales. -/
theorem exists_isStar_filled (hP : P.HasIndex k) (hends : P.HasEnds top C)
    (htop : top.IsFramed P.radial) {r : Fin P.arity → Vec} (hC : ∀ i, (C i).IsFramed (r i))
    {X : Finset ℂ} (hX : P.IsMarkedBy X) (Q : Fin n → (ℂ → Vec) → ℝ) (A Λ : ℝ) {η : ℝ}
    (hη : 0 < η) : ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ Z : Fin P.arity → EndProblem,
      (∀ i, (Z i).IsOver (C i) ∧ (∀ j, (Z i).image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) ∧
        (∀ s : ℝ, A ≤ |s| → (Z i).frame s = (C i).frame s) ∧
        ∀ z ∈ upperHalf, A ≤ ‖z‖ → (Z i).potential z = (C i).potential z) →
      let R := P.filled top Q Z ε
      R.IsOver top ∧ (∀ j, R.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) ∧
        ∃ eU eQ, P.IsStar X Q Z P.puncture (fun _ => ε ^ 2) (fun _ => ε * √ε) Λ η R eU eQ := by
  have hover {E : EndOperator} {r : Vec} (hE : E.IsFramed r) : E.toProblem.IsOver E :=
    ⟨hE.1, hE.2.1, hE.2.2.1, 0, fun _ _ => rfl, fun _ _ _ => rfl⟩
  obtain ⟨-, himg, Φ, T, m, hΦ, -⟩ := hP
  obtain ⟨B, hB⟩ := hends.exists_isTameFrame hX ⟨_, hover htop⟩ fun i => ⟨_, hover (hC i)⟩
  obtain ⟨c, hc, hcη, hcB⟩ : ∃ c > 0, c ≤ η ∧ 4 * B * c < 1 := by
    refine ⟨min η (4 * |B| + 1)⁻¹, by positivity, min_le_left _ _, ?_⟩
    have h1 : (4 * |B| + 1) * min η (4 * |B| + 1)⁻¹ ≤ 1 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (mul_inv_cancel₀ (by positivity))
    have h2 : 0 < min η (4 * |B| + 1)⁻¹ := by positivity
    nlinarith [le_abs_self B]
  obtain ⟨c₀, hc₀, hstar⟩ := hends.exists_isStar_planted (Q := Q) hΦ.injective_puncture hX htop.1
    (fun i => (hC i).2.2.1.continuousOn) |Λ| hc
  obtain ⟨hap, hstar⟩ := hstar (c₀ / 2) ⟨half_pos hc₀, half_lt_self hc₀⟩
  obtain ⟨ε₀, hε₀, hpl⟩ := exists_isPlanting C A |Λ| (half_pos hc₀)
  refine ⟨ε₀, hε₀, fun ε hε Z hZ => ?_⟩
  have hpl := hpl ε hε Z fun i => (hZ i).2.2
  have h := hstar (fun i => (hZ i).1) hpl
  dsimp only
  rw [filled_eq_planted]
  exact ⟨hends.isOver_planted hΦ.contDiffOn_potential (hover htop) (fun i => (hZ i).1) hpl.pos
    (hpl.isApart hap) hε.1 (h.totallyReal hX hB hcB (abs_nonneg Λ) fun i => (hZ i).1.totallyReal),
    hends.image_planted_mem himg hpl.pos fun i => (hZ i).2.1, _, _, h.mono (le_abs_self Λ) hcη⟩

/-- Inserted operators are inserted pieces without unknowns. -/
theorem capped_eq_filled (Q : Fin n → (ℂ → Vec) → ℝ) (ε : ℝ) :
    P.capped top C Q ε = P.filled top Q (fun i => (C i).toProblem) ε := by
  have h1 : List.ofFn P.image =
      List.ofFn (P.filled top Q (fun i => (C i).toProblem) ε).image := by
    dsimp only [filled]
    rw [List.ofFn_fin_append, List.self_eq_append_right]
    exact List.length_eq_zero_iff.1 (List.length_ofFn.trans (Finset.sum_eq_zero fun _ _ => rfl))
  have h2 : List.ofFn (P.cappedForms C Q ε).get =
      List.ofFn (P.filled top Q (fun i => (C i).toProblem) ε).form := by
    dsimp only [filled]
    rw [List.ofFn_fin_append, List.ofFn_get]
    exact congrArg _ (ofFn_finSigmaFinEquiv fun i l (ξ : ℂ → Vec) =>
      (C i).forms l fun ζ => ξ (insertedPoint (P.puncture i) ε ζ)).symm
  exact congrArg₂ (fun (p : Σ n, Fin n → ℂ → Vec) (q : Σ n, Fin n → (ℂ → Vec) → ℝ) =>
    (⟨P.cappedFrame top C ε, P.cappedPotential top C ε, p.1, p.2, q.1, q.2⟩ : EndProblem))
    (List.ofFn_inj'.1 h1) (List.ofFn_inj'.1 h2)

/-- The sign of a disc is that of the problem with the inserted operators as pieces. -/
theorem hasSign_iff_filled (Q : Fin n → (ℂ → Vec) → ℝ) (σ : ℤˣ) : P.HasSign top C Q σ ↔
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      (P.filled top Q (fun i => (C i).toProblem) ε).HasSign top P.radial σ := by
  simp only [hasSign_iff, capped_eq_filled]

end DiscProblem

end KnotContact

end
