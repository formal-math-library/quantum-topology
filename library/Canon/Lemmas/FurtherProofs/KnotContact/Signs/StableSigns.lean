/-
Framings with the same equations keep their relative sign when operators are glued in.
-/
import Canon.Lemmas.Analysis.SignCount
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.GluedFramings

/-!
# Stable signs

Two framings of a linear problem with the same equations are joined by framings, up to a matrix that
does not depend on the operator.  These also frame the problem with operators glued in at its
punctures, so the relative sign is the same there.

## Main definitions

* `KnotContact.DiscProblem.HasStableSign`: relative signs that survive when operators are glued in.

## Main results

* `KnotContact.DiscProblem.hasStableSign_of_equations`: framings with the same equations.
-/

open Set Filter Topology SingularInstanton

noncomputable section

namespace KnotContact

/-- A multiple of one map may be added to another so that the sum vanishes nearby only where the
first map vanishes. -/
theorem exists_smul_eventuallyEq {f g h : ℂ → Vec} (hf : ContinuousOn f upperHalf)
    (h0 : ∀ z ∉ upperHalf, f z = 0) (hh : ∀ z, f z ≠ 0 → h z = f z) :
    ∃ t : ℝ, ∀ z, g + t • h =ᶠ[𝓝 z] 0 → f z = 0 := by
  by_contra! H
  let S : ℝ → Set ℂ := fun t => {z | (g + t • h) z = 0 ∧ f z ≠ 0}
  refine not_countable_univ (α := ℝ) (PairwiseDisjoint.countable_of_nonempty_interior (s := S)
    (fun t _ t' _ ht => disjoint_left.2 fun z hz hz' => ?_) fun t _ => ?_)
  · have h1 : (t - t') • f z = 0 := by
      rw [sub_smul, ← hh z hz.2, sub_eq_zero]
      exact add_left_cancel (hz.1.trans hz'.1.symm)
    exact (smul_eq_zero.1 h1).elim (fun h => ht (sub_eq_zero.1 h)) hz.2
  · obtain ⟨z, hz, hfz⟩ := H t
    have hzu : z ∈ upperHalf := by
      by_contra h
      exact hfz (h0 z h)
    have hclosure : z ∈ closure {z : ℂ | 0 < z.im} := by
      rwa [Complex.closure_setOfPred_lt_im]
    have : (𝓝[{z : ℂ | 0 < z.im}] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hclosure
    have h1 : ∀ᶠ w in 𝓝[{z : ℂ | 0 < z.im}] z, 0 < w.im ∧ g + t • h =ᶠ[𝓝 w] 0 ∧ f w ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hz.eventuallyEq_nhds,
        ((hf z hzu).mono fun w (hw : 0 < w.im) => hw.le).eventually_ne hfz] with w h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨w, hw, hgw, hfw⟩ := h1.exists
    have hu : upperHalf ∈ 𝓝 w := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw] with v hv
      exact le_of_lt hv
    refine ⟨w, mem_interior_iff_mem_nhds.2 ?_⟩
    filter_upwards [hgw, (hf.continuousAt hu).eventually_ne hfw] with v h1 h2 using ⟨h1, h2⟩

/-- The operator is linear on the admitted sections. -/
theorem isLinearMap_dbarOperator {k : ℕ} {x : Fin k → ℝ} {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {r : Vec}
    {B : ℂ → Vec →L[ℝ] Vec} : IsLinearMap ℝ fun u : discSectionSpace x F r => dbarOperator x B u :=
  ⟨fun u v => dbarOperator_add u.2.2.1 v.2.2.1, fun c u => dbarOperator_smul u.2.2.1 c⟩

namespace DiscProblem

variable {P : DiscProblem} {k : ℤ} {top : EndOperator} {C : Fin P.arity → EndOperator}
  {r : Fin P.arity → Vec}

theorem isLinearMap_operator (P : DiscProblem) :
    IsLinearMap ℝ fun u : discSectionSpace P.puncture P.frame P.radial => P.operator u :=
  isLinearMap_dbarOperator

/-- The vectors of a framing may be changed by images of sections on which the equations vanish. -/
theorem Frames.of_eq_add {m n : ℕ} {ψ ψ' v : Fin m → ℂ → Vec} {Q : (ℂ → Vec) → Fin n → ℝ}
    (h : P.Frames ψ Q) (hψ' : ∀ j, ψ' j ∈ discTargets P.puncture)
    (hv : ∀ j, v j ∈ P.sections ∧ Q (v j) = 0) (c : Fin m → ℝ)
    (he : ∀ j, ψ' j = ψ j + c j • P.operator (v j)) : P.Frames ψ' Q :=
  isFraming_of_eq_add (U0 := discSectionSpace P.puncture P.frame P.radial)
    (T0 := discTargetSpace P.puncture) P.isLinearMap_operator h hψ' (v := fun j => c j • v j)
    (fun j => ⟨Submodule.smul_mem _ _ (hv j).1,
      (h.2.2.2.1 _ _ (hv j).1).trans ((congrArg _ (hv j).2).trans (smul_zero _))⟩)
    fun j => by rw [he, operator, dbarOperator_smul (hv j).1.2.1, add_comm]

theorem isLinearMap_glued (top : EndOperator) (hC : ∀ i, (C i).IsCap (r i)) (ε : ℝ) :
    IsLinearMap ℝ fun u : P.gluedSections top hC ε =>
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) (P.cappedPotential top C ε) u :=
  ⟨fun u v => dbarOperator_add u.2.1.2.1 v.2.1.2.1, fun c u => dbarOperator_smul u.2.1.2.1 c⟩

/-- Local admitted right-hand sides are bounded. -/
theorem exists_norm_le {x : Fin 0 → ℝ} {f : ℂ → Vec} (hf : f ∈ discTargets x)
    (h : f ∈ localMaps x) : ∃ M, ∀ z, ‖f z‖ ≤ M := by
  obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.1 h.2
  have hK : IsCompact (upperHalf ∩ Metric.closedBall 0 R) :=
    (isCompact_closedBall 0 R).inter_left (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hf.2.1.continuousOn.mono fun z hz => ⟨hz.1, fun i => i.elim0⟩)
  refine ⟨max M 0, fun z => ?_⟩
  by_cases hz : z ∈ upperHalf ∧ ‖z‖ ≤ R
  · exact (hM z ⟨hz.1, mem_closedBall_zero_iff.2 hz.2⟩).trans (le_max_left _ _)
  · have h0 : f z = 0 := by
      by_cases hz' : z ∈ upperHalf
      · exact hR (le_of_not_ge fun h => hz ⟨hz', h⟩)
      · exact hf.1 z fun h => hz' h.1
    rw [h0, norm_zero]
    exact le_max_right _ _

/-- Framings frame the glued problems also when their vectors move a little in the directions of
images. -/
theorem eventually_framesGlued_add (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C) {m n : ℕ} {ψ u : Fin m → ℂ → Vec}
    {Q : (ℂ → Vec) → Fin n → ℝ} (hψ : ∀ j, ψ j ∈ localMaps P.puncture) (h : P.Frames ψ Q)
    (hu : ∀ j, u j ∈ P.sections ∧ Q (u j) = 0) (hκ : ∀ j,
      P.operator (u j) ∈ localMaps P.puncture ∧ P.operator (u j) ∈ discTargets P.puncture) :
    ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝 0,
      P.FramesGlued top hC p.1 (fun j => ψ j + p.2 • P.operator (u j)) Q := by
  obtain ⟨A, hA, hAx, hAQ⟩ := exists_finite_of_mem_discForms h.2.1
  obtain ⟨c, hκ0, hc⟩ := ((eventually_all.2 fun j => eventually_of_mem_localMaps (hκ j).1).and
    self_mem_nhdsWithin).exists
  let B : Set ℂ := {z | c * ‖z‖ ≤ 1 ∧ ∀ i, c ≤ ‖z - P.puncture i‖}
  have hB : IsCompact B := by
    refine (isCompact_closedBall (0 : ℂ) c⁻¹).of_isClosed_subset (IsClosed.and
      (isClosed_le (by fun_prop) continuous_const) ?_) fun z hz => ?_
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
    · rw [mem_closedBall_zero_iff, ← one_div, le_div_iff₀' hc]
      exact hz.1
  obtain ⟨χ, hχ, hχ1, hχ0, hχ'⟩ := exists_cutOff (hA.isCompact.union hB)
    (finite_range fun i => (P.puncture i : ℂ)) (disjoint_left.2 fun z hz ⟨i, hi⟩ => by
      rcases hz with hz | hz
      · exact (hAx hz).2 i hi.symm
      · have h1 := hz.2 i
        rw [← hi, sub_self, norm_zero] at h1
        exact h1.not_gt hc)
  let v : Fin m → ℂ → Vec := fun j z => χ z • u j z
  have hv : ∀ j, v j ∈ localMaps P.puncture ∧ v j ∈ P.sections := fun j =>
    smul_mem_discSections (hu j).1 hχ (fun i => hχ0 _ (mem_range_self i)) hχ'
  have hQv : ∀ j, Q (v j) = 0 := fun j => (hAQ _ _ fun z hz => by
    simp [v, (hχ1 z (.inl hz)).eq_of_nhds]).trans (hu j).2
  have hvu : ∀ j z, P.operator (u j) z ≠ 0 → P.operator (v j) z = P.operator (u j) z :=
    fun j z hz => dbarOperator_congr ((hχ1 z (.inr ⟨le_of_not_ge fun h => hz (hκ0 j z (.inl h)),
      fun i => le_of_not_ge fun h => hz (hκ0 j z (.inr ⟨i, h⟩))⟩)).mono fun w hw => by
        simp [v, hw])
  have hfu : ∀ j, P.operator (u j) ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) := fun j =>
    mem_discTargets_of_mem_localMaps (hκ j).2 (hκ j).1
  choose t ht using fun j => exists_smul_eventuallyEq (g := ψ j) (h := P.operator (v j))
    ((hfu j).2.1.continuousOn.mono fun z hz => ⟨hz, fun i => i.elim0⟩)
    (fun z hz => (hfu j).1 z fun h => hz h.1) (hvu j)
  let φ : Fin m → ℂ → Vec := fun j => ψ j + t j • P.operator (v j)
  have hφ : ∀ j, φ j ∈ localMaps P.puncture := fun j =>
    add_mem (hψ j) (Submodule.smul_mem _ _ (dbarOperator_mem_localMaps (hv j).1 _))
  obtain ⟨-, -, Φ, T, -, hΦ, -, -⟩ := id hP
  have hφT : ∀ j, φ j ∈ discTargetSpace P.puncture := fun j =>
    add_mem (show ψ j ∈ discTargetSpace P.puncture from h.1 j) (Submodule.smul_mem _ _
      (dbarOperator_mem_discTargets (hv j).1 (hv j).2.2.1 hΦ.contDiffOn_potential))
  have hφf : P.Frames φ Q := h.of_eq_add hφT (fun j => ⟨(hv j).2, hQv j⟩) t fun _ => rfl
  obtain ⟨η, hη, H⟩ := exists_framesGlued hP htop hC hends hφ hφf
  choose M hM using fun j => exists_norm_le (hfu j) ⟨fun i => i.elim0, (hκ j).1.2⟩
  have hs : ∀ᶠ s : ℝ in 𝓝 0, ∀ j, |s| * M j < η := eventually_all.2 fun j =>
    (by fun_prop : Continuous fun s : ℝ => |s| * M j).continuousAt.eventually_lt_const (by simpa)
  filter_upwards [(H.and (eventually_all.2 fun j => eventually_mem_gluedSections hC
    hΦ.injective_puncture (hv j).2 (hv j).1)).prod_mk hs] with p hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  have h4 := h1 (fun j => φ j + p.2 • P.operator (u j)) (fun j => (discTargetSpace _).add_mem
    (hφT j) (Submodule.smul_mem _ _ (hκ j).2)) (fun j z => ?_) fun j z hz => ?_
  · refine isFraming_of_eq_add (T0 := discTargetSpace _) (isLinearMap_glued top hC p.1) h4
      (fun j => ?_) (v := fun j => -t j • v j) (fun j => ⟨Submodule.smul_mem _ _ (h2 j).1,
        (h.2.2.2.1 _ _ (hv j).2).trans ((congrArg _ (hQv j)).trans (smul_zero _))⟩) fun j => ?_
    · exact (discTargetSpace _).add_mem (mem_discTargets_of_mem_localMaps (h.1 j) (hψ j))
        (Submodule.smul_mem _ _ (hfu j))
    · rw [dbarOperator_smul (h2 j).1.1.2.1, (h2 j).2]
      simp only [φ]
      module
  · rw [Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hM j z) (abs_nonneg _)).trans (h3 j).le
  · rw [Pi.add_apply, Pi.smul_apply, ht j z hz, smul_zero, add_zero]
    exact hz.eq_of_nhds

/-- A segment of framings in the directions of images frames the glued problems. -/
theorem eventually_forall_framesGlued (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C) {m n : ℕ} {ψ u : Fin m → ℂ → Vec}
    {Q : (ℂ → Vec) → Fin n → ℝ} (hψ : ∀ j, ψ j ∈ localMaps P.puncture) (h : P.Frames ψ Q)
    (hu : ∀ j, u j ∈ P.sections ∧ Q (u j) = 0) (hκ : ∀ j,
      P.operator (u j) ∈ localMaps P.puncture ∧ P.operator (u j) ∈ discTargets P.puncture) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      P.FramesGlued top hC ε (fun j => ψ j + s • P.operator (u j)) Q := by
  have key : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝ˢ (Icc 0 1),
      P.FramesGlued top hC p.1 (fun j => ψ j + p.2 • P.operator (u j)) Q :=
    isCompact_Icc.mem_prod_nhdsSet_of_forall fun s _ => by
      have h1 : P.Frames (fun j => ψ j + s • P.operator (u j)) Q := h.of_eq_add (fun j =>
        (discTargetSpace _).add_mem (h.1 j) (Submodule.smul_mem _ _ (hκ j).2)) hu _ fun _ => rfl
      have h2 := eventually_framesGlued_add hP htop hC hends
        (fun j => add_mem (hψ j) (Submodule.smul_mem _ _ (hκ j).1)) h1 hu hκ
      have h3 : Tendsto (fun p : ℝ × ℝ => (p.1, p.2 - s)) (𝓝[>] 0 ×ˢ 𝓝 s) (𝓝[>] 0 ×ˢ 𝓝 0) :=
        tendsto_id.prodMap ((continuous_id.sub continuous_const).tendsto' s 0 (sub_self s))
      refine (h3.eventually h2).mono fun p hp => ?_
      simpa only [add_assoc, ← add_smul, add_sub_cancel] using hp
  exact key.curry.mono fun ε h => h.self_of_nhdsSet

/-- At small scales two framings have the same relative sign with the operators `C i` glued in. -/
def HasStableSign (P : DiscProblem) (top : EndOperator) {C : Fin P.arity → EndOperator}
    {r : Fin P.arity → Vec} (hC : ∀ i, (C i).IsCap (r i)) (f g : Border (ℂ → Vec) (ℂ → Vec)) :
    Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), relSign (dbarOperator (Fin.elim0 : Fin 0 → ℝ) (P.cappedPotential top C ε))
    (P.gluedSections top hC ε) (discTargets (Fin.elim0 : Fin 0 → ℝ))
    (discForms (Fin.elim0 : Fin 0 → ℝ)) f g =
      relSign P.operator P.sections (discTargets P.puncture) (discForms P.puncture) f g

/-- **Framings with the same equations** have stable relative signs. -/
theorem hasStableSign_of_equations (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C) {m n : ℕ} {ψ ψ' : Fin m → ℂ → Vec}
    {Q : (ℂ → Vec) → Fin n → ℝ} (hψ : ∀ j, ψ j ∈ localMaps P.puncture)
    (hψ' : ∀ j, ψ' j ∈ localMaps P.puncture) (h : P.Frames ψ Q) (h' : P.Frames ψ' Q) :
    P.HasStableSign top hC ⟨m, n, ψ', Q, 0⟩ ⟨m, n, ψ, Q, 0⟩ := by
  let T0 := discTargetSpace P.puncture
  have hD := P.isLinearMap_operator
  obtain ⟨A, hA⟩ := exists_coefficients (T0 := T0) hD h
  let b : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun l k => A ⟨ψ' k, h'.1 k⟩ l
  choose u hu hQu hDu using fun k => (hA ⟨ψ' k, h'.1 k⟩ _).1 rfl
  let φ : Fin m → ℂ → Vec := fun k => ∑ l, b l k • ψ l
  have hκ : ∀ k, P.operator (u k) = ψ' k - φ k := fun k => eq_sub_of_add_eq (hDu k)
  have hφ : ∀ k, φ k ∈ localMaps P.puncture := fun k =>
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hψ l)
  have hφT : ∀ k, φ k ∈ T0 := fun k => Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (h.1 l)
  have hφf : P.Frames φ Q := h'.of_eq_add hφT (fun k => ⟨hu k, hQu k⟩) (fun _ => -1) fun k => by
    rw [hκ, neg_one_smul, neg_sub, add_sub_cancel]
  have hκT : ∀ k, P.operator (u k) ∈ localMaps P.puncture ∧ P.operator (u k) ∈ T0 := fun k => by
    rw [hκ]
    exact ⟨sub_mem (hψ' k) (hφ k), T0.sub_mem (h'.1 k) (hφT k)⟩
  filter_upwards [eventually_framesGlued hP htop hC hends hψ h,
    eventually_forall_framesGlued hP htop hC hends hφ hφf (fun k => ⟨hu k, hQu k⟩) hκT]
    with ε h3 h2
  have hDε := isLinearMap_glued (P := P) top hC ε
  let T1 := discTargetSpace (Fin.elim0 : Fin 0 → ℝ)
  obtain ⟨A', hA'⟩ := exists_coefficients (T0 := T1) hDε h3
  let w : Fin m → T1 := fun k => ⟨φ k, mem_discTargets_of_mem_localMaps (hφT k) (hφ k)⟩
  let κ : Fin m → T1 := fun k => ⟨P.operator (u k),
    mem_discTargets_of_mem_localMaps (hκT k).2 (hκT k).1⟩
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun l k => A' (κ k) l
  have hw : ∀ k, A' (w k) = fun l => b l k := fun k => (hA' _ _).2
    ⟨0, zero_mem _, h3.Q_zero (zero_mem _), by simp [dbarOperator_zero, w, φ]⟩
  have hN : ∀ s ∈ Icc (0 : ℝ) 1, relSign
      (dbarOperator (Fin.elim0 : Fin 0 → ℝ) (P.cappedPotential top C ε)) (P.gluedSections top hC ε)
      T1 (discForms (Fin.elim0 : Fin 0 → ℝ)) ⟨m, n, fun k => φ k + s • P.operator (u k), Q, 0⟩
      ⟨m, n, ψ, Q, 0⟩ = (SignType.sign (b + s • B).det : ℤ) := fun s hs => by
    refine (relSign_eq_sign_det hA' hDε h3 (h2 s hs).1 (h2 s hs)).trans ?_
    refine congrArg (fun N : Matrix _ _ ℝ => (SignType.sign N.det : ℤ)) (Matrix.ext fun l k => ?_)
    have h4 : A' (w k + s • κ k) l = b l k + s * A' (κ k) l := by
      rw [map_add, map_smul, hw]
      rfl
    exact h4
  have hsign := sign_eq_of_forall_ne_zero zero_le_one (f := fun s : ℝ => (b + s • B).det)
    (by fun_prop) fun s hs h0 => relSign_ne_zero (T0 := T1) hDε (h2 s hs) h3 rfl
      ((hN s hs).trans (by rw [h0, sign_zero]; rfl))
  have h4 := hN 1 (right_mem_Icc.2 zero_le_one)
  rw [← hsign, zero_smul, add_zero, show (fun k => φ k + (1 : ℝ) • P.operator (u k)) = ψ' from
    funext fun k => by rw [hκ, one_smul, add_sub_cancel]] at h4
  exact h4.trans (relSign_eq_sign_det (T0 := T0) hA hD h h'.1 h').symm

end DiscProblem

end KnotContact

end
