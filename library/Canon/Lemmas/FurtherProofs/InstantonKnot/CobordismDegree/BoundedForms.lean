/-
Closed one-forms on manifolds with cylindrical ends are bounded up to gradients.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.DetectForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.EndFunctions

/-!
# Closed one-forms on manifolds with ends

A smooth homotopy pushes the late parts of the ends of a manifold into slices.  So up to the
gradient of a function a closed one-form does not depend on the time far out on the ends, and it is
bounded.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_push`: the homotopy.
* `FurtherProofs.InstantonKnot.IsEndSystem.exists_norm_sub_gradient_le`: closed one-forms.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.IsEndSystem

open MetricBundle

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M (n + 1)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J}

/-- **The late parts of the ends** can be pushed into slices by a smooth homotopy. -/
theorem exists_push (h : IsEndSystem τ Φ) : ∃ ψ : M × ℝ → M,
    ContMDiff (I.prod 𝓘(ℝ)) I ∞ ψ ∧ (∀ x, ψ (x, 0) = x) ∧ ∀ k (p : ℝ × (Φ k).Slice),
      3 ≤ (Φ k).sign * p.1 → ψ ((Φ k).map p, 1) = (Φ k).map ((Φ k).sign * 2, p.2) := by
  let r (u s : ℝ) : ℝ := Real.smoothTransition s * Real.smoothTransition ((u - 1) / 2)
  let ρ (u s : ℝ) : ℝ := u + r u s * (2 - u)
  have hρ : ContDiff ℝ ∞ fun q : ℝ × ℝ => ρ q.1 q.2 :=
    contDiff_fst.add (((Real.smoothTransition.contDiff.comp contDiff_snd).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_fst.sub contDiff_const).div_const 2))).mul
        (contDiff_const.sub contDiff_fst))
  have hpos {u : ℝ} (hu : 0 < u) (s : ℝ) : 0 < ρ u s := by
    have h1 : 0 ≤ r u s :=
      mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have h2 : r u s ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    have h3 : ρ u s = (1 - r u s) * u + r u s * 2 := by
      simp only [ρ]
      ring
    obtain h4 | h4 := h1.eq_or_lt
    · rw [h3, ← h4]
      linarith
    · rw [h3]
      nlinarith [mul_nonneg (sub_nonneg.2 h2) hu.le]
  have hmem (k : κ) {p : ℝ × (Φ k).Slice} (hp : p ∈ (Φ k).map.source) (s : ℝ) :
      ((Φ k).sign * ρ ((Φ k).sign * p.1) s, p.2) ∈ (Φ k).map.source := by
    refine ((Φ k).mem_source_map _).2 ?_
    show 0 < (Φ k).sign * ((Φ k).sign * ρ ((Φ k).sign * p.1) s)
    rw [← mul_assoc, (Φ k).sign_mul_self, one_mul]
    exact hpos (((Φ k).mem_source_map p).1 hp) s
  have : Inhabited (ℝ → M → M) := ⟨fun _ x => x⟩
  obtain ⟨v, hv⟩ := h.exists_map_eq_apply (V := ℝ → M → M)
    fun k p s _ => (Φ k).map ((Φ k).sign * ρ ((Φ k).sign * p.1) s, p.2)
  have hτ : Continuous τ := h.contMDiff.continuous
  let ψ (q : M × ℝ) : M := if 0 < τ q.1 then v q.1 q.2 q.1 else q.1
  have hψ (k : κ) {p : ℝ × (Φ k).Slice} (hp : p ∈ (Φ k).map.source) (s : ℝ) :
      ψ ((Φ k).map p, s) = (Φ k).map ((Φ k).sign * ρ ((Φ k).sign * p.1) s, p.2) := by
    have h1 : 0 < τ ((Φ k).map p) := by
      rw [h.apply_map k p hp]
      exact ((Φ k).mem_source_map p).1 hp
    exact (if_pos h1).trans (congrFun (congrFun (hv k p hp) s) _)
  have hψ1 {x : M} (hx : τ x < 1) (s : ℝ) : ψ (x, s) = x := by
    by_cases h0 : 0 < τ x
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq h0
      rw [h.apply_map k p hp] at hx
      have h1 : ρ ((Φ k).sign * p.1) s = (Φ k).sign * p.1 := by
        have h2 : r ((Φ k).sign * p.1) s = 0 :=
          mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos (by linarith))
        simp only [ρ, h2, zero_mul, add_zero]
      rw [hψ k hp, h1, ← mul_assoc, (Φ k).sign_mul_self, one_mul]
    · exact if_neg h0
  refine ⟨ψ, fun q => ?_, fun x => ?_, fun k p hp => ?_⟩
  · by_cases h0 : 0 < τ q.1
    · obtain ⟨k, p, hp, hpq⟩ := h.exists_map_eq h0
      have hq : q.1 ∈ (Φ k).map.target := hpq ▸ (Φ k).map.map_source hp
      have h1 : ContMDiffAt (I.prod 𝓘(ℝ)) (𝓘(ℝ, ℝ).prod J) ∞
          (fun q : M × ℝ => (Φ k).map.symm q.1) q :=
        ((Φ k).isIdentification.contMDiffOn_symm.contMDiffAt
          ((Φ k).map.open_target.mem_nhds hq)).comp q contMDiffAt_fst
      have h2 : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : M × ℝ =>
          (Φ k).sign * ρ ((Φ k).sign * ((Φ k).map.symm q.1).1) q.2) q :=
        contMDiffAt_const.mul (hρ.contMDiff.contMDiffAt.comp q
          ((contMDiffAt_const.mul (contMDiffAt_fst.comp q h1)).prodMk_space contMDiffAt_snd))
      have h3 := ((Φ k).isIdentification.contMDiffAt
        (hmem k ((Φ k).map.map_target hq) q.2)).comp q
          (h2.prodMk (contMDiffAt_snd.comp q h1))
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [((Φ k).map.open_target.preimage continuous_fst).mem_nhds hq] with q' hq'
      have h4 := hψ k ((Φ k).map.map_target hq') q'.2
      rwa [(Φ k).map.right_inv hq'] at h4
    · refine contMDiffAt_fst.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt (hτ.comp continuous_fst) continuous_const).mem_nhds
        (show τ q.1 < 1 by linarith)] with q' hq' using hψ1 hq' q'.2
  · by_cases h0 : 0 < τ x
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq h0
      have h1 : ρ ((Φ k).sign * p.1) 0 = (Φ k).sign * p.1 := by
        simp only [ρ, r, Real.smoothTransition.zero, zero_mul, add_zero]
      rw [hψ k hp, h1, ← mul_assoc, (Φ k).sign_mul_self, one_mul]
    · exact if_neg h0
  · have h1 : ρ ((Φ k).sign * p.1) 1 = 2 := by
      have h2 : r ((Φ k).sign * p.1) 1 = 1 := by
        simp only [r, Real.smoothTransition.one, one_mul]
        exact Real.smoothTransition.one_of_one_le (by linarith)
      simp only [ρ, h2, one_mul]
      ring
    rw [hψ k (((Φ k).mem_source_map p).2 (by linarith)), h1]

end

section OneForms

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M 4} {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A pulled back form on an end where the map forgets the time. -/
private theorem norm_components_pullback_le {e : T.End J} {g : M → M} (hg : ContMDiff I I ∞ g)
    {t : ℝ} (ht : 0 < e.sign * t) {p : ℝ × e.Slice} (hp : p ∈ e.map.source)
    (h : g ∘ e.map =ᶠ[𝓝 p] fun q => e.map (t, q.2))
    (θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    ‖T.components (pullback I I g θ) (e.map p)‖ ≤ ‖T.components θ (e.map (t, p.2))‖ := by
  -- the derivative of the map on the frame
  have h1 (v : ℝ × E') : mfderiv I I g (e.map p) (mfderiv (𝓘(ℝ, ℝ).prod J) I e.map p v) =
      mfderiv J I (fun y => e.map (t, y)) p.2 v.2 := by
    have h2 := mfderiv_comp p (hg.mdifferentiable (by simp) (e.map p))
      ((e.isIdentification.contMDiffAt hp).mdifferentiableAt (by simp))
    have h3 := mfderiv_comp p ((e.contMDiff_slice ht).mdifferentiable (by simp) p.2)
      (mdifferentiableAt_snd (I := 𝓘(ℝ, ℝ)) (I' := J))
    rw [h.mfderiv_eq] at h2
    refine (congrArg (fun L : ℝ × E' →L[ℝ] E => L v) (h2.symm.trans h3)).trans ?_
    rw [mfderiv_snd]
    rfl
  have h4 (i : Fin 4) : ‖T.components (pullback I I g θ) (e.map p) i‖ ≤
      ‖T.components θ (e.map (t, p.2)) i‖ := by
    have h5 {x y : M} (hxy : x = y) (v : E) : θ x ![v] = θ y ![v] := by subst hxy; rfl
    have h6 {i : Fin 4} {w : E} (hw : mfderiv I I g (e.map p) (T.frame i (e.map p)) = w) :
        T.components (pullback I I g θ) (e.map p) i = θ (e.map (t, p.2)) ![w] := by
      refine Eq.trans ?_ (h5 h.self_of_nhds w)
      refine congrArg (θ (g (e.map p))) (funext fun j => ?_)
      fin_cases j
      exact hw
    have h7 (i : Fin 4) := congrArg (mfderiv I I g (e.map p))
      (e.isIdentification.mfderiv_frame i p hp).symm
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [h6 ((h7 0).trans ((h1 (1, 0)).trans (map_zero _))),
        (θ (e.map (t, p.2))).map_coord_zero 0 rfl, norm_zero]
      exact norm_nonneg _
    · rw [h6 ((h7 j.succ).trans ((h1 (0, e.frame.frame j p.2)).trans
        (e.mfderiv_slice_frame ht j p.2)))]
      exact le_rfl
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h4 i) 2)

/-- **A closed one-form is bounded** up to the gradient of a function. -/
theorem exists_norm_sub_gradient_le (h : IsEndSystem τ Φ) {a : M → PiLp 2 fun _ : Fin 4 => ℝ}
    (ha : (trivial T ℝ).forms.IsSmooth a) (hd : ∀ i j x, (trivial T ℝ).extDeriv a i j x = 0) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ ∃ C, ∀ x, ‖a x - (trivial T ℝ).gradient f x‖ ≤ C := by
  obtain ⟨θ, hθ, rfl⟩ := T.exists_components_eq ha
  obtain ⟨ψ, hψ, h0, h1⟩ := h.exists_push
  have hψ1 : ContMDiff I I ∞ fun x => ψ (x, 1) := hψ.comp (contMDiff_id.prodMk contMDiff_const)
  obtain ⟨f, hf, hfe⟩ := T.mem_exactForms_one_iff.1 <| pullback_sub_mem_exactForms_of_homotopy
    (f := id) (g := fun x => ψ (x, 1)) hψ h0 (fun _ => rfl) hθ <| funext fun x =>
      T.ext_twoForm fun i j => (T.extDeriv_components hθ i j x).symm.trans (hd i j x)
  set θ' := pullback I I (fun x => ψ (x, 1)) θ
  have h2 (x : M) : T.components θ x - (trivial T ℝ).gradient f x = T.components θ' x := by
    rw [← hfe, pullback_id]
    ext i
    exact sub_sub_cancel _ _
  obtain ⟨C, hC⟩ := (h.isCompact_le 3).exists_bound_of_continuousOn
    (T.isSmooth_components hθ).continuous_norm.continuousOn
  obtain ⟨C', hC'⟩ := (h.isCompact_le 3).exists_bound_of_continuousOn
    (T.isSmooth_components (hθ.pullback hψ1)).continuous_norm.continuousOn
  refine ⟨f, hf, max C C', fun x => ?_⟩
  rw [h2]
  rcases le_or_gt (τ x) 3 with hx | hx
  · exact ((le_abs_self _).trans (hC' x hx)).trans (le_max_right _ _)
  obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (three_pos.trans hx)
  rw [h.apply_map k p hp] at hx
  have hs : 0 < (Φ k).sign * ((Φ k).sign * 2) := by
    rw [← mul_assoc, (Φ k).sign_mul_self]
    norm_num
  refine (norm_components_pullback_le hψ1 hs hp ?_ θ).trans
    (((le_abs_self _).trans (hC _ ?_)).trans (le_max_left _ _))
  · have h4 : IsOpen {q : ℝ × (Φ k).Slice | 3 < (Φ k).sign * q.1} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_fst)
    filter_upwards [h4.mem_nhds hx] with q hq using h1 k q (le_of_lt hq)
  · show τ _ ≤ 3
    rw [h.apply_map k _ (((Φ k).mem_source_map _).2 hs), ← mul_assoc, (Φ k).sign_mul_self]
    norm_num

end OneForms

end FurtherProofs.InstantonKnot.IsEndSystem
