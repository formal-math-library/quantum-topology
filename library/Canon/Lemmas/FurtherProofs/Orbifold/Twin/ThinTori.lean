/-
Functions of twin traces are limits of cylinder functions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Tori.Noncompact
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Data

/-!
# Functions of twin traces as limits of cylinder functions

On thin solid tori round flat loops the cylinder functions of twin traces tend to the function of
the twin traces of the loops, with any signs.

## Main result

* `FurtherProofs.Orbifold.exists_seq_twinData`: the cylinder functions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.Orbifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {R : Set M} {x : M} {c : ℝ → M}

section Loop

omit [IsManifold (𝓡 3) ∞ M]

/-- A flat loop which goes on periodically, on one turn. -/
private theorem apply_fract (hc : IsFlatPath x x c) {k : ℤ} {s : ℝ} (h : k - 1 / 3 < s)
    (h' : s < k + 4 / 3) : c (Int.fract s) = c (s - k) := by
  have h1 := Int.floor_le s
  have h2 := Int.lt_floor_add_one s
  rcases lt_trichotomy ⌊s⌋ k with h3 | h3 | h3
  · have h4 : (⌊s⌋ : ℝ) + 1 ≤ k := by exact_mod_cast h3
    rw [Int.fract, hc.2.2 _ (by linarith), hc.2.1 _ (by linarith)]
  · rw [Int.fract, h3]
  · have h4 : (k : ℝ) + 1 ≤ ⌊s⌋ := by exact_mod_cast h3
    rw [Int.fract, hc.2.1 _ (by linarith), hc.2.2 _ (by linarith)]

/-- A flat loop which goes on periodically is smooth. -/
private theorem contMDiff_fract (hc : IsFlatPath x x c) :
    ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun s => c (Int.fract s) := fun s => by
  refine (hc.1.comp (contDiff_id.sub contDiff_const).contMDiff s).congr_of_eventuallyEq
    (f := fun r => c (r - (⌊s⌋ : ℝ))) ?_
  filter_upwards [Ioo_mem_nhds (show (⌊s⌋ : ℝ) - 1 / 3 < s by linarith [Int.floor_le s])
    (show s < ⌊s⌋ + 4 / 3 by linarith [Int.lt_floor_add_one s])] with r hr
  exact apply_fract hc hr.1 hr.2

/-- Signs do not depend on the parametrisation. -/
private theorem IsSign.comp_eq {χ : (ℝ → M) → ℝ} (hχ : IsSign R χ) (hc : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ c)
    (hcR : range c ⊆ R) {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (h : ∀ s : unitInterval, c (AffineMap.lineMap (φ (2 * Real.pi)) (ψ (2 * Real.pi)) (s : ℝ)) =
      c (AffineMap.lineMap (φ 0) (ψ 0) (s : ℝ))) : χ (c ∘ φ) = χ (c ∘ ψ) := by
  let F : C(unitInterval, C(ℝ, M)) := ContinuousMap.curry ⟨fun p =>
    c (AffineMap.lineMap (φ p.2) (ψ p.2) (p.1 : ℝ)), hc.continuous.comp (by
      have := hφ.continuous
      have := hψ.continuous
      simp only [AffineMap.lineMap_apply_module]
      fun_prop)⟩
  have hF (s : unitInterval) : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (F s) := hc.comp (ContDiff.contMDiff (by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop))
  have h1 : IsLocallyConstant fun s => χ (F s) := (IsLocallyConstant.iff_eventually_eq _).2
    fun s => (F.continuous.continuousAt.eventually (hχ.eventually_eq (hF s) (h s)
      (range_subset_iff.2 fun τ => hcR (mem_range_self _)))).mono fun t ht => ht (hF t) (h t)
  have h2 : c ∘ φ = F 0 := funext fun τ => congrArg c (AffineMap.lineMap_apply_zero _ _).symm
  have h3 : c ∘ ψ = F 1 := funext fun τ => congrArg c (AffineMap.lineMap_apply_one _ _).symm
  rw [h2, h3]
  exact h1.apply_eq_of_preconnectedSpace 0 1

/-- The sign of a flat loop which goes on periodically. -/
private theorem IsSign.apply_fract {χ : (ℝ → M) → ℝ} (hχ : IsSign R χ) (hc : IsFlatPath x x c)
    (hcR : range c ⊆ R) : χ (fun τ => c (Int.fract (τ / (2 * Real.pi)))) = χ c := by
  have h0 : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 : Real.smoothTransition (2 * Real.pi) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith [Real.two_le_pi])
  have h2 : Real.smoothTransition 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have h3 := hχ.comp_eq hc.1 hcR contDiff_id h0 fun s => by
    have h4 : 2 / 3 ≤ AffineMap.lineMap (2 * Real.pi) 1 (s : ℝ) := by
      simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
      nlinarith [Real.two_le_pi, s.2.1, s.2.2]
    rw [h1, h2, id, hc.2.2 _ h4, hc.2.1 _ (by simp)]
  have h4 := hχ.comp_eq (contMDiff_fract hc) ((range_comp_subset_range Int.fract c).trans hcR) h0
    (contDiff_id.div_const (2 * Real.pi)) fun s => by
      simp [h1, h2, Real.pi_ne_zero]
  refine h4.symm.trans (Eq.trans (congrArg χ (funext fun τ => ?_)) h3.symm)
  have h5 := Real.smoothTransition.nonneg τ
  have h6 := Real.smoothTransition.le_one τ
  simpa using Orbifold.apply_fract hc (k := 0) (s := Real.smoothTransition τ)
    (by push_cast; linarith) (by push_cast; linarith)

end Loop

variable {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The transport round a flat loop which goes on periodically. -/
private theorem curveTransport_fract (hc : IsFlatPath x x c) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) :
    curveTransport e A (fun τ => c (Int.fract (τ / (2 * Real.pi)))) (2 * Real.pi) =
        curveTransport e A c 1 ∧
      curveVariation e A b (fun τ => c (Int.fract (τ / (2 * Real.pi)))) (2 * Real.pi) =
        curveVariation e A b c 1 := by
  have hh := contMDiff_fract hc
  have hψ : ContDiff ℝ ∞ fun r : ℝ => r / (2 * Real.pi) := contDiff_id.div_const _
  obtain ⟨hT, hI⟩ := curveTransport_congr e hc.1 hA hb hh (convex_Icc (0 : ℝ) 1)
    (left_mem_Icc.2 zero_le_one) (fun τ hτ => by
      filter_upwards [Ioo_mem_nhds (show -(1 / 3) < τ by linarith [hτ.1])
        (show τ < 4 / 3 by linarith [hτ.2])] with r hr
      simpa using apply_fract hc (k := 0) (s := r) (by push_cast; linarith [hr.1])
        (by push_cast; linarith [hr.2])) (τ := 1) (right_mem_Icc.2 zero_le_one)
  have h1 := curveTransport_comp e hh hA hψ (2 * Real.pi)
  have h2 := curveVariation_comp e hh hA hb hψ (2 * Real.pi)
  simp only [Function.comp_def, div_self Real.two_pi_pos.ne', zero_div, hT, hI,
    curveTransport_zero e hh hA, curveVariation_zero, star_one, mul_one, one_mul, sub_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- The differential of a function of twin traces with signs. -/
private theorem fderiv_twins {l : ℕ} {f : (Fin l → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (ε : Fin l → ℝ)
    (p v : Fin (l * 2) → ℍ[ℝ]) : fderiv ℝ (fun p : Fin (l * 2) → ℍ[ℝ] =>
        f fun k => ε k * twin fun j => p (finProdFinEquiv (k, j))) p v =
      fderiv ℝ f (fun k => ε k * twin fun j => p (finProdFinEquiv (k, j))) fun k =>
        ε k * fderiv ℝ twin (fun j => p (finProdFinEquiv (k, j))) fun j =>
          v (finProdFinEquiv (k, j)) := by
  have h1 (k : Fin l) : HasFDerivAt (fun p : Fin (l * 2) → ℍ[ℝ] => fun j : Fin 2 =>
      p (finProdFinEquiv (k, j))) (ContinuousLinearMap.pi fun j : Fin 2 =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℍ[ℝ]) (finProdFinEquiv (k, j))) p :=
    (ContinuousLinearMap.pi fun j : Fin 2 =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℍ[ℝ]) (finProdFinEquiv (k, j))).hasFDerivAt
  have h2 (k : Fin l) := (((contDiff_twin.differentiable (by simp) _).hasFDerivAt.comp p
    (h1 k)).const_mul (ε k))
  exact congrArg (fun L : (Fin (l * 2) → ℍ[ℝ]) →L[ℝ] ℝ => L v)
    (((hf.differentiable (by simp) _).hasFDerivAt.comp p (hasFDerivAt_pi.2 h2)).fderiv)

/-- **Thin tori for twin traces.**  For pairs of flat loops and a function `f` of as many numbers
there are cylinder functions whose derivatives tend to that of `f` of the twin traces, for all
signs, at all connections and in all directions, with one bound.  They are constant at last near
each connection near whose twin traces `f` is constant. -/
theorem exists_seq_twinData [T2Space M] [SigmaCompactSpace M] {R : Set M} (hR : IsOpen R) {l : ℕ}
    {x : M} {c : Fin l → Fin 2 → ℝ → M} (hc : ∀ k j, IsFlatPath x x (c k j))
    (hcR : ∀ k, range (c k 1) ⊆ R) {f : (Fin l → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ D : ℕ → TwinData R, ∀ χ, IsSign R χ →
      (∀ A b, IsConnection A → IsConnection b →
        Tendsto (fun n => deriv (fun s : ℝ => (D n).eval e χ (A + s • b)) 0) atTop
          (𝓝 (fderiv ℝ f (fun k => χ (c k 1) * twin fun j => curveTransport e A (c k j) 1)
            fun k => χ (c k 1) * loopVariation e twin (c k) A b))) ∧
      (∃ K : ℝ, ∀ n A b (r : ℝ), IsConnection A → IsConnection b → 0 ≤ r →
        (∀ i x, ‖b i x‖ ≤ r) → |deriv (fun s : ℝ => (D n).eval e χ (A + s • b)) 0| ≤ K * r) ∧
      ∀ A, IsConnection A → ∀ {r : ℝ},
        (∀ᶠ v in 𝓝 fun k => χ (c k 1) * twin fun j => curveTransport e A (c k j) 1, f v = r) →
          ∃ ε > 0, ∀ᶠ n in atTop, ∀ B, IsConnection B → (∀ i x, ‖(B - A) i x‖ ≤ ε) →
            (D n).eval e χ B = r := by
  -- the periodic curves
  let γ (i : Fin (l * 2)) (τ : ℝ) : M :=
    c (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 (Int.fract (τ / (2 * Real.pi)))
  have hγe (k j) : γ (finProdFinEquiv (k, j)) = fun τ => c k j (Int.fract (τ / (2 * Real.pi))) := by
    simp only [γ, Equiv.symm_apply_apply]
  have hγ (i) : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (γ i) :=
    (contMDiff_fract (hc _ _)).comp (contDiff_id.div_const (2 * Real.pi)).contMDiff
  have hper (i) : Function.Periodic (γ i) (2 * Real.pi) := fun τ => by
    simp only [γ, add_div, div_self Real.two_pi_pos.ne', Int.fract_add_one]
  have hrest (i) (τ : ℝ) (hτ : |τ| ≤ 1) : γ i τ = x := by
    have h2 : |τ / (2 * Real.pi)| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
      linarith [Real.two_le_pi]
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    refine (apply_fract (hc _ _) (k := 0) (by push_cast; linarith) (by push_cast; linarith)).trans
      ((hc _ _).2.1 _ (by push_cast; linarith))
  obtain ⟨q, hq⟩ := InstantonKnot.exists_isTorusSequence e hγ hper
    ⟨1, one_pos, fun j j' τ hτ => by rw [hrest j τ hτ, hrest j' τ hτ]⟩
  obtain ⟨D₀⟩ := nonempty_cylinderData (M := M)
  -- the second tori of the pairs
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, ∀ k y, ‖y‖ ≤ 1 → ∀ τ, q n (finProdFinEquiv (k, 1)) τ y ∈ R := by
    refine eventually_atTop.1 (eventually_all.2 fun k => ?_)
    have h1 : MapsTo (γ (finProdFinEquiv (k, 1))) (Icc 0 (2 * Real.pi)) R := fun τ _ =>
      hcR k (hγe k 1 ▸ mem_range_self _)
    filter_upwards [hq.mapsTo _ isCompact_Icc hR h1] with n hn y hy τ
    obtain ⟨σ, hσ, hτσ⟩ := (hq.periodic n _ y).exists_mem_Ico₀ Real.two_pi_pos τ
    exact hτσ ▸ hn y hy ⟨hσ.1, hσ.2.le⟩
  -- the function of the transports
  let h (ε : Fin l → ℝ) (p : Fin (l * 2) → ℍ[ℝ]) : ℝ :=
    f fun k => ε k * twin fun j => p (finProdFinEquiv (k, j))
  have ht (ε : Fin l → ℝ) : ContDiff ℝ ∞ fun (p : Fin (l * 2) → ℍ[ℝ]) (k : Fin l) =>
      ε k * twin fun j => p (finProdFinEquiv (k, j)) := contDiff_pi.2 fun k => contDiff_const.mul
    (contDiff_twin.comp (contDiff_pi.2 fun j => contDiff_apply ℝ _ _))
  have hh (ε) : ContDiff ℝ ∞ (h ε) := hf.comp (ht ε)
  have hinv (ε) (g : ℍ[ℝ]) (v : Fin (l * 2) → ℍ[ℝ]) (hg : ‖g‖ = 1) :
      h ε (fun j => g * v j * star g) = h ε v :=
    congrArg f (funext fun k => congrArg (ε k * ·) (twin_conj hg _))
  let D (n : ℕ) : TwinData R :=
    { tori := hq.data D₀ (hh 0) (hinv 0) (n + N)
      l := l
      pair := finProdFinEquiv
      f := f
      contDiff_f := hf
      mem_q := fun k τ y hy => hN _ (Nat.le_add_left N n) k y hy τ }
  refine ⟨D, fun χ hχ => ?_⟩
  set ε : Fin l → ℝ := fun k => χ (c k 1)
  have h1 : ∀ᶠ n in atTop, ∀ k, χ (fun τ => q n (finProdFinEquiv (k, 1)) τ 0) = ε k := by
    refine eventually_all.2 fun k => ?_
    have h2 : Tendsto (fun n => (⟨fun τ => q n (finProdFinEquiv (k, 1)) τ 0,
        (hq.contMDiff_line n _ 0).continuous⟩ : C(ℝ, M))) atTop
          (𝓝 ⟨γ (finProdFinEquiv (k, 1)), (hγ _).continuous⟩) :=
      ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK O hO hKO =>
        (hq.mapsTo _ hK hO hKO).mono fun n hn => hn 0 (by simp)
    filter_upwards [h2.eventually (hχ.eventually_eq (hγ _) (hper _).eq (by
      rintro _ ⟨τ, rfl⟩
      exact hcR k (by simp [hγe])))] with n hn
    refine (hn (hq.contMDiff_line n _ 0) (hq.periodic n _ 0).eq).trans ?_
    show χ (γ _) = _
    rw [hγe]
    exact hχ.apply_fract (hc k 1) (hcR k)
  have h2 : ∀ᶠ n in atTop, ∀ A, (D n).eval e χ A =
      (hq.data D₀ (hh ε) (hinv ε) (n + N)).eval e A := by
    filter_upwards [(tendsto_add_atTop_nat N).eventually h1] with n hn A
    exact congrArg (fun ε => (hq.data D₀ (hh ε) (hinv ε) (n + N)).eval e A) (funext hn)
  have hT {A b : Form M} (hA : IsConnection A) (hb : IsConnection b) (k j) :=
    hγe k j ▸ curveTransport_fract e (hc k j) hA hb
  refine ⟨fun A b hA hb => ?_, ?_, fun A hA r h0 => ?_⟩
  · have h3 := (hq.tendsto_deriv_eval D₀ (hh ε) (hinv ε) hγ hA hb).comp (tendsto_add_atTop_nat N)
    rw [fderiv_twins hf] at h3
    simp only [(hT hA hb _ _).1, (hT hA hb _ _).2] at h3
    refine h3.congr' ?_
    filter_upwards [h2] with n hn
    simp only [Function.comp_apply, hn]
  · choose K hK using fun ε => hq.exists_abs_deriv_eval_le D₀ (hh ε) (hinv ε)
    obtain ⟨C, hC⟩ := ((Set.Finite.pi fun _ : Fin l =>
      Set.toFinite ({1, -1} : Set ℝ)).image K).bddAbove
    exact ⟨C, fun n A b r hA hb hr hbr => (hK _ (n + N) A b r hA hb hr hbr).trans
      (mul_le_mul_of_nonneg_right (hC ⟨_, fun k _ => hχ.eq_one_or _, rfl⟩) hr)⟩
  · obtain ⟨δ, hδ, h3⟩ := hq.exists_eval_eq D₀ (hh ε) (hinv ε) hγ hA (r := r) (by
      refine (ht ε).continuous.continuousAt.eventually (p := fun v => f v = r) ?_
      simpa only [(hT hA hA _ _).1] using h0)
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [h2, (tendsto_add_atTop_nat N).eventually h3] with n hn hn' B hB hBA
    rw [hn, hn' B hB hBA]

end FurtherProofs.Orbifold
