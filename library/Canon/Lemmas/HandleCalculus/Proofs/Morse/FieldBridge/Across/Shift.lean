/-
Shifts of space along a graph, and families which differ in a band.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.Models
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.Orbits

/-!
# Shifts along a graph

In the coordinates `(x + y i, z)` a point is moved along `y` by a multiple of a function of `x`,
cut off far out in `y` and `z`.  Members of a family which change an ordered family only over
values free of critical points and boxes form an ordered family.

## Main results

* `HandleCalculus.Cerf.exists_shift`: the isotopies;
* `HandleCalculus.Cerf.IsOrderedFamily.of_band`: the changed families.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open GeneralPosition Rechart

/-- Space with the last two coordinates exchanged. -/
def swapCoords : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (⟨p.1.re, p.2⟩, p.1.im)
      invFun := fun p => (⟨p.1.re, p.2⟩, p.1.im)
      map_add' := fun _ _ => Prod.ext (Complex.ext rfl rfl) rfl
      map_smul' := fun _ _ => Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The exchange of the two coordinates, written out. -/
theorem swapCoords_apply (p : ℂ × ℝ) : swapCoords p = (⟨p.1.re, p.2⟩, p.1.im) := rfl

/-- The exchange is its own inverse. -/
theorem swapCoords_symm_apply (p : ℂ × ℝ) : swapCoords.symm p = (⟨p.1.re, p.2⟩, p.1.im) := rfl

/-- A number cut off beyond two. -/
def clampTwo (u : ℝ) : ℝ := u * straightCut (u ^ 2)

/-- The cut-off number is smooth. -/
theorem contDiff_clampTwo : ContDiff ℝ ∞ clampTwo :=
  contDiff_id.mul (contDiff_straightCut.comp (contDiff_id.pow 2))

/-- Numbers up to one are kept. -/
theorem clampTwo_of_abs_le {u : ℝ} (h : |u| ≤ 1) : clampTwo u = u := by
  rw [clampTwo, straightCut_of_le ((sq_le_one_iff_abs_le_one u).2 h), mul_one]

/-- The cut-off number is at most two. -/
theorem abs_clampTwo_le (u : ℝ) : |clampTwo u| ≤ 2 := by
  rcases le_or_gt 2 |u| with h | h
  · rw [clampTwo, straightCut_of_ge (by nlinarith [sq_abs u]), mul_zero, abs_zero]
    exact zero_le_two
  · rw [clampTwo, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg u)
      ((abs_of_nonneg (straightCut_mem _).1).trans_le (straightCut_mem _).2)).trans h.le

/-- **Shifts along a graph.**  A bounded smooth function of compact support gives, once the
cut-off is far out, an isotopy moving points along `y` by its multiples. -/
theorem exists_shift {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {B R : ℝ} (hfB : ∀ x, |f x| ≤ B)
    (hfR : ∀ x, R ≤ |x| → f x = 0) :
    ∀ᶠ L in atTop, ∃ T : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] ℂ × ℝ,
      ContDiff ℝ ∞ (fun q : ℝ × ℂ × ℝ => T q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℂ × ℝ => (T q.1).symm q.2) ∧ (∀ q, T 0 q = q) ∧
      (∀ u q, R ≤ |q.1.re| ∨ 2 * L ≤ |q.1.im| ∨ 2 * L ≤ |q.2| → T u q = q) ∧
      ∀ u q, |u| ≤ 1 → |q.1.im| ≤ L → |q.2| ≤ L →
        T u q = (⟨q.1.re, q.1.im + u * f q.1.re⟩, q.2) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_straightCut
  filter_upwards [eventually_gt_atTop (2 * B * C), eventually_gt_atTop (0 : ℝ)] with L hL hL0
  set h := fun t : ℝ => straightCut (t ^ 2)
  have hh : ContDiff ℝ ∞ h := contDiff_straightCut.comp (contDiff_id.pow 2)
  have hhI : ∀ t, |h t| ≤ 1 := fun t =>
    (abs_of_nonneg (straightCut_mem _).1).trans_le (straightCut_mem _).2
  have hh1 : ∀ t, |t| ≤ L → h (t / L) = 1 := fun t ht => straightCut_of_le <|
    (sq_le_one_iff_abs_le_one _).2 (by rw [abs_div, abs_of_pos hL0, div_le_one hL0]; exact ht)
  have hh0 : ∀ t, 2 * L ≤ |t| → h (t / L) = 0 := fun t ht => straightCut_of_ge <| by
    have h2 : 2 ≤ |t / L| := by rw [abs_div, abs_of_pos hL0, le_div_iff₀ hL0]; exact ht
    nlinarith [sq_abs (t / L)]
  -- the move in the swapped coordinates
  set F := fun q : ℝ × ℂ × ℝ =>
    q.2.2 + clampTwo q.1 * f q.2.1.re * h (q.2.1.im / L) * h (q.2.2 / L)
  have hF : ContDiff ℝ ∞ F := contDiff_snd.snd.add
    ((((contDiff_clampTwo.comp contDiff_fst).mul
      (hf.comp (Complex.reCLM.contDiff.comp contDiff_snd.fst))).mul
      (hh.comp ((Complex.imCLM.contDiff.comp contDiff_snd.fst).div_const L))).mul
      (hh.comp (contDiff_snd.snd.div_const L)))
  have hb := fun s => bijective_fibre (V := ℂ) (f := fun p => F (s, p))
    ((hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
    (fun p => by
      have e : HasDerivAt (fun t => F (s, (p.1, t)))
          (1 + clampTwo s * f p.1.re * h (p.1.im / L) * (deriv h (p.2 / L) * (1 / L))) p.2 :=
        (hasDerivAt_id' p.2).fun_add ((((hh.differentiable (by simp) _).hasDerivAt.comp p.2
          ((hasDerivAt_id' p.2).div_const L))).const_mul
            (clampTwo s * f p.1.re * h (p.1.im / L)))
      rw [e.deriv]
      have hb' : |clampTwo s * f p.1.re * h (p.1.im / L) * (deriv h (p.2 / L) * (1 / L))| ≤
          2 * B * 1 * (C * (1 / L)) := by
        simp only [abs_mul, abs_of_pos (one_div_pos.2 hL0)]
        exact mul_le_mul (mul_le_mul (mul_le_mul (abs_clampTwo_le s) (hfB _) (abs_nonneg _)
          zero_le_two) (hhI _) (abs_nonneg _) (by linarith [(abs_nonneg (f 0)).trans (hfB 0)]))
          (mul_le_mul_of_nonneg_right (hC _).1 (by positivity)) (by positivity)
          (by linarith [(abs_nonneg (f 0)).trans (hfB 0)])
      have hlt : 2 * B * 1 * (C * (1 / L)) < 1 := by
        rw [mul_one, mul_one_div, ← mul_div_assoc, div_lt_one hL0]
        exact hL
      linarith [(abs_le.1 hb').1])
    (fun w => ⟨2 * L, fun t ht => by simp [F, hh0 t ht]⟩)
  obtain ⟨Φ, hΦ, hΦ', hΦe⟩ := exists_isotopy_of_bijective
    (F := fun q : ℝ × ℂ × ℝ => (q.2.1, F q)) (contDiff_snd.fst.prodMk hF) (fun s => (hb s).1)
    fun s => (hb s).2
  set S := swapCoords.toDiffeomorph
  refine ⟨fun s => S.trans ((Φ s).trans S.symm), ?_, ?_, fun q => ?_, fun s q hq => ?_,
    fun s q hs hy hz => ?_⟩
  · exact swapCoords.symm.contDiff.comp (hΦ.comp (contDiff_fst.prodMk
      (swapCoords.contDiff.comp contDiff_snd)))
  · exact swapCoords.symm.contDiff.comp (hΦ'.comp (contDiff_fst.prodMk
      (swapCoords.contDiff.comp contDiff_snd)))
  all_goals
    show swapCoords.symm (Φ _ (swapCoords q)) = _
    simp only [hΦe, swapCoords_apply, swapCoords_symm_apply, F]
  · simp [clampTwo]
  · rcases hq with hq | hq | hq
    · simp [hfR _ hq]
    · simp [hh0 _ hq]
    · simp [hh0 _ hq]
  · simp [hh1 _ hy, hh1 _ hz, clampTwo_of_abs_le hs]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {m : ℕ}
  {g : M → ℝ} {a b : ℝ} {W : P → M → EuclideanSpace ℝ (Fin 4)} {ψ : P → ℝ → M → M}
  {c : Fin m → ℂ × ℂ → M}

/-- A smooth family of pseudo-gradients which agree with a member of an ordered family outside a
closed set of values free of critical points and boxes is an ordered family. -/
theorem IsOrderedFamily.of_band (F : IsOrderedFamily g a b W ψ c) (u₀ : P) {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {V : Q → M → EuclideanSpace ℝ (Fin 4)}
    {φ : Q → ℝ → M → M} (hV : IsSmoothFieldFamily V) (hφ : ∀ q, IsFlowOf (φ q) (V q))
    (hp : ∀ q, IsPseudoGradient g (V q)) {S : Set ℝ} (hS : IsClosed S)
    (hcrit : ∀ p, IsCriticalPoint (𝓡 4) g p → g p ∉ S)
    (hbox : ∀ i, ∀ p ∈ boxDomain, g (c i p) ∉ S)
    (hout : ∀ q x, g x ∉ S → V q x = W u₀ x) :
    IsOrderedFamily g a b V φ c := by
  have hnear : ∀ p, IsCriticalPoint (𝓡 4) g p → ∀ᶠ x in 𝓝 p, ∀ q, V q x = W u₀ x := fun p hp' =>
    ((hS.isOpen_compl.preimage F.isMorse.1.continuous).mem_nhds (hcrit p hp') :
      g ⁻¹' Sᶜ ∈ 𝓝 p) |> fun h => mem_of_superset h fun x hx q => hout q x hx
  obtain ⟨i, hi, hv⟩ := F.exists_index
  refine ⟨F.isMorse, hV, hφ, hp, ⟨i, fun q z => (hi u₀ z).congr ?_, hv⟩, fun p hp' => ?_,
    fun q j => isFlowBox_of_eqOn (F.isFlowBox u₀ j) (F.isFlow u₀) (hφ q)
      (hp q).contMDiff_field ?_, F.disjoint, fun p => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (hnear z.1 z.2).mono fun x hx => hx q
  · exact (hnear p hp').mono fun x hx q => (hx q).trans (hx 0).symm
  · rintro _ ⟨z, hz, rfl⟩
    exact hout q _ (hbox j z hz)
  · refine (F.centre' u₀ p).1 (h.congr ?_)
    exact (hnear p ((hp 0).eq_zero_iff.1 h.field_eq_zero)).mono fun x hx => (hx 0).symm
  · have h0 := (F.centre' u₀ p).2 h
    exact h0.congr ((hnear p ((F.pseudo u₀).eq_zero_iff.1 h0.field_eq_zero)).mono
      fun x hx => hx 0)

end HandleCalculus.Cerf

end
