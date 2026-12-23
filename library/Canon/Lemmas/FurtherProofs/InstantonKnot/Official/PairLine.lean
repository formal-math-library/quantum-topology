/-
Fields of complex lines through pairs of functions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.DualLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.LineOf

/-!
# Lines through pairs of functions

A complex line in `ℂ²` is spanned by `(1, f)`, where `f` is its slope, or by `(g, 1)`.  A field of
lines is dual to the set `w` when it has smooth slopes off `w` and when it is spanned by `(g, 1)`
next to `w`, where `g` vanishes transversely on `w`.

## Main definitions

* `FurtherProofs.InstantonKnot.Official.pairLine v`: the projection onto the line of the pair `v`.

## Main results

* `FurtherProofs.InstantonKnot.Official.isLineOf_of_eventuallyEq`: dual lines.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

/-- The projection onto the line of a pair. -/
def pairLine (v : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b => unitPair v a * conj (unitPair v b)

variable {v : ℂ × ℂ} {P : Matrix (Fin 2) (Fin 2) ℂ} {u : Fin 2 → ℂ}

theorem pairLine_apply (v : ℂ × ℂ) (a b : Fin 2) :
    pairLine v a b = ![v.1, v.2] a * conj (![v.1, v.2] b) / lengthSq v := by
  have h (v : ℂ × ℂ) (a : Fin 2) : unitPair v a = ((√(lengthSq v))⁻¹ : ℝ) * ![v.1, v.2] a := by
    fin_cases a <;> simp [unitPair]
  have h1 : (((√(lengthSq v))⁻¹ : ℝ) : ℂ) * ((√(lengthSq v))⁻¹ : ℝ) = (lengthSq v : ℂ)⁻¹ := by
    have h0 : 0 ≤ lengthSq v := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt h0, Complex.ofReal_inv]
  simp only [pairLine, Matrix.of_apply, h, map_mul, Complex.conj_ofReal]
  rw [div_eq_mul_inv, ← h1]
  ring

theorem projectsOnto_pairLine (hv : v ≠ 0) : ProjectsOnto (pairLine v) (unitPair v) :=
  ⟨sum_unitPair hv, fun _ _ => rfl⟩

/-- The line of a multiple of a pair. -/
theorem pairLine_smul {c : ℂ} (hc : c ≠ 0) (v : ℂ × ℂ) :
    pairLine (c * v.1, c * v.2) = pairLine v := by
  have hl : (lengthSq (c * v.1, c * v.2) : ℂ) = c * conj c * lengthSq v := by
    simp only [coe_lengthSq, map_mul]
    ring
  have h (v : ℂ × ℂ) (a : Fin 2) : ![c * v.1, c * v.2] a = c * ![v.1, v.2] a := by
    fin_cases a <;> rfl
  ext a b
  rw [pairLine_apply, pairLine_apply, hl, h, h, map_mul, mul_mul_mul_comm,
    mul_div_mul_left _ _ (mul_ne_zero hc ((map_ne_zero _).2 hc))]

/-- The projection onto the line of a unit vector. -/
theorem _root_.FurtherProofs.InstantonKnot.ProjectsOnto.eq_pairLine (h : ProjectsOnto P u) :
    P = pairLine (u 0, u 1) := by
  have h1 := h.sum_eq
  rw [Fin.sum_univ_two] at h1
  have hl : (lengthSq (u 0, u 1) : ℂ) = 1 := by
    rw [coe_lengthSq, ← h1]
    ring
  ext a b
  rw [pairLine_apply, hl, div_one, h.apply_eq]
  fin_cases a <;> fin_cases b <;> rfl

/-- The slope of a line. -/
theorem eq_pairLine_slope (h : ProjectsOnto P u) (h0 : P 0 0 ≠ 0) :
    P = pairLine (1, P 1 0 / P 0 0) := by
  have hu : u 0 ≠ 0 := fun h' => h0 (by rw [h.apply_eq, h', zero_mul])
  have hu' : conj (u 0) ≠ 0 := (map_ne_zero _).2 hu
  conv_lhs => rw [h.eq_pairLine, ← pairLine_smul (inv_ne_zero hu)]
  rw [h.apply_eq, h.apply_eq, inv_mul_cancel₀ hu, mul_div_mul_right _ _ hu', div_eq_inv_mul]

/-- The inverse slope of a line. -/
theorem eq_pairLine_coordinate (h : ProjectsOnto P u) (h0 : P 1 1 ≠ 0) :
    P = pairLine (P 0 1 / P 1 1, 1) := by
  have hu : u 1 ≠ 0 := fun h' => h0 (by rw [h.apply_eq, h', zero_mul])
  have hu' : conj (u 1) ≠ 0 := (map_ne_zero _).2 hu
  conv_lhs => rw [h.eq_pairLine, ← pairLine_smul (inv_ne_zero hu)]
  rw [h.apply_eq, h.apply_eq, inv_mul_cancel₀ hu, mul_div_mul_right _ _ hu', div_eq_inv_mul]

theorem inv_div_eq (h : ProjectsOnto P u) (h0 : P 1 1 ≠ 0) : (P 0 1 / P 1 1)⁻¹ = P 1 0 / P 0 0 := by
  have hu : u 1 ≠ 0 := fun h' => h0 (by rw [h.apply_eq, h', zero_mul])
  simp only [h.apply_eq]
  by_cases hu' : u 0 = 0
  · simp [hu']
  · rw [inv_div, mul_div_mul_right _ _ ((map_ne_zero _).2 hu),
      mul_div_mul_right _ _ ((map_ne_zero _).2 hu')]

theorem contDiffAt_pairLine (hv : v ≠ 0) (a b : Fin 2) :
    ContDiffAt ℝ ∞ (fun v => pairLine v a b) v :=
  (contDiffAt_unitPair hv a).mul
    (Complex.conjCLE.contDiff.contDiffAt.comp v (contDiffAt_unitPair hv b))

private theorem left_ne_zero (z : ℂ) : ((z, 1) : ℂ × ℂ) ≠ 0 := fun h =>
  one_ne_zero (congrArg Prod.snd h)

private theorem right_ne_zero (z : ℂ) : ((1, z) : ℂ × ℂ) ≠ 0 := fun h =>
  one_ne_zero (congrArg Prod.fst h)

theorem contDiff_pairLine_left (a b : Fin 2) : ContDiff ℝ ∞ fun z => pairLine (z, 1) a b :=
  contDiff_iff_contDiffAt.2 fun z => (contDiffAt_pairLine (left_ne_zero z) a b).comp z
    (contDiffAt_id.prodMk contDiffAt_const)

theorem contDiff_pairLine_right (a b : Fin 2) : ContDiff ℝ ∞ fun z => pairLine (1, z) a b :=
  contDiff_iff_contDiffAt.2 fun z => (contDiffAt_pairLine (right_ne_zero z) a b).comp z
    (contDiffAt_const.prodMk contDiffAt_id)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Dual lines** have smooth slopes off `w`, and next to `w` the inverse of the slope vanishes
transversely on `w`. -/
theorem isLineOf_of_eventuallyEq {P : M → Matrix (Fin 2) (Fin 2) ℂ} {w : Set M}
    (h0 : ∀ x ∉ w, ∃ f : M → ℂ, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x ∧ ∀ᶠ y in 𝓝 x, P y = pairLine (1, f y))
    (h1 : ∀ x ∈ w, ∃ g : M → ℂ, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g x ∧ g x = 0 ∧
      Surjective (mfderiv I 𝓘(ℝ, ℂ) g x) ∧ ∀ᶠ y in 𝓝 x, P y = pairLine (g y, 1)) :
    IsLineOf I w P := by
  refine ⟨⟨fun a b x => ?_, fun x => ?_⟩, fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ w
    · obtain ⟨g, hg, -, -, h⟩ := h1 x hx
      exact ((contDiff_pairLine_left a b).contMDiff.contMDiffAt.comp x hg).congr_of_eventuallyEq
        (h.mono fun y hy => congrFun (congrFun hy a) b)
    · obtain ⟨g, hg, h⟩ := h0 x hx
      exact ((contDiff_pairLine_right a b).contMDiff.contMDiffAt.comp x hg).congr_of_eventuallyEq
        (h.mono fun y hy => congrFun (congrFun hy a) b)
  · by_cases hx : x ∈ w
    · obtain ⟨g, -, -, -, h⟩ := h1 x hx
      exact ⟨_, h.self_of_nhds ▸ projectsOnto_pairLine (left_ne_zero _)⟩
    · obtain ⟨g, -, h⟩ := h0 x hx
      exact ⟨_, h.self_of_nhds ▸ projectsOnto_pairLine (right_ne_zero _)⟩
  · by_cases hx : x ∈ w
    · obtain ⟨g, -, hg, -, h⟩ := h1 x hx
      simp [h.self_of_nhds, pairLine_apply, hg, hx]
    · obtain ⟨g, -, h⟩ := h0 x hx
      simpa [h.self_of_nhds, pairLine_apply, hx] using (lengthSq_pos (right_ne_zero (g x))).ne'
  · obtain ⟨g, hg, hg0, hs, h⟩ := h1 x hx
    have hmul : (fun z => pairLine (z, 1) 0 1) = fun z => z * pairLine (z, 1) 1 1 := by
      funext z
      simp [pairLine_apply, div_eq_mul_inv]
    have hd : HasFDerivAt (𝕜 := ℝ) (fun z => pairLine (z, 1) 0 1) (.id ℝ ℂ) (g x) := by
      rw [hmul, hg0]
      refine ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).mul ((contDiff_pairLine_left 1 1).differentiable
        (by simp) 0).hasFDerivAt).congr_fderiv ?_
      ext
      simp [pairLine_apply, lengthSq]
    have hc := hd.hasMFDerivAt.comp x (hg.mdifferentiableAt (by simp)).hasMFDerivAt
    have he : (fun y => P y 0 1) =ᶠ[𝓝 x] (fun z => pairLine (z, 1) 0 1) ∘ g :=
      h.mono fun y hy => congrFun (congrFun hy 0) 1
    rw [he.mfderiv_eq, hc.mfderiv]
    exact hs

end FurtherProofs.InstantonKnot.Official

end
