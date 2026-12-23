/-
A squeeze of the plane that keeps the pictures of the Homfly relations.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Homfly.DiagramSkein.Pictures

/-!
# A squeeze of the standard square

The pictures of the framed Homfly relations run along the half axes near the edge of the standard
square.  So they do not change when the square is squeezed a little along the axes.

## Main results

* `Homfly.exists_squeeze`: the squeeze.
-/

open Diagram Set
open scoped ContDiff Topology

noncomputable section

namespace Homfly

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A squeeze of the line. -/
private theorem exists_squeeze_line : ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ (∀ t, 0 < deriv s t) ∧
    (∀ t, |t| ≤ 9 / 4 → s t = t) ∧ s 3 = 13 / 5 ∧ s (-3) = -(13 / 5) := by
  obtain ⟨φ, hφ, hφ', h0, h1⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine (a := 9 / 4)
    (b := 3) (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := -(2 / 5)) (by norm_num) one_pos one_pos
    (by norm_num)
  simp only [one_mul, add_zero] at h0 h1
  have hneg : ContDiff ℝ ∞ fun t => φ (-t) := hφ.comp contDiff_neg
  have hd (t) : HasDerivAt (fun t => φ t - φ (-t) - t) (deriv φ t + deriv φ (-t) - 1) t := by
    have h2 := ((hφ.differentiable (by simp)) (-t)).hasDerivAt.scomp t (hasDerivAt_neg t)
    have h3 := (((hφ.differentiable (by simp)) t).hasDerivAt.fun_sub h2).fun_sub (hasDerivAt_id' t)
    simpa using h3
  have hlow : ∀ t < 9 / 4, deriv φ t = 1 := fun t ht => by
    have h2 : φ =ᶠ[𝓝 t] fun t => t :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds ht) fun u hu => h0 u (le_of_lt hu)
    rw [h2.deriv_eq, deriv_id'']
  refine ⟨fun t => φ t - φ (-t) - t, (hφ.sub hneg).sub contDiff_id, fun t => ?_, fun t ht => ?_, ?_,
    ?_⟩
  · rw [(hd t).deriv]
    rcases le_total t 0 with h | h
    · linarith [hlow t (by linarith), hφ' (-t)]
    · linarith [hlow (-t) (by linarith), hφ' t]
  · have h2 := abs_le.1 ht
    simp only [h0 t h2.2, h0 (-t) (by linarith)]
    ring
  · norm_num [h1 3 le_rfl, h0 (-3) (by norm_num)]
  · norm_num [h1 3 le_rfl, h0 (-3) (by norm_num)]

/-- A strand over a half axis passes over no other strand. -/
private theorem not_over {P : Set (R3 × R3 × R3)} (hP : P \ middle = halfAxes ∨ P \ middle = ∅)
    {q : R3 × R3 × R3} (hq : q ∈ P \ middle) :
    ¬ ∃ q' ∈ P, vertProj q'.1 = vertProj q.1 ∧ q'.1 2 < q.1 2 := by
  rcases hP with hP | hP
  · rintro ⟨q', hq', h, hlt⟩
    have e0 : q'.1 0 = q.1 0 := congrArg (fun v => v 0) h
    have e1 : q'.1 1 = q.1 1 := congrArg (fun v => v 1) h
    have hm : q' ∈ P \ middle := ⟨hq', fun hm => hq.2 (by rwa [middle, mem_ofPred_eq, ← e0, ← e1])⟩
    have h2 : ∀ q ∈ halfAxes, q.1 2 = 0 := by
      rintro q ⟨d, rfl | rfl, t, a, e, b, -, -, -, rfl⟩ <;>
        simp [AxisStrands.axisOne, AxisStrands.axisTwo]
    rw [hP] at hq hm
    rw [h2 q hq, h2 q' hm] at hlt
    exact lt_irrefl _ hlt
  · rw [hP] at hq
    exact hq.elim

/-- **The squeeze.**  A map of the plane carries the standard square onto a smaller square, and the
pictures of the Homfly relations, seen from above, to themselves. -/
theorem exists_squeeze : ∃ σ : R2 → R2, ContDiff ℝ ∞ σ ∧ Function.Injective σ ∧
    (∀ p, 0 < (fderiv ℝ σ p).det) ∧ σ '' standardSquare = {p | ∀ k, |p k| ≤ 13 / 5} ∧
    ∀ P : Set (R3 × R3 × R3), (P \ middle = halfAxes ∨ P \ middle = ∅) →
      (fun q => (σ q.1, fderiv ℝ σ q.1 q.2.1, q.2.2)) ''
        (fromAbove P ∩ Prod.fst ⁻¹' standardSquare) =
      fromAbove P ∩ Prod.fst ⁻¹' {p | ∀ k, |p k| ≤ 13 / 5} := by
  obtain ⟨s, hs, hs', hid, h3, hn3⟩ := exists_squeeze_line
  have hmono : StrictMono s := strictMono_of_deriv_pos hs'
  have hid' : ∀ t, |t| < 9 / 4 → deriv s t = 1 := fun t ht => by
    have h2 : s =ᶠ[𝓝 t] fun t => t :=
      Filter.eventuallyEq_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds ht)
        fun u hu => hid u (le_of_lt hu)
    rw [h2.deriv_eq, deriv_id'']
  -- the values on the interval
  have hle : ∀ t, |s t| ≤ 13 / 5 ↔ |t| ≤ 3 := fun t => by
    rw [abs_le, abs_le, ← hn3, ← h3, hmono.le_iff_le, hmono.le_iff_le]
  have hlt : ∀ t, 2 < |s t| ↔ 2 < |t| := fun t => by
    constructor
    · intro h
      by_contra hn
      rw [not_lt] at hn
      rw [hid t (by linarith)] at h
      linarith
    · intro h
      rcases lt_abs.1 h with h | h
      · have := hmono h
        rw [hid 2 (by norm_num [abs_of_pos])] at this
        exact lt_abs.2 (Or.inl this)
      · have := hmono (show t < -2 by linarith)
        rw [hid (-2) (by norm_num [abs_of_pos])] at this
        exact lt_abs.2 (Or.inr (by linarith))
  have hsurj : ∀ r, |r| ≤ 13 / 5 → ∃ t, s t = r := fun r hr => by
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show (-3 : ℝ) ≤ 3 by norm_num)
      hs.continuous.continuousOn ⟨hn3.le.trans (abs_le.1 hr).1, (abs_le.1 hr).2.trans h3.ge⟩
    exact ⟨t, ht⟩
  -- the squeeze of the plane
  set σ : R2 → R2 := fun p =>
    s (p 0) • EuclideanSpace.single 0 1 + s (p 1) • EuclideanSpace.single 1 1 with hσ
  have hσa : ∀ p, σ p = !₂[s (p 0), s (p 1)] := fun p => by
    ext k
    fin_cases k <;> simp [hσ]
  have hσd : ∀ p u, fderiv ℝ σ p u = !₂[deriv s (p 0) * u 0, deriv s (p 1) * u 1] := fun p u => by
    have h1 : ∀ k : Fin 2, HasFDerivAt (fun p : R2 => s (p k))
        (deriv s (p k) • (EuclideanSpace.proj k : R2 →L[ℝ] ℝ)) p := fun k =>
      ((hs.differentiable (by simp)) (p k)).hasDerivAt.comp_hasFDerivAt p
        (EuclideanSpace.proj k : R2 →L[ℝ] ℝ).hasFDerivAt
    rw [hσ, (((h1 0).smul_const _).fun_add ((h1 1).smul_const _)).fderiv]
    ext k
    fin_cases k <;> simp
  have hin : ∀ q ∈ middle, σ (vertProj q.1) = vertProj q.1 ∧
      ∀ u, fderiv ℝ σ (vertProj q.1) u = u := by
    rintro q ⟨h0, h1⟩
    have h0' : |(vertProj q.1) 0| ≤ 2 := h0
    have h1' : |(vertProj q.1) 1| ≤ 2 := h1
    constructor
    · rw [hσa, hid _ (by linarith), hid _ (by linarith)]
      ext k
      fin_cases k <;> rfl
    · intro u
      rw [hσd, hid' _ (by linarith), hid' _ (by linarith)]
      ext k
      fin_cases k <;> simp
  have hout : ∀ d, (d = AxisStrands.axisOne ∨ d = AxisStrands.axisTwo) → ∀ t a : ℝ,
      σ (vertProj (t • d)) = vertProj (s t • d) ∧
        fderiv ℝ σ (vertProj (t • d)) (vertProj (a • d)) = vertProj ((deriv s t * a) • d) := by
    have h0 := hid 0 (by norm_num)
    rintro d (rfl | rfl) t a
    · rw [hσa, hσd]
      constructor <;> ext k <;> fin_cases k <;> simp [AxisStrands.axisOne, vertProj, h0]
    · rw [hσa, hσd]
      constructor <;> ext k <;> fin_cases k <;> simp [AxisStrands.axisTwo, vertProj, h0]
  have hsq : ∀ {d}, (d = AxisStrands.axisOne ∨ d = AxisStrands.axisTwo) → ∀ {t r : ℝ}, 0 ≤ r →
      ((∀ k, |(vertProj (t • d)) k| ≤ r) ↔ |t| ≤ r) := by
    rintro d (rfl | rfl) t r hr <;>
      simp [Fin.forall_fin_two, AxisStrands.axisOne, AxisStrands.axisTwo, vertProj, hr]
  refine ⟨σ, ?_, fun p q h => ?_, fun p => ?_, ?_, fun P hP => ?_⟩
  · exact ((hs.comp (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff).smul
      contDiff_const).add
        ((hs.comp (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff).smul contDiff_const)
  · rw [hσa, hσa] at h
    have h0 : s (p 0) = s (q 0) := congrArg (fun v => v 0) h
    have h1 : s (p 1) = s (q 1) := congrArg (fun v => v 1) h
    ext k
    fin_cases k
    exacts [hmono.injective h0, hmono.injective h1]
  · rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simpa [LinearMap.toMatrix_apply, hσd] using mul_pos (hs' (p 0)) (hs' (p 1))
  · ext p
    constructor
    · rintro ⟨q, hq, rfl⟩ k
      rw [hσa]
      fin_cases k
      exacts [(hle _).2 (hq 0), (hle _).2 (hq 1)]
    · intro hp
      obtain ⟨t₀, h0⟩ := hsurj _ (hp 0)
      obtain ⟨t₁, h1⟩ := hsurj _ (hp 1)
      refine ⟨!₂[t₀, t₁], fun k => ?_, ?_⟩
      · fin_cases k
        exacts [(hle _).1 (h0 ▸ hp 0), (hle _).1 (h1 ▸ hp 1)]
      · rw [hσa]
        ext k
        fin_cases k
        exacts [h0, h1]
  · -- the strands along a half axis
    have key : ∀ q ∈ P \ middle, P \ middle = halfAxes := fun q hq =>
      hP.resolve_right fun h => (h ▸ hq : q ∈ (∅ : Set _)).elim
    ext y
    constructor
    · rintro ⟨_, ⟨⟨q, hq, rfl⟩, hqs⟩, rfl⟩
      by_cases hm : q ∈ middle
      · refine ⟨⟨q, hq, ?_⟩, fun k => ?_⟩
        · simp only [(hin q hm).1, (hin q hm).2]
        · simp only [(hin q hm).1]
          fin_cases k
          exacts [hm.1.trans (by norm_num), hm.2.trans (by norm_num)]
      · have hax := key q ⟨hq, hm⟩
        obtain ⟨d, hd, t, a, e, b, ht, ha, he, rfl⟩ : q ∈ halfAxes := hax ▸ ⟨hq, hm⟩
        have hq' : (s t • d, (deriv s t * a) • d, (1 : ℝ) • vertical + (0 : ℝ) • d) ∈ P \ middle :=
          hax ▸ ⟨d, hd, s t, _, 1, 0, (hlt t).2 ht, mul_pos (hs' t) ha, one_pos, rfl⟩
        refine ⟨⟨_, hq'.1, ?_⟩, ?_⟩
        · refine Prod.ext (hout d hd t a).1.symm (Prod.ext (hout d hd t a).2.symm ?_)
          exact propext (iff_of_false (not_over hP hq') (not_over hP ⟨hq, hm⟩))
        · simp only [mem_preimage, (hout d hd t a).1]
          exact (hsq hd (by norm_num)).2 ((hle t).2 ((hsq hd (by norm_num)).1 hqs))
    · rintro ⟨⟨q, hq, rfl⟩, hqs⟩
      by_cases hm : q ∈ middle
      · refine ⟨_, ⟨⟨q, hq, rfl⟩, fun k => ?_⟩, ?_⟩
        · fin_cases k
          exacts [hm.1.trans (by norm_num), hm.2.trans (by norm_num)]
        · simp only [(hin q hm).1, (hin q hm).2]
      · have hax := key q ⟨hq, hm⟩
        obtain ⟨d, hd, t', a', e, b, ht', ha', he, rfl⟩ : q ∈ halfAxes := hax ▸ ⟨hq, hm⟩
        have ht3 := (hsq hd (by norm_num)).1 hqs
        obtain ⟨t, rfl⟩ := hsurj t' ht3
        have hq' : (t • d, (a' / deriv s t) • d, (1 : ℝ) • vertical + (0 : ℝ) • d) ∈ P \ middle :=
          hax ▸ ⟨d, hd, t, _, 1, 0, (hlt t).1 ht', div_pos ha' (hs' t), one_pos, rfl⟩
        refine ⟨_, ⟨⟨_, hq'.1, rfl⟩, (hsq hd (by norm_num)).2 ((hle t).1 ht3)⟩, ?_⟩
        refine Prod.ext (hout d hd t 0).1 (Prod.ext ((hout d hd t _).2.trans ?_) ?_)
        · rw [mul_div_cancel₀ _ (hs' t).ne']
        · exact propext (iff_of_false (not_over hP hq') (not_over hP ⟨hq, hm⟩))

end Homfly
