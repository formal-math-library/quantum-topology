/-
Tori over which the bundle of a complex line is odd.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.LineFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Periods
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Winding

/-!
# Odd tori and lines

A coordinate of a field of complex lines is a section of the dual line bundle.  If it has an odd
number of zeros on a torus, and all of them are transverse, then the bundle of the line is odd over
the torus.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOfLine.isOddTorus`: these tori.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {m : ℕ} {P : M → Matrix (Fin m) (Fin m) ℂ}

/-- The unit quaternions over a turn of a line are its square roots. -/
private theorem sq_eq_of_conj {p : ℍ[ℝ]} (hp : ‖p‖ = 1) {c : Circle}
    (h : ∀ u, p * u * p⁻¹ = lineTurn c u) : (p.imJ = 0 ∧ p.imK = 0) ∧
      (⟨p.re, p.imI⟩ : ℂ) ^ 2 = c := by
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by simp [hp])
  have h1 := (mul_inv_eq_iff_eq_mul₀ hp0).1 (h (ofPair Complex.I 0))
  have h2 := (mul_inv_eq_iff_eq_mul₀ hp0).1 (h (ofPair 0 1))
  rw [lineTurn_ofPair, Quaternion.ext_iff] at h1 h2
  simp at h1 h2
  have hJ : p.imJ = 0 := by linarith [h1.2]
  have hK : p.imK = 0 := by linarith [h1.1]
  have h3 : p.re ^ 2 + p.imI ^ 2 = 1 := by
    have h4 := Quaternion.normSq_eq_norm_mul_self p
    rw [Quaternion.normSq_def', hp, hJ, hK] at h4
    linarith
  refine ⟨⟨hJ, hK⟩, Complex.ext ?_ ?_⟩ <;> simp [sq]
  · linear_combination (c : ℂ).re * h3 + p.re * h2.2.2.1 - p.imI * h2.2.2.2
  · linear_combination (c : ℂ).im * h3 + p.imI * h2.2.2.1 + p.re * h2.2.2.2

/-- A real-linear map onto the plane has a determinant. -/
private theorem planeDet_ne_zero {L : ℂ →L[ℝ] ℂ} (hL : Function.Surjective L) :
    ContinuousLog.planeDet L ≠ 0 := fun h => by
  have h1 (v : ℂ) : L v = v.re • L 1 + v.im • L Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  obtain ⟨v, hv⟩ := hL 1
  obtain ⟨v', hv'⟩ := hL Complex.I
  rw [h1, Complex.ext_iff] at hv hv'
  simp at hv hv'
  rw [ContinuousLog.planeDet] at h
  refine one_ne_zero (α := ℝ) ?_
  linear_combination -hv.1 - hv'.2 * (v.re * (L 1).re + v.im * (L Complex.I).re) +
    hv.2 * (v'.re * (L 1).re + v'.im * (L Complex.I).re) + (v.re * v'.im - v.im * v'.re) * h

/-- **Tori on which a coordinate of the line has an odd number of zeros.** -/
theorem IsOfLine.isOddTorus (h : F.IsOfLine P) {φ : ℝ × ℝ → M} (hφ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ φ)
    (hl : ∀ z, φ (z + (1, 0)) = φ z) (hr : ∀ z, φ (z + (0, 1)) = φ z) {a : Fin m} {w : Set (ℝ × ℝ)}
    (hw : ∀ z, P (φ z) a a = 0 ↔ z ∈ w)
    (hs : ∀ z ∈ w, ∃ b, Function.Surjective (fderiv ℝ (fun y => P (φ y) a b) z))
    (hi : w ∩ Icc 0 1 ⊆ interior (Icc 0 1)) (hodd : Odd (w ∩ Icc 0 1).ncard) :
    F.IsOddTorus φ := by
  obtain ⟨V, u, hV, hu, hu1, hVu⟩ := h.exists_frameAlong hφ
  obtain ⟨p, hp, hp1⟩ := hV.exists_conj_eq (hV.comp_add hl)
  obtain ⟨q, hq, hq1⟩ := hV.exists_conj_eq (hV.comp_add hr)
  have key {e : ℝ × ℝ} (he : ∀ z, φ (z + e) = φ z) {g : ℝ × ℝ → ℍ[ℝ]}
      (hg : ∀ z, ‖g z‖ = 1 ∧ ∀ p, V (z + e) p = V z (g z * p * (g z)⁻¹)) (z : ℝ × ℝ) :
      ((g z).imJ = 0 ∧ (g z).imK = 0) ∧
        ∀ a, u (z + e) a = (⟨(g z).re, (g z).imI⟩ : ℂ) ^ 2 * u z a := by
    obtain ⟨c, hc⟩ := (hu1 z).exists_eq_mul (he z ▸ hu1 (z + e))
    obtain ⟨h1, h2⟩ := sq_eq_of_conj (hg z).1 fun p => (V z).injective
      (((hg z).2 p).symm.trans (hVu (he z) hc p))
    exact ⟨h1, fun a => by rw [h2, hc]⟩
  refine hV.isOddTorus hφ hl hr (hp.differentiable (by simp)) hp1 (hq.differentiable (by simp))
    hq1 ?_
  have hfin : (w ∩ Icc 0 1).Finite := Set.finite_of_ncard_ne_zero fun h => by simp [h] at hodd
  let Z : Finset ℂ := hfin.toFinset.map Complex.equivRealProdCLM.symm.toEquiv.toEmbedding
  have hZ (ζ : ℂ) : ζ ∈ Z ↔ (ζ.re, ζ.im) ∈ w ∩ Icc 0 1 := by
    rw [Finset.mem_map_equiv, Finite.mem_toFinset]
    rfl
  let f (ζ : ℂ) : ℂ := u (ζ.re, ζ.im) a
  have hf : ContDiff ℝ ∞ f := (hu a).comp Complex.equivRealProdCLM.contDiff
  have hwu (z : ℝ × ℝ) : z ∈ w ↔ u z a = 0 := by
    rw [← hw, (hu1 z).apply_eq, Complex.mul_conj, Complex.ofReal_eq_zero, Complex.normSq_eq_zero]
  have hc {g : ℝ × ℝ → ℍ[ℝ]} (hg : ContDiff ℝ ∞ g) :
      Continuous fun z => (⟨(g z).re, (g z).imI⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((Quaternion.continuous_re.prodMk Quaternion.continuous_imI).comp hg.continuous)
  have h1 := mul_eq_of_edges (f := f) hf.continuous.continuousOn Z (L := fderiv ℝ f)
    (p := fun t => ⟨(p (0, t)).re, (p (0, t)).imI⟩) (q := fun t => ⟨(q (t, 0)).re, (q (t, 0)).imI⟩)
    (fun ζ hζ h0 => (hZ ζ).2 ⟨(hwu _).2 h0, ⟨hζ.1.1, hζ.2.1⟩, hζ.1.2, hζ.2.2⟩)
    (fun ζ hζ => ⟨(hwu _).1 ((hZ ζ).1 hζ).1, (hf.differentiable (by simp) ζ).hasFDerivAt,
      planeDet_ne_zero ?_⟩)
    (fun ζ hζ => ?_) ((hc hp).comp (by fun_prop)).continuousOn
    ((hc hq).comp (by fun_prop)).continuousOn (fun t _ => ?_) (fun t _ => ?_)
  · rw [Finset.card_map, ← ncard_eq_toFinset_card _ hfin, hodd.neg_one_pow, Complex.ext_iff] at h1
    have h2 := (key hl hp1 0).1
    have h3 := (key hr hq1 0).1
    have h4 := (key hl hp1 (0, 1)).1
    have h5 := (key hr hq1 (1, 0)).1
    simp [Prod.mk_zero_zero] at h1
    ext <;> simp [h2, h3, h4, h5]
    · linarith [h1.1]
    · linarith [h1.2]
  · obtain ⟨hζw, -⟩ := (hZ ζ).1 hζ
    set z : ℝ × ℝ := (ζ.re, ζ.im)
    have h0 := (hwu z).1 hζw
    obtain ⟨b, hb⟩ := hs z hζw
    have h2 (a : Fin m) : HasFDerivAt (fun z => u z a) (fderiv ℝ (fun z => u z a) z) z :=
      ((hu a).differentiable (by simp) z).hasFDerivAt
    have h3 (v : ℝ × ℝ) : fderiv ℝ (fun y => P (φ y) a b) z v =
        conj (u z b) * fderiv ℝ (fun z => u z a) z v := by
      rw [(((h2 a).mul (Complex.conjCLE.hasFDerivAt.comp z (h2 b))).congr_of_eventuallyEq
        (f₁ := fun z => P (φ z) a b) (.of_forall fun z => (hu1 z).apply_eq a b)).fderiv]
      show u z a * _ + _ = _
      rw [h0, zero_mul, zero_add]
      rfl
    intro c
    obtain ⟨v, hv⟩ := hb (conj (u z b) * c)
    obtain ⟨v', hv'⟩ := hb 1
    rw [h3] at hv hv'
    refine ⟨Complex.equivRealProdCLM.symm v, Eq.trans ?_
      (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hv') hv)⟩
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L (Complex.equivRealProdCLM.symm v))
      ((h2 a).comp ζ Complex.equivRealProdCLM.hasFDerivAt).fderiv
  · have h2 := hi ((hZ ζ).1 hζ)
    rw [← Prod.mk_zero_zero, ← Prod.mk_one_one, ← Icc_prod_Icc, interior_prod_eq, interior_Icc]
      at h2
    exact h2
  · have h2 := (key hl hp1 (0, t)).2 a
    simpa [f] using h2
  · have h2 := (key hr hq1 (t, 0)).2 a
    simpa [f] using h2

end FurtherProofs.InstantonKnot.QuaternionBundle
