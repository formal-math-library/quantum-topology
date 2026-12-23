/-
The charts of the crossings of two strands across a thickened torus.
-/
import Canon.Lemmas.FurtherProofs.SkeinFloer.TwoStrands.Strands
import Canon.Lemmas.Skein.Homotopy.EventChart
import Canon.Lemmas.Skein.Homotopy.StandardCrossing

/-!
# Charts of crossings across a thickened torus

Let `π : ℝ³ → M` cover a thickened torus in an oriented three-manifold `M`, with deck group the
lattice `ℤ² × 0`, and let a core system run through the slab in two strands.  Near a height `z₀`
let the strands be the graphs `x = x₀ ± (z - z₀)`, the first one passing the second one on the
side of the smaller second coordinates.  The chart `π ∘ crossChart x₀ z₀` turns them into the two
strands of the standard crossing.

## Main definitions and results

* `FurtherProofs.SkeinFloer.crossChart`: the chart of `ℝ³`.
* `FurtherProofs.SkeinFloer.contMDiff_comp_crossChart`,
  `FurtherProofs.SkeinFloer.injective_comp_crossChart`,
  `FurtherProofs.SkeinFloer.preserves_comp_crossChart`: it gives a smooth injective
  orientation-preserving map into the manifold.
* `FurtherProofs.SkeinFloer.disjoint_crossChart`: the cubes at two distant heights are disjoint.
* `FurtherProofs.SkeinFloer.IsStrandPair.isCrossing`: the core system is standard at a crossing
  in this chart.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein Skein.Homotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {π : EuclideanSpace ℝ (Fin 3) → M}

/-- The chart at the height `z₀` over the point `(x₀, 1 / 4)` in which the strands over the curves
`x = x₀ + (z - z₀)` and `x = x₀ - (z - z₀)` are the axes of the standard crossing. -/
def crossChart (x₀ z₀ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  aloft (x₀ + (squashLine (q 0) - squashLine (q 1)) / 64, 1 / 4 - squashLine (q 2) / 64)
    (z₀ + (squashLine (q 0) + squashLine (q 1)) / 64)

/-- In the cube `|q k| ≤ 4` the chart is affine. -/
theorem crossChart_of_abs_le (x₀ z₀ : ℝ) {q : EuclideanSpace ℝ (Fin 3)} (hq : ∀ k, |q k| ≤ 4) :
    crossChart x₀ z₀ q =
      aloft (x₀ + (q 0 - q 1) / 64, 1 / 4 - q 2 / 64) (z₀ + (q 0 + q 1) / 64) := by
  rw [crossChart, squashLine_of_abs_le (hq 0), squashLine_of_abs_le (hq 1),
    squashLine_of_abs_le (hq 2)]

/-- The chart is smooth. -/
theorem contDiff_crossChart (x₀ z₀ : ℝ) : ContDiff ℝ ∞ (crossChart x₀ z₀) := by
  have h : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => squashLine (q k) :=
    fun k => contDiff_squashLine.comp (contDiff_euclidean.1 contDiff_id k)
  exact contDiff_aloft ((contDiff_const.add (((h 0).sub (h 1)).div_const _)).prodMk
    (contDiff_const.sub ((h 2).div_const _))) (contDiff_const.add (((h 0).add (h 1)).div_const _))

/-- The chart gives a smooth map into the manifold. -/
theorem contMDiff_comp_crossChart (hπ : IsLatticeCover I π gridLattice) (x₀ z₀ : ℝ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ fun q => π (crossChart x₀ z₀ q) :=
  hπ.1.comp (contDiff_crossChart x₀ z₀).contMDiff

/-- Two points of the plane which differ by an integer vector and are close to each other are
equal. -/
theorem IntegerApart.eq {x y : ℝ × ℝ} (h : IntegerApart x y) (h₁ : |x.1 - y.1| < 1)
    (h₂ : |x.2 - y.2| < 1) : x = y := by
  obtain ⟨a, b, rfl⟩ := h
  rw [Prod.fst_add, add_sub_cancel_left, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt,
    Int.abs_lt_one_iff] at h₁
  rw [Prod.snd_add, add_sub_cancel_left, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt,
    Int.abs_lt_one_iff] at h₂
  rw [h₁, h₂]
  simp

/-- The relation is transitive. -/
theorem IntegerApart.trans {x y z : ℝ × ℝ} (h : IntegerApart x y) (h' : IntegerApart y z) :
    IntegerApart x z := by
  obtain ⟨a, b, rfl⟩ := h
  obtain ⟨a', b', rfl⟩ := h'
  refine ⟨a' + a, b' + b, ?_⟩
  push_cast
  ext
  · simp [add_assoc]
  · simp [add_assoc]

/-- The relation is symmetric. -/
theorem IntegerApart.symm {x y : ℝ × ℝ} (h : IntegerApart x y) : IntegerApart y x := by
  obtain ⟨a, b, rfl⟩ := h
  refine ⟨-a, -b, ?_⟩
  ext <;> simp

/-- The chart gives an injective map into the manifold. -/
theorem injective_comp_crossChart (hπ : IsLatticeCover I π gridLattice) (x₀ z₀ : ℝ) :
    Injective fun q => π (crossChart x₀ z₀ q) := by
  intro q q' h
  obtain ⟨h₁, h₂⟩ := (apply_aloft_eq_iff hπ).1 h
  have hb : ∀ k : Fin 3, |squashLine (q k)| < 5 := fun k => abs_squashLine_lt _
  have hb' : ∀ k : Fin 3, |squashLine (q' k)| < 5 := fun k => abs_squashLine_lt _
  have hbd : ∀ k : Fin 3, squashLine (q k) < 5 ∧ -5 < squashLine (q k) ∧
      squashLine (q' k) < 5 ∧ -5 < squashLine (q' k) := fun k =>
    ⟨(abs_lt.1 (hb k)).2, (abs_lt.1 (hb k)).1, (abs_lt.1 (hb' k)).2, (abs_lt.1 (hb' k)).1⟩
  obtain ⟨a1, a2, a3, a4⟩ := hbd 0
  obtain ⟨b1, b2, b3, b4⟩ := hbd 1
  obtain ⟨c1, c2, c3, c4⟩ := hbd 2
  have h₃ := h₁.eq (by rw [abs_lt]; constructor <;> simp only <;> linarith)
    (by rw [abs_lt]; constructor <;> simp only <;> linarith)
  rw [Prod.ext_iff] at h₃
  obtain ⟨h₃, h₄⟩ := h₃
  simp only at h₃ h₄
  ext k
  apply injective_squashLine
  fin_cases k
  · simp only [Fin.zero_eta]; linarith
  · simp only [Fin.mk_one]; linarith
  · simp only [Fin.reduceFinMk]; linarith

/-- The derivative of the chart. -/
theorem fderiv_crossChart_apply (x₀ z₀ : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (crossChart x₀ z₀) q v = !₂[
      (deriv squashLine (q 0) * v 0 - deriv squashLine (q 1) * v 1) / 64,
      -(deriv squashLine (q 2) * v 2 / 64),
      (deriv squashLine (q 0) * v 0 + deriv squashLine (q 1) * v 1) / 64] := by
  have hd := ((contDiff_crossChart x₀ z₀).differentiable (by simp) q).hasFDerivAt
  have hk := fun k => ((hasFDerivWithinAt_euclidean (t := univ)).1
    hd.hasFDerivWithinAt k).hasFDerivAt Filter.univ_mem
  have hs : ∀ k : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => squashLine (y k))
      (deriv squashLine (q k) • (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) q := by
    intro k
    have h1 : HasDerivAt squashLine (deriv squashLine (q k)) (q k) :=
      (contDiff_squashLine.differentiable (by simp) (q k)).hasDerivAt
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y k)
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q :=
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    have h3 := h1.comp_hasFDerivAt q h2
    exact h3
  have h0 := (hk 0).unique ((((hs 0).sub (hs 1)).mul_const (64 : ℝ)⁻¹).const_add x₀)
  have h1 := (hk 1).unique (((hs 2).mul_const (64 : ℝ)⁻¹).const_sub (1 / 4))
  have h2 := (hk 2).unique ((((hs 0).add (hs 1)).mul_const (64 : ℝ)⁻¹).const_add z₀)
  have e0 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h0
  have e1 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h1
  have e2 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h2
  ext k
  fin_cases k
  · simpa [div_eq_mul_inv, mul_comm] using e0
  · simpa [div_eq_mul_inv, mul_comm] using e1
  · simpa [div_eq_mul_inv, mul_comm, mul_add] using e2

/-- The chart gives an orientation-preserving map into the manifold. -/
theorem preserves_comp_crossChart [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    (hπ : IsLatticeCover I π gridLattice) (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    (x₀ z₀ : ℝ) :
    (Manifold.Orientation.euclidean 3).Preserves o fun q => π (crossChart x₀ z₀ q) := by
  intro q
  refine (ho _).comp ?_ (hπ.1.mdifferentiableAt (by simp))
    ((contDiff_crossChart x₀ z₀).contMDiff.mdifferentiableAt (by simp))
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  have h0 := deriv_squashLine_pos (q 0)
  have h1 := deriv_squashLine_pos (q 1)
  have h2 := deriv_squashLine_pos (q 2)
  have h3 := mul_pos (mul_pos h0 h1) h2
  simp [Module.Basis.toMatrix_apply, fderiv_crossChart_apply]
  nlinarith

/-- The cubes of the charts at two heights which differ by more than `1 / 4` are disjoint. -/
theorem disjoint_crossChart (hπ : IsLatticeCover I π gridLattice) {x₀ z₀ x₁ z₁ : ℝ}
    (h : 1 / 4 < |z₀ - z₁|) :
    Disjoint ((fun q => π (crossChart x₀ z₀ q)) '' {q | ∀ k, |q k| ≤ 4})
      ((fun q => π (crossChart x₁ z₁ q)) '' {q | ∀ k, |q k| ≤ 4}) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', hqq⟩
  simp only at hqq
  rw [crossChart_of_abs_le _ _ hq, crossChart_of_abs_le _ _ hq', apply_aloft_eq_iff hπ] at hqq
  have hz := hqq.2
  have b0 := abs_le.1 (hq 0)
  have b1 := abs_le.1 (hq 1)
  have c0 := abs_le.1 (hq' 0)
  have c1 := abs_le.1 (hq' 1)
  have h' : |z₀ - z₁| ≤ 1 / 4 := by
    rw [abs_le]
    constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, c0.1, c0.2, c1.1, c1.2]
  linarith

/-- **The crossing of two strands.**  Let a core system run through the slab in two strands which
near the height `z₀` are the graphs `x = x₀ ± (z - z₀)`, the first one going over a hill towards
the smaller second coordinates and the second one towards the greater ones.  Then the core system
is standard at a crossing in the chart at the height `z₀`. -/
theorem IsStrandPair.isCrossing {S : Set M} {n : ℕ} {c : Fin n → ℝ → M} {i₁ i₂ : Fin n}
    {t₁ v₁ t₂ v₂ : ℝ} {f g : ℝ → ℝ × ℝ} (h : IsStrandPair I π S c i₁ i₂ t₁ v₁ t₂ v₂ f g)
    (hπ : IsLatticeCover I π gridLattice) {x₀ z₀ : ℝ} (hz₀ : |z₀| ≤ 3 / 4)
    (hf : ∀ z, |z - z₀| ≤ 1 / 8 →
      IntegerApart (f z) (x₀ + (z - z₀), 1 / 4 - hill (64 * (z - z₀)) / 64))
    (hg : ∀ z, |z - z₀| ≤ 1 / 8 →
      IntegerApart (g z) (x₀ - (z - z₀), 1 / 4 + hill (64 * (z - z₀)) / 64)) :
    IsCrossing c (fun q => π (crossChart x₀ z₀ q)) i₁ i₂ (t₁ + v₁ * z₀) (v₁ / 64)
      (t₂ + v₂ * z₀) (v₂ / 64) := by
  have hz := abs_le.1 hz₀
  have hh : ∀ x, |hill x| ≤ 4 := fun x => by
    rw [abs_of_nonneg (hill_nonneg x)]
    linarith [hill_le_one x]
  refine ⟨div_ne_zero h.speed₁ (by norm_num), div_ne_zero h.speed₂ (by norm_num),
    fun x hx => ?_, fun y hy => ?_, fun i s q hq hs => ?_⟩
  · have hx' : |x| ≤ 4 := abs_le.2 hx
    have h1 : t₁ + v₁ * z₀ + v₁ / 64 * x = t₁ + v₁ * (z₀ + x / 64) := by ring
    have h2 : z₀ + x / 64 - z₀ = x / 64 := by ring
    rw [h1, h.strand₁ _ ⟨by linarith [hx.1], by linarith [hx.2]⟩, crossChart_of_abs_le,
      apply_aloft_eq_iff hπ]
    · refine ⟨?_, by simp⟩
      have h3 := hf (z₀ + x / 64) (by
        rw [h2, abs_le]
        constructor <;> linarith [hx.1, hx.2])
      rw [h2] at h3
      have h4 : 64 * (x / 64) = x := by ring
      rw [h4] at h3
      simpa using h3
    · intro k
      fin_cases k
      · simpa using hx'
      · simp
      · simpa using hh x
  · have hy' : |y| ≤ 4 := abs_le.2 hy
    have h1 : t₂ + v₂ * z₀ + v₂ / 64 * y = t₂ + v₂ * (z₀ + y / 64) := by ring
    have h2 : z₀ + y / 64 - z₀ = y / 64 := by ring
    rw [h1, h.strand₂ _ ⟨by linarith [hy.1], by linarith [hy.2]⟩, crossChart_of_abs_le,
      apply_aloft_eq_iff hπ]
    · refine ⟨?_, by simp⟩
      have h3 := hg (z₀ + y / 64) (by
        rw [h2, abs_le]
        constructor <;> linarith [hy.1, hy.2])
      rw [h2] at h3
      have h4 : 64 * (y / 64) = y := by ring
      rw [h4] at h3
      simpa [neg_div, sub_eq_add_neg] using h3
    · intro k
      fin_cases k
      · simp
      · simpa using hy'
      · simpa using hh y
  · have b0 := abs_le.1 (hq 0)
    have b1 := abs_le.1 (hq 1)
    have b2 := abs_le.1 (hq 2)
    rw [crossChart_of_abs_le _ _ hq] at hs
    set z : ℝ := z₀ + (q 0 + q 1) / 64 with hzdef
    have hz1 : z ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [b0.1, b1.1], by linarith [b0.2, b1.2]⟩
    have hz2 : z - z₀ = (q 0 + q 1) / 64 := by rw [hzdef]; ring
    have hz3 : |z - z₀| ≤ 1 / 8 := by
      rw [hz2, abs_le]
      constructor <;> linarith [b0.1, b1.1, b0.2, b1.2]
    have h5 : 64 * (z - z₀) = q 0 + q 1 := by rw [hz2]; ring
    rcases h.box i s _ z hz1 hs with ⟨hi, k, hk⟩ | ⟨hi, k, hk⟩
    · left
      have h1 : c i s = π (aloft (f z) z) := by
        rw [hi, hk, h.core.apply_add_intCast, h.strand₁ _ hz1]
      rw [h1, apply_aloft_eq_iff hπ] at hs
      have h2 := hs.1.symm.trans (hf z hz3)
      rw [h5, hz2] at h2
      have h3 := hill_nonneg (q 0 + q 1)
      have h4 := hill_le_one (q 0 + q 1)
      have h6 := h2.eq
        (by rw [abs_lt]; constructor <;> simp only <;> linarith [b0.1, b1.1, b0.2, b1.2])
        (by rw [abs_lt]; constructor <;> simp only <;> linarith [b2.1, b2.2])
      rw [Prod.ext_iff] at h6
      simp only at h6
      have h7 : q 1 = 0 := by linarith [h6.1]
      rw [h7, add_zero] at h6
      exact ⟨h7, by linarith [h6.2]⟩
    · right
      have h1 : c i s = π (aloft (g z) z) := by
        rw [hi, hk, h.core.apply_add_intCast, h.strand₂ _ hz1]
      rw [h1, apply_aloft_eq_iff hπ] at hs
      have h2 := hs.1.symm.trans (hg z hz3)
      rw [h5, hz2] at h2
      have h3 := hill_nonneg (q 0 + q 1)
      have h4 := hill_le_one (q 0 + q 1)
      have h6 := h2.eq
        (by rw [abs_lt]; constructor <;> simp only <;> linarith [b0.1, b1.1, b0.2, b1.2])
        (by rw [abs_lt]; constructor <;> simp only <;> linarith [b2.1, b2.2])
      rw [Prod.ext_iff] at h6
      simp only at h6
      have h7 : q 0 = 0 := by linarith [h6.1]
      rw [h7, zero_add] at h6
      exact ⟨h7, by linarith [h6.2]⟩

end FurtherProofs.SkeinFloer
