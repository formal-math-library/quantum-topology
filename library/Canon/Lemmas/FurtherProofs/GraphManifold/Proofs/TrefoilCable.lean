/-
Surgeries on cables of the trefoil that are no L-spaces.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.Drop
import Canon.Lemmas.FurtherProofs.GraphManifold.FloerProperty
import Canon.Lemmas.FurtherProofs.GraphManifold.Moves
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.KnotNoLSpace
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.LensFilling
import Canon.Lemmas.FurtherProofs.GraphManifold.SmallSlopes
import Canon.Lemmas.FurtherProofs.GraphManifold.SolidCoordinates

/-!
# Surgeries on cables of the trefoil

The boundary torus of a tube of the trefoil splits a surgery on a cable into a pair of pants times
the circle with two solid tori and the exterior of the trefoil.

## Main definition

* `GraphManifold.Code.trefoil`: the tree of the exterior of the trefoil.

## Main results

* `GraphManifold.closure_fillingSlopes_trefoil_subset`: the surgeries on the trefoil that are no
  L-spaces.
* `GraphManifold.exists_noLSpace_trefoil_cable`: surgeries on cables that are no L-spaces.
-/

open Set
open Metric (sphere)
open scoped LaurentPolynomial Manifold OnePoint

namespace FurtherProofs.GraphManifold

/-- The exterior of the trefoil is a pair of pants times the circle with two solid tori. -/
def Code.trefoil : Code :=
  .node ⟨!![-2, 1; -1, 1], by simp⟩ .solid ⟨!![-3, 2; 2, -1], by simp⟩ .solid

/-- The gluing with the opposite directions on both circles. -/
def Gluing.neg (B : Gluing) : Gluing :=
  ⟨-B.1, by rw [Matrix.det_neg, B.2]; simp⟩

/-- The directions of the circles of a solid torus do not matter. -/
theorem noLSpace_neg_iff {c : Code} {B : Gluing} :
    (⟨c, B.neg, .solid⟩ : ClosedCode).NoLSpace ↔ (⟨c, B, .solid⟩ : ClosedCode).NoLSpace := by
  refine ClosedCode.noLSpace_congr fun Y _ ⟨K, L, f, g, hK, hL, hf, hg, hcov, hKL, hfg⟩ => ?_
  refine ⟨K, L, f, _, hK, hL, hf, hg.solid_comp (P := -1) (by simp) (by simp [Matrix.det_neg]),
    hcov, hKL, fun x => ?_⟩
  rw [Function.comp_apply, hfg, ← ContinuousMap.comp_apply, ← Torus.monomialMap_mul]
  simp [Gluing.neg]

/-- The turn of the pieces around a node. -/
theorem noLSpace_rotate {r s t : Code} {A B C : Gluing} :
    (⟨.node A s B t, C, r⟩ : ClosedCode).NoLSpace ↔
      (⟨.node B t C r, A, s⟩ : ClosedCode).NoLSpace :=
  ClosedCode.noLSpace_congr fun _ _ h => h.rotate

/-- A solid torus whose fibre winds once around the core may be left out. -/
theorem noLSpace_drop_iff {r s : Code} {A B C D : Gluing} (hB : |C.1 0 0| = 1)
    (hD : B.1 * D.1 = !![-1, 0; C.1 1 0 * C.1 0 0, 1] * A.1) :
    (⟨.node A r B s, C, .solid⟩ : ClosedCode).NoLSpace ↔ (⟨s, D, r⟩ : ClosedCode).NoLSpace :=
  ClosedCode.noLSpace_congr fun _ _ h => h.rotate.drop hB hD

/-- The surgery of slope `5` on the trefoil is a lens space. -/
theorem not_noLSpace_trefoil_five :
    ¬ (⟨.trefoil, ⟨!![1, 0; 1, -1], by simp⟩, .solid⟩ : ClosedCode).NoLSpace := by
  rw [Code.trefoil, noLSpace_drop_iff (D := ⟨!![-4, 3; -5, 4], by simp⟩) (by simp) (by simp),
    noLSpace_solid_iff]
  simp

/-- The trefoil, whose Alexander polynomial has the degree one. -/
theorem exists_isKnotExterior_trefoil :
    ∃ (J : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (Δ : ℤ[T;T⁻¹]),
      Code.trefoil.IsKnotExterior !![0, 1; -1, 6] J ∧
        Alexander.IsNormalizedAlexanderPolynomial J.complement Δ ∧
          IsGreatest {j : ℤ | Δ.coeff j ≠ 0} 1 := by
  obtain ⟨J, Δ, hJ, hΔ⟩ := (isKnotExterior_solid (.refl Knot.unknot.toSphere)).exists_cable
    ((Alexander.isAlexanderPolynomial_unknot_complement_and_isConwayNormalized_iff 1).2 rfl)
    isGreatest_coeff_one (p := 3) (q := 2) (u := 1) (v := 2) (by norm_num) (by norm_num)
    (by norm_num) (A := ⟨!![-2, 1; -1, 1], by simp⟩) (G := ⟨!![-3, 2; 2, -1], by simp⟩) rfl rfl
    (by decide) (g' := 1) (by norm_num)
  exact ⟨J, Δ, hJ, hΔ⟩

/-- **Surgeries on the trefoil.**  If the surgery with the slope `a / b` is no L-space, `a / b` is
less than one. -/
theorem le_of_noLSpace_trefoil {B : Gluing} (h : (⟨.trefoil, B, .solid⟩ : ClosedCode).NoLSpace) :
    5 * B.1 1 0 ^ 2 ≤ B.1 0 0 * B.1 1 0 := by
  wlog hb : 0 < B.1 1 0 generalizing B
  · obtain hb | hb := (not_lt.1 hb).eq_or_lt
    · simp [hb]
    · simpa [Gluing.neg] using this (noLSpace_neg_iff.2 h) (by simpa [Gluing.neg] using hb)
  rw [sq, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hb.le
  by_contra! hlt
  obtain ⟨J, Δ, hJ, hΔ, hg⟩ := exists_isKnotExterior_trefoil
  have h1 := (hJ.noLSpace_iff (n := 5) (by norm_num) (by decide) not_noLSpace_trefoil_five hΔ hg
    (a := 6 * B.1 1 0 - B.1 0 0) (b := B.1 1 0) (by linarith) hb (B := B) ?_).1 h
  · linarith
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- The slopes on the boundary torus of the exterior of the trefoil along which it has to be filled
to get no L-space. -/
theorem closure_fillingSlopes_trefoil_subset :
    closure (fillingSlopes ClosedCode.NoLSpace .trefoil) ⊆ (↑) '' Icc (-(1 / 5) : ℝ) 0 := by
  refine closure_minimal ?_ (isCompact_Icc.image OnePoint.continuous_coe).isClosed
  rintro x ⟨B, hx, hB⟩
  have h := le_of_noLSpace_trefoil hB
  have h0 : B.1 0 0 ≠ 0 := fun h0 => by
    have h1 : B.1 1 0 = 0 := by
      rw [h0, zero_mul] at h
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
    have := B.2
    rw [Matrix.det_fin_two, h0, h1] at this
    simp at this
  have hs : B.HasSlope (-B.1 1 0 / B.1 0 0) := mul_div_cancel₀ _ (Int.cast_ne_zero.2 h0)
  refine ⟨_, ?_, MulAction.injective B.toGL ((Gluing.hasSlope_iff.1 hs).trans hx.symm)⟩
  have h2 : (5 * (B.1 1 0 / B.1 0 0) ^ 2 : ℝ) ≤ B.1 1 0 / B.1 0 0 := by
    have h3 : (0 : ℝ) < (B.1 0 0) ^ 2 := by positivity
    have h4 : (5 * B.1 1 0 ^ 2 : ℝ) ≤ B.1 0 0 * B.1 1 0 := by exact_mod_cast h
    calc (5 * (B.1 1 0 / B.1 0 0) ^ 2 : ℝ) = 5 * B.1 1 0 ^ 2 / B.1 0 0 ^ 2 := by ring
      _ ≤ B.1 0 0 * B.1 1 0 / B.1 0 0 ^ 2 := by gcongr
      _ = B.1 1 0 / B.1 0 0 := by field_simp
  push_cast
  rw [neg_div]
  constructor <;> nlinarith

/-- The slopes on the boundary torus of the tube that contains a cable of the trefoil. -/
theorem mem_Icc_of_smul_mem {x p y m : ℕ} (hm : 0 < m) (hp : 0 < p) (h : y * p = x * m + 1)
    {G : Gluing} (hG : G.1 = !![-(p : ℤ), 5 * p - m; (x : ℤ), y - 5 * x]) {z : OnePoint ℝ}
    (hz : G.toGL • z ∈ ((↑) '' Icc (-(1 / 5) : ℝ) 0 : Set (OnePoint ℝ))) :
    z ∈ ((↑) '' Icc (x / p : ℝ) (y / m) : Set (OnePoint ℝ)) := by
  obtain ⟨w, ⟨hw, hw'⟩, hwz⟩ := hz
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have h : (y * p : ℝ) = x * m + 1 := by exact_mod_cast h
  have hE : 0 < (5 * p - m) * w + p := by
    obtain rfl | hw' := hw'.eq_or_lt
    · simpa
    · nlinarith [mul_nonneg hp0.le (by linarith : 0 ≤ 1 + 5 * w), mul_pos hm0 (neg_pos.2 hw')]
  refine ⟨((5 * x - y) * w + x) / ((5 * p - m) * w + p), ⟨?_, ?_⟩, MulAction.injective G.toGL ?_⟩
  · rw [div_le_div_iff₀ hp0 hE]
    nlinarith
  · rw [div_le_div_iff₀ hE hm0]
    nlinarith
  · refine Eq.trans ?_ hwz
    dsimp only
    rw [OnePoint.smul_some_eq_ite]
    have h00 : G.toGL 0 0 = -p := by
      change ((G.1 0 0 : ℤ) : ℝ) = _
      simp [hG]
    have h01 : G.toGL 0 1 = x := by
      change ((G.1 1 0 : ℤ) : ℝ) = _
      simp [hG]
    have h10 : G.toGL 1 0 = 5 * p - m := by
      change ((G.1 0 1 : ℤ) : ℝ) = _
      simp [hG]
    have h11 : G.toGL 1 1 = y - 5 * x := by
      change ((G.1 1 1 : ℤ) : ℝ) = _
      simp [hG]
    have h1 : (5 * p - m) * (((5 * x - y) * w + x) / ((5 * p - m) * w + p)) + (y - 5 * x) =
        1 / ((5 * p - m) * w + p) := by
      field_simp
      linear_combination h
    have h2 : -p * (((5 * x - y) * w + x) / ((5 * p - m) * w + p)) + x =
        w / ((5 * p - m) * w + p) := by
      rw [eq_div_iff hE.ne', add_mul, mul_assoc, div_mul_cancel₀ _ hE.ne']
      linear_combination w * h
    rw [h00, h01, h10, h11, h1, h2, if_neg (one_div_pos.2 hE).ne', div_div_div_cancel_right₀ hE.ne',
      div_one]

/-- **Surgeries on cables of the trefoil that are no L-spaces.**  The surgery splits along the
boundary torus of a tube of the trefoil; `c` is the exterior of the trefoil. -/
theorem exists_noLSpace_trefoil_cable {x p y m : ℕ} (hm : 0 < m) (hp : 2 ≤ p)
    (h : y * p = x * m + 1) {r : ℚ} (hr : 1 < r * (p * (p + m))) (hr' : r * m < 1) :
    ∃ (c : Code) (A B G : Gluing), c.IsReduced ∧ c ≠ .solid ∧ A.HasSlope (-r) ∧
      B.HasSlope (-(x / p)) ∧ (⟨.node A .solid B .solid, G, c⟩ : ClosedCode).NoLSpace ∧
        ∀ z, G.toGL • z ∈ closure (fillingSlopes ClosedCode.NoLSpace c) →
          z ∈ ((↑) '' Set.Icc (x / p : ℝ) (y / m) : Set (OnePoint ℝ)) := by
  obtain ⟨A, hA, hA'⟩ := Gluing.exists_of_isCoprime r.isCoprime_num_den.symm
  have hp0 : (0 : ℚ) < p := Nat.cast_pos.2 (by omega)
  have h' : (y * p : ℤ) = x * m + 1 := by exact_mod_cast h
  let B : Gluing := ⟨!![-(p : ℤ), m; -(x : ℤ), y], by
    rw [Matrix.det_fin_two_of]
    linear_combination -h'⟩
  let G : Gluing := ⟨!![-(p : ℤ), 5 * p - m; (x : ℤ), y - 5 * x], by
    rw [Matrix.det_fin_two_of]
    linear_combination -h'⟩
  refine ⟨.trefoil, A, B, G, ⟨?_, trivial, ?_, trivial⟩, by simp [Code.trefoil], ?_, ?_, ?_,
    fun z hz => mem_Icc_of_smul_mem hm (by omega) h rfl (closure_fillingSlopes_trefoil_subset hz)⟩
  · simp [Gluing.IsReduced]
  · simp [Gluing.IsReduced]
  · simp [Gluing.HasSlope, hA, hA', Rat.den_mul_eq_num]
  · simp only [Gluing.HasSlope, B, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    field_simp
  · rw [← noLSpace_rotate, ← noLSpace_rotate]
    obtain ⟨J, Δ, hJ, hΔ, hg⟩ := exists_isKnotExterior_trefoil
    have hodd : Even ((p + m - 1 : ℤ) * (p - 1)) := by
      have : ¬ (Even (p : ℤ) ∧ Even (m : ℤ)) := fun ⟨h1, h2⟩ => by
        have := (h1.mul_left y).sub (h2.mul_left x)
        rw [h', add_sub_cancel_left] at this
        exact absurd this (by decide)
      rw [Int.even_mul, Int.even_sub, Int.even_sub, Int.even_add]
      tauto
    obtain ⟨g, hg'⟩ := hodd
    obtain ⟨K, Δ', hK, hΔ', hgK⟩ := hJ.exists_cable hΔ hg (p := p + m) (q := p) (u := x)
      (v := x + y) (by omega) (by omega) (by push_cast; linear_combination h') (A := B) (G := G)
      rfl rfl (by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply, Fin.sum_univ_two]
        · ring
        · linear_combination h'
        · linear_combination -h'
        · linear_combination 6 * h')
      (g' := p + g) (by push_cast; linear_combination -hg')
    have hden : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
    have hr0 : 0 < r := pos_of_mul_pos_left (one_pos.trans hr) (by positivity)
    have h1 : (r.den : ℤ) < r.num * (p * (p + m)) := by
      rw [← Rat.num_div_den r, div_mul_eq_mul_div, one_lt_div hden] at hr
      exact_mod_cast hr
    have h2 : r.num * m < r.den := by
      rw [← Rat.num_div_den r, div_mul_eq_mul_div, div_lt_one hden] at hr'
      exact_mod_cast hr'
    refine (hK.noLSpace_iff (n := p * (p + m) - 1) (by nlinarith) (N := ⟨!![1, 0; 1, -1], by simp⟩)
      ?_ ?_ hΔ' hgK (a := r.num * (p * (p + m)) - r.den) (b := r.num) (by linarith)
      (Rat.num_pos.2 hr0) ?_).2 ?_
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · rw [noLSpace_drop_iff (D := ⟨!![p * m - 1 - 5 * (p * p), 5 + 5 * (p * m) - m * m; -(p * p),
        1 + p * m], by rw [Matrix.det_fin_two_of]; ring⟩) (by simp) (by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [B, G, Matrix.mul_apply, Fin.sum_univ_two]
          · ring
          · ring
          · linear_combination -p * h'
          · linear_combination m * h')]
      intro hN
      have h3 := le_of_noLSpace_trefoil hN
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h3
      have h4 : (2 : ℤ) ≤ p * m := by nlinarith
      have h5 : (0 : ℤ) < p * p := by positivity
      nlinarith
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA, hA']
      ring
    · have : (2 * (p + g) - 1) * r.num = r.num * (p * (p + m)) - r.num * m := by
        linear_combination -r.num * hg'
      linarith

end FurtherProofs.GraphManifold
