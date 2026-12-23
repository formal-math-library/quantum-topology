/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Line
import Canon.Lemmas.FurtherProofs.BasicBundle.DiscExpansion
import Canon.Lemmas.FurtherProofs.BasicBundle.DiscPlace
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.PolarParts

/-!
# The complex of two charts and the corner

A bundle on a curve with parameters that is trivial on two charts has a complex with two terms,
given by its transition matrix.  If it is twisted with a line bundle without cohomology, then this
complex maps to the corner of the expansion of the matrix, and the map is bijective on cohomology.

## Main results

* `BasicBundle.Theta.exists_eq_expand_add`: series as sums of a function and a series without pole.
* `BasicBundle.Theta.exists_isQuis_corner`: **the complex of two charts is the corner.**
-/

noncomputable section

open PowerSeries LaurentSeries TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

namespace BasicBundle.Theta

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- The regular part commutes with changes of the coefficients. -/
theorem regularPart_mapCoeffAlgHom (q : ℕ → ℂ⟦X⟧) (f : LaurentSeries ℂ) :
    regularPart q (mapCoeffAlgHom (Algebra.ofId ℂ R) f) =
      PowerSeries.map (algebraMap ℂ R) (regularPart q f) := by
  ext k
  rw [PowerSeries.coeff_map, coeff_regularPart, coeff_regularPart, map_add,
    map_finsum (algebraMap ℂ R) (finite_support_negative f _)]
  simp only [map_mul]
  rfl

variable {C : TwoChartCurve ℂ} (E : C.Disc) {N : Submodule ℂ C.A}
  (hN : IsCompl N (Subalgebra.toSubmodule C.i₁.range)) {q : ℕ → ℂ⟦X⟧}
  (hq : ∀ n : ℕ, ∃ c ∈ N, E.exp c = HahnSeries.single (-(n : ℤ) - 1) 1 - (q n : LaurentSeries ℂ))

include hN hq in
/-- The regular part of a function with parameters in the complement vanishes. -/
theorem regularPart_expand_of_mem {c : R ⊗[ℂ] C.A}
    (hc : c ∈ LinearMap.range (N.subtype.lTensor R)) : regularPart q (expand E.exp R c) = 0 := by
  obtain ⟨z, rfl⟩ := hc
  induction z with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_zero]
  | tmul r n =>
    rw [LinearMap.lTensor_tmul, expand_tmul, regularPart_C_mul, regularPart_mapCoeffAlgHom,
      N.subtype_apply, regularPart_exp_of_mem E hN hq n.2, map_zero, smul_zero]

include hN hq in
/-- **A Laurent series is the sum of the expansion of a function in the complement and of its
regular part.** -/
theorem exists_eq_expand_add (y : LaurentSeries R) :
    ∃ c ∈ LinearMap.range (N.subtype.lTensor R),
      y = expand E.exp R c + (regularPart q y : LaurentSeries R) := by
  choose s hs hs' using id hq
  let c : R ⊗[ℂ] C.A :=
    ∑ n ∈ Finset.range (-y.order).toNat, y.coeff (-(n : ℤ) - 1) ⊗ₜ s n
  have hc : c ∈ LinearMap.range (N.subtype.lTensor R) := Submodule.sum_mem _ fun n _ =>
    ⟨y.coeff (-(n : ℤ) - 1) ⊗ₜ ⟨s n, hs n⟩, rfl⟩
  have h1 : ∀ k < 0, (y - expand E.exp R c).coeff k = 0 := by
    intro k hk
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n : ℤ) - 1 := ⟨(-k - 1).toNat, by omega⟩
    have hm (m : ℕ) : (expand E.exp R (y.coeff (-(m : ℤ) - 1) ⊗ₜ s m)).coeff (-(n : ℤ) - 1) =
        if m = n then y.coeff (-(n : ℤ) - 1) else 0 := by
      rw [E.coeff_expand_tmul, hs', HahnSeries.coeff_sub, PowerSeries.coeff_coe, if_pos hk,
        sub_zero, HahnSeries.coeff_single]
      split_ifs with h1 h2 h2
      · rw [h2, one_smul]
      · omega
      · omega
      · rw [zero_smul]
    rw [map_sum, HahnSeries.coeff_sub, HahnSeries.coeff_sum, Finset.sum_congr rfl fun m _ => hm m,
      Finset.sum_ite_eq', ite_eq_left_iff.2, sub_self]
    intro hn
    rw [Finset.mem_range, not_lt] at hn
    exact (HahnSeries.coeff_eq_zero_of_lt_order (by omega)).symm
  have h2 := coe_regularPart (q := q) (HahnSeries.le_orderTop_iff_forall.2 fun k hk =>
    h1 k (by exact_mod_cast hk))
  rw [map_sub, regularPart_expand_of_mem E hN hq hc, sub_zero] at h2
  exact ⟨c, hc, by rw [h2]; abel⟩

/-- Functions on the second chart with parameters have no pole. -/
theorem coe_regularPart_expand {z : R ⊗[ℂ] C.A}
    (hz : z ∈ LinearMap.range (C.i₁.toLinearMap.lTensor R)) :
    (regularPart q (expand E.exp R z) : LaurentSeries R) = expand E.exp R z := by
  obtain ⟨y, rfl⟩ := hz
  refine coe_regularPart (HahnSeries.le_orderTop_iff_forall.2 fun k hk => ?_)
  have hk' : k < 0 := by exact_mod_cast hk
  induction y with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, HahnSeries.coeff_add, hx, hy, add_zero]
  | tmul r b =>
    rw [LinearMap.lTensor_tmul, E.coeff_expand_tmul]
    exact (congrArg (· • r) ((E.mem_range_iff (C.i₁ b)).1 ⟨b, rfl⟩ k hk')).trans (zero_smul ℂ r)

/-- Functions with parameters without pole are defined on the second chart. -/
theorem mem_range_of_expand_eq_coe {z : R ⊗[ℂ] C.A} {f : R⟦X⟧}
    (h : expand E.exp R z = (f : LaurentSeries R)) :
    z ∈ LinearMap.range (C.i₁.toLinearMap.lTensor R) := by
  obtain ⟨y, rfl⟩ := E.exists_res₁_eq (z := z) fun n hn => by
    rw [h, PowerSeries.coeff_coe, if_pos hn]
  exact ⟨y, LinearMap.congr_fun (TensorProduct.ext' fun r b => rfl :
    C.i₁.toLinearMap.lTensor R = ((C.res₁ R).restrictScalars ℂ).toLinearMap) y⟩

variable (q) in
/-- The regular parts of the expansions of functions. -/
def regularExpansion (ι : Type*) : (ι → R ⊗[ℂ] C.A) →ₗ[R] ι → R⟦X⟧ where
  toFun v i := regularPart q (expand E.exp R (v i))
  map_add' v w := funext fun i => by simp only [Pi.add_apply, map_add]
  map_smul' r v := funext fun i => by
    have h : r • v i = (r ⊗ₜ 1) * v i := by
      rw [Algebra.smul_def]
      rfl
    rw [Pi.smul_apply, h, map_mul, expand_tmul, map_one, map_one, mul_one, regularPart_C_mul]
    rfl

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra in
/-- **The complex of two charts is the corner.** `N` are the functions on the overlap that are
sections of a line bundle without cohomology over the first chart. -/
theorem exists_isQuis_corner {C : TwoChartCurve ℂ} (E : C.Disc) {N : Submodule ℂ C.A}
    (hN : IsCompl N (Subalgebra.toSubmodule C.i₁.range)) {q : ℕ → ℂ⟦X⟧}
    (hq : ∀ n : ℕ, ∃ c ∈ N, E.exp c = HahnSeries.single (-(n : ℤ) - 1) 1 - (q n : LaurentSeries ℂ))
    {R : Type} [CommRing R] [Algebra ℂ R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : (Matrix ι ι (R ⊗[ℂ] C.A))ˣ) {M₀ M₁ M : Type} [AddCommGroup M₀] [AddCommGroup M₁]
    [AddCommGroup M] [Module R M₀] [Module R M₁] [Module R M] (d : M₀ × M₁ →ₗ[R] M)
    (x₀ : M₀ →ₗ[R] ι → R ⊗[ℂ] C.A) (x₁ : M₁ →ₗ[R] ι → R ⊗[ℂ] C.A)
    (x : M ≃ₗ[R] (ι → R ⊗[ℂ] C.A)) (h₀ : Function.Injective x₀)
    (h₀' : ∀ v, v ∈ LinearMap.range x₀ ↔ ∀ i, v i ∈ LinearMap.range (N.subtype.lTensor R))
    (h₁ : Function.Injective x₁)
    (h₁' : ∀ v, v ∈ LinearMap.range x₁ ↔
      ∀ i, v i ∈ LinearMap.range (C.i₁.toLinearMap.lTensor R))
    (hd : ∀ m, x (d m) = (g : Matrix ι ι (R ⊗[ℂ] C.A)).mulVec (x₁ m.2) - x₀ m.1) :
    ∃ χ : DetCohomology.Square d (corner q ((g : Matrix ι ι (R ⊗[ℂ] C.A)).map
      (LaurentSeries.expand E.exp R))), χ.IsQuis := by
  let e := expand E.exp R
  let G := (g : Matrix ι ι (R ⊗[ℂ] C.A)).map e
  have he (v : ι → R ⊗[ℂ] C.A) : G.mulVec (fun i => e (v i)) = fun i => e (g.val.mulVec v i) :=
    funext fun i => (RingHom.map_mulVec e.toRingHom g.val v i).symm
  have hx₁ (m : M₁) (i) : (regularPart q (e (x₁ m i)) : LaurentSeries R) = e (x₁ m i) :=
    coe_regularPart_expand E ((h₁' _).1 ⟨m, rfl⟩ i)
  have hx₀ (m : M₀) (i) : regularPart q (e (x₀ m i)) = 0 :=
    regularPart_expand_of_mem E hN hq ((h₀' _).1 ⟨m, rfl⟩ i)
  have hG : (g⁻¹.val.map e) * G = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    exact Matrix.map_one e (map_zero e) (map_one e)
  have hG' : G * (g⁻¹.val.map e) = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact Matrix.map_one e (map_zero e) (map_one e)
  have hlift {n : ι → R⟦X⟧} {c : ι → R ⊗[ℂ] C.A}
      (h : G.mulVec (fun j => (n j : LaurentSeries R)) = fun i => e (c i)) :
      (∀ i, e (g⁻¹.val.mulVec c i) = (n i : LaurentSeries R)) ∧
        ∃ m, x₁ m = g⁻¹.val.mulVec c := by
    have h1 (i) : e (g⁻¹.val.mulVec c i) = (n i : LaurentSeries R) := by
      refine (RingHom.map_mulVec e.toRingHom g⁻¹.val c i).trans ?_
      change (g⁻¹.val.map e).mulVec (fun i => e (c i)) i = _
      rw [← h, Matrix.mulVec_mulVec, hG, Matrix.one_mulVec]
    exact ⟨h1, (h₁' _).2 fun i => mem_range_of_expand_eq_coe E (h1 i)⟩
  refine ⟨⟨regularExpansion E q ι ∘ₗ x₁ ∘ₗ LinearMap.snd R M₀ M₁,
    regularExpansion E q ι ∘ₗ x.toLinearMap, fun m => funext fun i => ?_⟩, ?_, ?_, ?_, ?_⟩
  · change regularPart q (G.mulVec (fun j => (regularPart q (e (x₁ m.2 j)) : LaurentSeries R)) i) =
      regularPart q (e (x (d m) i))
    simp only [hx₁, he, hd, Pi.sub_apply, map_sub, hx₀, sub_zero]
  · rintro ⟨m₀, m₁⟩ hm h
    have h1 : x₁ m₁ = 0 := funext fun i => E.expand_injective E.exp_injective <| by
      refine (hx₁ m₁ i).symm.trans ?_
      rw [show regularPart q (e (x₁ m₁ i)) = 0 from congrFun h i]
      simp
    have h2 := hd (m₀, m₁)
    rw [hm, map_zero, h1, Matrix.mulVec_zero, zero_sub, eq_comm, neg_eq_zero] at h2
    exact Prod.ext (h₀ (h2.trans (map_zero x₀).symm)) (h₁ (h1.trans (map_zero x₁).symm))
  · intro n hn
    choose c hc hc' using fun i =>
      exists_eq_expand_add E hN hq (G.mulVec (fun j => (n j : LaurentSeries R)) i)
    obtain ⟨h1, m₁, hm₁⟩ := hlift (n := n) (c := c) (funext fun i => by
      rw [hc' i, show regularPart q (G.mulVec _ i) = 0 from congrFun hn i]
      simp [e])
    obtain ⟨m₀, hm₀⟩ := (h₀' c).2 hc
    refine ⟨(m₀, m₁), x.injective ?_, funext fun i => ?_⟩
    · rw [hd, hm₁, hm₀, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_mulVec, sub_self, map_zero]
    · change regularPart q (e (x₁ m₁ i)) = n i
      rw [hm₁, h1, regularPart_coe]
  · intro y n hy
    choose c hc hc' using fun i => exists_eq_expand_add E hN hq
      (e (x y i) - G.mulVec (fun j => (n j : LaurentSeries R)) i)
    obtain ⟨h1, m₁, hm₁⟩ := hlift (n := n) (c := x y - c) (funext fun i => by
      have h2 := hc' i
      rw [map_sub, show regularPart q (e (x y i)) = regularPart q (G.mulVec _ i) from congrFun hy i,
        sub_self, map_zero, add_zero] at h2
      rw [Pi.sub_apply, map_sub]
      exact (sub_sub_cancel _ _).symm.trans (congrArg (e (x y i) - ·) h2))
    obtain ⟨m₀, hm₀⟩ := (h₀' (-c)).2 fun i => neg_mem (hc i)
    refine ⟨(m₀, m₁), x.injective ?_⟩
    rw [hd, hm₁, hm₀, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec, sub_neg_eq_add, sub_add_cancel]
  · intro n
    let u := (g⁻¹.val.map e).mulVec fun j => (n j : LaurentSeries R)
    choose a ha ha' using fun i => exists_eq_expand_add E hN hq (u i)
    have hu : G.mulVec u = G.mulVec (fun i => e (a i)) +
        G.mulVec (fun i => (regularPart q (u i) : LaurentSeries R)) := by
      rw [← Matrix.mulVec_add]
      exact congrArg G.mulVec (funext ha')
    rw [Matrix.mulVec_mulVec, hG', Matrix.one_mulVec, he] at hu
    refine ⟨x.symm (g.val.mulVec a), fun i => regularPart q (u i), funext fun i => ?_⟩
    refine (regularPart_coe (q := q) (n i)).symm.trans ((congrArg (regularPart q)
      (congrFun hu i)).trans ((map_add (regularPart q) _ _).trans (congrArg (· + _) ?_)))
    exact congrArg (fun v => regularPart q (e (v i))) (x.apply_symm_apply _).symm

end BasicBundle.Theta
