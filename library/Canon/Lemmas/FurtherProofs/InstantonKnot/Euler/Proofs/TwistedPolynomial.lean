/-
The Laurent polynomials of twisted products of a surface and the circle.
-/
import Canon.Lemmas.Manifold.CircleLattice.Angle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.FibrePolynomial
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.Bounds

/-!
# Laurent polynomials of twisted products

The product of a surface of genus `g` and the circle, with a bundle that is odd on a torus of
orbits, has the Laurent polynomial `-(T - 2 + T⁻¹) ^ (g - 1)`.  By a gluing along tori it suffices
to know the last coefficients, and the middle one for genus two.

## Main results

* `InstantonKnot.Marked.IsTwistedProduct.coeff_neg`: the polynomial is symmetric.
* `InstantonKnot.ValueLaws.euler_of_isTwistedProduct`: the polynomial.
-/

open scoped Manifold ContDiff LaurentPolynomial ComplexConjugate
open Set Module InstantonFloer.Admissible LaurentPolynomial
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] Marked.finiteDimensional_homology

/-- The coefficients of a product with `T - 2 + T⁻¹`. -/
theorem coeff_mul_sub (p : ℤ[T;T⁻¹]) (m : ℤ) :
    (p * (T 1 - 2 + T (-1))).coeff m = p.coeff (m - 1) - 2 * p.coeff m + p.coeff (m + 1) := by
  have h (n : ℤ) : (p * T n).coeff m = p.coeff (m - n) := by
    rw [T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, sub_eq_add_neg]
  rw [mul_add, mul_sub, mul_two]
  change (p * T 1).coeff m - (p.coeff m + p.coeff m) + (p * T (-1)).coeff m = _
  rw [h, h, two_mul, sub_neg_eq_add]

/-- The leading coefficient of a power of `T - 2 + T⁻¹`. -/
theorem coeff_pow (n : ℕ) : ((T 1 - 2 + T (-1) : ℤ[T;T⁻¹]) ^ n).coeff n = 1 ∧
    ∀ m : ℤ, n < m → ((T 1 - 2 + T (-1) : ℤ[T;T⁻¹]) ^ n).coeff m = 0 := by
  induction n with
  | zero =>
    rw [pow_zero, ← T_zero]
    exact ⟨by simp, fun m hm => by rw [T_apply, if_neg (by simpa using hm.ne)]⟩
  | succ n ih =>
    refine ⟨?_, fun m hm => ?_⟩
    · rw [pow_succ, coeff_mul_sub, ih.2 (n + 1 : ℕ) (by push_cast; omega),
        ih.2 ((n + 1 : ℕ) + 1) (by push_cast; omega), Nat.cast_succ, add_sub_cancel_right, ih.1]
      norm_num
    · push_cast at hm
      rw [pow_succ, coeff_mul_sub, ih.2 _ (by omega), ih.2 _ (by omega), ih.2 _ (by omega)]
      norm_num

/-- The surface with the opposite direction. -/
theorem IsOddSurface.star {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {w : Set Y} {θ : Y → ℂ}
    {g : ℕ} (h : IsOddSurface w θ g) : IsOddSurface w (fun y => conj (θ y)) g := by
  have h1 (y : Y) : conj (θ y) = 1 ↔ θ y = 1 := map_eq_one_iff _ (starRingEnd ℂ).injective
  have h2 : {y | conj (θ y) = 1} = {y | θ y = 1} := Set.ext h1
  have h3 := CircleLattice.angularForm_conj h.contMDiff h.norm_eq_one
  refine ⟨h.toIsCircleMap.star, fun y hy h0 => ?_, h2 ▸ h.isOfType, ?_, h2 ▸ h.odd_ncard⟩
  · refine h.angularForm_ne_zero (h.mfderiv_ne_zero y ((h1 y).1 hy)) (neg_eq_zero.1 ?_)
    rw [← Pi.neg_apply, ← h3]
    ext v
    unfold Manifold.angularForm
    rw [h0]
    change (2 * Real.pi)⁻¹ * (conj (conj (θ y)) * (0 : ℂ)).im = 0
    simp
  · obtain ⟨n, c, hc, hd, hw, ht⟩ := h.isTransverseCurve
    refine ⟨n, c, hc, hd, hw, fun k t => ⟨(ht k t).1, fun hθ => ?_⟩⟩
    rw [h3]
    exact neg_ne_zero.2 ((ht k t).2 ((h1 _).1 hθ))

/-- The common generalised eigenspaces for the opposite surface. -/
theorem jointEigenspace_neg {V : Type*} [AddCommGroup V] [Module ℂ V] (R P : End ℂ V) (z p : ℂ) :
    jointEigenspace (-R) P z p = jointEigenspace R P (-z) p := by
  ext x
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · simpa using mem_maxGenEigenspace_smul (-1) h
  · simpa using mem_maxGenEigenspace_smul (-1) h

/-- An odd subspace. -/
theorem gradedDifference_of_le {V : Type*} [AddCommGroup V] [Module ℂ V] {S : Submodule ℂ V}
    {P : ZMod 2 → Submodule ℂ V} (h : Disjoint (P 0) (P 1)) (hS : S ≤ P 1) :
    gradedDifference S P = -finrank ℂ S := by
  rw [gradedDifference, inf_eq_left.2 hS, (h.mono_right hS).symm.eq_bot, finrank_bot]
  simp

/-- The coefficients are the Euler characteristics of common generalised eigenspaces. -/
theorem Laws.coeff_euler_fibreOperators (L : Laws) {A : Marked}
    {a : FloerData A.orientation A.curve} (d : OrientationData a) {ε : a.CriticalClass → ZMod 2}
    (hε : d.IsParity ε) {θ : A.Y → ℂ} (hθ : IsCircleMap θ) (i : ℤ) :
    ((L.fibreOperators d hε hθ).euler 1).coeff i =
      gradedDifference (jointEigenspace (d.muOfMap θ) d.muPoint (2 * i) 2) (d.degreePart ε) := by
  rw [GradedOperators.coeff_euler, L.summand_fibreOperators]
  rfl

/-- Similar manifolds have the same polynomial. -/
theorem Laws.euler_of_isSimilar (L : Laws) (G : GradingLaws) {A B : Marked} (h : A.IsSimilar B)
    {a : FloerData A.orientation A.curve} (d : OrientationData a) {ε : a.CriticalClass → ZMod 2}
    (hc : GaugeAnalysis.IsCanonicalParity d ε) {b : FloerData B.orientation B.curve}
    (d' : OrientationData b) {ε' : b.CriticalClass → ZMod 2}
    (hc' : GaugeAnalysis.IsCanonicalParity d' ε') :
    (L.fibreOperators d (G.isParity d hc) A.isCircleMap_surface).euler 1 =
      (L.fibreOperators d' (G.isParity d' hc') B.isCircleMap_surface).euler 1 := by
  obtain ⟨f, hf, hs, hw⟩ := h
  exact L.euler_of_diffeomorph d _ _ G f hf hw d' _ hc hc' B.isCircleMap_surface hs

namespace Marked.IsTwistedProduct

variable {A B : Marked} {g : ℕ}

/-- The same product with the opposite rotation. -/
theorem star (hA : A.IsTwistedProduct g) :
    (hA.1.star.marked A.orientation).IsTwistedProduct g := by
  obtain ⟨hS, act, hact, τ, hτ, hτa⟩ := hA
  refine ⟨hS.star, fun c => act c⁻¹, ⟨⟨fun _ => mapsTo_univ _ _, fun y hy => ?_, fun b c y hy => ?_,
    fun c y hy h => inv_eq_one.1 (hact.free _ y hy h), ?_⟩, fun c y => ?_⟩, τ, hτ,
    fun c => hτa c⁻¹⟩
  · rw [inv_one]
    exact hact.one y hy
  · rw [mul_inv]
    exact hact.mul _ _ y hy
  · exact hact.contMDiffOn.comp (((contMDiff_inv (𝓡 1) ∞).comp contMDiff_fst).prodMk
      contMDiff_snd).contMDiffOn fun p _ => ⟨mem_univ _, mem_univ _⟩
  · refine (congrArg conj (hact.surface_act c⁻¹ y)).trans ?_
    rw [map_mul, Circle.coe_inv_eq_conj, Complex.conj_conj]
    rfl

/-- **The polynomial of a product is symmetric.** -/
theorem coeff_neg (hA : A.IsTwistedProduct g) (L : Laws) (G : GradingLaws)
    {a : FloerData A.orientation A.curve} (d : OrientationData a) {ε : a.CriticalClass → ZMod 2}
    (hε : d.IsParity ε) (hc : GaugeAnalysis.IsCanonicalParity d ε) (i : ℤ) :
    ((L.fibreOperators d hε A.isCircleMap_surface).euler 1).coeff (-i) =
      ((L.fibreOperators d hε A.isCircleMap_surface).euler 1).coeff i := by
  obtain ⟨f, hf, hs, hw⟩ := hA.isSimilar hA.star
  have hA' := A.isCircleMap_surface
  have h1 := L.euler_of_diffeomorph (B := hA.1.star.marked A.orientation) d hε hA' G f hf hw d hε hc
    hc hA'.star hs
  have h2 : d.muOfMap (fun y => conj (A.surface y)) = -d.muOfMap A.surface := by
    have h3 := L.isAdditive_mu d
    rw [eq_neg_iff_add_eq_zero, add_comm, ← h3.mul hA' hA'.star, ← h3.one]
    refine congrArg d.muOfMap (funext fun x => ?_)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hA'.norm_eq_one, one_pow, Complex.ofReal_one]
  refine (L.coeff_euler_fibreOperators d hε hA' (-i)).trans (Eq.trans ?_
    ((congrArg (fun p : ℤ[T;T⁻¹] => p.coeff i) h1).trans
      (L.coeff_euler_fibreOperators (A := hA.1.star.marked A.orientation) d hε hA'.star i)).symm)
  change _ = gradedDifference
      (jointEigenspace (d.muOfMap fun y => conj (A.surface y)) d.muPoint _ _) _
  rw [h2, jointEigenspace_neg, Int.cast_neg, mul_neg]
  rfl

/-- The coefficients of large degree vanish, and the last one is that of an odd line. -/
theorem coeff_eq (hg : 0 < g) (hA : A.IsTwistedProduct g) (V : ValueLaws)
    {a : FloerData A.orientation A.curve} (d : OrientationData a) {ε : a.CriticalClass → ZMod 2}
    (hε : d.IsParity ε) (ht : topEigenspace (d.muOfMap A.surface) d.muPoint g ≤ d.degreePart ε 1) :
    ((V.laws.fibreOperators d hε A.isCircleMap_surface).euler 1).coeff (g - 1) = -1 ∧
      ∀ i : ℤ, g ≤ |i| →
        ((V.laws.fibreOperators d hε A.isCircleMap_surface).euler 1).coeff i = 0 := by
  obtain ⟨hv, hl⟩ := V.hasValues_of_isTwistedProduct hg hA d
  refine ⟨?_, fun i hi => ?_⟩
  · rw [V.laws.coeff_euler_fibreOperators, ← show topEigenspace (d.muOfMap A.surface) d.muPoint g =
      jointEigenspace (d.muOfMap A.surface) d.muPoint (2 * ((g - 1 : ℤ) : ℂ)) 2 by
        rw [topEigenspace_natCast]
        push_cast
        ring_nf,
      gradedDifference_of_le (V.laws.isCompl_parityPart d hε).disjoint ht, hl, Nat.cast_one]
  · rw [V.laws.coeff_euler_fibreOperators]
    have h0 : jointEigenspace (d.muOfMap A.surface) d.muPoint (2 * i) 2 = ⊥ := by
      by_contra h0
      obtain ⟨k, hk, h1⟩ := hv.exists_eq_two_mul h0
      obtain rfl : i = k := by exact_mod_cast mul_left_cancel₀ two_ne_zero h1
      exact hi.not_gt hk
    rw [h0, gradedDifference, bot_inf_eq, bot_inf_eq, sub_self]

end Marked.IsTwistedProduct

section Products

variable (V : ValueLaws) (G : GradingLaws)
  (htop : ∀ {A : Marked} {g : ℕ}, 0 < g → A.IsTwistedProduct g →
    ∀ {a : FloerData A.orientation A.curve} (d : OrientationData a) {ε : a.CriticalClass → ZMod 2},
      GaugeAnalysis.IsCanonicalParity d ε →
        topEigenspace (d.muOfMap A.surface) d.muPoint g ≤ d.degreePart ε 1)
  (hmid : ∃ (A : Marked) (a : FloerData A.orientation A.curve) (d : OrientationData a)
    (ε : a.CriticalClass → ZMod 2), A.IsTwistedProduct 2 ∧ GaugeAnalysis.IsCanonicalParity d ε ∧
      gradedDifference (jointEigenspace (d.muOfMap A.surface) d.muPoint 0 2) (d.degreePart ε) = 2)
include G htop hmid

/-- **The polynomials of twisted products.** -/
theorem ValueLaws.euler_of_isTwistedProduct {A : Marked} {g : ℕ} (hg : 0 < g)
    (hA : A.IsTwistedProduct g) {a : FloerData A.orientation A.curve} (d : OrientationData a)
    {ε : a.CriticalClass → ZMod 2} (hε : d.IsParity ε) (hc : GaugeAnalysis.IsCanonicalParity d ε) :
    (V.laws.fibreOperators d hε A.isCircleMap_surface).euler 1 =
      -(T 1 - 2 + T (-1)) ^ (g - 1) := by
  induction g using Nat.strong_induction_on generalizing A with
  | h g ih =>
    obtain ⟨h1, h0⟩ := hA.coeff_eq hg V d hε (htop hg hA d hc)
    obtain rfl | rfl | ⟨g, rfl, h2⟩ : g = 1 ∨ g = 2 ∨ ∃ k, g = k + 1 ∧ 2 ≤ k := by
      by_cases h : 3 ≤ g
      · exact .inr (.inr ⟨g - 1, by omega, by omega⟩)
      · omega
    · refine LaurentPolynomial.ext fun i => ?_
      rw [Nat.sub_self, pow_zero, ← T_zero]
      change _ = -(T 0 : ℤ[T;T⁻¹]).coeff i
      obtain rfl | hi := eq_or_ne i 0
      · simpa using h1
      · rw [h0 i (by simpa using Int.one_le_abs hi), T_apply, if_neg hi.symm, neg_zero]
    · refine LaurentPolynomial.ext fun i => ?_
      rw [show 2 - 1 = 1 from rfl, pow_one, ← one_mul (T 1 - 2 + T (-1))]
      change _ = -(1 * (T 1 - 2 + T (-1)) : ℤ[T;T⁻¹]).coeff i
      rw [coeff_mul_sub, ← T_zero, T_apply, T_apply, T_apply]
      obtain hi | rfl | rfl | rfl : 2 ≤ |i| ∨ i = 0 ∨ i = 1 ∨ i = -1 := by
        rw [le_abs]
        omega
      · rw [h0 i hi]
        rw [le_abs] at hi
        split_ifs <;> omega
      · obtain ⟨B, b, d', ε', hB, hc', hm⟩ := hmid
        rw [V.laws.euler_of_isSimilar G (hA.isSimilar hB) d hc d' hc',
          V.laws.coeff_euler_fibreOperators, Int.cast_zero, mul_zero, hm]
        norm_num
      · simpa using h1
      · rw [hA.coeff_neg V.laws G d hε hc]
        simpa using h1
    · obtain ⟨M, P, B, E, τ, hE, hM, hP, hB, hτ, hfit⟩ :=
        Marked.exists_excision_isTwistedProduct h2
      obtain ⟨m, ⟨dM⟩⟩ := V.exists_data M
      obtain ⟨p, ⟨dP⟩⟩ := V.exists_data P
      obtain ⟨b, ⟨dB⟩⟩ := V.exists_data B
      obtain ⟨εM, hcM⟩ := G.exists_isCanonicalParity dM
      obtain ⟨εP, hcP⟩ := G.exists_isCanonicalParity dP
      obtain ⟨εB, hcB⟩ := G.exists_isCanonicalParity dB
      have hMu := ih g (by omega) (by omega) hM dM (G.isParity dM hcM) hcM
      have hPu := ih 2 (by omega) two_pos hP dP (G.isParity dP hcP) hcP
      have hτ' : IsNull P.curve τ := ⟨hτ.toIsCircleMap, .inr hτ⟩
      have hvM z (h : jointEigenspace (dM.muOfMap M.surface) dM.muPoint z 2 ≠ ⊥) :
          ∃ k : ℤ, z = 2 * k :=
        ((V.hasValues_of_isTwistedProduct (by omega) hM dM).1.exists_eq_two_mul h).imp
          fun _ h => h.2
      have hvP z (h : jointEigenspace (dP.muOfMap fun y => P.surface y * τ y) dP.muPoint z 2 ≠ ⊥) :
          ∃ k : ℤ, z = 2 * k := by
        rw [(V.isAdditive_mu dP).mul P.isCircleMap_surface hτ.toIsCircleMap,
          jointEigenspace_add (V.commute_mu dP P.isCircleMap_surface hτ.toIsCircleMap)
            (V.maxGenEigenspace_le hτ dP)] at h
        exact ((V.hasValues_of_isTwistedProduct two_pos hP dP).1.exists_eq_two_mul h).imp
          fun _ h => h.2
      obtain ⟨s, hs⟩ := V.laws.exists_euler_eq_mul dM (G.isParity dM hcM) M.isCircleMap_surface E hE
        dP (G.isParity dP hcP) dB (G.isParity dB hcB)
        (P.isCircleMap_surface.mul hτ.toIsCircleMap) B.isCircleMap_surface hfit hvM hvP
      rw [V.laws.euler_mul dP _ P.isCircleMap_surface hτ', hMu, hPu,
        ← V.laws.euler_of_isSimilar G (hA.isSimilar hB) d hc dB hcB, neg_mul_neg, ← pow_add,
        show g - 1 + (2 - 1) = g by omega] at hs
      rw [hs, Nat.cast_succ, add_sub_cancel_right, AddMonoidAlgebra.coeff_smul_apply,
        (coeff_pow g).1, smul_eq_mul, mul_one] at h1
      rw [hs, h1, neg_one_smul, Nat.add_sub_cancel]

end Products

end FurtherProofs.InstantonKnot
