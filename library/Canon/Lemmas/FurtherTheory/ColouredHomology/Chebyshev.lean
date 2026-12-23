/-
The Kauffman–Lins evaluation of a coloured diagram is its bracket in Chebyshev colours.
-/
import Canon.Diagram.Linking
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.Invariance
import Canon.Lemmas.Diagram.ComponentEquiv
import Canon.Lemmas.Diagram.ExistsLink
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.LaurentPolynomial.FiniteRange
import Canon.LinkPoly.MultiBracket

/-!
# The Kauffman–Lins evaluation in Chebyshev colours

The unnormalized Jones polynomials of the cables of a diagram with more and more negative twists
converge to the Kauffman–Lins evaluation.  The bracket of a cable is a combination of brackets in
Chebyshev colours, and a twist multiplies each of these by a unit whose degree is extreme for the
top colour.  So the limit is the bracket of the diagram in the top colours, corrected by the
writhe.

## Main results

* `FurtherTheory.linking_twist`: the linking numbers of a diagram of a twisted link.
* `FurtherTheory.multiBracketAt_twist`: its brackets in Chebyshev colours.
* `FurtherTheory.exists_kauffmanLins_eq_multiBracket`: the evaluation is the bracket in Chebyshev
  colours.
-/

open Diagram Diagram.PD LaurentPolynomial Polynomial

noncomputable section

namespace FurtherTheory

variable {k : ℕ} {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} {P P' : PD}
  {o : P.Orientation} {o' : P'.Orientation} {e : P.Component ≃ Fin k} {e' : P'.Component ≃ Fin k}
  {t : Fin k → ℤ}

/-- The blackboard framings of a diagram of a framed link and of one of the twisted link differ
by these twists. -/
theorem isotopicB_horizontalFramed_twist {G G' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k}
    {D D' : PlaneDiagram k} (hG : L.IsotopicB G) (hB : D.IsBlackboardProjectionOf G)
    (hG' : (L.twist t).IsotopicB G') (hB' : D'.IsBlackboardProjectionOf G') :
    (horizontalFramed G'.toLink hB'.1.deriv_horizontal).IsotopicB
      ((horizontalFramed G.toLink hB.1.deriv_horizontal).twist t) :=
  (hB'.1.isotopic_horizontalFramed hB'.2).symm.trans (hG'.symm.trans
    ((hG.trans (hB.1.isotopic_horizontalFramed hB.2)).twist t))

/-- Twisting changes the linking number of a component with itself by the number of twists, and
no other linking number. -/
theorem linking_twist (hP : P.IsBlackboardDiagramOf o L e)
    (hP' : P'.IsBlackboardDiagramOf o' (L.twist t) e') (a b : Fin k) :
    P'.linking o' (e'.symm a) (e'.symm b) =
      P.linking o (e.symm a) (e.symm b) + if a = b then t a else 0 := by
  obtain ⟨G, D, comp, par, hG, hB, hM, he⟩ := hP
  obtain ⟨G', D', comp', par', hG', hB', hM', he'⟩ := hP'
  have hH := isotopicB_horizontalFramed_twist hG hB hG' hB'
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    obtain ⟨ε₁, hε₁, h1⟩ := hB'.1.exists_pos_linkingIntegral_pushoff_eq
      (K := horizontalFramed G'.toLink hB'.1.deriv_horizontal)
      (fun i t => ⟨rfl, inner_leftNormal_self _⟩) a
    obtain ⟨ε₂, hε₂, h2⟩ := hB.1.exists_pos_linkingIntegral_pushoff_eq
      (K := horizontalFramed G.toLink hB.1.deriv_horizontal)
      (fun i t => ⟨rfl, inner_leftNormal_self _⟩) a
    obtain ⟨ε₃, hε₃, h3⟩ := hH.exists_pos_forall_linkingIntegral_pushoff_eq
    obtain ⟨ε₄, hε₄, h4⟩ := Knot.FramedLink.exists_pos_forall_linkingIntegral_pushoff_twist
      (horizontalFramed G.toLink hB.1.deriv_horizontal) t
    have hε0 : 0 < min (min ε₁ ε₂) (min ε₃ ε₄) := lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)
    have e1 := h1 _ hε0 ((min_le_left _ _).trans (min_le_left _ _))
    have e2 := h2 _ hε0 ((min_le_left _ _).trans (min_le_right _ _))
    have e3 := h3 _ hε0 ((min_le_right _ _).trans (min_le_left _ _)) a
    have e4 := h4 _ hε0 ((min_le_right _ _).trans (min_le_right _ _)) a
    have e5 := e1.symm.trans (e3.trans (e4.trans (congrArg (· + _) e2)))
    rw [← hM.linking_symm_self e he a, ← hM'.linking_symm_self e' he' a] at e5
    have e6 : (4 * Real.pi) * (P'.linking o' (e'.symm a) (e'.symm a) : ℝ) =
        (4 * Real.pi) * ((P.linking o (e.symm a) (e.symm a) : ℝ) + t a) := by
      rw [e5]; ring
    exact_mod_cast mul_left_cancel₀ (by positivity) e6
  · rw [if_neg hab, add_zero, hM'.linking_eq hB'.1 e' he' (e'.symm.injective.ne hab),
      hM.linking_eq hB.1 e he (e.symm.injective.ne hab)]
    simp only [Equiv.apply_symm_apply]
    exact hH.toLink.linkingNumber_eq a b

/-- Twisting multiplies the bracket in the colours `S_j` by the twist factors of the colours. -/
theorem multiBracketAt_twist {A : ℤ[T;T⁻¹]ˣ} (hA : A = (isUnit_T (R := ℤ) 1).unit)
    (hP : P.IsBlackboardDiagramOf o L e) (hP' : P'.IsBlackboardDiagramOf o' (L.twist t) e')
    (j : Fin k → ℕ) :
    LinkPoly.multiBracketAt A P' (fun a => Chebyshev.S ℤ[T;T⁻¹] (j (e' a))) =
      ((∏ i, WRT.twistFactor A (j i) ^ t i : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        LinkPoly.multiBracketAt A P fun a => Chebyshev.S ℤ[T;T⁻¹] (j (e a)) := by
  obtain ⟨G, D, comp, par, hG, hB, hM, he⟩ := hP
  obtain ⟨G', D', comp', par', hG', hB', hM', he'⟩ := hP'
  have hH := isotopicB_horizontalFramed_twist hG hB hG' hB'
  obtain ⟨w₀, hw₀, hf₀⟩ := Knot.FramedLink.exists_pos_isBandFamily
    (horizontalFramed G.toLink hB.1.deriv_horizontal)
  obtain ⟨w₁, hw₁, hf₁⟩ := Knot.FramedLink.exists_pos_isBandFamily
    ((horizontalFramed G.toLink hB.1.deriv_horizontal).twist t)
  obtain ⟨w₂, hw₂, hf₂⟩ := Knot.FramedLink.exists_pos_isBandFamily
    (horizontalFramed G'.toLink hB'.1.deriv_horizontal)
  rw [← Skein.bracket_thread_horizontalFramed A hM' he' hB'.1
      (fun i => Chebyshev.S ℤ[T;T⁻¹] (j i)) hw₂ (hf₂ w₂ hw₂ le_rfl),
    ← Skein.bracket_thread_horizontalFramed A hM he hB.1
      (fun i => Chebyshev.S ℤ[T;T⁻¹] (j i)) hw₀ (hf₀ w₀ hw₀ le_rfl),
    hH.thread_bandOfWidth_eq _ A hw₂ hw₁ (hf₂ w₂ hw₂ le_rfl) (hf₁ w₁ hw₁ le_rfl),
    Skein.bracket_thread_twist_chebyshevS hA _ _ j hw₀ (hf₀ w₀ hw₀ le_rfl) hw₁
      (hf₁ w₁ hw₁ le_rfl)]
  rfl

/-- The writhe of the cable of a diagram of a twisted link, from the linking numbers of a diagram
of the link. -/
theorem writhe_cable_twist (hP : P.IsBlackboardDiagramOf o L e)
    (hP' : P'.IsBlackboardDiagramOf o' (L.twist t) e') (n : Fin k → ℕ)
    (oE : (P'.cable (colourMult e' n)).Orientation)
    (hoE : ∀ x, oE.out x = o'.out ((P'.cableTriple (colourMult e' n) x.1).1, x.2)) :
    (P'.cable (colourMult e' n)).writhe oE =
      ∑ a, ∑ b, (n (e a) : ℤ) * n (e b) * P.linking o a b + ∑ i, (n i * n i : ℕ) * t i := by
  rw [writhe_cable_eq_sum_linking o' oE hoE]
  have h : ∀ a b, P'.linking o' a b =
      P.linking o (e.symm (e' a)) (e.symm (e' b)) + if e' a = e' b then t (e' a) else 0 :=
    fun a b => by simpa using linking_twist hP hP' (e' a) (e' b)
  simp only [h, mul_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Fintype.sum_equiv (e'.trans e.symm) _ _ fun a =>
      Fintype.sum_equiv (e'.trans e.symm) _ _ fun b => ?_
    simp
  · refine Fintype.sum_equiv e' _ _ fun a => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      rw [if_neg fun h => hb (e'.injective h).symm, mul_zero]
    · simp

/-- One negative twist on every component multiplies the part of the Jones polynomial of the cable
with `n` copies that comes from the colours `S_j` by a sign and a power of `A`, and the sign is `1`
for the top colours. -/
theorem exists_val_twist_eq {A : ℤ[T;T⁻¹]ˣ} (hA : A = (isUnit_T (R := ℤ) 1).unit)
    (n j : Fin k → ℕ) :
    ∃ s : ℤ, (j = n → s = 1) ∧
      ((∏ i, (-A ^ 3) ^ (n i * n i) * (WRT.twistFactor A (j i))⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
        s • T (∑ i, (3 * ((n i : ℤ) * n i) - j i * (j i + 2))) := by
  refine ⟨∏ i, (-1) ^ (n i * n i + j i), fun h => ?_, ?_⟩
  · subst h
    exact Finset.prod_eq_one fun i _ => Even.neg_one_pow (by simp [Nat.even_add, Nat.even_mul])
  have h1 : ∀ i, (-A ^ 3) ^ (n i * n i) * (WRT.twistFactor A (j i))⁻¹ =
      (-1) ^ (n i * n i + j i) * A ^ (3 * ((n i : ℤ) * n i) - j i * (j i + 2)) := fun i => by
    rw [WRT.twistFactor, neg_pow, mul_inv, ← inv_pow, inv_neg, inv_one, pow_add, zpow_sub,
      ← pow_mul, mul_mul_mul_comm, ← zpow_natCast A, ← zpow_natCast A]
    push_cast
    rfl
  have h2 : ∀ f : Fin k → ℤ, ∏ i, A ^ f i = A ^ ∑ i, f i := fun f =>
    (map_sum (AddMonoidHom.mk' (fun z : ℤ => Additive.ofMul (A ^ z)) fun _ _ =>
      congrArg Additive.ofMul (zpow_add A _ _)) f Finset.univ).symm
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_mul_distrib, h2, Units.val_mul, hA,
    LinkPoly.val_unit_T_zpow, one_mul, zsmul_eq_mul]
  push_cast
  rfl

/-- The Jones polynomial of the cable with `n` copies of a diagram of the link with `m` negative
twists, in the variable `A`, is a sum over the colours up to `n` in which only the signs and the
degrees depend on `m`. -/
theorem eval₂_unnormalizedJones_cable_twist {A : ℤ[T;T⁻¹]ˣ} (hA : A = (isUnit_T (R := ℤ) 1).unit)
    (hP : P.IsBlackboardDiagramOf o L e) {m : ℕ}
    (hP' : P'.IsBlackboardDiagramOf o' (L.twist fun _ => -(m : ℤ)) e') (n : Fin k → ℕ)
    (oE : (P'.cable (colourMult e' n)).Orientation)
    (hoE : ∀ x, oE.out x = o'.out ((P'.cableTriple (colourMult e' n) x.1).1, x.2))
    (c : Fin k → ℕ → ℤ[T;T⁻¹]) (hc : ∀ i, (X : ℤ[T;T⁻¹][X]) ^ n i =
      ∑ j ∈ Finset.range (n i + 1), Polynomial.C (c i j) * Chebyshev.S ℤ[T;T⁻¹] (j : ℤ)) :
    eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-A⁻¹ ^ 2)
        (LinkPoly.unnormalizedJones (P'.cable (colourMult e' n)) oE) =
      ∑ j ∈ Fintype.piFinset fun i => Finset.range (n i + 1),
        ((∏ i, (-A ^ 3) ^ (n i * n i) * (WRT.twistFactor A (j i))⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ m *
          ((∏ i, c i (j i)) *
            ((((-A ^ 3) ^ (-∑ a, ∑ b, (n (e a) : ℤ) * n (e b) * P.linking o a b) : ℤ[T;T⁻¹]ˣ) :
              ℤ[T;T⁻¹]) *
            LinkPoly.multiBracketAt A P fun a => Chebyshev.S ℤ[T;T⁻¹] (j (e a)))) := by
  have hu : Units.map ((eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-A⁻¹ ^ 2) :
      ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 1).unit =
      -A⁻¹ ^ 2 := by
    refine Units.ext ?_
    rw [Units.coe_map, IsUnit.unit_spec]
    simp
  rw [LinkPoly.unnormalizedJones, LinkPoly.map_unnormalizedJonesAt, hu,
    LinkPoly.unnormalizedJonesAt_eq_mul_bracketAt A _ rfl, writhe_cable_twist hP hP' n oE hoE,
    bracketAt_cable_eq_sum_chebyshevS A P' e' n c hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [multiBracketAt_twist hA hP hP' j]
  have h : (-A ^ 3) ^ (-(∑ a, ∑ b, (n (e a) : ℤ) * n (e b) * P.linking o a b +
        ∑ i, (n i * n i : ℕ) * -(m : ℤ))) * ∏ i, WRT.twistFactor A (j i) ^ (-(m : ℤ)) =
      (∏ i, (-A ^ 3) ^ (n i * n i) * (WRT.twistFactor A (j i))⁻¹) ^ m *
        (-A ^ 3) ^ (-∑ a, ∑ b, (n (e a) : ℤ) * n (e b) * P.linking o a b) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_pow, neg_add, zpow_add,
      ← Finset.sum_mul, mul_neg, neg_neg, zpow_mul, zpow_natCast, ← Nat.cast_sum, zpow_natCast,
      Finset.prod_inv_distrib, Finset.prod_zpow, zpow_neg (∏ i, WRT.twistFactor A (j i)),
      zpow_natCast, inv_pow]
    ac_rfl
  have h' := congrArg (Units.val) h
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at h' ⊢
  linear_combination ((∏ i, c i (j i)) *
    LinkPoly.multiBracketAt A P fun a => Chebyshev.S ℤ[T;T⁻¹] (j (e a))) * h'

/-- A product with a power of a monomial of positive degree, moved down by this degree. -/
theorem eventually_coeff_pow_mul_eq_zero {d : ℤ} (hd : 0 < d) (s : ℤ) (D : ℤ) (f : ℤ[T;T⁻¹])
    (x : ℤ) : ∀ᶠ m : ℕ in Filter.atTop,
      ((s • T (D + d)) ^ m * f : ℤ[T;T⁻¹]).coeff (x + m * D) = 0 := by
  obtain ⟨b, hb⟩ := f.coeff.support.bddBelow
  filter_upwards [Filter.eventually_gt_atTop (x - b).toNat] with m hm
  rw [_root_.smul_pow, T_pow, smul_mul_assoc, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    StateSum.coeff_T_mul]
  have : f.coeff (x + m * D - m * (D + d)) = 0 := by
    by_contra h
    have := hb (Finsupp.mem_support_iff.2 h)
    have h1 : (m : ℤ) ≤ m * d := le_mul_of_one_le_right (by omega) hd
    have h2 : x + m * D - m * (D + d) = x - m * d := by ring
    omega
  rw [this, smul_zero]

/-- **The cables of a link with many negative twists have a limit**, the bracket in the top
colours. -/
theorem eventually_coeff_cable_eq {A : ℤ[T;T⁻¹]ˣ} (hA : A = (isUnit_T (R := ℤ) 1).unit)
    (hP : P.IsBlackboardDiagramOf o L e) (n : Fin k → ℕ) (x : ℤ) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ (P' : PD) (o' : P'.Orientation) (e' : P'.Component ≃ Fin k)
      (oE : (P'.cable (colourMult e' n)).Orientation),
      P'.IsBlackboardDiagramOf o' (L.twist fun _ => -(m : ℤ)) e' →
      (∀ x, oE.out x = o'.out ((P'.cableTriple (colourMult e' n) x.1).1, x.2)) →
      (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-A⁻¹ ^ 2)
          (LinkPoly.unnormalizedJones (P'.cable (colourMult e' n)) oE)).coeff
            (x + m * ∑ i, 2 * ((n i : ℤ) * (n i - 1))) =
        ((((-A ^ 3) ^ (-∑ a, ∑ b, (n (e a) : ℤ) * n (e b) * P.linking o a b) : ℤ[T;T⁻¹]ˣ) :
            ℤ[T;T⁻¹]) *
          LinkPoly.multiBracketAt A P fun a => Chebyshev.S ℤ[T;T⁻¹] (n (e a))).coeff x := by
  choose c hctop hcexp using fun i => LinkPoly.exists_X_pow_eq_sum_chebyshevS ℤ[T;T⁻¹] (n i)
  choose s hs hsT using exists_val_twist_eq hA n
  have hlow : ∀ j ∈ (Fintype.piFinset fun i => Finset.range (n i + 1)).erase n,
      ∀ᶠ m : ℕ in Filter.atTop,
        (((∏ i, (-A ^ 3) ^ (n i * n i) * (WRT.twistFactor A (j i))⁻¹ : ℤ[T;T⁻¹]ˣ) :
            ℤ[T;T⁻¹]) ^ m * ((∏ i, c i (j i)) *
          ((((-A ^ 3) ^ (-∑ a, ∑ b, (n (e a) : ℤ) * n (e b) * P.linking o a b) : ℤ[T;T⁻¹]ˣ) :
              ℤ[T;T⁻¹]) *
            LinkPoly.multiBracketAt A P fun a => Chebyshev.S ℤ[T;T⁻¹] (j (e a))))).coeff
          (x + m * ∑ i, 2 * ((n i : ℤ) * (n i - 1))) = 0 := by
    intro j hj
    obtain ⟨hne, hj⟩ := Finset.mem_erase.1 hj
    have hle : ∀ i, (j i : ℤ) ≤ n i := fun i => by
      exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hj i))
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hne
    have hlt : (j i₀ : ℤ) < n i₀ := lt_of_le_of_ne (hle i₀) (by exact_mod_cast hi₀)
    have hd : 0 < ∑ i, ((n i : ℤ) * (n i + 2) - j i * (j i + 2)) :=
      Finset.sum_pos' (fun i _ => by nlinarith [hle i, Int.natCast_nonneg (j i)])
        ⟨i₀, Finset.mem_univ _, by nlinarith [Int.natCast_nonneg (j i₀)]⟩
    rw [hsT j, show ∑ i, (3 * ((n i : ℤ) * n i) - j i * (j i + 2)) =
        ∑ i, 2 * ((n i : ℤ) * (n i - 1)) + ∑ i, ((n i : ℤ) * (n i + 2) - j i * (j i + 2)) by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring]
    exact eventually_coeff_pow_mul_eq_zero hd (s j) _ _ x
  filter_upwards [(Filter.eventually_all_finset _).2 hlow] with m hm P' o' e' oE hP' hoE
  have htop : n ∈ Fintype.piFinset fun i => Finset.range (n i + 1) :=
    Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_self _)
  rw [eval₂_unnormalizedJones_cable_twist hA hP hP' n oE hoE c hcexp,
    ← Finset.add_sum_erase _ _ htop, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_eq_zero hm, add_zero, hsT n,
    hs n rfl, one_smul, T_pow, StateSum.coeff_T_mul, Finset.prod_eq_one fun i _ => hctop i, one_mul]
  congr 1
  rw [add_sub_assoc, ← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_zero fun i _ => by ring]
  simp

/-- In the variable `A` with `q = -A⁻²` there are no odd degrees. -/
theorem coeff_eval₂_neg_inv_sq_odd {A : ℤ[T;T⁻¹]ˣ} (hA : A = (isUnit_T (R := ℤ) 1).unit)
    (f : ℤ[T;T⁻¹]) {x : ℤ} (hx : Odd x) :
    (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-A⁻¹ ^ 2) f).coeff x = 0 := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_zero]
  | C_mul_T i a =>
    have h : (((-A⁻¹ ^ 2 : ℤ[T;T⁻¹]ˣ) ^ i : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
        ((((-1 : ℤ[T;T⁻¹]ˣ) ^ i : ℤ[T;T⁻¹]ˣ)) : ℤ[T;T⁻¹]) * T (-2 * i) := by
      rw [← neg_one_mul, mul_zpow, Units.val_mul, inv_pow, inv_zpow, ← zpow_natCast, ← zpow_mul,
        ← zpow_neg, hA, LinkPoly.val_unit_T_zpow, one_mul, Nat.cast_ofNat, neg_mul]
    have hne : x ≠ -2 * i := by
      obtain ⟨y, rfl⟩ := hx
      omega
    have h0 : ((a : ℤ[T;T⁻¹]) * T (-2 * i)).coeff x = 0 := by
      rw [← zsmul_eq_mul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, T_apply,
        if_neg hne.symm, smul_zero]
    rw [eval₂_C_mul_T, h, mul_left_comm, eq_intCast (Int.castRingHom ℤ[T;T⁻¹])]
    rcases Int.even_or_odd i with hi | hi
    · rw [hi.neg_one_zpow, Units.val_one, one_mul, h0]
    · rw [hi.neg_one_zpow, Units.val_neg, Units.val_one, neg_one_mul, AddMonoidAlgebra.coeff_neg,
        Finsupp.neg_apply, h0, neg_zero]

/-- Every code with numbered components is a blackboard diagram of a framed link. -/
theorem exists_isBlackboardDiagramOf (o : P.Orientation) (e : P.Component ≃ Fin k) :
    ∃ L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k, P.IsBlackboardDiagramOf o L e := by
  obtain ⟨k', L, D, ⟨comp, par, hm⟩, K, -, hproj⟩ := P.exists_isDiagramOf o
  obtain ⟨e₀, he₀⟩ := hm.exists_componentEquiv
  obtain rfl : k' = k := by simpa using Fintype.card_congr (e₀.symm.trans e)
  have hp := hproj.reindex (e.symm.trans e₀)
  exact ⟨horizontalFramed _ hp.deriv_horizontal, _, _, _, par, Knot.FramedLink.IsotopicB.refl _,
    ⟨hp, fun _ _ => ⟨rfl, inner_leftNormal_self _⟩⟩, hm.reindex (e.symm.trans e₀),
    fun d => by simp [← he₀ d]⟩

/-- **The Kauffman–Lins evaluation is the bracket in Chebyshev colours**, at `q = -A⁻²` and up to
the factor `(-A ^ 3) ^ (-w)`, where `w` is the writhe of the cable. -/
theorem exists_kauffmanLins_eq_multiBracket (e : P.Component ≃ Fin k) (n : Fin k → ℕ)
    (hn : ∀ i, 0 < n i) (cut : P.CutPoints o) :
    ∃ p : ℤ[T;T⁻¹],
      kauffmanLins e n hn cut =
        eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) p ∧
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(@isUnit_T ℤ _ 1).unit⁻¹ ^ 2) p =
        (((-(@isUnit_T ℤ _ 1).unit ^ 3) ^
            (-∑ a, ∑ b, (n (e a) : ℤ) * n (e b) * P.linking o a b) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
          LinkPoly.multiBracket P fun a => Chebyshev.S ℤ[T;T⁻¹] (n (e a)) := by
  obtain ⟨A, hA⟩ : ∃ A : ℤ[T;T⁻¹]ˣ, A = (isUnit_T (R := ℤ) 1).unit := ⟨_, rfl⟩
  obtain ⟨L, hP⟩ := exists_isBlackboardDiagramOf o e
  rw [LinkPoly.multiBracket, ← hA]
  set R := (((-A ^ 3) ^ (-∑ a, ∑ b, (n (e a) : ℤ) * n (e b) * P.linking o a b) : ℤ[T;T⁻¹]ˣ) :
    ℤ[T;T⁻¹]) * LinkPoly.multiBracketAt A P fun a => Chebyshev.S ℤ[T;T⁻¹] (n (e a)) with hR
  choose Q oQ eQ oE hQ hoE g using fun m => hP.exists_cable_linearEquiv (hn := hn) cut m
  have hlim : ∀ x, ∃ K : ℕ, ∀ m ≥ K,
      (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-A⁻¹ ^ 2)
        (LinkPoly.unnormalizedJones ((Q m).cable (colourMult (eQ m) n)) (oE m))).coeff
          (x + m * ∑ i, 2 * ((n i : ℤ) * (n i - 1))) = R.coeff x := fun x => by
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (eventually_coeff_cable_eq hA hP n x)
    exact ⟨K, fun m hm => hK m hm _ _ _ _ (hQ m) (hoE m)⟩
  have hodd : ∀ x, Odd x → R.coeff x = 0 := fun x hx => by
    obtain ⟨K, hK⟩ := hlim x
    rw [← hK K le_rfl]
    refine coeff_eval₂_neg_inv_sq_odd hA _ (hx.add_even ?_)
    rw [← Finset.mul_sum, mul_left_comm]
    exact even_two_mul _
  set p : ℤ[T;T⁻¹] := AddMonoidAlgebra.ofCoeff (Finsupp.onFinset
    (R.coeff.support.image fun x => -x / 2) (fun q => (((-1 : ℤˣ) ^ q : ℤˣ) : ℤ) * R.coeff (-2 * q))
      fun q hq => Finset.mem_image.2 ⟨-2 * q, Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hq),
        by omega⟩) with hp
  have hpc : ∀ q, p.coeff q = (((-1 : ℤˣ) ^ q : ℤˣ) : ℤ) * R.coeff (-2 * q) := fun q => rfl
  refine ⟨p, ?_, LaurentPolynomial.ext fun x => ?_⟩
  · rw [LaurentPolynomial.eval₂_eq_sum]
    refine (kauffmanLins_eq_of_eventually_eulerChar_curlPow (BarNatan.exists_curlComplex_unit ℚ)
      BarNatan.nonempty_cap_curlComplex e n hn cut p fun q => ?_).symm.trans
        (Finset.sum_congr rfl fun j _ => by simp)
    obtain ⟨K, hK⟩ := hlim (-2 * q)
    refine ⟨K, fun m hm => ?_⟩
    have h := LinkPoly.coeff_eval₂_neg_inv_sq A hA
      (LinkPoly.unnormalizedJones ((Q m).cable (colourMult (eQ m) n)) (oE m))
      (q - m * ∑ l, (n l : ℤ) * ((n l : ℤ) - 1))
    have hev : Even ((m : ℤ) * ∑ l, (n l : ℤ) * ((n l : ℤ) - 1)) :=
      Even.mul_left (Finset.even_sum _ fun i _ => Int.even_mul_pred_self _) _
    rw [hpc, ← hK m hm, ← Finset.mul_sum, show -2 * q + m * (2 * ∑ l, (n l : ℤ) * ((n l : ℤ) - 1)) =
      -2 * (q - m * ∑ l, (n l : ℤ) * ((n l : ℤ) - 1)) by ring, h, zpow_sub, hev.neg_one_zpow,
      inv_one, mul_one, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul,
      KhovanovB.coeff_unnormalizedJones_eq_finsum ℚ _ (oE m)]
    exact finsum_congr fun i => by rw [(g m i q).some.finrank_eq]
  · rcases Int.even_or_odd' x with ⟨y, rfl | rfl⟩
    · have h := LinkPoly.coeff_eval₂_neg_inv_sq A hA p (-y)
      rw [neg_mul_neg] at h
      rw [h, hpc, neg_mul_neg, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        one_mul]
    · rw [hodd _ (odd_two_mul_add_one y), coeff_eval₂_neg_inv_sq_odd hA _ (odd_two_mul_add_one y)]

end FurtherTheory
