/-
The Kauffman–Lins evaluation of a link in which some components have colour zero.
-/
import Canon.Lemmas.FurtherTheory.ColouredHomology.Chebyshev
import Canon.Lemmas.Skein.ThreadOne

/-!
# Colour zero

A component with the constant polynomial `1` can be left out of a threading, and with it out of
the bracket in Chebyshev colours, as `S 0 = 1`.  So the formula of
`FurtherTheory.exists_kauffmanLins_eq_multiBracket` holds for colours that may vanish, once the
components of colour zero are left out of the diagram that is evaluated.

## Main results

* `FurtherTheory.exists_kauffmanLins_sublink_eq_multiBracket`: the Kauffman–Lins evaluation of the
  components of positive colour is the bracket of the whole link in Chebyshev colours.
-/

open Diagram Diagram.PD LaurentPolynomial Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

variable {j k : ℕ} {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k}
  {L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) j} {P P' : PD} {o : P.Orientation}
  {o' : P'.Orientation} {e : P.Component ≃ Fin k} {e' : P'.Component ≃ Fin j}

/-- The linking numbers of a diagram of a sublink are those of a diagram of the link. -/
theorem linking_sublink (hP : P.IsBlackboardDiagramOf o L e)
    (hP' : P'.IsBlackboardDiagramOf o' L' e') (f : Fin j ↪ Fin k)
    (hL : ∀ i t, L'.toFun i t = L.toFun (f i) t) (hF : ∀ i t, L'.framing i t = L.framing (f i) t)
    (a b : Fin j) :
    P'.linking o' (e'.symm a) (e'.symm b) = P.linking o (e.symm (f a)) (e.symm (f b)) := by
  obtain ⟨G, D, comp, par, hG, hB, hM, he⟩ := hP
  obtain ⟨G', D', comp', par', hG', hB', hM', he'⟩ := hP'
  have hH := hG.trans (hB.1.isotopic_horizontalFramed hB.2)
  have hH' := hG'.trans (hB'.1.isotopic_horizontalFramed hB'.2)
  by_cases hab : a = b
  · subst hab
    obtain ⟨ε₁, hε₁, h1⟩ := hB'.1.exists_pos_linkingIntegral_pushoff_eq
      (K := horizontalFramed G'.toLink hB'.1.deriv_horizontal)
      (fun i t => ⟨rfl, inner_leftNormal_self _⟩) a
    obtain ⟨ε₂, hε₂, h2⟩ := hB.1.exists_pos_linkingIntegral_pushoff_eq
      (K := horizontalFramed G.toLink hB.1.deriv_horizontal)
      (fun i t => ⟨rfl, inner_leftNormal_self _⟩) (f a)
    obtain ⟨ε₃, hε₃, h3⟩ := hH'.exists_pos_forall_linkingIntegral_pushoff_eq
    obtain ⟨ε₄, hε₄, h4⟩ := hH.exists_pos_forall_linkingIntegral_pushoff_eq
    have hε0 : 0 < min (min ε₁ ε₂) (min ε₃ ε₄) := lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)
    have e1 := h1 _ hε0 ((min_le_left _ _).trans (min_le_left _ _))
    have e2 := h2 _ hε0 ((min_le_left _ _).trans (min_le_right _ _))
    have e3 := h3 _ hε0 ((min_le_right _ _).trans (min_le_left _ _)) a
    have e4 := h4 _ hε0 ((min_le_right _ _).trans (min_le_right _ _)) (f a)
    have e5 : Knot.linkingIntegral (L'.toFun a) (L'.pushoff a (min (min ε₁ ε₂) (min ε₃ ε₄))) =
        Knot.linkingIntegral (L.toFun (f a))
          (L.pushoff (f a) (min (min ε₁ ε₂) (min ε₃ ε₄))) :=
      congrArg₂ Knot.linkingIntegral (funext (hL a)) (funext fun t =>
        congrArg₂ (· + _ • ·) (hL a t) (hF a t))
    have e6 := e1.symm.trans (e3.symm.trans (e5.trans (e4.trans e2)))
    rw [← hM.linking_symm_self e he (f a), ← hM'.linking_symm_self e' he' a] at e6
    exact_mod_cast mul_left_cancel₀ (by positivity) e6
  · rw [hM'.linking_eq hB'.1 e' he' (e'.symm.injective.ne hab),
      hM.linking_eq hB.1 e he (e.symm.injective.ne (f.injective.ne hab))]
    simp only [Equiv.apply_symm_apply]
    refine (hG'.toLink.linkingNumber_eq a b).symm.trans (Eq.trans ?_
      (hG.toLink.linkingNumber_eq (f a) (f b)))
    unfold Knot.Link.linkingNumber
    rw [if_neg hab, if_neg (f.injective.ne hab)]
    exact congrArg₂ _ (funext (hL a)) (funext (hL b))

/-- The bracket of a sublink is that of the link with the polynomial `1` on the other
components. -/
theorem multiBracketAt_sublink {A : ℤ[T;T⁻¹]ˣ} (hP : P.IsBlackboardDiagramOf o L e)
    (hP' : P'.IsBlackboardDiagramOf o' L' e') (f : Fin j ↪ Fin k)
    (hL : ∀ i t, L'.toFun i t = L.toFun (f i) t) (hF : ∀ i t, L'.framing i t = L.framing (f i) t)
    (q : Fin k → ℤ[T;T⁻¹][X]) (hq : ∀ i ∉ Set.range f, q i = 1) :
    LinkPoly.multiBracketAt A P' (fun a => q (f (e' a))) =
      LinkPoly.multiBracketAt A P fun a => q (e a) := by
  obtain ⟨G, D, comp, par, hG, hB, hM, he⟩ := hP
  obtain ⟨G', D', comp', par', hG', hB', hM', he'⟩ := hP'
  have hH := hG.trans (hB.1.isotopic_horizontalFramed hB.2)
  have hH' := hG'.trans (hB'.1.isotopic_horizontalFramed hB'.2)
  obtain ⟨w₀, hw₀, hf₀⟩ := Knot.FramedLink.exists_pos_isBandFamily
    (horizontalFramed G.toLink hB.1.deriv_horizontal)
  obtain ⟨w₁, hw₁, hf₁⟩ := Knot.FramedLink.exists_pos_isBandFamily
    (horizontalFramed G'.toLink hB'.1.deriv_horizontal)
  obtain ⟨w₂, hw₂, hf₂⟩ := L.exists_pos_isBandFamily
  have hb : L'.bandOfWidth w₂ = fun i => L.bandOfWidth w₂ (f i) := funext fun i =>
    funext fun p => congrArg₂ (· + _ • ·) (hL i _) (hF i _)
  rw [← Skein.bracket_thread_horizontalFramed A hM' he' hB'.1 (fun i => q (f i)) hw₁
      (hf₁ w₁ hw₁ le_rfl),
    ← Skein.bracket_thread_horizontalFramed A hM he hB.1 q hw₀ (hf₀ w₀ hw₀ le_rfl),
    ← hH'.thread_bandOfWidth_eq _ A hw₂ hw₁ (hb ▸ (hf₂ w₂ hw₂ le_rfl).reindex f.injective)
      (hf₁ w₁ hw₁ le_rfl),
    ← hH.thread_bandOfWidth_eq _ A hw₂ hw₀ (hf₂ w₂ hw₂ le_rfl) (hf₀ w₀ hw₀ le_rfl), hb,
    Skein.threadFamily_comp_embedding _ A f q hq]

/-- **Colour zero.**  Let the framed link `L'` consist of the components of `L` of positive
colour.  Its Kauffman–Lins evaluation is the bracket of a diagram of the whole link in Chebyshev
colours, corrected by the writhe of the cable as for positive colours. -/
theorem exists_kauffmanLins_sublink_eq_multiBracket (hP : P.IsBlackboardDiagramOf o L e)
    (hP' : P'.IsBlackboardDiagramOf o' L' e') (f : Fin j ↪ Fin k)
    (hL : ∀ i t, L'.toFun i t = L.toFun (f i) t) (hF : ∀ i t, L'.framing i t = L.framing (f i) t)
    (n : Fin k → ℕ) (h0 : ∀ i ∉ Set.range f, n i = 0) (hn : ∀ i, 0 < n (f i))
    (cut : P'.CutPoints o') :
    ∃ p : ℤ[T;T⁻¹],
      kauffmanLins e' (fun i => n (f i)) hn cut =
        eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) p ∧
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 2) p =
        (((-(isUnit_T (R := ℤ) 1).unit ^ 3) ^
            (-∑ a, ∑ b, (n (e a) : ℤ) * n (e b) * P.linking o a b) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
          LinkPoly.multiBracket P fun a => Chebyshev.S ℤ[T;T⁻¹] (n (e a)) := by
  obtain ⟨p, h1, h2⟩ := exists_kauffmanLins_eq_multiBracket e' (fun i => n (f i)) hn cut
  refine ⟨p, h1, h2.trans ?_⟩
  have hw : ∑ a, ∑ b, (n (f (e' a)) : ℤ) * n (f (e' b)) * P'.linking o' a b =
      ∑ a, ∑ b, (n (e a) : ℤ) * n (e b) * P.linking o a b := by
    have hsum : ∀ g : Fin k → ℤ, (∀ i ∉ Set.range f, g i = 0) → ∑ i, g (f i) = ∑ i, g i :=
      fun g hg => by
        classical
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f)), Finset.sum_map]
        exact fun i _ hi => hg i fun ⟨a, ha⟩ => hi (Finset.mem_map.2 ⟨a, Finset.mem_univ _, ha⟩)
    have h1 : ∀ a, ∑ b, (n (f (e' a)) : ℤ) * n (f (e' b)) * P'.linking o' a b =
        ∑ b, (n (f (e' a)) : ℤ) * n (e b) * P.linking o (e.symm (f (e' a))) b := fun a => by
      rw [← e'.symm.sum_comp, ← e.symm.sum_comp, ← hsum _ fun i hi => by simp [h0 i hi]]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← linking_sublink hP hP' f hL hF, e'.symm_apply_apply, e'.apply_symm_apply,
        e.apply_symm_apply]
    rw [Finset.sum_congr rfl fun a _ => h1 a, ← e'.symm.sum_comp, ← e.symm.sum_comp,
      ← hsum _ fun i hi => by simp [h0 i hi]]
    simp only [Equiv.apply_symm_apply]
  rw [hw, LinkPoly.multiBracket, LinkPoly.multiBracket]
  congr 1
  exact multiBracketAt_sublink hP hP' f hL hF (fun i => Chebyshev.S ℤ[T;T⁻¹] (n i))
    fun i hi => by simp [h0 i hi]

end FurtherTheory
