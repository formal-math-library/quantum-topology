/-
The point measures of the difference of two lifts of a map to the circle.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.WoundRadius
import Canon.Lemmas.FloerAnalysis.IND.IndexFormula
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.FloerAnalysis.ISO.IsotopyCurves
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.DualLift

/-!
# The difference of two lifts

Let a map of a surface to the circle have a lift off the curves of each of two families.  Beside a
curve a lift is the lift along the curve up to one integer on each side.  So the point measure of
the difference of the two lifts at a tuple on both families is, up to a constant, the sum of the
lifts along the curves of the first family less that along the curves of the second.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_sides`: a lift beside the curves.
* `FurtherTheorems.ZeroSurgery.exists_pointMeasure_eq`: the point measures.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis

noncomputable section

namespace FurtherTheorems.ZeroSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [SigmaCompactSpace S] {d : ℕ} {u : C(S, Circle)}

/-- **A lift beside the curves of a family** is the lift along the curve up to one integer on each
side. -/
theorem exists_sides {c : Fin d → Circle → S}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) {f : S → ℝ}
    (hf : ContinuousOn f (circleSet c)ᶜ)
    (hu : ∀ p ∉ circleSet c, (u p : ℂ) = Circle.exp (2 * π * f p)) {L : Fin d → ℝ → ℝ}
    (hL : ∀ k, Continuous (L k)) (hLu : ∀ k s, u (c k (Circle.exp s)) = Circle.exp (L k s)) :
    ∃ (e : Fin d → Bool → ℤ) (P : Fin d → Bool → Set S), (∀ k i, IsOpen (P k i)) ∧
      (∀ k, Disjoint (P k false) (P k true)) ∧ (∀ k i, Disjoint (P k i) (circleSet c)) ∧
      ∀ k s, (∀ i, c k (Circle.exp s) ∈ closure (P k i)) ∧ ∀ ε > 0,
        ∃ U ∈ 𝓝 (c k (Circle.exp s)), (∀ y ∈ U, y ∉ circleSet c → ∃ i, y ∈ P k i) ∧
          ∀ i, ∀ y ∈ U, y ∈ P k i → |f y - (L k s / (2 * π) + e k i)| < ε := by
  have hsys := Isotopy.isCircleSystem_comp_exp (K := ∅) hc hd fun _ => disjoint_empty _
  obtain ⟨G, hG, hG0, -, hGd⟩ := Isotopy.exists_isBand hsys.contMDiff hsys.periodic
    hsys.velocity_ne_zero hsys.injective hsys.disjoint isClosed_empty fun _ => disjoint_empty _
  have hopen := (Isotopy.isBandSystem hG hGd).isOpen_image
  have hGc : ∀ k, Continuous (G k) := fun k => (hG k).contMDiff.continuous
  -- the lifts over the bands
  have hlift : ∀ k, ∃ F : C(ℝ × ℝ, ℝ), (∀ z, Circle.exp (F z) = u (G k z)) ∧
      ∀ s, F (s, 0) = L k s := fun k => by
    obtain ⟨F, ⟨hF0, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      (u.comp ⟨G k, hGc k⟩) (0, 0) (L k 0) (by
        change Circle.exp (L k 0) = u (G k (0, 0))
        rw [← hLu, hG0]
        rfl)
    have hF' : ∀ z, Circle.exp (F z) = u (G k z) := fun z => congrFun hF z
    refine ⟨F, hF', congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun s => F (s, 0)) (by fun_prop) (hL k) (funext fun s => ?_) 0 hF0)⟩
    change Circle.exp (F (s, 0)) = Circle.exp (L k s)
    rw [hF', hG0, ← hLu]
    rfl
  choose F hF hF0 using hlift
  -- the sides of the bands
  let W : Bool → Set (ℝ × ℝ) := fun i => univ ×ˢ if i then Ioo 0 1 else Ioo (-1) 0
  have hW : ∀ i, IsOpen (W i) := fun i => isOpen_univ.prod (by cases i <;> exact isOpen_Ioo)
  have hWs : ∀ i, ∀ z ∈ W i, |z.2| < 1 ∧ z.2 ≠ 0 ∧ (i = true ↔ 0 < z.2) := by
    rintro (_ | _) z ⟨-, hz⟩
    · exact ⟨abs_lt.2 ⟨hz.1, hz.2.trans one_pos⟩, hz.2.ne, by simpa using hz.2.le⟩
    · exact ⟨abs_lt.2 ⟨(neg_one_lt_zero).trans hz.1, hz.2⟩, hz.1.ne', by simpa using hz.1⟩
  have hoff : ∀ k (z : ℝ × ℝ), |z.2| < 1 → (G k z ∈ circleSet c ↔ z.2 = 0) := fun k z hz => by
    constructor
    · intro h
      obtain ⟨l, v, hv⟩ := mem_iUnion.1 h
      obtain ⟨s, rfl⟩ := Circle.exp_surjective v
      have e : G l (s, 0) = G k z := (hG0 l s).trans hv
      obtain rfl := hGd l k _ _ (by simp) hz e
      exact ((hG l).injective _ _ (by simp) hz e).1.symm
    · intro h
      obtain ⟨s, t⟩ := z
      obtain rfl : t = 0 := h
      rw [hG0]
      exact mem_iUnion.2 ⟨k, mem_range_self _⟩
  -- the integers
  have hint : ∀ k i, ∃ e : ℤ, ∀ z ∈ W i, f (G k z) = F k z / (2 * π) + e := fun k i => by
    have hpre : IsPreconnected (W i) := isPreconnected_univ.prod (by
      cases i <;> exact isPreconnected_Ioo)
    have hmaps : MapsTo (G k) (W i) (circleSet c)ᶜ := fun z hz h =>
      (hWs i z hz).2.1 ((hoff k z (hWs i z hz).1).1 h)
    have hmem : ∀ z ∈ W i, ∃ m : ℤ, f (G k z) - F k z / (2 * π) = m := fun z hz =>
      SpinAdmissible.exists_int_of_exp_eq (by
        rw [← hu _ (hmaps hz), ← hF, mul_div_cancel₀ _ (by positivity)])
    obtain ⟨z₀, hz₀⟩ : (W i).Nonempty := by
      cases i
      · exact ⟨(0, -1 / 2), trivial, by norm_num, by norm_num⟩
      · exact ⟨(0, 1 / 2), trivial, by norm_num, by norm_num⟩
    obtain ⟨e, he⟩ := hmem z₀ hz₀
    refine ⟨e, fun z hz => ?_⟩
    have := SpinAdmissible.eq_of_isPreconnected_of_intValued hpre
      ((hf.comp (hGc k).continuousOn hmaps).sub
        ((F k).continuous.div_const _).continuousOn) hmem hz hz₀
    simp only [Pi.sub_apply, comp_apply] at this
    linarith
  choose e he using hint
  refine ⟨e, fun k i => G k '' W i, fun k i => hopen k _ (hW i) fun z hz =>
    ⟨trivial, abs_lt.1 (hWs i z hz).1⟩, fun k => disjoint_left.2 ?_, fun k i => disjoint_left.2 ?_,
    fun k s => ⟨fun i => ?_, fun ε hε => ?_⟩⟩
  · rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', h⟩
    have := ((hG k).injective _ _ (hWs _ z' hz').1 (hWs _ z hz).1 h).1
    exact Bool.false_ne_true ((hWs _ z hz).2.2.2 (this ▸ (hWs _ z' hz').2.2.1 rfl))
  · rintro _ ⟨z, hz, rfl⟩ h
    exact (hWs i z hz).2.1 ((hoff k z (hWs i z hz).1).1 h)
  · rw [show c k (Circle.exp s) = G k (s, 0) from (hG0 k s).symm]
    refine (hGc k).continuousAt.continuousWithinAt.mem_closure_image (s := W i) ?_
    rw [closure_prod_eq]
    refine ⟨by simp, ?_⟩
    cases i
    · simp only [Bool.false_eq_true, if_false]
      rw [closure_Ioo (by norm_num)]
      exact ⟨by norm_num, le_rfl⟩
    · simp only [if_true]
      rw [closure_Ioo (by norm_num)]
      exact ⟨le_rfl, by norm_num⟩
  · have hB : IsOpen {z : ℝ × ℝ | |F k z / (2 * π) - L k s / (2 * π)| < ε ∧ |z.2| < 1} :=
      (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt (by fun_prop) continuous_const)
    refine ⟨G k '' {z | |F k z / (2 * π) - L k s / (2 * π)| < ε ∧ |z.2| < 1},
      (hopen k _ hB fun z hz => ⟨trivial, abs_lt.1 hz.2⟩).mem_nhds
        ⟨(s, 0), ⟨by rw [hF0, sub_self, abs_zero]; exact hε, by simp⟩, hG0 k s⟩, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ h
      rcases lt_or_gt_of_ne fun h0 => h ((hoff k z hz.2).2 h0) with h0 | h0
      · exact ⟨false, z, ⟨trivial, (abs_lt.1 hz.2).1, h0⟩, rfl⟩
      · exact ⟨true, z, ⟨trivial, h0, (abs_lt.1 hz.2).2⟩, rfl⟩
    · rintro i _ ⟨z, hz, rfl⟩ ⟨z', hz', h⟩
      have h2 := ((hG k).injective _ _ (hWs i z' hz').1 hz.2 h).1
      have hzi : z ∈ W i := ⟨trivial, h2 ▸ hz'.2⟩
      rw [he k i z hzi, add_sub_add_right_eq_sub]
      exact hz.1

/-- **The point measures of the difference of two lifts** at the tuples on both families. -/
theorem exists_pointMeasure_eq {a b : Fin d → Circle → S}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (hbd : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hcross : ∀ p ∈ circleSet a ∩ circleSet b, IsCrossing (range ∘ a) (range ∘ b) p)
    {f₁ f₂ : S → ℝ} (hf₁ : ContinuousOn f₁ (circleSet a)ᶜ) (hf₂ : ContinuousOn f₂ (circleSet b)ᶜ)
    (h₁ : ∀ p ∉ circleSet a, (u p : ℂ) = Circle.exp (2 * π * f₁ p))
    (h₂ : ∀ p ∉ circleSet b, (u p : ℂ) = Circle.exp (2 * π * f₂ p)) {P : S → ℤ}
    (hP : ∀ p ∉ circleSet a ∪ circleSet b, f₁ p - f₂ p = P p) {L L' : Fin d → ℝ → ℝ}
    (hL : ∀ k, Continuous (L k)) (hLu : ∀ k s, u (a k (Circle.exp s)) = Circle.exp (L k s))
    (hL' : ∀ k, Continuous (L' k)) (hLu' : ∀ k s, u (b k (Circle.exp s)) = Circle.exp (L' k s)) :
    ∃ C : ℝ, ∀ s s' : Fin d → ℝ,
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) =
        SymmetricProductSpace.mk (fun k => b k (Circle.exp (s' k))) →
      (pointMeasure (range ∘ a) (range ∘ b) P
        (SymmetricProductSpace.mk fun k => a k (Circle.exp (s k))) : ℝ) =
        C + (∑ k, L k (s k) - ∑ k, L' k (s' k)) / (2 * π) := by
  obtain ⟨e, A, hAo, hAd, hAc, hA⟩ := exists_sides ha had hf₁ h₁ hL hLu
  obtain ⟨e', B, hBo, hBd, hBc, hB⟩ := exists_sides hb hbd hf₂ h₂ hL' hLu'
  have hreg : ∀ x ∉ circleSet a ∪ circleSet b,
      ∀ y ∈ connectedComponentIn (circleSet a ∪ circleSet b)ᶜ x, P y = P x := fun x hx y hy => by
    have hsub := connectedComponentIn_subset (circleSet a ∪ circleSet b)ᶜ x
    have := SpinAdmissible.eq_of_isPreconnected_of_intValued (f := fun p => f₁ p - f₂ p)
      (isPreconnected_connectedComponentIn (F := (circleSet a ∪ circleSet b)ᶜ) (x := x))
      ((hf₁.mono fun p hp h => hsub hp (Or.inl h)).sub
        (hf₂.mono fun p hp h => hsub hp (Or.inr h))) (fun p hp => ⟨P p, hP p (hsub hp)⟩) hy
      (mem_connectedComponentIn hx)
    rw [hP y (hsub hy), hP x hx] at this
    exact_mod_cast this
  have key : ∀ (k l : Fin d) (s s' : ℝ), a k (Circle.exp s) = b l (Circle.exp s') →
      (pointMeasureAt (range ∘ a) (range ∘ b) P (a k (Circle.exp s)) : ℝ) =
        ((e k false + e k true : ℤ) : ℝ) / 2 - ((e' l false + e' l true : ℤ) : ℝ) / 2 +
          (L k s - L' l s') / (2 * π) := fun k l s s' h => by
    obtain ⟨N, hN⟩ : ∃ N : ℤ, L k s / (2 * π) - L' l s' / (2 * π) = N :=
      SpinAdmissible.exists_int_of_exp_eq (by
        rw [mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity), ← hLu, ← hLu', h])
    obtain ⟨U, hU, hUA, hUf⟩ := (hA k s).2 (1 / 2) one_half_pos
    obtain ⟨V, hV, hVB, hVf⟩ := (hB l s').2 (1 / 2) one_half_pos
    rw [pointMeasureAt_of_sides (a := range ∘ a) (b := range ∘ b) (U := U ∩ V) (P := A k) (Q := B l)
      (u := fun i => e k i + N) (v := fun j => -e' l j) hreg
      (hcross _ ⟨mem_iUnion.2 ⟨k, mem_range_self _⟩, h ▸ mem_iUnion.2 ⟨l, mem_range_self _⟩⟩)
      (inter_mem hU (h ▸ hV)) (hAo k) (hBo l) (hAd k) (hBd l) (hAc k) (hBc l)
      (fun y hy => hUA y hy.1) (fun y hy => hVB y hy.2) (hA k s).1 (h ▸ (hB l s').1)
      fun i j y hy hi hj hy' => ?_]
    · rw [sub_div, hN]
      push_cast
      ring
    · have h1 := abs_lt.1 (hUf i y hy.1 hi)
      have h2 := abs_lt.1 (hVf j y hy.2 hj)
      have h3 := hP y hy'
      have h4 : |((P y - (e k i + N + -e' l j) : ℤ) : ℝ)| < 1 := by
        push_cast
        rw [← h3, ← hN, abs_lt]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast h4))
  refine ⟨∑ k, ((e k false + e k true : ℤ) : ℝ) / 2 - ∑ k, ((e' k false + e' k true : ℤ) : ℝ) / 2,
    fun s s' h => ?_⟩
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h.symm
  rw [IND.pointMeasure_mk, Rat.cast_sum, Finset.sum_congr rfl fun k _ =>
    key k (σ k) (s k) (s' (σ k)) (congrFun hσ k)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [Equiv.sum_comp σ fun l => ((e' l false + e' l true : ℤ) : ℝ),
    Equiv.sum_comp σ fun l => L' l (s' l)]

end FurtherTheorems.ZeroSurgery

end
