/-
The Wess–Zumino–Witten action of two surfaces with the same boundary.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.WessZuminoLine

/-!
# The Wess–Zumino–Witten action of two surfaces with the same boundary

Two surfaces bounded by the same circles and two maps to a group with the same boundary values form
a closed surface. Its Wess–Zumino–Witten action does not depend on the fundamental cycles of the
two parts, and the elements of the lines of the two surfaces change in the same way.

## Main results

* `FurtherNotions.exists_index_push`, `FurtherNotions.exists_chainBoundary_eq_sub`: the two surfaces have
  fundamental cycles with the same boundary, and the closed surface bounds.
* `FurtherNotions.potential_sub_eq`: the action does not depend on the fundamental cycles.
* `FurtherNotions.apply_eq_of_apply_eq`: a relation between the values of elements of the lines of two
  surfaces holds for all extensions if it holds for one pair.
-/

open Manifold ChernSimons LieGroup FurtherTheory.WessZuminoWitten
open scoped Manifold ContDiff

namespace FurtherNotions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : LieGroup.InvariantQuadraticForm I G} {W W' : BorderedField I G}
  {B : (SmoothSimplex I G 2 →₀ ℤ) →+ AddCircle (1 : ℝ)}

omit [FiniteDimensional ℝ E] in
/-- Two surfaces bounded by the same circles have fundamental cycles with the same boundary. -/
theorem exists_index_push (f : W'.circles.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ W.circles.carrier)
    (hf : W'.circles.orientation.Preserves W.circles.orientation f) :
    ∃ (i : W.Index) (i' : W'.Index),
      i.boundary.chain = pushChain f.contMDiff 1 i'.boundary.chain := by
  obtain ⟨i'⟩ := W'.nonempty_index
  obtain ⟨i, hi⟩ := W.exists_index ⟨pushChain f.contMDiff 1 i'.boundary.chain, by
    rw [toSingularChain_pushChain]
    exact i'.boundary.isFundamentalCycle.push_diffeomorph f hf⟩
  exact ⟨i, i', congrArg SmoothFundamentalCycle.chain hi⟩

/-- With its fundamental cycle the image of a surface changes by that of a chain of the circles. -/
theorem potential_eq_add (hB : IsGroupPotential P B) {Γ : W.carrier → G}
    (hΓ : ContMDiff W.IY I ∞ Γ) (i j : W.Index)
    {v : SmoothSimplex (𝓡 1) W.circles.carrier 2 →₀ ℤ}
    (hv : chainBoundary 1 v = j.boundary.chain - i.boundary.chain) :
    B (pushChain hΓ 2 j.surface.chain) =
      B (pushChain hΓ 2 i.surface.chain) + B (pushChain (hΓ.comp W.contMDiff_incl) 2 v) := by
  obtain ⟨w, hw⟩ := SmoothFundamentalCycle.exists_chainBoundary_eq_relative_curve_of_finrank
    W.contMDiff_incl W.isBoundary hv i.chainBoundary_surface j.chainBoundary_surface
  rw [← sub_add_cancel j.surface.chain (i.surface.chain + pushChain W.contMDiff_incl 2 v), ← hw,
    map_add, map_add, map_add, map_add, ← chainBoundary_pushChain hΓ, hB, chainIntegral_pushChain,
    form_eq_zero_of_finrank_lt (by rw [W.finrank_eq]; omega) (pullback W.IY I Γ _),
    chainIntegral_zero, AddCircle.coe_zero, neg_zero, zero_add, pushChain_pushChain]

/-- The action of the closed surface formed by two maps with the same boundary values does not
depend on the fundamental cycles. -/
theorem potential_sub_eq (hB : IsGroupPotential P B)
    (f : W'.circles.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ W.circles.carrier) {Γ : W.carrier → G}
    {Γ' : W'.carrier → G} (hΓ : ContMDiff W.IY I ∞ Γ) (hΓ' : ContMDiff W'.IY I ∞ Γ')
    (h : Γ' ∘ W'.incl = Γ ∘ W.incl ∘ f) {i j : W.Index} {i' j' : W'.Index}
    (hi : i.boundary.chain = pushChain f.contMDiff 1 i'.boundary.chain)
    (hj : j.boundary.chain = pushChain f.contMDiff 1 j'.boundary.chain) :
    B (pushChain hΓ' 2 j'.surface.chain) - B (pushChain hΓ 2 j.surface.chain) =
      B (pushChain hΓ' 2 i'.surface.chain) - B (pushChain hΓ 2 i.surface.chain) := by
  obtain ⟨v, hv⟩ := i'.boundary.exists_chainBoundary_eq_sub_curve j'.boundary
  have h1 := potential_eq_add hB hΓ i j (v := pushChain f.contMDiff 2 v) (by
    rw [chainBoundary_pushChain, hv, map_sub, hi, hj])
  have h2 : pushChain (hΓ.comp W.contMDiff_incl) 2 (pushChain f.contMDiff 2 v) =
      pushChain (hΓ'.comp W'.contMDiff_incl) 2 v := by
    rw [pushChain_pushChain]
    exact pushChain_congr _ _ (fun x => (congrFun h x).symm) _ _
  rw [potential_eq_add hB hΓ' i' j' hv, h1, h2, add_sub_add_right_eq_sub]

variable [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]

/-- In a simply connected group the closed surface formed by two maps with the same boundary values
bounds. -/
theorem exists_chainBoundary_eq_sub (f : W'.circles.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ W.circles.carrier)
    {Γ : W.carrier → G} {Γ' : W'.carrier → G} (hΓ : ContMDiff W.IY I ∞ Γ)
    (hΓ' : ContMDiff W'.IY I ∞ Γ') (h : Γ' ∘ W'.incl = Γ ∘ W.incl ∘ f) {i : W.Index}
    {i' : W'.Index} (hi : i.boundary.chain = pushChain f.contMDiff 1 i'.boundary.chain) :
    ∃ c : SmoothSimplex I G 3 →₀ ℤ, chainBoundary 2 c =
      pushChain hΓ 2 i.surface.chain - pushChain hΓ' 2 i'.surface.chain := by
  refine FurtherTheory.SecondHomology.exists_chainBoundary_eq_of_simplyConnected _ ?_
  rw [map_sub, chainBoundary_pushChain, chainBoundary_pushChain, i.chainBoundary_surface,
    i'.chainBoundary_surface, hi, pushChain_pushChain, pushChain_pushChain, pushChain_pushChain,
    sub_eq_zero]
  exact pushChain_congr _ _ (fun x => (congrFun h x).symm) _ _

/-- Let the values of elements `κ` and `κ'` of the lines of two surfaces at two extensions differ by
the action of the closed surface that these form. Then so do their values at any two extensions. -/
theorem apply_eq_of_apply_eq (hB : IsGroupPotential P B)
    (f : W'.circles.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ W.circles.carrier) {γ : W.circles.carrier → G}
    {i j : W.Index} {i' j' : W'.Index}
    (hi : i.boundary.chain = pushChain f.contMDiff 1 i'.boundary.chain)
    (hj : j.boundary.chain = pushChain f.contMDiff 1 j'.boundary.chain)
    {κ : line P W.orientation W.incl γ} {κ' : line P W'.orientation W'.incl (γ ∘ f)}
    {Γ₀ Γ : Extension I W.IY W.incl γ} {Γ₀' Γ' : Extension I W'.IY W'.incl (γ ∘ f)}
    (h : κ'.1 Γ₀' = AddCircle.toCircle (B (pushChain Γ₀'.2.1 2 i'.surface.chain) -
      B (pushChain Γ₀.2.1 2 i.surface.chain)) * κ.1 Γ₀) {c : SmoothSimplex I G 3 →₀ ℤ}
    (hc : chainBoundary 2 c =
      pushChain Γ.2.1 2 j.surface.chain - pushChain Γ'.2.1 2 j'.surface.chain) :
    κ'.1 Γ' = phase (chainIntegral I (form P) c) * κ.1 Γ := by
  have key : ∀ (x y z w : AddCircle (1 : ℝ)) (r s t u : ℂ),
      r = AddCircle.toCircle (x - y) * s → s = AddCircle.toCircle (y - z) * t →
      t = AddCircle.toCircle (z - w) * u → r = AddCircle.toCircle (x - w) * u := by
    rintro x y z w - - - u rfl rfl rfl
    rw [← mul_assoc, ← mul_assoc, ← Circle.coe_mul, ← Circle.coe_mul, ← AddCircle.toCircle_add,
      ← AddCircle.toCircle_add, sub_add_sub_cancel, sub_add_sub_cancel]
  have h1 := potential_sub_eq hB f Γ.2.1 Γ'.2.1
    (Γ'.2.2.trans (congrArg (· ∘ f) Γ.2.2).symm) hi hj
  have h2 : phase (chainIntegral I (form P) c) =
      AddCircle.toCircle (B (pushChain Γ'.2.1 2 j'.surface.chain) -
        B (pushChain Γ.2.1 2 j.surface.chain)) := by
    rw [phase, ← neg_neg (chainIntegral I (form P) c : AddCircle (1 : ℝ)), ← hB, hc, map_sub,
      neg_sub]
  exact (key _ _ _ _ _ _ _ _ (line_apply_eq hB κ' Γ₀' Γ' i'.surface) h
    (line_apply_eq hB κ Γ Γ₀ i.surface)).trans (congrArg (· * κ.1 Γ)
      ((congrArg (fun x => (AddCircle.toCircle x : ℂ)) h1).symm.trans h2.symm))

end FurtherNotions
