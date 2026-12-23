/-
Characters of the 2-categories with weights, read on the 2-category of `B₁`.
-/
import Canon.Lemmas.KacMoody.BraidModel
import Canon.Lemmas.KacMoody.RegionLift

/-!
# A difference of two composites that is not an identity

Giving every region of a diagram its weight carries a diagram in dots, crossings, units and
counits over one group of weights to a diagram over another group. When this carries the
relations of a first presentation to relations of a second, a rank-one model of the second
2-category reads on the first: if a word is supported in the model at some base weight and two
other words are not, then the identity 2-morphism of the first word is not a difference of a
2-morphism through the second and a 2-morphism through the third.
-/

universe u v₀ v w

open PresentedBicategory CategoryTheory

namespace KacMoody

variable {I : Type u} {X₀ : Type v₀} {X : Type v} [AddCommGroup X₀] [AddCommGroup X]
  {k : Type w} [CommRing k] [Nontrivial k] {α₀ : I → X₀} {α : I → X} {S : Set X}
  {val : Gen I X PEmpty.{1} → k}
  {R₀ : X₀ → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X₀ PEmpty.{1}))}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X PEmpty.{1}))}

/-- Suppose that giving every region its weight carries the relations `R₀` over the weights
`X₀` to the relations `R` over the weights `X`, and that the scalars of a rank-one model over
`X` satisfy the relations `R`. If a word `f` is supported in the model at the base weight `a`
and the words `g`, `g'` are not, then in the 2-category presented with the relations `R₀` the
identity 2-morphism of `f` is not the difference of a 2-morphism through `g` and a 2-morphism
through `g'`. -/
theorem comp_sub_comp_ne_id
    (hlift : ∀ b₀ b x y ρ, ρ ∈ R₀ b₀ x y → lift (act α) Gen.atRegion b ρ ∈ R b x y)
    (hR : ∀ b x y ρ, ρ ∈ R b x y →
      ρ ∈ cells k (act α) (Gen.reg (PEmpty.elim : PEmpty.{1} → X)) (Gen.dom PEmpty.elim)
        (Gen.cod PEmpty.elim) b x y →
      Supported (act α) S b x → Supported (act α) S b y →
      charHom (act α) (Gen.dom PEmpty.elim) (Gen.cod PEmpty.elim) S val b ρ = 0)
    {a₀ b₀ : PresentedBicategory k (act α₀) (Gen.reg (PEmpty.elim : PEmpty.{1} → X₀))
      (Gen.dom PEmpty.elim) (Gen.cod PEmpty.elim) R₀}
    {f g g' : a₀ ⟶ b₀} (a : X) (hf : Supported (act α) S a f.1)
    (hg : ¬ Supported (act α) S a g.1) (hg' : ¬ Supported (act α) S a g'.1)
    (p : f ⟶ g) (q : g ⟶ f) (p' : f ⟶ g') (q' : g' ⟶ f) : p ≫ q - p' ≫ q' ≠ 𝟙 f := by
  intro e
  obtain ⟨m, hm, rfl⟩ := exists_cell p
  obtain ⟨n, hn, rfl⟩ := exists_cell q
  obtain ⟨m', hm', rfl⟩ := exists_cell p'
  obtain ⟨n', hn', rfl⟩ := exists_cell q'
  rw [cell_comp_cell_sub_cell_comp_cell, id_eq_cell, cell_eq_cell_iff] at e
  have h2 := lift_mem_ideal (act := act α₀) (reg := Gen.reg PEmpty.elim)
    (dom := Gen.dom PEmpty.elim) (cod := Gen.cod PEmpty.elim) (act' := act α)
    (reg' := Gen.reg (PEmpty.elim : PEmpty.{1} → X)) (dom' := Gen.dom PEmpty.elim)
    (cod' := Gen.cod PEmpty.elim) (R := R₀) (R' := R) (γ := Gen.atRegion (Ex := PEmpty.{1}))
    (P := fun _ _ => True) Gen.reg_atRegion Gen.dom_atRegion Gen.cod_atRegion
    (Gen.wordAct_dom_eq_cod α) (fun _ _ _ _ => trivial)
    (fun b b' x y ρ _ hρ hc =>
      mem_ideal_of_mem (hlift b b' x y ρ hρ) (lift_atRegion_mem_cells b' hc))
    (a' := a) trivial e
  have h3 := charHom_eq_zero_of_mem_ideal (S := S) (val := val) hR hf hf h2
  have hz : ∀ {h : a₀ ⟶ b₀} {c : PreCell k (Letter I) (Gen I X₀ PEmpty.{1})},
      c ∈ cells k (act α₀) (Gen.reg PEmpty.elim) (Gen.dom PEmpty.elim) (Gen.cod PEmpty.elim)
        a₀.as f.1 h.1 → ¬ Supported (act α) S a h.1 →
      charHom (act α) (Gen.dom PEmpty.elim) (Gen.cod PEmpty.elim) S val a
        (lift (act α) Gen.atRegion a c) = 0 := fun hc hh =>
    charHom_eq_zero_of_not_supported_right (reg := Gen.reg PEmpty.elim)
      (lift_atRegion_mem_cells a hc) hf hh
  simp only [map_sub, map_mul, map_one] at h3
  rw [hz hm hg, hz hm' hg', zero_mul, zero_mul, sub_zero, zero_sub] at h3
  exact one_ne_zero (neg_eq_zero.1 h3)

end KacMoody
