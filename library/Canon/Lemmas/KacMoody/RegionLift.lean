/-
Lifting the diagrams of Rouquier's category `B₁` to the 2-categories with weights.
-/
import Canon.KacMoody.TwoCategory
import Canon.Lemmas.Bicategory.PresentedLift
import Canon.Lemmas.KLR.Basic

/-!
# Diagrams in dots, crossings, units and counits, with the weights of their regions changed

A diagram in the generators `KacMoody.Gen` without further generators, over any group `X₀` of
weights, becomes a diagram over another group `X` of weights, seen from a base weight `a`,
when every generator is given the weight of the region on its right
(`KacMoody.Gen.atRegion`). The common relations `KacMoody.coreRel` are carried to the common
relations, so that relations between two words are carried to relations
(`KacMoody.lift_atRegion_mem_ideal`).

For the one-point group `X₀` the first presentation is that of Rouquier's monoidal category
`B₁`, and this shows that a 2-morphism of `B₁` is not zero when its lift to a 2-category with
weights, such as the 2-Kac–Moody algebra of `sl₂`, is not zero.
-/

universe u v₀ v w w'

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X₀ : Type v₀} {X : Type v} {Ex : Type w'}

/-- The generator of the same kind and colours as `g` whose region on the right has the weight
`x`. -/
def Gen.atRegion (g : Gen I X₀ PEmpty.{1}) (x : X) : Gen I X Ex :=
  match g with
  | Sum.inl (i, _) => Gen.dot i x
  | Sum.inr (Sum.inl (i, j, _)) => Gen.cross i j x
  | Sum.inr (Sum.inr (Sum.inl (i, _))) => Gen.unit i x
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, _)))) => Gen.counit i x
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr e))) => e.elim

variable {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}

/-- The region of `Gen.atRegion g x` has the weight `x`. -/
theorem Gen.reg_atRegion (g : Gen I X₀ PEmpty.{1}) (x : X) :
    Gen.reg regEx (Gen.atRegion g x : Gen I X Ex) = x := by
  rcases g with ⟨i, _⟩ | ⟨i, j, _⟩ | ⟨i, _⟩ | ⟨i, _⟩ | e
  · rfl
  · rfl
  · rfl
  · rfl
  · exact e.elim

/-- `Gen.atRegion g x` starts at the word at which `g` starts. -/
theorem Gen.dom_atRegion (g : Gen I X₀ PEmpty.{1}) (x : X) :
    Gen.dom domEx (Gen.atRegion g x : Gen I X Ex) = Gen.dom PEmpty.elim g := by
  rcases g with ⟨i, _⟩ | ⟨i, j, _⟩ | ⟨i, _⟩ | ⟨i, _⟩ | e
  · rfl
  · rfl
  · rfl
  · rfl
  · exact e.elim

/-- `Gen.atRegion g x` ends at the word at which `g` ends. -/
theorem Gen.cod_atRegion (g : Gen I X₀ PEmpty.{1}) (x : X) :
    Gen.cod codEx (Gen.atRegion g x : Gen I X Ex) = Gen.cod PEmpty.elim g := by
  rcases g with ⟨i, _⟩ | ⟨i, j, _⟩ | ⟨i, _⟩ | ⟨i, _⟩ | e
  · rfl
  · rfl
  · rfl
  · rfl
  · exact e.elim

variable [AddCommGroup X]

/-- The two words of a generator carry every weight to the same weight. -/
theorem Gen.wordAct_dom_eq_cod (α : I → X) (g : Gen I X₀ PEmpty.{1}) (x : X) :
    wordAct (act α) (Gen.dom PEmpty.elim g) x = wordAct (act α) (Gen.cod PEmpty.elim g) x := by
  rcases g with ⟨i, _⟩ | ⟨i, j, _⟩ | ⟨i, _⟩ | ⟨i, _⟩ | e
  · rfl
  · simp only [Gen.dom, Gen.cod, wordAct_cons, wordAct_nil, act, Units.val_one, one_smul]
    abel
  · simp only [Gen.dom, Gen.cod, wordAct_cons, wordAct_nil, act, Units.val_one, one_smul,
      Units.val_neg, neg_smul]
    abel
  · simp only [Gen.dom, Gen.cod, wordAct_cons, wordAct_nil, act, Units.val_one, one_smul,
      Units.val_neg, neg_smul]
    abel
  · exact e.elim

variable [AddCommGroup X₀] {k : Type w} [CommRing k] (α₀ : I → X₀) (α : I → X)

/-- The lift of a dot is the dot at the same place. -/
@[simp]
theorem lift_atRegion_gen_dot (a₀ : X₀) (a : X) (u : List (Letter I)) (i : I)
    (v : List (Letter I)) :
    lift (act α) (Gen.atRegion (Ex := Ex)) a (gen k α₀ a₀ u (Gen.dot i) v) =
      gen k α a u (Gen.dot i) v := by
  simp [gen, Gen.atRegion, Gen.dot]

/-- The lift of a crossing is the crossing at the same place. -/
@[simp]
theorem lift_atRegion_gen_cross (a₀ : X₀) (a : X) (u : List (Letter I)) (i j : I)
    (v : List (Letter I)) :
    lift (act α) (Gen.atRegion (Ex := Ex)) a (gen k α₀ a₀ u (Gen.cross i j) v) =
      gen k α a u (Gen.cross i j) v := by
  simp [gen, Gen.atRegion, Gen.cross]

/-- The lift of a unit is the unit at the same place. -/
@[simp]
theorem lift_atRegion_gen_unit (a₀ : X₀) (a : X) (u : List (Letter I)) (i : I)
    (v : List (Letter I)) :
    lift (act α) (Gen.atRegion (Ex := Ex)) a (gen k α₀ a₀ u (Gen.unit i) v) =
      gen k α a u (Gen.unit i) v := by
  simp [gen, Gen.atRegion, Gen.unit]

/-- The lift of a counit is the counit at the same place. -/
@[simp]
theorem lift_atRegion_gen_counit (a₀ : X₀) (a : X) (u : List (Letter I)) (i : I)
    (v : List (Letter I)) :
    lift (act α) (Gen.atRegion (Ex := Ex)) a (gen k α₀ a₀ u (Gen.counit i) v) =
      gen k α a u (Gen.counit i) v := by
  simp [gen, Gen.atRegion, Gen.counit]

variable {α₀ α}

/-- The lift of a common relation is the common relation of the same shape. -/
theorem lift_atRegion_mem_coreRel (Q : I → I → MvPolynomial (Fin 2) k) {a₀ : X₀} (a : X)
    {x y : List (Letter I)} {ρ : PreCell k (Letter I) (Gen I X₀ PEmpty.{1})}
    (hρ : ρ ∈ coreRel k α₀ Q a₀ x y) :
    lift (act α) (Gen.atRegion (Ex := Ex)) a ρ ∈ coreRel k α Q a x y := by
  rcases hρ with ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, hil, rfl, rfl, rfl⟩ |
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩
  · exact Or.inl ⟨i, j, rfl, rfl, by simp [KLRAlgebra.map_evalTwo]⟩
  · exact Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, by simp⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, by simp⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, by simp⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, by simp⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, l, hil, rfl, rfl, by simp⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, j, rfl, rfl, by simp [KLRAlgebra.map_divDiff]⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, rfl, rfl, by simp⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨i, rfl, rfl, by simp⟩)))))))

/-- The lift of a span of diagrams between two words is a span of diagrams between the same
words, seen from any base weight. -/
theorem lift_atRegion_mem_cells {a₀ : X₀} (a : X) {x y : List (Letter I)}
    {m : PreCell k (Letter I) (Gen I X₀ PEmpty.{1})}
    (hm : m ∈ cells k (act α₀) (Gen.reg PEmpty.elim) (Gen.dom PEmpty.elim)
      (Gen.cod PEmpty.elim) a₀ x y) :
    lift (act α) (Gen.atRegion (Ex := Ex)) a m ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a x y :=
  lift_mem_cells Gen.reg_atRegion Gen.dom_atRegion Gen.cod_atRegion (Gen.wordAct_dom_eq_cod α)
    a hm

/-- The lift of a relation of the 2-category presented by dots, crossings, units and counits
with the common relations is a relation of any 2-category, with any weights, whose relations
contain the common relations. -/
theorem lift_atRegion_mem_ideal {Q : I → I → MvPolynomial (Fin 2) k}
    {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
    (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y) {a₀ : X₀} (a : X)
    {x y : List (Letter I)} {m : PreCell k (Letter I) (Gen I X₀ PEmpty.{1})}
    (hm : m ∈ ideal k (act α₀) (Gen.reg PEmpty.elim) (Gen.dom PEmpty.elim)
      (Gen.cod PEmpty.elim) (fun lam x y => coreRel k α₀ Q lam x y) a₀ x y) :
    lift (act α) (Gen.atRegion (Ex := Ex)) a m ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a x y :=
  lift_mem_ideal (act := act α₀) (reg := Gen.reg PEmpty.elim) (dom := Gen.dom PEmpty.elim)
    (cod := Gen.cod PEmpty.elim) (act' := act α) (reg' := Gen.reg regEx)
    (dom' := Gen.dom domEx) (cod' := Gen.cod codEx)
    (R := fun lam x y => coreRel k α₀ Q lam x y) (R' := R) (γ := Gen.atRegion (Ex := Ex))
    (P := fun _ _ => True) Gen.reg_atRegion Gen.dom_atRegion Gen.cod_atRegion
    (Gen.wordAct_dom_eq_cod α) (fun _ _ _ _ => trivial)
    (fun _ b' x y _ _ hρ hc =>
      mem_ideal_of_mem (hR b' x y (lift_atRegion_mem_coreRel Q b' hρ))
        (lift_atRegion_mem_cells b' hc))
    trivial hm

end KacMoody
