/-
Weights of the points of a homotopy colimit with respect to a set of objects.
-/
import Canon.Lemmas.HomotopyCoherent.Hocolim
import Canon.Lemmas.HomotopyCoherent.Reduce

/-!
# Weights on the pieces of a homotopy colimit

Let `S` be a set of objects of a category. The weight of a point `(fₙ, …, f₁; t₁, …, tₙ; a)` of
a piece of a homotopy colimit is the product of the parameters `tᵢ` of the morphisms `fᵢ` whose
target lies in `S`. The weight is unchanged by the identifications of the homotopy colimit
that remove an identity, compose two morphisms at a parameter `1` or remove the last morphism
at a parameter `1`, and it is `0` where the parameter of a morphism into `S` is `0`. Weights
are the coordinates that compare a homotopy colimit over a small category with a mapping
cylinder or a suspension.

## Main definitions

* `HomotopyCoherentDiagram.weight S p t`: the weight of the parameters `t` on the sequence `p`.

## Main results

* `HomotopyCoherentDiagram.weight_id_first`, `weight_id_later`, `weight_one`,
  `weight_one_last`: the weight is compatible with the identifications.
* `HomotopyCoherentDiagram.Hocolim.exists_noIdentity`: every point of a homotopy colimit other
  than the base point lies in the piece of a sequence of non-identity morphisms.
-/

universe v u w

open CategoryTheory

namespace HomotopyCoherentDiagram

variable {C : Type u} [Category.{v} C]

section Weight

variable (S : C → Prop) [DecidablePred S]

/-- The weight of a sequence of parameters on a sequence of composable morphisms, with respect
to a set `S` of objects: the product of the parameters of the morphisms whose target lies in
`S`. The parameter of the morphism number `i`, counted from `0`, is the term of index `i`. -/
def weight {x : C} : ∀ {y : C}, Quiver.Path x y → (ℕ → unitInterval) → unitInterval
  | _, .nil, _ => 1
  | z, .cons p _, t => if S z then weight p t * t p.length else weight p t

/-- The weight of the empty sequence of morphisms is `1`. -/
theorem weight_nil (x : C) (t : ℕ → unitInterval) :
    weight S (Quiver.Path.nil : Quiver.Path x x) t = 1 :=
  rfl

/-- Adding a morphism whose target lies in `S` multiplies the weight by the parameter of that
morphism. -/
theorem weight_cons_of_pos {x y z : C} (p : Quiver.Path x y) (e : y ⟶ z) (t : ℕ → unitInterval)
    (hz : S z) : weight S (p.cons e) t = weight S p t * t p.length :=
  if_pos hz

/-- Adding a morphism whose target does not lie in `S` leaves the weight unchanged. -/
theorem weight_cons_of_neg {x y z : C} (p : Quiver.Path x y) (e : y ⟶ z) (t : ℕ → unitInterval)
    (hz : ¬ S z) : weight S (p.cons e) t = weight S p t :=
  if_neg hz

/-- The weight of one morphism with target in `S` is its parameter. -/
theorem weight_toPath_of_pos {x y : C} (f : x ⟶ y) (t : ℕ → unitInterval) (hy : S y) :
    weight S f.toPath t = t 0 :=
  (weight_cons_of_pos S Quiver.Path.nil f t hy).trans (one_mul _)

/-- The weight of one morphism with target outside `S` is `1`. -/
theorem weight_toPath_of_neg {x y : C} (f : x ⟶ y) (t : ℕ → unitInterval) (hy : ¬ S y) :
    weight S f.toPath t = 1 :=
  weight_cons_of_neg S Quiver.Path.nil f t hy

/-- The weight depends only on the parameters of the sequence. -/
theorem weight_congr {x y : C} (p : Quiver.Path x y) {t t' : ℕ → unitInterval}
    (h : ∀ j, j < p.length → t j = t' j) : weight S p t = weight S p t' := by
  induction p with
  | nil => rfl
  | @cons y z p e ih =>
    have h₁ : weight S p t = weight S p t' :=
      ih fun j hj => h j (by rw [Quiver.Path.length_cons]; omega)
    have h₂ : t p.length = t' p.length := h _ (by rw [Quiver.Path.length_cons]; omega)
    by_cases hz : S z
    · rw [weight_cons_of_pos S p e t hz, weight_cons_of_pos S p e t' hz, h₁, h₂]
    · rw [weight_cons_of_neg S p e t hz, weight_cons_of_neg S p e t' hz, h₁]

/-- The weight of a concatenation is the product of the weights. -/
theorem weight_comp {x y z : C} (p : Quiver.Path x y) (q : Quiver.Path y z)
    (t : ℕ → unitInterval) :
    weight S (p.comp q) t = weight S p t * weight S q fun j => t (p.length + j) := by
  induction q with
  | nil => exact (mul_one _).symm
  | @cons y' z' q e ih =>
    by_cases hz : S z'
    · rw [Quiver.Path.comp_cons, weight_cons_of_pos S _ e t hz, weight_cons_of_pos S q e _ hz, ih,
        Quiver.Path.length_comp, mul_assoc]
    · rw [Quiver.Path.comp_cons, weight_cons_of_neg S _ e t hz, weight_cons_of_neg S q e _ hz, ih]

/-- If no morphism leads out of `S`, a sequence that ends outside `S` has weight `1`. -/
theorem weight_eq_one_of_not (hS : ∀ {x y : C}, (x ⟶ y) → S x → S y) {x y : C}
    (p : Quiver.Path x y) (hy : ¬ S y) (t : ℕ → unitInterval) : weight S p t = 1 := by
  induction p with
  | nil => rfl
  | @cons y z p e ih => rw [weight_cons_of_neg S p e t hy, ih fun h => hy (hS e h)]

/-- Where the parameter of a morphism into `S` is `0`, the weight is `0`. -/
theorem weight_eq_zero {w x y z : C} (p : Quiver.Path w x) (f : x ⟶ y) (q : Quiver.Path y z)
    (t : ℕ → unitInterval) (hy : S y) (ht : t p.length = 0) :
    weight S ((p.cons f).comp q) t = 0 := by
  rw [weight_comp, weight_cons_of_pos S p f t hy, ht, mul_zero, zero_mul]

/-- Removing an identity in first place, at an object outside `S`, does not change the
weight. -/
theorem weight_id_first {x y : C} (hx : ¬ S x) (q : Quiver.Path x y) (t : ℕ → unitInterval) :
    weight S ((𝟙 x : x ⟶ x).toPath.comp q) t = weight S q (skip 0 t) := by
  rw [weight_comp, weight_toPath_of_neg S _ t hx, one_mul]
  exact weight_congr S q fun j _ => by
    rw [skip_of_le t (Nat.zero_le j)]
    exact congrArg t (Nat.add_comm _ _)

/-- Removing an identity after a morphism does not change the weight, when the two parameters
next to it are multiplied. -/
theorem weight_id_later {w x y z : C} (p : Quiver.Path w x) (f : x ⟶ y) (q : Quiver.Path y z)
    (t : ℕ → unitInterval) :
    weight S ((p.cons f).comp ((𝟙 y : y ⟶ y).toPath.comp q)) t =
      weight S ((p.cons f).comp q) (merge p.length t) := by
  have h₁ : weight S p (merge p.length t) = weight S p t :=
    weight_congr S p fun j hj => merge_of_lt t hj
  have h₂ : (weight S q fun j => merge p.length t ((p.cons f).length + j)) =
      weight S q fun j => t ((p.cons f).length + (1 + j)) :=
    weight_congr S q fun j _ => by
      rw [Quiver.Path.length_cons, merge_of_gt t (by omega)]
      exact congrArg t (by omega)
  have h₃ : (weight S q fun j => t ((p.cons f).length + ((𝟙 y : y ⟶ y).toPath.length + j))) =
      weight S q fun j => t ((p.cons f).length + (1 + j)) :=
    rfl
  rw [weight_comp, weight_comp, weight_comp, h₂, h₃]
  by_cases hy : S y
  · rw [weight_cons_of_pos S p f t hy, weight_cons_of_pos S p f _ hy, h₁, merge_self,
      weight_toPath_of_pos S _ _ hy, Nat.add_zero, Quiver.Path.length_cons, mul_assoc, mul_assoc,
      mul_assoc]
  · rw [weight_cons_of_neg S p f t hy, weight_cons_of_neg S p f _ hy, h₁,
      weight_toPath_of_neg S _ _ hy, one_mul]

/-- Composing a morphism whose parameter is `1` with the next one does not change the
weight. -/
theorem weight_one {w x y z z' : C} (p : Quiver.Path w x) (f : x ⟶ y) (g : y ⟶ z)
    (q : Quiver.Path z z') (t : ℕ → unitInterval) (ht : t p.length = 1) :
    weight S ((p.cons f).comp (g.toPath.comp q)) t =
      weight S ((p.cons (f ≫ g)).comp q) (skip p.length t) := by
  have h₁ : weight S p (skip p.length t) = weight S p t :=
    weight_congr S p fun j hj => skip_of_lt t hj
  have h₂ : (weight S q fun j => skip p.length t ((p.cons (f ≫ g)).length + j)) =
      weight S q fun j => t ((p.cons f).length + (1 + j)) :=
    weight_congr S q fun j _ => by
      rw [Quiver.Path.length_cons, skip_of_le t (by omega)]
      exact congrArg t (by rw [Quiver.Path.length_cons]; omega)
  have h₃ : weight S (p.cons f) t = weight S p t := by
    by_cases hy : S y
    · rw [weight_cons_of_pos S p f t hy, ht, mul_one]
    · exact weight_cons_of_neg S p f t hy
  have h₄ : (weight S q fun j => t ((p.cons f).length + (g.toPath.length + j))) =
      weight S q fun j => t ((p.cons f).length + (1 + j)) :=
    rfl
  rw [weight_comp, weight_comp, weight_comp, h₂, h₃, h₄]
  by_cases hz : S z
  · rw [weight_cons_of_pos S p (f ≫ g) _ hz, h₁, skip_of_le t (le_refl _),
      weight_toPath_of_pos S _ _ hz, Nat.add_zero, Quiver.Path.length_cons, mul_assoc]
  · rw [weight_cons_of_neg S p (f ≫ g) _ hz, h₁, weight_toPath_of_neg S _ _ hz, one_mul]

/-- Removing a last morphism whose parameter is `1` does not change the weight. -/
theorem weight_one_last {x y z : C} (p : Quiver.Path x y) (f : y ⟶ z) (t : ℕ → unitInterval)
    (ht : t p.length = 1) : weight S (p.cons f) t = weight S p t := by
  by_cases hz : S z
  · rw [weight_cons_of_pos S p f t hz, ht, mul_one]
  · exact weight_cons_of_neg S p f t hz

/-- The weight is continuous in the parameters. -/
theorem continuous_weight {x y : C} (p : Quiver.Path x y) :
    Continuous fun t : ℕ → unitInterval => weight S p t := by
  induction p with
  | nil => exact continuous_const
  | @cons y z p e ih =>
    by_cases hz : S z
    · simp only [weight_cons_of_pos S p e _ hz]
      exact ih.mul (continuous_apply _)
    · simp only [weight_cons_of_neg S p e _ hz]
      exact ih

end Weight

namespace Hocolim

variable {X : C → Type w} [∀ c, TopologicalSpace (X c)] {pt : ∀ c, X c}
  (F : HomotopyCoherentDiagram X pt)

/-- Every point of the homotopy colimit other than the base point lies in the piece of a
sequence of non-identity morphisms (Lawson, Lipshitz, Sarkar, *Khovanov homotopy type,
Burnside category, and products*, Observation 4.12). -/
theorem exists_noIdentity (z : (Hocolim F).right) :
    z = (Hocolim F).pt ∨ ∃ (x y : C) (p : Quiver.Path x y) (t : Fin p.length → unitInterval)
      (a : X x), Burnside.NoIdentity p ∧ z = mk F p t a := by
  induction z using induction_on F with
  | base => exact Or.inl rfl
  | @mk x y p t a =>
  refine Or.inr ?_
  suffices key : ∀ (n : ℕ) {x y : C} (p : Quiver.Path x y) (t : Fin p.length → unitInterval)
      (a : X x), p.length = n → ∃ (x' y' : C) (p' : Quiver.Path x' y')
        (t' : Fin p'.length → unitInterval) (a' : X x'),
        Burnside.NoIdentity p' ∧ mk F p t a = mk F p' t' a' from
    key _ p t a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y p t a hn
    by_cases hp : Burnside.NoIdentity p
    · exact ⟨x, y, p, t, a, hp, rfl⟩
    · obtain ⟨w, p₁, q₁, rfl⟩ := exists_eq_comp_id_comp p hp
      obtain ⟨t', rfl⟩ := exists_eq_restrict t
      have hlen : (p₁.comp ((𝟙 w : w ⟶ w).toPath.comp q₁)).length =
          p₁.length + (1 + q₁.length) := by
        rw [Quiver.Path.length_comp, Quiver.Path.length_comp]
        rfl
      cases p₁ with
      | nil =>
        rw [Quiver.Path.nil_comp, mk_id_first]
        exact ih q₁.length (by rw [← hn, hlen]; omega) q₁ _ a rfl
      | cons p₀ f =>
        rw [mk_id_later]
        refine ih ((p₀.cons f).comp q₁).length ?_ _ _ a rfl
        rw [← hn, hlen, Quiver.Path.length_comp]
        omega

end Hocolim

end HomotopyCoherentDiagram
