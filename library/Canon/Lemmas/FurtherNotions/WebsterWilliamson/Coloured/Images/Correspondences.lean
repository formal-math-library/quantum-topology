import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedOver
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Site

/-!
# Maps of direct images that correspondences give

Let `Q` and `Q'` be smooth quotient stacks over `S` with two open parts each, and let `K` have maps
to both of them. Let the powers of a Chern class of `K` be a basis for the map to `Q'`, up to some
exponent. Then the direct image of `Q` has a map to the direct image of `Q'`: the coefficient of the
inverse image at the last power. These maps commute, if both ways to compose two correspondences
come from the same quotient stack.

## Main definitions

* `FurtherNotions.WebsterWilliamson.Correspondence Q Q'`: the correspondences.
* `FurtherNotions.WebsterWilliamson.ClosedOver.Hom.IsSplit c f χ n`: the powers up to the exponent `n`
  are a basis.
* `FurtherNotions.WebsterWilliamson.Correspondence.arrow hK h`: the map.
* `FurtherNotions.WebsterWilliamson.Correspondence.Square`: two correspondences in both orders.

## Main results

* `FurtherNotions.WebsterWilliamson.Correspondence.arrow_comp_arrow`: the maps commute.
-/

open CategoryTheory DerivedCategory Functor Limits WebsterWilliamson QuotientStack

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

section Objects

variable {k : Type} [CommRing k] {S : QuotientStack k}

/-- The composite of two maps over `S`. -/
def ClosedOver.Hom.comp {P Q V : ClosedOver S} (g : Q.Hom V) (f : P.Hom Q) : P.Hom V where
  toMap := g.toMap.comp f.toMap
  isSmooth := g.isSmooth.comp f.isSmooth
  comp_toMap := by
    rw [← f.comp_toMap, ← g.comp_toMap]
    rfl
  mem_support A _ _ x hx := g.mem_support A _ (f.mem_support A x hx)
  mem_closed A _ _ x hx := f.mem_closed A x (g.mem_closed A _ hx)

section Pullback

variable {Q : ClosedOver S} {T : QuotientStack k} {f : T.Map Q.source} (hf : f.IsSmooth)

variable (Q) in
/-- A smooth quotient stack over another one, with the inverse images of the two open parts. -/
def ClosedOver.pullback : ClosedOver S where
  source := T
  map := Q.map.comp f
  isSmooth := Q.isSmooth ∘ hf
  support := openPreimage f Q.support
  closed := openPreimage f Q.closed

variable (Q) in
/-- The map from a smooth quotient stack with the inverse images of the two open parts. -/
def ClosedOver.fromPullback : (Q.pullback hf).Hom Q where
  toMap := f
  isSmooth := hf
  comp_toMap := rfl
  mem_support _ _ _ _ := id
  mem_closed _ _ _ _ := id

/-- The other maps from a smooth quotient stack with the inverse images of two open parts. -/
def ClosedOver.homOfPullback {Q' : ClosedOver S} {g : T.Map Q'.source} (hg : g.IsSmooth)
    (h : Q'.map.comp g = Q.map.comp f)
    (hs : ∀ (A : Type) [CommRing A] [Algebra k A] (x : T.Points A),
      f.onPoints x ∈ Q.support.1 A → g.onPoints x ∈ Q'.support.1 A)
    (hc : ∀ (A : Type) [CommRing A] [Algebra k A] (x : T.Points A),
      g.onPoints x ∈ Q'.closed.1 A → f.onPoints x ∈ Q.closed.1 A) : (Q.pullback hf).Hom Q' where
  toMap := g
  isSmooth := hg
  comp_toMap := h
  mem_support := hs
  mem_closed := hc

/-- The maps to a smooth quotient stack with the inverse images of two open parts. -/
def ClosedOver.Hom.toPullback {P : ClosedOver S} (e : P.Hom Q) {g : P.source.Map T}
    (hg : g.IsSmooth) (h : f.comp g = e.toMap) : P.Hom (Q.pullback hf) where
  toMap := g
  isSmooth := hg
  comp_toMap := (congrArg Q.map.comp h).trans e.comp_toMap
  mem_support A _ _ x hx := by
    have := e.mem_support A x hx
    rwa [← h] at this
  mem_closed A _ _ x hx := e.mem_closed A x (by rwa [← h])

end Pullback

/-- A correspondence of smooth quotient stacks over `S`, with a character. -/
structure Correspondence (Q Q' : ClosedOver S) where
  /-- The quotient stack with maps to both. -/
  middle : ClosedOver S
  /-- The map to the first one. -/
  left : middle.Hom Q
  /-- The map to the second one. -/
  right : middle.Hom Q'
  /-- The character. -/
  character : Character middle.source

variable {Q Q₁ Q₂ Q' : ClosedOver S}

/-- Two steps in both orders, with a quotient stack over both composites: the second way begins with
the step that ends the first one, so `K₂` has the character of `K₁'`, and `K₂'` that of `K₁`. -/
structure Correspondence.Square (K₁ : Correspondence Q Q₁) (K₁' : Correspondence Q₁ Q')
    (K₂ : Correspondence Q Q₂) (K₂' : Correspondence Q₂ Q') where
  /-- The quotient stack with maps to all others. -/
  total : ClosedOver S
  /-- The map to the first correspondence of the first way. -/
  first₁ : total.Hom K₁.middle
  /-- The map to the second correspondence of the first way. -/
  second₁ : total.Hom K₁'.middle
  /-- The map to the first correspondence of the second way. -/
  first₂ : total.Hom K₂.middle
  /-- The map to the second correspondence of the second way. -/
  second₂ : total.Hom K₂'.middle
  left_eq : K₂.left.toMap.comp first₂.toMap = K₁.left.toMap.comp first₁.toMap
  middle_eq₁ : K₁'.left.toMap.comp second₁.toMap = K₁.right.toMap.comp first₁.toMap
  middle_eq₂ : K₂'.left.toMap.comp second₂.toMap = K₂.right.toMap.comp first₂.toMap
  right_eq : K₂'.right.toMap.comp second₂.toMap = K₁'.right.toMap.comp second₁.toMap
  character_eq : K₂'.character.pullback second₂.toMap = K₁.character.pullback first₁.toMap
  character_eq' : K₂.character.pullback first₂.toMap = K₁'.character.pullback second₁.toMap

end Objects

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k}
  {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime]
  [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ)

/-- The powers of a Chern class up to the exponent `n` are a basis of the maps to a direct image. -/
def ClosedOver.Hom.IsSplit {P Q : ClosedOver S} (f : P.Hom Q) (χ : Character P.source) (n : ℕ) :
    Prop :=
  ∀ (b : ℤ) (t : Fin (n + 1) → ℤ) (ht : ∀ i, t i + (i : ℕ) = b),
    IsImageBasis (𝟭 (Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])))) fun i ↦
      f.pull F ℓ (t i) ≫ mulPow c χ (ht i)

namespace Correspondence

open ClosedOver

variable {c} {b b' : ℤ}

section Arrow

variable {Q Q' : ClosedOver S} {K : Correspondence Q Q'} {n : ℕ}
  (hK : K.right.IsSplit c K.character n)

/-- The coefficient of the inverse image at the largest power of the Chern class. -/
def arrow (h : b' + n = b) : Q.image F ℓ b ⟶ Q'.image F ℓ b' :=
  (hK b (fun i : Fin (n + 1) ↦ b - (i : ℕ)) fun i ↦ sub_add_cancel b _).coefficient
    (K.left.pull F ℓ b) (Fin.last _) ≫ eqToHom (congrArg (Q'.image F ℓ) (by simp [← h]))

/-- The map is the last coefficient, for every choice of the twists. -/
theorem arrow_eq {t : Fin (n + 1) → ℤ} (ht : ∀ i, t i + (i : ℕ) = b) :
    arrow hK (ht (Fin.last _)) = (hK b t ht).coefficient (K.left.pull F ℓ b) (Fin.last _) := by
  obtain rfl : t = fun i : Fin (n + 1) ↦ b - ((i : ℕ) : ℤ) := funext fun i ↦ by have := ht i; lia
  exact Category.comp_id _

end Arrow

section Square

variable {Q Q₁ Q' T : ClosedOver S} {K : Correspondence Q Q₁} {K' : Correspondence Q₁ Q'}
  {f : T.Hom K.middle} {f' : T.Hom K'.middle} {e : T.Hom Q₁} {r : T.Hom Q'}
  (he : K.right.toMap.comp f.toMap = e.toMap) (he' : K'.left.toMap.comp f'.toMap = e.toMap)
  (hr : K'.right.toMap.comp f'.toMap = r.toMap) {χ χ' : Character T.source}
  (hχ : K.character.pullback f.toMap = χ) (hχ' : K'.character.pullback f'.toMap = χ')
  {b₁ b₂ : ℤ} {i j : ℕ} (h : b₁ + i = b) (h' : b₂ + j = b₁)

include hr hχ' in
/-- The product of the bases for two correspondences. -/
theorem pull_comp_mulPow_comp :
    (K'.right.pull F ℓ b₂ ≫ mulPow c K'.character h') ≫ f'.pull F ℓ b₁ ≫ mulPow c χ h =
      r.pull F ℓ b₂ ≫ mulPow c χ' h' ≫ mulPow c χ h := by
  rw [Category.assoc, ← Category.assoc (mulPow c _ h'), f'.mulPow_comp_pull c hχ' h',
    Category.assoc, ← Category.assoc, ClosedOver.Hom.pull_comp_pull _ _ _ hr]

include he he' hχ in
/-- The inverse image of the basis for a correspondence. -/
theorem pull_comp_mulPow_comp_pull :
    (K.right.pull F ℓ b₁ ≫ mulPow c K.character h) ≫ f.pull F ℓ b =
      K'.left.pull F ℓ b₁ ≫ f'.pull F ℓ b₁ ≫ mulPow c χ h := by
  rw [Category.assoc, f.mulPow_comp_pull c hχ, ← Category.assoc, ← Category.assoc,
    ClosedOver.Hom.pull_comp_pull _ _ _ he, ClosedOver.Hom.pull_comp_pull _ _ _ he']

end Square

section Commute

variable [IsAlgClosed F] {Q Q₁ Q₂ Q' : ClosedOver S} {K₁ : Correspondence Q Q₁}
  {K₁' : Correspondence Q₁ Q'} {K₂ : Correspondence Q Q₂} {K₂' : Correspondence Q₂ Q'}
  (D : Square K₁ K₁' K₂ K₂') {n n' : ℕ} (h₁ : K₁.right.IsSplit c K₁.character n)
  (h₁' : K₁'.right.IsSplit c K₁'.character n') (h₂ : K₂.right.IsSplit c K₂.character n')
  (h₂' : K₂'.right.IsSplit c K₂'.character n)
  (hD : D.second₁.IsSplit c (K₁.character.pullback D.first₁.toMap) n)

include hD in
/-- The maps that correspondences give commute. -/
theorem arrow_comp_arrow {b₁ b₂ : ℤ} (e₁ : b₁ + n = b) (e₁' : b' + n' = b₁) (e₂ : b₂ + n' = b)
    (e₂' : b' + n = b₂) : arrow h₁ e₁ ≫ arrow h₁' e₁' = arrow h₂ e₂ ≫ arrow h₂' e₂' := by
  let s (i : Fin (n + 1)) : ℤ := b - (i : ℕ)
  let s' (j : Fin (n' + 1)) : ℤ := b - (j : ℕ)
  let t (i : Fin (n + 1)) (j : Fin (n' + 1)) : ℤ := b - (i : ℕ) - (j : ℕ)
  have hs (i) : s i + (i : ℕ) = b := by lia
  have hs' (j) : s' j + (j : ℕ) = b := by lia
  have ht (i j) : t i j + (j : ℕ) = s i := by lia
  have ht' (j i) : t i j + (i : ℕ) = s' j := by lia
  obtain rfl : b₁ = s (Fin.last n) := eq_sub_of_add_eq e₁
  obtain rfl : b₂ = s' (Fin.last n') := eq_sub_of_add_eq e₂
  obtain rfl : b' = t (Fin.last n) (Fin.last n') := eq_sub_of_add_eq e₁'
  refine (congrArg₂ (· ≫ ·) (arrow_eq h₁ hs) (arrow_eq h₁' (ht _))).trans (Eq.trans ?_
    (congrArg₂ (· ≫ ·) (arrow_eq h₂ hs') (arrow_eq h₂' (ht' _))).symm)
  exact IsImageBasis.coefficients_comp ((h₁ b s hs).sum_coefficient _)
    (fun i ↦ (h₁' (s i) (t i) (ht i)).sum_coefficient _)
    (fun i ↦ pull_comp_mulPow_comp_pull (e := K₁.right.comp D.first₁) rfl D.middle_eq₁ rfl (hs i))
    (hD b s hs) (fun i ↦ h₁' (s i) (t i) (ht i))
    ((h₂ b s' hs').sum_coefficient _)
    (fun j ↦ (h₂' (s' j) (fun i ↦ t i j) (ht' j)).sum_coefficient _)
    (fun j ↦ pull_comp_mulPow_comp_pull (e := K₂.right.comp D.first₂) rfl D.middle_eq₂
      D.character_eq' (hs' j))
    ((ClosedOver.Hom.pull_comp_pull _ _ (K₁.left.comp D.first₁) rfl b).trans
      (ClosedOver.Hom.pull_comp_pull _ _ _ D.left_eq b).symm)
    (fun i j ↦ (pull_comp_mulPow_comp (r := K₁'.right.comp D.second₁) rfl rfl (hs i) (ht i j)).trans
      ((congrArg (_ ≫ ·) (mulPow_comp_mulPow ..)).trans
        (pull_comp_mulPow_comp D.right_eq D.character_eq (hs' j) (ht' j i)).symm)) _ _

end Commute

end Correspondence

end FurtherNotions.WebsterWilliamson
