/-
The values at the vertices under renumbering.
-/
import Canon.Lemmas.FurtherTheory.ShadowFrames.Symmetries

/-!
# Renumbering the nodes of the tetrahedral graph

Relisting does not depend on the names of the points and commutes with moving a vector to equal
legs.  So the pairing of two opposite germs is unchanged when both are relisted by mirrored
permutations, and the tetrahedral graph, each of whose legs is named by its two nodes, has the
same value for all twenty-four numberings of its nodes.

## Main definitions

* `FurtherTheory.ShadowFrames.quadForm`: the 6j-symbol for legs named by their two nodes.

## Main results

* `FurtherTheory.ShadowFrames.multiplicityPairing_renumber`
* `FurtherTheory.ShadowFrames.quadForm_renumber`
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow

noncomputable section

namespace FurtherTheory.ShadowFrames

open Geometry Geometry.SimplicialComplex

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] {k : Type w} [Field k] [Linear k C]
  {ι : Type*} {V : ι → C} {r : ι → k} {E : Type*}

/-- Relisting does not see the names of the points. -/
theorem relist_map [DecidableEq E] {α : Type*} [DecidableEq α] {φ : α → E}
    (hφ : Function.Injective φ) (leg : E → ι × Bool) (p q : Fin 3 → α)
    (f : multiplicitySpace V (leg (φ (p 0))) (leg (φ (p 1))) (leg (φ (p 2)))) :
    relist k V r leg (φ ∘ p) (φ ∘ q) f = relist k V r (leg ∘ φ) p q f := by
  simp only [relist, Function.comp_apply, funext_iff, Fin.forall_fin_succ, IsEmpty.forall_iff,
    and_true, Matrix.cons_val_zero, Matrix.cons_val_succ, hφ.eq_iff]

omit [Preadditive C] [Linear k C] in
/-- The transposition of the first two legs commutes with moving to equal legs. -/
theorem swapFirst_recast [Preadditive C] [Linear k C] {x y z x' y' z' : ι × Bool} (hx : x = x')
    (hy : y = y') (hz : z = z') (f : multiplicitySpace V x y z) :
    swapFirst k V r (recast V f : multiplicitySpace V x' y' z') =
      recast V (swapFirst k V r f) := by
  subst hx hy hz
  simp [recast_self]

omit [Preadditive C] [Linear k C] in
/-- The transposition of the last two legs commutes with moving to equal legs. -/
theorem swapLast_recast [Preadditive C] [Linear k C] {x y z x' y' z' : ι × Bool} (hx : x = x')
    (hy : y = y') (hz : z = z') (f : multiplicitySpace V x y z) :
    swapLast k V r (recast V f : multiplicitySpace V x' y' z') = recast V (swapLast k V r f) := by
  subst hx hy hz
  simp [recast_self]

omit [BraidedCategory C] in
/-- Moving twice is moving once. -/
theorem recast_recast {x y z x' y' z' x'' y'' z'' : ι × Bool} (hx : x = x') (hy : y = y')
    (hz : z = z') (f : multiplicitySpace V x y z) :
    (recast V (recast V f : multiplicitySpace V x' y' z') : multiplicitySpace V x'' y'' z'') =
      recast V f := by
  subst hx hy hz
  simp [recast_self]

/-- Relisting along two assignments of legs that agree on the points. -/
theorem relist_recast [DecidableEq E] {leg leg' : E → ι × Bool} {p q : Fin 3 → E}
    (hl : ∀ i, leg (p i) = leg' (p i)) (hp : Function.Injective p) (hq : Function.Injective q)
    (hpq : ∀ i, q i ∈ Set.range p)
    (f : multiplicitySpace V (leg (p 0)) (leg (p 1)) (leg (p 2))) :
    relist k V r leg' p q (recast V f) = recast V (relist k V r leg p q f) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl := listing_cases hq hpq <;>
    simp [relist, recast_self, hl, hp.eq_iff, swapFirst_recast, swapLast_recast,
      funext_iff, Fin.forall_fin_succ]

section Values

variable [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : IsRibbon θ) (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr : ∀ i, r i ≠ 0)
  [DecidableEq E]

include hθ h hr

/-- Two opposite germs relisted by mirrored permutations keep their pairing. -/
theorem multiplicityPairing_renumber {l l' : E → ι × Bool} {p p' q q' : Fin 3 → E}
    {π : Fin 3 → Fin 3} (hp : Function.Injective p) (hq : Function.Injective q)
    (hπ : Function.Injective π) (hp' : p' = p ∘ π) (hq' : q' = q ∘ Fin.rev ∘ π ∘ Fin.rev)
    (hl : ∀ i, l' (q i.rev) = negLeg (l (p i)))
    (f : multiplicitySpace V (l (p 0)) (l (p 1)) (l (p 2)))
    (g : multiplicitySpace V (l' (q 0)) (l' (q 1)) (l' (q 2))) :
    multiplicityPairing k θ V (relist k V r l p p' f) (recast V (relist k V r l' q q' g)) =
      multiplicityPairing k θ V f (recast V g) := by
  subst hp' hq'
  have e : ∀ i, (fun x => negLeg (l (p x))) i = l' (q i.rev) := fun i => (hl i).symm
  have hh := multiplicityPairing_relist hθ h hr (l ∘ p) (p := id) (q := π)
    Function.injective_id hπ (fun i => ⟨π i, rfl⟩) f (recast V g)
  refine Eq.trans ?_ hh
  congr 1
  · exact relist_map hp l id π f
  · rw [show relist k V r l' q (q ∘ Fin.rev ∘ π ∘ Fin.rev) g = _ from
      relist_map (k := k) (V := V) (r := r) hq l' id (Fin.rev ∘ π ∘ Fin.rev) g]
    obtain rfl | rfl | rfl | rfl | rfl | rfl :=
        listing_cases (p := (id : Fin 3 → Fin 3)) hπ (fun i => ⟨π i, rfl⟩) <;>
      simp [relist, funext_iff, Fin.forall_fin_succ, recast_self, swapFirst_recast,
        swapLast_recast, ← hl]

omit h hr [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The pairing read from the other germ. -/
theorem multiplicityPairing_recast_symm {a b c x y z : ι × Bool} (ha : a = negLeg z)
    (hb : b = negLeg y) (hc : c = negLeg x) (f : multiplicitySpace V x y z)
    (g : multiplicitySpace V a b c) :
    multiplicityPairing k θ V g (recast V f) = multiplicityPairing k θ V f (recast V g) := by
  subst ha hb hc
  rw [multiplicityPairing_symm hθ.1, recast_self]

end Values

/-- The value of the tetrahedral graph whose leg from the node `p` to the node `q` is `L p q`. -/
def quadForm (θ : 𝟭 C ≅ 𝟭 C) (L : Fin 4 → Fin 4 → ι × Bool)
    (v : ∀ p, multiplicitySpace V (L p (planarTarget p 0)) (L p (planarTarget p 1))
      (L p (planarTarget p 2))) : k :=
  normalisedSixJ k θ V (a := L 0 2) (b := L 0 3) (c := L 0 1) (d := L 1 3) (e := L 1 2)
    (f := L 2 3) (v 0) (recast V (v 1)) (recast V (v 2)) (recast V (v 3))

/-- The vectors of the graph renumbered by `σ`. -/
def renumber (r : ι → k) (L : Fin 4 → Fin 4 → ι × Bool) (σ : Fin 4 → Fin 4)
    (v : ∀ p, multiplicitySpace V (L p (planarTarget p 0)) (L p (planarTarget p 1))
      (L p (planarTarget p 2))) (p : Fin 4) :
    multiplicitySpace V (L (σ p) (σ (planarTarget p 0))) (L (σ p) (σ (planarTarget p 1)))
      (L (σ p) (σ (planarTarget p 2))) :=
  relist k V r (L (σ p)) (planarTarget (σ p)) (σ ∘ planarTarget p) (v (σ p))

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : IsRibbon θ) (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr : ∀ i, r i ≠ 0)

include hθ h hr

omit [IsFusion k C] in
/-- The outer nodes moved on by one, for legs given up to equality. -/
theorem normalisedSixJ_rotate' {a b c d e f a' b' c' d' e' f' : ι × Bool} (ha : a' = negLeg c)
    (hb : b' = d) (hc : c' = e) (hd : d' = f) (he : e' = negLeg a) (hf : f' = b)
    (f₀ : multiplicitySpace V a b c) (f₁ : multiplicitySpace V (negLeg c) d e)
    (f₂ : multiplicitySpace V (negLeg e) f (negLeg a))
    (f₃ : multiplicitySpace V (negLeg f) (negLeg d) (negLeg b)) :
    normalisedSixJ k θ V (a := a') (b := b') (c := c') (d := d') (e := e') (f := f')
        (recast V f₁) (recast V f₂) (recast V f₀)
        (recast V (swapFirst k V r (swapLast k V r f₃))) =
      normalisedSixJ k θ V f₀ f₁ f₂ f₃ := by
  subst ha hb hc hd he hf
  simp only [recast_self]
  exact normalisedSixJ_rotate hθ h hr f₀ f₁ f₂ f₃

/-- The last two nodes exchanged, for legs given up to equality. -/
theorem normalisedSixJ_mirror' {a b c d e f a' b' c' d' e' f' : ι × Bool} (ha : a' = b)
    (hb : b' = a) (hc : c' = c) (hd : d' = e) (he : e' = d) (hf : f' = negLeg f)
    (f₀ : multiplicitySpace V a b c) (f₁ : multiplicitySpace V (negLeg c) d e)
    (f₂ : multiplicitySpace V (negLeg e) f (negLeg a))
    (f₃ : multiplicitySpace V (negLeg f) (negLeg d) (negLeg b)) :
    normalisedSixJ k θ V (a := a') (b := b') (c := c') (d := d') (e := e') (f := f')
        (recast V (swapFirst k V r f₀)) (recast V (swapLast k V r f₁))
        (recast V (swapFirst k V r f₃)) (recast V (swapFirst k V r f₂)) =
      normalisedSixJ k θ V f₀ f₁ f₂ f₃ := by
  subst ha hb hc hd he hf
  simp only [recast_self]
  exact normalisedSixJ_mirror hθ h hr f₀ f₁ f₂ f₃

/-- The outer nodes moved on, or the last two exchanged. -/
private def gen : Bool → Fin 4 → Fin 4
  | false => ![1, 2, 0, 3]
  | true => ![0, 1, 3, 2]

omit hθ h hr in
/-- The numbering given by a word in the two generators. -/
private def wordMap : List Bool → Fin 4 → Fin 4
  | [] => id
  | b :: w => wordMap w ∘ gen b

omit hθ h hr in
private theorem wordMap_injective : ∀ w, Function.Injective (wordMap w)
  | [] => Function.injective_id
  | b :: w => (wordMap_injective w).comp (by cases b <;> decide)

omit hθ h hr in
/-- Words for all numberings. -/
private def words : List (List Bool) := [
    [],
    [false],
    [true],
    [false, false],
    [true, false],
    [false, true],
    [true, false, false],
    [false, true, false],
    [false, false, true],
    [true, false, true],
    [false, true, false, false],
    [false, false, true, false],
    [true, false, true, false],
    [true, false, false, true],
    [false, true, false, true],
    [false, false, true, false, false],
    [true, false, true, false, false],
    [true, false, false, true, false],
    [false, true, false, false, true],
    [false, false, true, false, true],
    [false, true, false, false, true, false],
    [true, false, true, false, false, true],
    [true, false, false, true, false, true],
    [true, false, true, false, false, true, false]]

omit hθ h hr in
private theorem exists_word (σ : Fin 4 → Fin 4) (hσ : Function.Injective σ) :
    ∃ w, wordMap w = σ := by
  have key : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∃ w ∈ words, wordMap w 0 = a ∧ wordMap w 1 = b ∧ wordMap w 2 = c ∧ wordMap w 3 = d := by
    decide
  obtain ⟨w, -, h⟩ := key (σ 0) (σ 1) (σ 2) (σ 3) (hσ.ne (by decide)) (hσ.ne (by decide))
    (hσ.ne (by decide)) (hσ.ne (by decide)) (hσ.ne (by decide)) (hσ.ne (by decide))
  exact ⟨w, funext fun i => by fin_cases i <;> simp [h]⟩

private theorem quadForm_gen (b : Bool) (L : Fin 4 → Fin 4 → ι × Bool)
    (hL : ∀ p q, p ≠ q → L q p = negLeg (L p q))
    (v : ∀ p, multiplicitySpace V (L p (planarTarget p 0)) (L p (planarTarget p 1))
      (L p (planarTarget p 2))) :
    quadForm θ (fun p q => L (gen b p) (gen b q)) (renumber r L (gen b) v) =
      quadForm (k := k) θ L v := by
  have e := fun p q (hpq : p ≠ q) => hL p q hpq
  have e01 := e 0 1 (by decide)
  have e02 := e 0 2 (by decide)
  have e03 := e 0 3 (by decide)
  have e12 := e 1 2 (by decide)
  have e13 := e 1 3 (by decide)
  have e23 := e 2 3 (by decide)
  cases b
  · refine Eq.trans ?_ (normalisedSixJ_rotate' hθ h hr (a' := L 1 0) (b' := L 1 3) (c' := L 1 2)
      (d' := L 2 3) (e' := L 2 0) (f' := L 0 3) (e 0 1 (by decide)) rfl rfl rfl (e 0 2 (by decide))
      rfl _ _ _ _)
    simp [quadForm, renumber, gen, relist, planarTarget, funext_iff, Fin.forall_fin_succ,
      recast_self, -Matrix.cons_val]
    congr 1 <;> repeat first
      | erw [recast_recast] | erw [swapFirst_recast] | erw [swapLast_recast]
      | exact e01 | exact e02 | exact e03 | exact e12 | exact e13 | exact e23 | rfl
  · refine Eq.trans ?_ (normalisedSixJ_mirror' hθ h hr (a' := L 0 3) (b' := L 0 2) (c' := L 0 1)
      (d' := L 1 2) (e' := L 1 3) (f' := L 3 2) rfl rfl rfl rfl rfl (e 2 3 (by decide))
      _ _ _ _)
    simp [quadForm, renumber, gen, relist, planarTarget, funext_iff, Fin.forall_fin_succ,
      recast_self, -Matrix.cons_val]
    congr 1 <;> repeat first
      | erw [recast_recast] | erw [swapFirst_recast] | erw [swapLast_recast]
      | exact e01 | exact e02 | exact e03 | exact e12 | exact e13 | exact e23 | rfl
      | rw [if_pos (by decide)] | rw [if_neg (by decide)] | erw [recast_self]

/-- **All numberings of the nodes give the same value.** -/
theorem quadForm_renumber (σ : Fin 4 → Fin 4) (hσ : Function.Injective σ)
    (L : Fin 4 → Fin 4 → ι × Bool) (hL : ∀ p q, p ≠ q → L q p = negLeg (L p q))
    (v : ∀ p, multiplicitySpace V (L p (planarTarget p 0)) (L p (planarTarget p 1))
      (L p (planarTarget p 2))) :
    quadForm θ (fun p q => L (σ p) (σ q)) (renumber r L σ v) = quadForm (k := k) θ L v := by
  have ht : ∀ p, Function.Injective (planarTarget p) := by decide
  have hne : ∀ p i, planarTarget p i ≠ p := by decide
  have hall : ∀ q x : Fin 4, x ≠ q → ∃ i, planarTarget q i = x := by decide
  have hrange : ∀ (τ : Fin 4 → Fin 4), Function.Injective τ → ∀ p i,
      τ (planarTarget p i) ∈ Set.range (planarTarget (τ p)) := fun τ hτ p i =>
    hall _ _ (hτ.ne (hne p i))
  obtain ⟨w, rfl⟩ := exists_word σ hσ
  induction w with
  | nil =>
    refine congrArg (quadForm θ L) (funext fun p => ?_)
    exact relist_self _ _ _
  | cons b w ih =>
    have hw := wordMap_injective w
    have hb : Function.Injective (gen b) := by cases b <;> decide
    refine Eq.trans ?_ (ih hw)
    refine Eq.trans ?_ (quadForm_gen hθ h hr b (fun p q => L (wordMap w p) (wordMap w q))
      (fun p q hpq => hL _ _ (hw.ne hpq)) (renumber r L (wordMap w) v))
    refine congrArg (quadForm θ _) (funext fun p => ?_)
    symm
    simp only [renumber]
    rw [show relist k V r (fun q => L (wordMap w (gen b p)) (wordMap w q)) _ _ _ =
      _ from (relist_map (φ := wordMap w) hw (L (wordMap w (gen b p))) _ _ _).symm]
    exact relist_relist hθ h hr _ (ht _) (hw.comp (ht _)) ((hw.comp hb).comp (ht _))
      (hrange _ hw _) (fun i => by
        obtain ⟨j, hj⟩ := hrange _ hb p i
        exact ⟨j, congrArg (wordMap w) hj⟩) _

end FurtherTheory.ShadowFrames

end
