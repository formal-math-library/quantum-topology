/-
The action of the listings of three legs on the vectors of germs.
-/
import Canon.Lemmas.TensorCat.Shadow.Contraction
import Canon.Lemmas.FurtherTheory.ShadowFrames.Germs

/-!
# Relisting

For square roots of the twists, relisting is an action of the changes of listing of three points:
relisting twice is relisting once, and the pairing of opposite germs is unchanged when both are
relisted.

## Main results

* `FurtherTheory.ShadowFrames.relist_relist`: relisting twice.
* `FurtherTheory.ShadowFrames.multiplicityPairing_relist`: both germs relisted.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow

noncomputable section

namespace FurtherTheory.ShadowFrames

open Geometry Geometry.SimplicialComplex

universe w v u

variable {E : Type*}

/-- A listing of the three points of another is one of six. -/
theorem listing_cases {p q : Fin 3 → E} (hq : Function.Injective q)
    (hpq : ∀ i, q i ∈ Set.range p) :
    q = p ∨ q = ![p 1, p 0, p 2] ∨ q = ![p 0, p 2, p 1] ∨ q = ![p 1, p 2, p 0] ∨
      q = ![p 2, p 0, p 1] ∨ q = ![p 2, p 1, p 0] := by
  choose σ hσ using hpq
  have hi : Function.Injective σ := fun i j h => hq (by rw [← hσ i, ← hσ j, h])
  have e : q = p ∘ σ := funext fun i => (hσ i).symm
  have key : ∀ σ : Fin 3 → Fin 3, Function.Injective σ → σ = id ∨ σ = ![1, 0, 2] ∨ σ = ![0, 2, 1] ∨
      σ = ![1, 2, 0] ∨ σ = ![2, 0, 1] ∨ σ = ![2, 1, 0] := by decide
  rcases key σ hi with h | h | h | h | h | h <;> rw [h] at e <;>
    simp only [e] <;> simp [funext_iff, Fin.forall_fin_succ]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] {k : Type w} [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {ι : Type*} {V : ι → C} {r : ι → k} {θ : 𝟭 C ≅ 𝟭 C} [DecidableEq E]

variable (hθ : IsRibbon θ) (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr : ∀ i, r i ≠ 0)
  (leg : E → ι × Bool)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [DecidableEq E] in
/-- A relisting of a listing to itself. -/
theorem relist_self [DecidableEq E] (p : Fin 3 → E)
    (f : multiplicitySpace V (leg (p 0)) (leg (p 1)) (leg (p 2))) :
    relist k V r leg p p f = f := by
  rw [relist, if_pos rfl, recast_self]

include hθ h hr

/-- One more transposition of the first two. -/
theorem relist_swapFirst {p q : Fin 3 → E} (hp : Function.Injective p) (hq : Function.Injective q)
    (hpq : ∀ i, q i ∈ Set.range p) (f : multiplicitySpace V (leg (p 0)) (leg (p 1)) (leg (p 2))) :
    relist k V r leg p ![q 1, q 0, q 2] f = swapFirst k V r (relist k V r leg p q f) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl := listing_cases hq hpq <;>
    simp [relist, funext_iff, Fin.forall_fin_succ, hp.eq_iff, recast_self,
      swapFirst_swapFirst hθ h hr]

/-- One more transposition of the last two. -/
theorem relist_swapLast {p q : Fin 3 → E} (hp : Function.Injective p) (hq : Function.Injective q)
    (hpq : ∀ i, q i ∈ Set.range p) (f : multiplicitySpace V (leg (p 0)) (leg (p 1)) (leg (p 2))) :
    relist k V r leg p ![q 0, q 2, q 1] f = swapLast k V r (relist k V r leg p q f) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl := listing_cases hq hpq <;>
    simp [relist, funext_iff, Fin.forall_fin_succ, hp.eq_iff, recast_self,
      swapLast_swapLast hθ h hr, swap_braid hr]

/-- Relisting twice is relisting once. -/
theorem relist_relist {p q s : Fin 3 → E} (hp : Function.Injective p) (hq : Function.Injective q)
    (hs : Function.Injective s) (hpq : ∀ i, q i ∈ Set.range p) (hqs : ∀ i, s i ∈ Set.range q)
    (f : multiplicitySpace V (leg (p 0)) (leg (p 1)) (leg (p 2))) :
    relist k V r leg q s (relist k V r leg p q f) = relist k V r leg p s f := by
  have key : ∀ t : Fin 3 → E, Function.Injective t → (∀ i, t i ∈ Set.range q) →
      (∀ i, t i ∈ Set.range p) := fun t _ ht i => by
    obtain ⟨j, hj⟩ := ht i
    exact hj ▸ hpq j
  have hF : ∀ t : Fin 3 → E, Function.Injective t → (∀ i, t i ∈ Set.range q) →
      relist k V r leg q t (relist k V r leg p q f) = relist k V r leg p t f →
        relist k V r leg q ![t 1, t 0, t 2] (relist k V r leg p q f) =
          relist k V r leg p ![t 1, t 0, t 2] f := fun t ht htq e => by
    rw [relist_swapFirst hθ h hr leg hq ht htq, relist_swapFirst hθ h hr leg hp ht (key t ht htq)]
    exact congrArg _ e
  have hL : ∀ t : Fin 3 → E, Function.Injective t → (∀ i, t i ∈ Set.range q) →
      relist k V r leg q t (relist k V r leg p q f) = relist k V r leg p t f →
        relist k V r leg q ![t 0, t 2, t 1] (relist k V r leg p q f) =
          relist k V r leg p ![t 0, t 2, t 1] f := fun t ht htq e => by
    rw [relist_swapLast hθ h hr leg hq ht htq, relist_swapLast hθ h hr leg hp ht (key t ht htq)]
    exact congrArg _ e
  have h0 := relist_self (k := k) (V := V) (r := r) leg q (relist k V r leg p q f)
  have mem : ∀ a b c : Fin 3, ∀ i, ![q a, q b, q c] i ∈ Set.range q := fun a b c i => by
    fin_cases i <;> simp
  have inj : ∀ a b c : Fin 3, Function.Injective ![a, b, c] →
      Function.Injective ![q a, q b, q c] := fun a b c hi i j e => hi (hq (by
    fin_cases i <;> fin_cases j <;> simp_all))
  have h1 := hF q hq (fun i => ⟨i, rfl⟩) h0
  have h2 := hL q hq (fun i => ⟨i, rfl⟩) h0
  have h12 := hL _ (inj 1 0 2 (by decide)) (mem 1 0 2) h1
  have h21 := hF _ (inj 0 2 1 (by decide)) (mem 0 2 1) h2
  have h121 := hF _ (inj 1 2 0 (by decide)) (mem 1 2 0) h12
  obtain rfl | rfl | rfl | rfl | rfl | rfl := listing_cases hs hqs
  exacts [h0, h1, h2, h12, h21, h121]

/-- The pairing of opposite germs is unchanged when both are relisted. -/
theorem multiplicityPairing_relist {p q : Fin 3 → E} (hp : Function.Injective p)
    (hq : Function.Injective q) (hpq : ∀ i, q i ∈ Set.range p)
    (f : multiplicitySpace V (leg (p 0)) (leg (p 1)) (leg (p 2)))
    (g : multiplicitySpace V (negLeg (leg (p 2))) (negLeg (leg (p 1))) (negLeg (leg (p 0)))) :
    multiplicityPairing k θ V (relist k V r leg p q f)
        (relist k V r (fun x => negLeg (leg x)) ![p 2, p 1, p 0] ![q 2, q 1, q 0] g) =
      multiplicityPairing k θ V f g := by
  let M : (Fin 3 → E) → Prop := fun t => multiplicityPairing k θ V (relist k V r leg p t f)
    (relist k V r (fun x => negLeg (leg x)) ![p 2, p 1, p 0] ![t 2, t 1, t 0] g) =
      multiplicityPairing k θ V f g
  have rev : ∀ t : Fin 3 → E, Function.Injective t → Function.Injective ![t 2, t 1, t 0] :=
    fun t ht i j e => by fin_cases i <;> fin_cases j <;> simp_all [ht.eq_iff]
  have revmem : ∀ t : Fin 3 → E, (∀ i, t i ∈ Set.range p) →
      ∀ i, ![t 2, t 1, t 0] i ∈ Set.range ![p 2, p 1, p 0] := fun t ht i => by
    have hh : ∀ x ∈ Set.range p, x ∈ Set.range ![p 2, p 1, p 0] := by
      rintro _ ⟨j, rfl⟩; fin_cases j <;> simp
    fin_cases i <;> exact hh _ (ht _)
  have hF : ∀ t, Function.Injective t → (∀ i, t i ∈ Set.range p) → M t → M ![t 1, t 0, t 2] := by
    intro t ht htp e
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e ⊢
    erw [relist_swapFirst hθ h hr leg hp ht htp, relist_swapLast hθ h hr _ (rev p hp) (rev t ht)
      (revmem t htp), multiplicityPairing_swapFirst]
    erw [swapLast_swapLast hθ h hr]
    exact e
  have hL : ∀ t, Function.Injective t → (∀ i, t i ∈ Set.range p) → M t → M ![t 0, t 2, t 1] := by
    intro t ht htp e
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e ⊢
    erw [relist_swapLast hθ h hr leg hp ht htp, relist_swapFirst hθ h hr _ (rev p hp) (rev t ht)
      (revmem t htp), multiplicityPairing_swapLast]
    erw [swapFirst_swapFirst hθ h hr]
    exact e
  have h0 : M p := by
    simp only [M]
    erw [relist_self leg, relist_self]
  have mem : ∀ a b c : Fin 3, ∀ i, ![p a, p b, p c] i ∈ Set.range p := fun a b c i => by
    fin_cases i <;> simp
  have inj : ∀ a b c : Fin 3, Function.Injective ![a, b, c] →
      Function.Injective ![p a, p b, p c] := fun a b c hi i j e => hi (hp (by
    fin_cases i <;> fin_cases j <;> simp_all))
  have h1 := hF p hp (fun i => ⟨i, rfl⟩) h0
  have h2 := hL p hp (fun i => ⟨i, rfl⟩) h0
  have h12 := hL _ (inj 1 0 2 (by decide)) (mem 1 0 2) h1
  have h21 := hF _ (inj 0 2 1 (by decide)) (mem 0 2 1) h2
  have h121 := hF _ (inj 1 2 0 (by decide)) (mem 1 2 0) h12
  obtain rfl | rfl | rfl | rfl | rfl | rfl := listing_cases hq hpq
  exacts [h0, h1, h2, h12, h21, h121]

end FurtherTheory.ShadowFrames

end
