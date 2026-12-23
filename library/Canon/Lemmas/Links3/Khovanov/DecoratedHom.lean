/-
The morphisms out of the empty collection of circles in Wehrli's category.
-/
import Canon.Lemmas.Links3.Khovanov.DecoratedTheory
import Canon.Lemmas.StatementNotions.Mutation.EmptySmoothing
import Mathlib.Algebra.Module.ZMod

/-!
# The field theory of `𝔽₂[t][X]/(X² - t)` as the morphisms out of the empty collection

Over the polynomials in `t` with coefficients in the field with two elements, the functor
`Published3.decoratedFieldTheory t` on Wehrli's category of decorated cobordisms is the functor of
the morphisms out of the empty collection of circles: a morphism from the empty collection to the
circles `O` is determined by the image of `1`, which can be any element of the module of `O`.

## Main definitions and results

* `Published3.unitImage`: the image of `1` under a morphism out of the empty collection.
* `Published3.unitImage_comp`: it is natural.
* `Published3.unitImage_bijective`, `Published3.decoratedFieldTheory_map_single_bijective`: it
  determines the morphism and is arbitrary.
-/

open CategoryTheory BarNatan Finset KhovanovB KhovanovB.Wehrli

namespace Published3

universe u

section

variable {R : Type u} [CommRing R] [Algebra (ZMod 2) R] (t : R) {O O' : Smoothing 0}

/-- The action of a morphism of Wehrli's category in the field theory, as a linear map. -/
noncomputable def decoratedAction (f : CobEll.of O ⟶ CobEll.of O') :
    (Finset O.Loop → R) →ₗ[R] (Finset O'.Loop → R) :=
  ModuleCat.Hom.hom ((decoratedFieldTheory t).map f)

/-- The image of `1` under a morphism out of the empty collection of circles. -/
noncomputable def unitImage (O : Smoothing 0) :
    (CobEll.of (Smoothing.circles 0) ⟶ CobEll.of O) →+ (Finset O.Loop → R) where
  toFun f := decoratedAction t f (Pi.single ∅ 1)
  map_zero' := by
    rw [decoratedAction, Functor.map_zero]
    rfl
  map_add' f g := by
    rw [decoratedAction, Functor.map_add]
    rfl

/-- The image of `1` under a composite. -/
theorem unitImage_comp (f : CobEll.of (Smoothing.circles 0) ⟶ CobEll.of O)
    (g : CobEll.of O ⟶ CobEll.of O') :
    unitImage t O' (f ≫ g) = decoratedAction t g (unitImage t O f) := by
  change decoratedAction t (f ≫ g) _ = _
  rw [decoratedAction, Functor.map_comp]
  rfl

/-- An endomorphism of the empty collection multiplies the image of `1`. -/
theorem unitImage_comp_eq_smul
    (e : CobEll.of (Smoothing.circles 0) ⟶ CobEll.of (Smoothing.circles 0))
    (f : CobEll.of (Smoothing.circles 0) ⟶ CobEll.of O) :
    unitImage t O (e ≫ f) = unitImage t _ e ∅ • unitImage t O f := by
  have h : unitImage t _ e = unitImage t _ e ∅ • Pi.single ∅ 1 := by
    funext S
    obtain rfl : S = ∅ := eq_empty_of_isEmpty S
    simp
  rw [unitImage_comp, h, map_smul]
  simp
  rfl

/-- The image of `1` under the class of a dotted cobordism. -/
theorem unitImage_homMk (C : DottedCobordism (Smoothing.circles 0) O) (S : Finset O.Loop) :
    unitImage t O (CobEll.homMk C) S = dottedEntry 0 t C ∅ S :=
  decoratedFieldTheory_map_homMk_single t C ∅ S

/-- The image of `1` under `n` spheres with three dots is `t ^ n`. -/
theorem unitImage_threePow (n : ℕ) : unitImage t _ (CobEll.threePow n) ∅ = t ^ n := by
  refine (unitImage_homMk t _ _).trans ?_
  have hc : ((DottedCobordism.id (Smoothing.circles 0)).withClosed
      (Multiset.replicate n (0, 3))).closed = Multiset.replicate n (0, 3) := rfl
  have hv : componentValue 0 t 0 3 0 = t := by
    simp [componentValue, rankTwoCounit, pow_succ]
  rw [dottedEntry, hc, Multiset.map_replicate, Multiset.prod_replicate, hv]
  simp

/-- Disks on the circles of a collection, with a dot on the circles of a state. -/
def stateDisks (S : Finset O.Loop) : DottedCobordism (Smoothing.circles 0) O :=
  DottedCobordism.disks _ _ (fun x => match x with
      | Sum.inr (Sum.inr l) => if l ∈ S then 1 else 0
      | _ => 0) (by
    rintro (i | l) (j | m) h
    · exact i.elim0
    · exact h.elim
    · exact h.elim
    · rw [show l = m from h])

/-- The image of `1` under the disks of a state is the basis vector of the state. -/
theorem unitImage_stateDisks (S : Finset O.Loop) :
    unitImage t O (CobEll.homMk (stateDisks S)) = Pi.single S 1 := by
  funext S'
  refine (unitImage_homMk t _ _).trans ?_
  let f : Port (Smoothing.circles 0) O → O.Loop :=
    Sum.elim (fun i => i.elim0) (Sum.elim (fun i => i.elim0) id)
  have hf : ∀ x y, (stateDisks S).rel.r x y ↔ f x = f y := by
    intro x y
    refine (DottedCobordism.onCircle_iff_eq x y).trans ?_
    rcases x with i | i | l
    · exact i.elim0
    · exact i.elim0
    rcases y with j | j | m
    · exact j.elim0
    · exact j.elim0
    simp [f]
  have himg : univ.image f = univ :=
    eq_univ_of_forall fun l => mem_image.2 ⟨Sum.inr (Sum.inr l), mem_univ _, rfl⟩
  rw [dottedEntry_eq_prod_label 0 t _ f (fun _ => 0) (fun l => if l ∈ S then 1 else 0) hf
    (fun _ => rfl) fun x => ?_, himg]
  · have hc : (stateDisks S).closed = 0 := rfl
    have key : ∀ l : O.Loop, componentValue 0 t 0
        ((if l ∈ S then 1 else 0) + #{l' ∈ (∅ : Finset (Smoothing.circles 0).Loop) |
          f (Sum.inr (Sum.inl l')) = l}) #{l' ∈ S'ᶜ | f (Sum.inr (Sum.inr l')) = l} =
        if (l ∈ S ↔ l ∈ S') then 1 else 0 := by
      intro l
      change componentValue 0 t 0 ((if l ∈ S then 1 else 0) + 0) #{l' ∈ S'ᶜ | l' = l} = _
      by_cases h1 : l ∈ S <;> by_cases h2 : l ∈ S' <;>
        simp [filter_eq', h1, h2, componentValue_zero_zero_zero, componentValue_zero_one_zero,
          componentValue_zero_zero_one, componentValue_zero_one_one]
    rw [hc, Multiset.map_zero, Multiset.prod_zero, mul_one, prod_congr rfl fun l _ => key l,
      Pi.single_apply, prod_ite_zero]
    simp [Finset.ext_iff, eq_comm]
  · rcases x with i | i | l
    · exact i.elim0
    · exact i.elim0
    · rfl

end

section Polynomial

open Polynomial

variable {O : Smoothing 0}

/-- An endomorphism of the empty collection that sends `1` to zero is zero. -/
theorem eq_zero_of_unitImage_empty
    {e : CobEll.of (Smoothing.circles 0) ⟶ CobEll.of (Smoothing.circles 0)}
    (h : unitImage (X : (ZMod 2)[X]) _ e = 0) : e = 0 := by
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 (CobEll.mem_span_threePow e)
  suffices hc : c = 0 by rw [hc, Finsupp.sum_zero_index]
  have h1 := congrFun h ∅
  rw [Finsupp.sum, map_sum, Finset.sum_apply] at h1
  simp only [ZMod.map_smul, Pi.smul_apply, unitImage_threePow, Pi.zero_apply] at h1
  ext n
  simpa [finsetSum_coeff, coeff_X_pow, eq_comm] using congrArg (fun p => coeff p n) h1

/-- A morphism out of the empty collection that sends `1` to zero is zero. -/
theorem eq_zero_of_unitImage {f : CobEll.of (Smoothing.circles 0) ⟶ CobEll.of O}
    (h : unitImage (X : (ZMod 2)[X]) O f = 0) : f = 0 := by
  suffices key : ∀ x : CobEll.of O ⟶ CobEll.of O, f ≫ x = 0 by simpa using key (𝟙 _)
  intro x
  induction CobEll.mem_span_through x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, rfl⟩ := hx
    have h0 : f ≫ a = 0 := eq_zero_of_unitImage_empty (by rw [unitImage_comp, h, map_zero])
    rw [← Category.assoc, h0, Limits.zero_comp]
  | zero => exact Limits.comp_zero
  | add x y _ _ hx hy => rw [Preadditive.comp_add, hx, hy, add_zero]
  | smul c x _ hx => rw [Linear.comp_smul, hx, smul_zero]

/-- **The field theory is the functor of the morphisms out of the empty collection**: over the
polynomials in `t` with coefficients in the field with two elements, sending a morphism from the
empty collection to the circles `O` to the image of `1` is a bijection with the module of `O`. -/
theorem unitImage_bijective (O : Smoothing 0) :
    Function.Bijective (unitImage (X : (ZMod 2)[X]) O) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun f => eq_zero_of_unitImage, fun v => ?_⟩
  have key : ∀ (S : Finset O.Loop) (p : (ZMod 2)[X]),
      Pi.single S p ∈ (unitImage (X : (ZMod 2)[X]) O).range := by
    intro S p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => exact Pi.single_add (f := fun _ => (ZMod 2)[X]) S p q ▸ add_mem hp hq
    | monomial n a =>
      obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
      · simp
      · refine ⟨CobEll.threePow n ≫ CobEll.homMk (stateDisks S), ?_⟩
        rw [unitImage_comp_eq_smul, unitImage_threePow, unitImage_stateDisks, ← X_pow_eq_monomial,
          ← Pi.single_smul, smul_eq_mul, mul_one]
  have h : ∑ S, Pi.single S (v S) ∈ (unitImage (X : (ZMod 2)[X]) O).range :=
    sum_mem fun S _ => key S (v S)
  rwa [univ_sum_single] at h

/-- The same bijection, written with the functor. -/
theorem decoratedFieldTheory_map_single_bijective (O : Smoothing 0) :
    Function.Bijective fun f : CobEll.of (Smoothing.circles 0) ⟶ CobEll.of O =>
      (ModuleCat.Hom.hom ((decoratedFieldTheory (X : (ZMod 2)[X])).map f) :
        (Finset (Smoothing.circles 0).Loop → (ZMod 2)[X]) →ₗ[(ZMod 2)[X]]
          (Finset O.Loop → (ZMod 2)[X])) (Pi.single ∅ 1) :=
  unitImage_bijective O

end Polynomial

end Published3
