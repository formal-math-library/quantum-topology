/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.MarkedDescent.Legs
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Splitting a fibre in steps

Let `q` be a coCartesian fibration over the nerve of a category.  If two arrows `x ⟶ z` and `x ⟶ y`
split the fibre over `x` and arrows out of `z` split the fibre over `z`, then the arrow `x ⟶ y` and
the composites through `z` split the fibre over `x`.

## Main results

* `InfinityCat.SplitsFibreOver.of_last`
* `InfinityCat.SplitsFibreOver.of_isPullback`: edges split a fibre of a base change if their images
  do.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- A joint equivalence to a product and one more factor, as one to a product. -/
theorem isEquivalence_pi_lift_of_last {A : SSet.{u}} {n : ℕ} {Z : Fin (n + 1) → SSet.{u}}
    {F : ∀ i, A ⟶ Z i}
    (h : IsEquivalence (lift (Pi.lift fun i : Fin n => F i.castSucc) (F (Fin.last n)))) :
    IsEquivalence (Pi.lift F) := by
  let e : (∏ᶜ fun i : Fin n => Z i.castSucc) ⊗ Z (Fin.last n) ⟶ ∏ᶜ Z :=
    Pi.lift (Fin.lastCases (snd _ _) fun i => fst _ _ ≫ Pi.π (fun i : Fin n => Z i.castSucc) i)
  have : IsIso e := ⟨lift (Pi.lift fun i => Pi.π Z i.castSucc) (Pi.π Z (Fin.last n)),
    CartesianMonoidalCategory.hom_ext _ _ (Pi.hom_ext _ _ fun i => by simp [e]) (by simp [e]),
    Pi.hom_ext _ _ fun i => by cases i using Fin.lastCases <;> simp [e]⟩
  have he : lift (Pi.lift fun i : Fin n => F i.castSucc) (F (Fin.last n)) ≫ e = Pi.lift F :=
    Pi.hom_ext _ _ fun i => by cases i using Fin.lastCases <;> simp [e]
  obtain ⟨-, _, -⟩ := id h
  exact he ▸ h.comp (isEquivalence_of_isIso e)

/-- Edges split a fibre of a base change if their images do. -/
theorem SplitsFibreOver.of_isPullback {X' X S' S : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'}
    {p : X ⟶ S} {g : S' ⟶ S} (sq : IsPullback t p' p g) {I : Type} {s : S' _⦋0⦌}
    {c : I → S' _⦋0⦌} {e : ∀ i, Edge s (c i)} (h : SplitsFibreOver p fun i => (e i).map g) :
    SplitsFibreOver p' e := by
  obtain ⟨F, hF, hE⟩ := h
  exact exists_isAssociatedFunctor_of_isPullback sq e F hF hE

/-- Two edges that split a fibre, in a base change. -/
theorem exists_isAssociatedFunctor_pair_of_isPullback {X' X S' S : SSet.{u}} {t : X' ⟶ X}
    {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S} (sq : IsPullback t p' p g) {s a b : S' _⦋0⦌}
    {s' a' b' : S _⦋0⦌}
    {e : Edge s a} {f : Edge s b} {e' : Edge s' a'} {f' : Edge s' b'}
    (he : g.app _ e.edge = e'.edge) (hf : g.app _ f.edge = f'.edge)
    (h : ∃ G H, IsAssociatedFunctor p e' G ∧ IsAssociatedFunctor p f' H ∧
      IsEquivalence (lift G H)) :
    ∃ G H, IsAssociatedFunctor p' e G ∧ IsAssociatedFunctor p' f H ∧ IsEquivalence (lift G H) := by
  obtain rfl : g.app _ s = s' :=
    (e.map g).src_eq.symm.trans ((congrArg (S.δ 1) he).trans e'.src_eq)
  obtain rfl : g.app _ a = a' :=
    (e.map g).tgt_eq.symm.trans ((congrArg (S.δ 0) he).trans e'.tgt_eq)
  obtain rfl : g.app _ b = b' :=
    (f.map g).tgt_eq.symm.trans ((congrArg (S.δ 0) hf).trans f'.tgt_eq)
  obtain rfl : e' = e.map g := Edge.ext he.symm
  obtain rfl : f' = f.map g := Edge.ext hf.symm
  obtain ⟨G, H, hG, hH, hE⟩ := h
  refine ⟨_, _, hG.of_isPullback sq e, hH.of_isPullback sq f, ?_⟩
  have := hE.iso_comp_iso (fibreIsoOfIsPullback sq s)
    (tensorIso (fibreIsoOfIsPullback sq a).symm (fibreIsoOfIsPullback sq b).symm)
  simpa using this

/-- **A fibre split in steps**: if `g : x ⟶ z` and the last of the arrows `a i` split the fibre over
`x`, and the other arrows factor through arrows `f i` that split the fibre over `z`, the arrows
`a i` split the fibre over `x`. -/
theorem SplitsFibreOver.of_last {C : Type u} [SmallCategory C] {E : SSet.{u}} {q : E ⟶ nerve C}
    (hq : IsCoCartesianFibration q) {x z : C} {n : ℕ} {y : Fin (n + 1) → C} {a : ∀ i, x ⟶ y i}
    {g : x ⟶ z} {G : (fibre q (nerveEquiv.symm x) : SSet.{u}) ⟶ fibre q (nerveEquiv.symm z)}
    {H : (fibre q (nerveEquiv.symm x) : SSet.{u}) ⟶ fibre q (nerveEquiv.symm (y (Fin.last n)))}
    (hG : IsAssociatedFunctor q (nerve.edgeMk g) G)
    (hH : IsAssociatedFunctor q (nerve.edgeMk (a (Fin.last n))) H) (h : IsEquivalence (lift G H))
    {f : ∀ i : Fin n, z ⟶ y i.castSucc} (hf : SplitsFibreOver q fun i => nerve.edgeMk (f i))
    (hc : ∀ i, g ≫ f i = a i.castSucc) : SplitsFibreOver q fun i => nerve.edgeMk (a i) := by
  obtain ⟨F, hF, hE⟩ := hf
  choose K hK using fun i =>
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hq (nerve.edgeMk (a i))
  have : Quasicategory (fibre q (nerveEquiv.symm (y (Fin.last n))) : SSet.{u}) :=
    have := hq.1
    quasicategory_fibre q _
  refine ⟨K, hK, isEquivalence_pi_lift_of_last ?_⟩
  have := h.comp (hE.whiskerRight (fibre q (nerveEquiv.symm (y (Fin.last n))) : SSet.{u}))
  rw [lift_whiskerRight] at this
  refine this.of_areNaturallyEquivalent (AreNaturallyEquivalent.prod_lift ?_
    (hH.areNaturallyEquivalent hq rfl (hK _)))
  have e : G ≫ Pi.lift F = Pi.lift fun i => G ≫ F i := Pi.hom_ext _ _ fun i => by simp
  rw [e]
  exact AreNaturallyEquivalent.pi_lift fun i =>
    hG.areNaturallyEquivalent_comp hq (hc i) (hF i) (hK _)

end InfinityCat
