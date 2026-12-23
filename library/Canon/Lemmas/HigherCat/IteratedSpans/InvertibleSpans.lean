import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.SSet.ClassesTransport

/-!
# Invertible spans of spaces

A span that has a right inverse and a left inverse consists of bijections, for spans of sets with
weak pullbacks as composites.  On homotopy classes of maps a homotopy pullback of spaces becomes a
weak pullback, so a span of spaces that has a right inverse and a left inverse consists of weak
homotopy equivalences.

## Main definitions

* `HigherCat.HasSpanInverse q r`: the span with legs `q` and `r` has a right inverse.

## Main results

* `HigherCat.HasSpanInverse.bijective`: a span with inverses on both sides.
* `HigherCat.IsHomotopyPullback.exists_postcomp`: homotopy classes of maps into the corner of a
  homotopy pullback square.
* `HigherCat.IsHomotopyPullback.hasSpanInverse`: composites of spans of spaces.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Function

namespace HigherCat

section Sets

variable {X Y Z X' Y' Z' : Type u}

/-- The span of sets with legs `q` and `r` has a *right inverse* `W`, up to a weak pullback `T` of
`r` and the leg of `W` that is an equivalence over the ends. -/
def HasSpanInverse (q : Z → X) (r : Z → Y) : Prop :=
  ∃ (W T : Type u) (a : W → Y) (p : T → Z) (p' : T → W), (∀ t, r (p t) = a (p' t)) ∧
    (∀ z w, r z = a w → ∃ t, p t = z ∧ p' t = w) ∧ Surjective (q ∘ p) ∧ Injective p'

/-- **A span of sets with inverses on both sides consists of bijections.** -/
theorem HasSpanInverse.bijective {q : Z → X} {r : Z → Y} (h : HasSpanInverse q r)
    (h' : HasSpanInverse r q) : Bijective q ∧ Bijective r := by
  obtain ⟨W, T, a, p, p', hp, hT, hqp, hp'⟩ := h
  obtain ⟨W', T', c, s', s, hs, hT', hrs, hs'⟩ := h'
  -- an element of `Z` over the image of `t` in the inverse is the image of `t`
  have h₁ (t z) (h : r z = a (p' t)) : z = p t := by
    obtain ⟨t₁, rfl, e⟩ := hT _ _ h
    rw [hp' e]
  have h₂ (t z) (h : q z = c (s t)) : z = s' t := by
    obtain ⟨t₁, rfl, e⟩ := hT' _ _ h
    rw [hs' e]
  refine ⟨⟨fun z z' h => ?_, hqp.of_comp⟩, fun z z' h => ?_, hrs.of_comp⟩
  · obtain ⟨t, ht⟩ := hqp (q z)
    obtain ⟨u, hu⟩ := hrs (r (p t))
    have e : s' u = p t := h₁ t _ (hu.trans (hp t))
    have hz : q z = c (s u) := ht.symm.trans ((congrArg q e.symm).trans (hs u))
    exact (h₂ u z hz).trans (h₂ u z' (h.symm.trans hz)).symm
  · obtain ⟨u, hu⟩ := hrs (r z)
    obtain ⟨t, ht⟩ := hqp (q (s' u))
    have e : p t = s' u := h₂ u _ (ht.trans (hs u))
    have hz : r z = a (p' t) := hu.symm.trans ((congrArg r e.symm).trans (hp t))
    exact (h₁ t z hz).trans (h₁ t z' (h.symm.trans hz)).symm

/-- Isomorphic spans have inverses together. -/
theorem HasSpanInverse.congr {q : Z → X} {r : Z → Y} {q' : Z' → X'} {r' : Z' → Y'} (eZ : Z ≃ Z')
    (eX : X ≃ X') (eY : Y ≃ Y') (hq : ∀ z, q' (eZ z) = eX (q z)) (hr : ∀ z, r' (eZ z) = eY (r z))
    (h : HasSpanInverse q r) : HasSpanInverse q' r' := by
  obtain ⟨W, T, a, p, p', hp, hT, hqp, hp'⟩ := h
  refine ⟨W, T, eY ∘ a, eZ ∘ p, p', fun t => (hr _).trans (congrArg eY (hp t)), fun z w h => ?_,
    fun x => ?_, hp'⟩
  · obtain ⟨z, rfl⟩ := eZ.surjective z
    obtain ⟨t, rfl, rfl⟩ := hT z w (eY.injective ((hr z).symm.trans h))
    exact ⟨t, rfl, rfl⟩
  · obtain ⟨t, ht⟩ := hqp (eX.symm x)
    exact ⟨t, (hq _).trans ((congrArg eX ht).trans (eX.apply_symm_apply x))⟩

end Sets

variable {W X Y Z : SSet.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- **Maps into a homotopy pullback.**  Classes of maps into the two sides that agree in the base
come from a class of maps into the corner. -/
theorem IsHomotopyPullback.exists_postcomp [SSet.KanComplex W] [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex Z] (h : IsHomotopyPullback a b f g) {K : SSet.{u}}
    {x : HomotopyClass K X} {y : HomotopyClass K Y}
    (hxy : HomotopyClass.postcomp K f x = HomotopyClass.postcomp K g y) :
    ∃ w : HomotopyClass K W,
      HomotopyClass.postcomp K a w = x ∧ HomotopyClass.postcomp K b w = y := by
  obtain ⟨φ, rfl⟩ := HomotopyClass.mk_surjective x
  obtain ⟨ψ, rfl⟩ := HomotopyClass.mk_surjective y
  obtain ⟨H⟩ := nonempty_homotopy_of_mk_eq hxy
  have := kanComplex_hoPullback f g
  let w₀ : K ⟶ hoPullback f g := hoPullback.mk φ ψ
    (MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) K).hom ≫ H.h))
    (by rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry]; exact H.h₀.symm)
    (by rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry]; exact H.h₁.symm)
  obtain ⟨w, hw⟩ := (SSet.bijective_postcomp_of_isWeakEquivalence (K := K)
    h.isWeakEquivalence_lift).2 (HomotopyClass.mk w₀)
  obtain ⟨w, rfl⟩ := HomotopyClass.mk_surjective w
  refine ⟨HomotopyClass.mk w, ?_, ?_⟩
  · have := congrArg (HomotopyClass.postcomp K (hoPullback.fst f g)) hw
    simpa [w₀] using this
  · have := congrArg (HomotopyClass.postcomp K (hoPullback.snd f g)) hw
    simpa [w₀] using this

/-- If the composite of two spans of spaces consists of weak equivalences, the first of them has a
right inverse on homotopy classes of maps. -/
theorem IsHomotopyPullback.hasSpanInverse [SSet.KanComplex W] [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex Z] (h : IsHomotopyPullback a b f g) {V U : SSet.{u}}
    [SSet.KanComplex V] [SSet.KanComplex U] {q : X ⟶ V} {q' : Y ⟶ U}
    (hq : IsWeakEquivalence (a ≫ q)) (hq' : IsWeakEquivalence (b ≫ q')) (K : SSet.{u}) :
    HasSpanInverse (HomotopyClass.postcomp K q) (HomotopyClass.postcomp K f) := by
  have e := SSet.bijective_postcomp_of_isWeakEquivalence (K := K) hq
  have e' := SSet.bijective_postcomp_of_isWeakEquivalence (K := K) hq'
  rw [SSet.postcomp_comp_eq] at e e'
  refine ⟨_, _, HomotopyClass.postcomp K g, HomotopyClass.postcomp K a, HomotopyClass.postcomp K b,
    fun t => ?_, fun z w h' => h.exists_postcomp h', e.2, e'.1.of_comp⟩
  have := congrFun (congrArg (HomotopyClass.postcomp K) h.w) t
  rwa [SSet.postcomp_comp_eq, SSet.postcomp_comp_eq] at this

/-- A map of Kan complexes that is bijective on homotopy classes of maps is a weak equivalence. -/
theorem isWeakEquivalence_of_bijective_postcomp [SSet.KanComplex X] [SSet.KanComplex Z]
    (h : ∀ K, Bijective (HomotopyClass.postcomp K f)) : IsWeakEquivalence f := by
  obtain ⟨s, hs⟩ := (h Z).2 (HomotopyClass.mk (𝟙 Z))
  obtain ⟨s, rfl⟩ := HomotopyClass.mk_surjective s
  refine isWeakEquivalence_of_homotopyInverse f s ((h X).1 ?_) hs
  simpa using HomotopyClass.mk_comp_congr_right f hs

end HigherCat
