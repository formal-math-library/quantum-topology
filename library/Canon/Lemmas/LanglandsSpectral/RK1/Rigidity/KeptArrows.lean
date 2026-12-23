import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# The Künneth formula from universal arrows that a square keeps

Let a square `t ⋙ p ≅ t' ⋙ q` of pullbacks, as along the projections of a product over the point,
keep a universal arrow out of an object universal.  Then classes pulled back along `p` multiply
injectively with those pulled back along `q`, as soon as their transposes are split epimorphisms,
and pullback along `p` is bijective on the classes if `t'` is fully faithful.  Pullback from the
point is fully faithful when it is the composite of a fully faithful left adjoint with an
equivalence.

## Main results

* `LanglandsSpectral.eq_zero_of_kept_universal`: the injectivity.
* `LanglandsSpectral.eq_zero_of_kept_universal_shift`: the same at shifts of units.
* `LanglandsSpectral.bijective_map_comp_of_kept_universal`: the bijectivity.
* `LanglandsSpectral.fullyFaithful_of_leftAdjoint_comp_equivalence`: full faithfulness.
-/

open CategoryTheory Limits

namespace LanglandsSpectral

variable {P A A' B : Type*} [Category* P] [Category* A] [Category* A'] [Category* B]
  {t : P ⥤ A} {t' : P ⥤ A'} {p : A ⥤ B} {q : A' ⥤ B} (e : t ⋙ p ≅ t' ⋙ q)
  {a : A} {v : P} {η : a ⟶ t.obj v}

/-- **A class from the first factor with split epimorphic transpose multiplies injectively with
those of the second.** -/
theorem eq_zero_of_kept_universal [HasZeroMorphisms A'] [HasZeroMorphisms B]
    [q.PreservesZeroMorphisms] (hη : t.IsUniversalArrowTo η)
    (hkept : q.IsUniversalArrowTo (p.map η ≫ e.hom.app v)) {u : P} (x : a ⟶ t.obj u)
    (hx : ∀ y : v ⟶ u, η ≫ t.map y = x → IsSplitEpi y) {c : A'} {g : t'.obj u ⟶ c}
    (h : p.map x ≫ e.hom.app u ≫ q.map g = 0) : g = 0 := by
  obtain ⟨y, rfl⟩ := (hη u).2 x
  have := hx y rfl
  have hn := e.hom.naturality y
  dsimp at hn
  rw [p.map_comp, Category.assoc, reassoc_of% hn, ← q.map_comp] at h
  have hy : t'.map y ≫ g = 0 :=
    (hkept c).1 (show (p.map η ≫ e.hom.app v) ≫ q.map (t'.map y ≫ g) =
      (p.map η ≫ e.hom.app v) ≫ q.map 0 by rw [q.map_zero, comp_zero, Category.assoc, h])
  have : IsSplitEpi (t'.map y) :=
    ⟨⟨⟨t'.map (section_ y), by rw [← t'.map_comp, IsSplitEpi.id, t'.map_id]⟩⟩⟩
  exact (cancel_epi (t'.map y)).1 (hy.trans comp_zero.symm)

/-- **Classes on a product with a space whose functions are the constants.** -/
theorem bijective_map_comp_of_kept_universal (hη : t.IsUniversalArrowTo η)
    (hkept : q.IsUniversalArrowTo (p.map η ≫ e.hom.app v)) (u : P)
    (ht : Function.Bijective fun y : v ⟶ u => t'.map y) :
    Function.Bijective fun x : a ⟶ t.obj u => p.map x ≫ e.hom.app u := by
  have h : (fun x : a ⟶ t.obj u => p.map x ≫ e.hom.app u) ∘ (fun y => η ≫ t.map y) =
      (fun z => (p.map η ≫ e.hom.app v) ≫ q.map z) ∘ fun y : v ⟶ u => t'.map y :=
    funext fun y => by
      have hn := e.hom.naturality y
      dsimp at hn
      simp [hn]
  exact (Function.Bijective.of_comp_iff _ (hη u)).1 (h ▸ (hkept _).comp ht)

omit e in
/-- **Products with shifted units, whatever the comparison.**  An automorphism of a shift of the
unit of the product that comes from the base does not disturb the injectivity. -/
theorem eq_zero_of_kept_universal_shift [Preadditive P] [Preadditive A] [Preadditive B]
    [HasShift P ℤ] [HasShift A ℤ] [HasShift B ℤ] (T : P ⥤ A) (T' : P ⥤ B) (f g : A ⥤ B)
    [T.CommShift ℤ] [T'.CommShift ℤ] [T.Additive] [g.Additive]
    (a₁ : T ⋙ f ≅ T') (a₂ : T ⋙ g ≅ T') {oP : P} {oA : A} {oB : B} (iA : T.obj oP ≅ oA)
    (iB : T'.obj oP ≅ oB)
    (hend : ∀ w : oB ≅ oB, ∃ s : oP ≅ oP, iB.inv ≫ T'.map s.hom ≫ iB.hom = w.hom) {j : ℤ}
    (hsplit : ∀ (v : P) (y : v ⟶ oP⟦j⟧), y ≠ 0 → IsSplitEpi y) {v : P} {η : oA ⟶ T.obj v}
    (hη : T.IsUniversalArrowTo η)
    (hkept : g.IsUniversalArrowTo (f.map η ≫ a₁.hom.app v ≫ a₂.inv.app v))
    (x : oA ⟶ oA⟦j⟧) (hx : x ≠ 0) (τ : f.obj (oA⟦j⟧) ≅ g.obj (oA⟦j⟧)) {Z : A}
    (c : oA⟦j⟧ ⟶ Z) (h : f.map x ≫ τ.hom ≫ g.map c = 0) : c = 0 := by
  let kA : T.obj (oP⟦j⟧) ≅ oA⟦j⟧ := (T.commShiftIso j).app _ ≪≫ (shiftFunctor A j).mapIso iA
  let kB : T'.obj (oP⟦j⟧) ≅ oB⟦j⟧ := (T'.commShiftIso j).app _ ≪≫ (shiftFunctor B j).mapIso iB
  let θ : T'.obj (oP⟦j⟧) ≅ T'.obj (oP⟦j⟧) :=
    (a₁.app _).symm ≪≫ f.mapIso kA ≪≫ τ ≪≫ g.mapIso kA.symm ≪≫ a₂.app _
  have : (shiftFunctor B j).IsEquivalence := inferInstance
  let w : oB ≅ oB := (shiftFunctor B j).preimageIso (kB.symm ≪≫ θ ≪≫ kB)
  have hw : w.hom⟦j⟧' = kB.inv ≫ θ.hom ≫ kB.hom := Functor.map_preimage _ _
  obtain ⟨s, hs⟩ := hend w
  have hθ : T'.map ((shiftFunctor _ j).map s.hom) = θ.hom := by
    have n₁ := (T'.commShiftIso j).hom.naturality s.hom
    simp only [Functor.comp_map] at n₁
    rw [← cancel_epi kB.inv, ← cancel_mono kB.hom, Category.assoc, Category.assoc, ← hw, ← hs]
    simp only [kB, Iso.trans_inv, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_inv,
      Iso.app_hom, Iso.app_inv, Category.assoc, Functor.map_comp]
    rw [reassoc_of% n₁, Iso.inv_hom_id_app_assoc]
  have hτ : f.map kA.hom ≫ τ.hom ≫ g.map kA.inv =
      a₁.hom.app _ ≫ a₂.inv.app _ ≫ g.map (T.map ((shiftFunctor _ j).map s.hom)) := by
    have n₂ : g.map (T.map ((shiftFunctor _ j).map s.hom)) ≫ a₂.hom.app _ =
        a₂.hom.app _ ≫ T'.map ((shiftFunctor _ j).map s.hom) :=
      a₂.hom.naturality _
    rw [← cancel_mono (a₂.hom.app _)]
    simp [n₂, hθ, θ]
  have hs' : IsIso (T.map ((shiftFunctor _ j).map s.hom)) := inferInstance
  refine (cancel_epi (T.map ((shiftFunctor _ j).map s.hom) ≫ kA.hom)).1 (Eq.trans ?_ comp_zero.symm)
  refine eq_zero_of_kept_universal (a₁ ≪≫ a₂.symm) hη hkept (x ≫ kA.inv) (fun y hy => ?_) ?_
  · refine hsplit v y fun h0 => hx ((cancel_mono kA.inv).1 (hy.symm.trans ?_))
    rw [h0, T.map_zero, comp_zero, zero_comp]
  · simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc, Functor.map_comp]
    rw [← reassoc_of% hτ]
    simpa using h

variable {D Q : Type*} [Category* D] [Category* Q]

/-- **Constant functions from the transform**: a left adjoint of `Φ ⋙ r` is fully faithful if `Φ`
is an equivalence and `r` has a fully faithful left adjoint. -/
theorem fullyFaithful_of_leftAdjoint_comp_equivalence {T : P ⥤ Q} {G : Q ⥤ P} {i : P ⥤ D}
    {r : D ⥤ P} (adjT : T ⊣ G) (adj : i ⊣ r) [i.Full] [i.Faithful] (Φ : Q ⥤ D) [Φ.IsEquivalence]
    (γ : Φ ⋙ r ≅ G) : T.Full ∧ T.Faithful := by
  let e : T ≅ i ⋙ Φ.asEquivalence.inverse :=
    ((adj.comp Φ.asEquivalence.symm.toAdjunction).ofNatIsoRight γ).leftAdjointUniq adjT |>.symm
  exact ⟨Functor.Full.of_iso e.symm, Functor.Faithful.of_iso e.symm⟩

end LanglandsSpectral
