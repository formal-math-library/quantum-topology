import Canon.CategoryTheory.Bicategory.TwoCore
import Canon.Lemmas.Bicategory.EndomorphismSquares
import Canon.Lemmas.Bicategory.OmegaStarNaturality
import Canon.Lemmas.Bicategory.WhiskerEquivalence

/-!
# Endomorphisms that pass all others, transferred along an equivalence

Let `F` be a pseudofunctor with values in its source. Squares over a 1-morphism `t : F i ⟶ i` from
the endomorphisms `F p` to `p` are natural and multiplicative when they behave as those of a
transformation from `F` to the identity. Given such squares over an equivalence `l` and over `t`,
an endomorphism `A` of `i` with `l ≫ A ≅ t` passes all endomorphisms of `i`, naturally and
multiplicatively.

## Main results

* `FurtherProofs.EmergentFermions.exists_transferredSquares`
-/

universe w v u

open CategoryTheory Bicategory
open CategoryTheory.Bicategory.EndSquare
open scoped Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {B : Type u} [Bicategory.{w, v} B] {F : B ⥤ᵖ B} {i : B}

/-- **Squares transferred along an equivalence.** -/
theorem exists_transferredSquares {l t : F.obj i ⟶ i} (hl : IsEquivalence l)
    (L : ∀ p : i ⟶ i, F.map p ≫ l ≅ l ≫ p) (T : ∀ p : i ⟶ i, F.map p ≫ t ≅ t ≫ p)
    (hL : ∀ {p q : i ⟶ i} (φ : p ⟶ q), F.map₂ φ ▷ l ≫ (L q).hom = (L p).hom ≫ l ◁ φ)
    (hT : ∀ {p q : i ⟶ i} (φ : p ⟶ q), F.map₂ φ ▷ t ≫ (T q).hom = (T p).hom ≫ t ◁ φ)
    (hL' : ∀ p q : i ⟶ i, (L (p ≫ q)).hom = (F.mapComp p q).hom ▷ l ≫ vcomp (L p).hom (L q).hom)
    (hT' : ∀ p q : i ⟶ i, (T (p ≫ q)).hom = (F.mapComp p q).hom ▷ t ≫ vcomp (T p).hom (T q).hom)
    {A : i ⟶ i} (e : l ≫ A ≅ t) :
    ∃ σ : ∀ p : i ⟶ i, p ≫ A ≅ A ≫ p,
      (∀ {p q : i ⟶ i} (φ : p ⟶ q), φ ▷ A ≫ (σ q).hom = (σ p).hom ≫ A ◁ φ) ∧
      (∀ p q : i ⟶ i, (σ (p ≫ q)).hom = vcomp (σ p).hom (σ q).hom) ∧
      ∀ p : i ⟶ i, SquareComm (pasteNat (L p) (σ p)) (T p) e.hom e.hom := by
  obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := hl
  let P := precompEquivalenceOfIso η ε i
  have hinj {x y : i ⟶ i} {s t : x ⟶ y} (h : l ◁ s = l ◁ t) : s = t :=
    P.functor.map_injective h
  let s (p : i ⟶ i) : l ≫ p ≫ A ≅ l ≫ A ≫ p :=
    (α_ l p A).symm ≪≫ whiskerRightIso (L p).symm A ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (F.map p) e ≪≫ T p ≪≫ whiskerRightIso e.symm p ≪≫ α_ _ _ _
  let σ (p : i ⟶ i) : p ≫ A ≅ A ≫ p := P.fullyFaithfulFunctor.preimageIso (s p)
  have hσ (p : i ⟶ i) : l ◁ (σ p).hom = (s p).hom :=
    P.fullyFaithfulFunctor.map_preimage _
  have he (p : i ⟶ i) : F.map p ◁ e.hom ≫ (T p).hom =
      hcomp (L p).hom (σ p).hom ≫ e.hom ▷ p := by
    simp [hcomp, hσ, s]
  have hc (p : i ⟶ i) {q : i ⟶ i} {x y : p ≫ A ⟶ A ≫ q}
      (h : hcomp (L p).hom x = hcomp (L p).hom y) : x = y := by
    refine hinj ?_
    simpa only [hcomp, cancel_epi, cancel_mono] using h
  have hcan {p q : i ⟶ i} {x y : F.map p ≫ l ≫ A ⟶ (l ≫ A) ≫ q}
      (h : x ≫ e.hom ▷ q = y ≫ e.hom ▷ q) : x = y := (cancel_mono _).1 h
  refine ⟨σ, fun {p q} φ => hc p (hcan ?_), fun p q => hc _ (hcan ?_), he⟩
  · rw [hcomp_whiskerLeft, Category.assoc, whisker_exchange, ← reassoc_of% he p, ← hT,
      whisker_exchange_assoc, he q, ← hcomp_middle, ← hL, whiskerRight_hcomp, Category.assoc]
  · rw [← he, hT', hL', whiskerRight_hcomp, hcomp_vcomp, Category.assoc,
      ← reindex_vcomp (he p) (he q), whisker_exchange_assoc]

/-- The squares of a transformation to the identity are multiplicative. -/
theorem naturality_comp_eq_vcomp (L : F ⟶ Pseudofunctor.id B) (p q : i ⟶ i) :
    (L.naturality (p ≫ q)).hom =
      (F.mapComp p q).hom ▷ L.app i ≫ vcomp (L.naturality p).hom (L.naturality q).hom := by
  refine Eq.trans ?_ (L.naturality_comp p q)
  symm
  exact (congrArg ((L.naturality (p ≫ q)).hom ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans
    (Category.comp_id _)

/-- Squares transferred from one transformation to the identity to another. -/
theorem exists_squares_of_trans (L T : F ⟶ Pseudofunctor.id B) (hL : IsEquivalence (L.app i))
    {A : i ⟶ i} (e : L.app i ≫ A ≅ T.app i) :
    ∃ σ : ∀ p : i ⟶ i, p ≫ A ≅ A ≫ p,
      (∀ {p q : i ⟶ i} (φ : p ⟶ q), φ ▷ A ≫ (σ q).hom = (σ p).hom ≫ A ◁ φ) ∧
      (∀ p q : i ⟶ i, (σ (p ≫ q)).hom = vcomp (σ p).hom (σ q).hom) ∧
      ∀ p : i ⟶ i,
        SquareComm (pasteNat (L.naturality p) (σ p)) (T.naturality p) e.hom e.hom :=
  exists_transferredSquares hL (fun p => L.naturality p) (fun p => T.naturality p)
    (fun φ => L.naturality_naturality φ) (fun φ => T.naturality_naturality φ)
    (naturality_comp_eq_vcomp L) (naturality_comp_eq_vcomp T) e

end FurtherProofs.EmergentFermions
