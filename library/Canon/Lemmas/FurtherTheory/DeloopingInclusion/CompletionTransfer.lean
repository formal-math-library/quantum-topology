import Canon.CategoryTheory.Bicategory.Monad.Separable
import Canon.Lemmas.Bicategory.LiftPseudofunctor
import Canon.Lemmas.HigherFusion.Suspension.CompletionTrivialisation

/-!
# Idempotent completeness along equivalences

Separable monads split in a bicategory that is equivalent to one in which they split: map the
monad over, move the splitting to an object of the image and pull the two 1-morphisms back.

## Main results

* `FurtherTheory.DeloopingInclusion.separableMonadsSplit_of_isEquivalence`: the transfer.
* `FurtherTheory.DeloopingInclusion.isIdempotentComplete_of_separableMonadsSplit`: the two ways
  of saying that separable monads split agree.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion

namespace FurtherTheory.DeloopingInclusion

variable {B : Type u} [Bicategory.{w, v} B]

/-- Splitting every separable monad is being idempotent complete, for split idempotent
2-morphisms. -/
theorem isIdempotentComplete_of_separableMonadsSplit
    [h : ∀ a b : B, CategoryTheory.IsIdempotentComplete (a ⟶ b)] (hB : SeparableMonadsSplit B) :
    Bicategory.IsIdempotentComplete B where
  isIdempotentComplete_hom := h
  isSeparablySplit a p _ hp := by
    obtain ⟨Δ⟩ := hp
    exact hB a p ⟨Δ.sec, Δ.mul_sec_dom, Δ.mul_sec_cod, Δ.sec_mul⟩

/-- Separable monads split in a bicategory equivalent to one in which they split. -/
theorem separableMonadsSplit_of_isEquivalence {D : Type*} [Bicategory D] (E : B ⥤ᵖ D)
    (hE : E.IsEquivalence) (hD : SeparableMonadsSplit D) : SeparableMonadsSplit B := by
  have hb := hE.isBiequivalence
  intro a p _ hp
  obtain ⟨sec, h₁, h₂, h₃⟩ := hp
  let := mapMonad E p
  obtain ⟨Δ⟩ := mapSection E p ⟨sec, h₃, h₁, h₂⟩
  obtain ⟨d, l, r, S, ⟨⟨se⟩⟩⟩ := hD (E.obj a) (E.map p)
    ⟨Δ.sec, Δ.mul_sec_dom, Δ.mul_sec_cod, Δ.sec_mul⟩
  have h : SplitsThrough (E.map p) (mapMul E (monadMul p)) d :=
    ⟨l, r, S.adj, ⟨se.section_, se.id⟩, S.ψ,
      by
        have hm : monadMul (E.map p) = mapMul E (monadMul p) := rfl
        rw [← hm]
        simpa [adjunctionMul] using S.mul_ψ⟩
  obtain ⟨b, ⟨e⟩⟩ := hb.1 d
  obtain ⟨L, R, adj, ⟨s, hs⟩, ψ, hψ⟩ := h.trans_equivalence
    (Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm)
  have := hb.2 a b
  have := hb.2 b a
  let el := (E.mapFunctor a b).objObjPreimageIso L
  let er := (E.mapFunctor b a).objObjPreimageIso R
  obtain ⟨adj', ⟨s', hs'⟩, ψ', hψ'⟩ := exists_adjunction_of_iso_legs adj hs ψ hψ el er
  obtain ⟨l', r', T, hT⟩ := exists_monadSplitting_of_splitsThrough p
    (SplitsThrough.of_map_legs E (fun {x y} f g =>
      haveI := hb.2 x y
      ⟨(E.mapFunctor x y).map_injective, (E.mapFunctor x y).map_surjective⟩) adj' hs' ψ' hψ')
  exact ⟨b, l', r', T, hT⟩

/-- Objects equivalent to a common one are equivalent. -/
theorem nonempty_equivalence_trans {x y z : B} (e : Bicategory.Equivalence x y)
    (e' : Bicategory.Equivalence y z) : Nonempty (Bicategory.Equivalence x z) :=
  ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := e.hom ≫ e'.hom) (g := e'.inv ≫ e.inv)
    (e.unit ≪≫ whiskerLeftIso e.hom ((λ_ e.inv).symm ≪≫ whiskerRightIso e'.unit e.inv ≪≫
      α_ _ _ _) ≪≫ (α_ _ _ _).symm)
    (α_ _ _ _ ≪≫ whiskerLeftIso e'.inv ((α_ _ _ _).symm ≪≫ whiskerRightIso e.counit e'.hom ≪≫
      λ_ e'.hom) ≪≫ e'.counit)⟩

/-- Objects with equivalent images under an equivalence are equivalent. -/
theorem nonempty_equivalence_of_obj {D : Type*} [Bicategory D] (E : B ⥤ᵖ D)
    (hE : E.IsEquivalence) {x y : B} (e : Bicategory.Equivalence (E.obj x) (E.obj y)) :
    Nonempty (Bicategory.Equivalence x y) := by
  have hb := hE.isBiequivalence.2
  have := hb x y
  have := hb y x
  have := hb x x
  have := hb y y
  let f := (E.mapFunctor x y).objPreimage e.hom
  let g := (E.mapFunctor y x).objPreimage e.inv
  let ef : E.map f ≅ e.hom := (E.mapFunctor x y).objObjPreimageIso e.hom
  let eg : E.map g ≅ e.inv := (E.mapFunctor y x).objObjPreimageIso e.inv
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := f) (g := g)
    ((E.mapFunctor x x).preimageIso (E.mapId x ≪≫ e.unit ≪≫ whiskerRightIso ef.symm e.inv ≪≫
      whiskerLeftIso (E.map f) eg.symm ≪≫ (E.mapComp f g).symm))
    ((E.mapFunctor y y).preimageIso (E.mapComp g f ≪≫ whiskerRightIso eg (E.map f) ≪≫
      whiskerLeftIso e.inv ef ≪≫ e.counit ≪≫ (E.mapId y).symm))⟩

end FurtherTheory.DeloopingInclusion
