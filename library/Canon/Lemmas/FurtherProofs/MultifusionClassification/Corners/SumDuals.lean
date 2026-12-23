/-
Duals of direct sums in linear Gray categories.
-/
import Canon.Lemmas.Bicategory.DirectSum.Components
import Canon.Lemmas.CategoryTheory.Monoidal.DualOfSum
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Classes

/-!
# Duals of direct sums

* `FurtherProofs.MultifusionClassification.isDualPair_sum`: the direct sum of duals is a dual of
  the direct sum.
-/

universe w u

open CategoryTheory Bicategory HigherFusion StatementNotions HomotopyOneCategory Limits
open ShortProofs.WeakEquivalence

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i : ι}

/-- **The direct sum of duals is a dual of the direct sum.** -/
theorem isDualPair_sum [IsLocallyAdditive (D.hom i i).Obj] {J : Type} [Fintype J]
    {x y : J → D.hom i i} (S : FamilyDirectSum x) (T : FamilyDirectSum y)
    (h : ∀ s, D.IsDualPair (x s) (y s)) : D.IsDualPair S.pt T.pt := by
  refine (isDualPair_iff D).2 ?_
  let M := monoidalClasses D i
  have P (s : J) := ((isDualPair_iff D).1 (h s)).some
  choose c hc using fun s => Quotient.exists_rep (P s).coevaluation'
  choose e he using fun s => Quotient.exists_rep (P s).evaluation'
  let L (a : D.hom i i) := toPseudofunctor (D.left (l := i) a)
  have hL (a b b' : D.hom i i) : ((L a).mapFunctor b b').Additive := ((D.left a).linear b b').1
  let S' := S.map (L T.pt) (hL T.pt)
  let T' := T.map (L S.pt) (hL S.pt)
  obtain ⟨c', hc'⟩ := exists_comp_iso_of_orthogonal T'.π T'.incl (fun s => ⟨T'.unit s⟩) T'.orth
    fun s => (c s : D.unit i ⟶ D.tensor (x s) (y s)) ≫ ((D.right (y s)).map _ _).obj (S.incl s)
  let e' := ⨁ fun s => S'.π s ≫ ((D.right (x s)).map _ _).obj (T.π s) ≫
    (e s : D.tensor (y s) (x s) ⟶ D.unit i)
  have he' (s : J) := S'.nonempty_incl_comp_iso (fun s => ((D.right (x s)).map _ _).obj (T.π s) ≫
    (e s : D.tensor (y s) (x s) ⟶ D.unit i)) s
  let (s : J) : ExactPairing (⟨x s⟩ : HomotopyOneCategory (D.hom i i)) ⟨y s⟩ := P s
  refine ⟨ExactPairing.ofSum (x := fun s => (⟨x s⟩ : HomotopyOneCategory (D.hom i i)))
    (y := fun s => ⟨y s⟩) (fun s => homMk (S.incl s)) (fun s => homMk (T.π s)) ?_ ?_ (homMk c')
    (homMk e') ?_ ?_⟩
  · intro f g hfg
    induction f using Quotient.inductionOn with | _ f
    induction g using Quotient.inductionOn with | _ g
    exact Quotient.sound (S.nonempty_iso_of_incl fun s => Quotient.exact (hfg s))
  · intro f g hfg
    induction f using Quotient.inductionOn with | _ f
    induction g using Quotient.inductionOn with | _ g
    exact Quotient.sound ⟨(T.exists_whiskerRightIso fun s => (Quotient.exact (hfg s)).some).choose⟩
  · intro s
    change _ = (P s).coevaluation' ≫ _
    rw [← hc s]
    exact Quotient.sound (hc' s)
  · intro s
    change _ = _ ≫ (P s).evaluation'
    rw [← he s]
    exact Quotient.sound (he' s)

end FurtherProofs.MultifusionClassification
