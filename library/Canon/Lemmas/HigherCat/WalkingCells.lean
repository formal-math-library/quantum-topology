import Canon.Lemmas.HigherCat.CoherentReindexEval
import Canon.Lemmas.HigherCat.GlobularYoneda

/-!
# The coherent Yoneda lemma for the walking cells

Evaluation at the generic cell is a weak homotopy equivalence from the space of homotopy coherent
maps out of the walking cell of multi-index `k` to the level `k` of an n-fold Segal space with Kan
complexes as levels.

## Main results

* `HigherCat.isWeakEquivalence_evalAt_genericCell`
-/

open CategoryTheory Simplicial MonoidalCategory Opposite

namespace HigherCat

variable {n : ℕ} (k : Fin n → SimplexCategory)

/-- The generic cell of the walking cell. -/
def NUpleSimplicialSpace.genericCell :
    (((NUpleSimplicialSpace.cell.{0} n).obj k).obj (op k)) _⦋0⦌ :=
  ULift.up (Quot.mk _ (𝟙 k))

/-- The walking cell is the collapse of the represented n-uple simplicial set over objects. -/
def pairsIsoCell : GlobularYoneda.pairs (C := Discrete PUnit.{1}) ⟨⟨⟩⟩ k Set.univ ⋙ discrete ≅
    CategoryTheory.Prod.snd (Discrete PUnit.{1}) (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} n).obj k where
  hom :=
    { app := fun d =>
        { app := fun c => ↾fun x => ULift.up (Quot.lift (Quot.mk _) (fun _ _ h =>
            h.elim (congrArg _) fun ⟨p, _, hp, hc⟩ => Quot.sound ⟨p.1, hp, p.2, hc⟩) x.2)
          naturality := fun _ _ _ => rfl }
      naturality := by
        rintro d d' u
        ext c ⟨γ, ⟨f⟩⟩
        rfl }
  inv :=
    { app := fun d =>
        { app := fun c => ↾fun x =>
            ((⟨⟨Subsingleton.elim _ _⟩⟩ : (⟨⟨⟩⟩ : Discrete PUnit.{1}) ⟶ d.1), Quot.map (fun f => f)
              (fun _ _ ⟨i, hi, c, hc⟩ => Or.inr ⟨⟨i, c⟩, trivial, hi, hc⟩) x.down)
          naturality := fun _ _ _ => rfl }
      naturality := by
        rintro d d' u
        ext c ⟨⟨f⟩⟩
        rfl }
  hom_inv_id := by
    ext d c ⟨γ, ⟨f⟩⟩
    exact Prod.ext (Subsingleton.elim _ _) rfl
  inv_hom_id := by
    ext d c ⟨⟨f⟩⟩
    rfl

/-- **The coherent Yoneda lemma for the walking cells**: into an n-fold Segal space with Kan
complexes as levels, evaluation at the generic cell is a weak homotopy equivalence. -/
theorem isWeakEquivalence_evalAt_genericCell {X : NUpleSimplicialSpace.{0} n}
    (hK : ∀ K, SSet.KanComplex (X.obj K)) (hX : IsNFoldSegal X) :
    IsWeakEquivalence (coherentNat.evalAt (G := X) (op k)
      (NUpleSimplicialSpace.genericCell k)) := by
  let p := CategoryTheory.Prod.snd (Discrete PUnit.{1}) (Fin n → SimplexCategory)ᵒᵖ
  let F := (NUpleSimplicialSpace.cell.{0} n).obj k
  have h := GlobularYoneda.isWeakEquivalence_evalAt_point (C := Discrete PUnit.{1}) (e := ⟨⟨⟩⟩)
    (G := p ⋙ X) k (fun d => hK d.2) fun i l m => hX.2 i l m
  have : IsIso (coherentNat.reindex p F X) :=
    ⟨coherentNat.reindex (CategoryTheory.Prod.sectR ⟨⟨⟩⟩ _) (p ⋙ F) (p ⋙ X), rfl, rfl⟩
  have : IsIso (coherentNat.precomp (pairsIsoCell k).hom (p ⋙ X)) :=
    ⟨coherentNat.precomp (pairsIsoCell k).inv _,
      by rw [← coherentNat.precomp_comp, Iso.inv_hom_id, coherentNat.precomp_id],
      by rw [← coherentNat.precomp_comp, Iso.hom_inv_id, coherentNat.precomp_id]⟩
  have h' := (isWeakEquivalence_of_isIso (coherentNat.precomp (pairsIsoCell k).hom
    (p ⋙ X))).comp h
  rw [coherentNat.precomp_evalAt] at h'
  have e : coherentNat.reindex p F X ≫ coherentNat.evalAt (F := p ⋙ F) (G := p ⋙ X)
      ((⟨⟨⟩⟩, op k) : Discrete PUnit.{1} × _) (NUpleSimplicialSpace.genericCell k) =
        coherentNat.evalAt (F := F) (G := X) (op k) (NUpleSimplicialSpace.genericCell k) :=
    coherentNat.reindex_evalAt p F X (⟨⟨⟩⟩, op k) _
  exact e ▸ (isWeakEquivalence_of_isIso (coherentNat.reindex p F X)).comp h'

end HigherCat
