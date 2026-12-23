/-
The calculus condition out of a sum of two representable diagrams.
-/
import Canon.HigherFusion.Ribbon.FixedPoint
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Restriction out of sums of two diagrams of sets

The coherent transformations out of the pointwise sum of two diagrams of sets are the pairs of
transformations out of the two.  So if restriction along a functor is a weak equivalence out of
each, it is one out of the sum, in particular out of the sum of two representable diagrams of
framed pictures.

## Main results

* `HigherFusion.isWeakEquivalence_reindex_sum`
* `HigherFusion.isWeakEquivalence_reindex_pair`
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat

noncomputable section

namespace HigherFusion

variable {D E : Type} [SmallCategory D] [SmallCategory E]

/-- The pointwise sum of two diagrams of sets. -/
def pairSum (P Q : D ⥤ Type) : D ⥤ Type where
  obj d := P.obj d ⊕ Q.obj d
  map f := ↾(Sum.map (fun x => P.map f x) fun x => Q.map f x)
  map_id d := by ext (x | x) <;> simp
  map_comp f g := by ext (x | x) <;> simp

/-- The inclusion of the first summand. -/
def pairSum.inl (P Q : D ⥤ Type) : P ⟶ pairSum P Q where
  app _ := ↾Sum.inl
  naturality _ _ _ := rfl

/-- The inclusion of the second summand. -/
def pairSum.inr (P Q : D ⥤ Type) : Q ⟶ pairSum P Q where
  app _ := ↾Sum.inr
  naturality _ _ _ := rfl

/-- Restricting transformations out of a sum to the two summands. -/
def pairSum.split (P Q : D ⥤ Type) (G : D ⥤ SSet.{0}) :
    coherentNat (pairSum P Q ⋙ discrete) G ⟶
      coherentNat (P ⋙ discrete) G ⊗ coherentNat (Q ⋙ discrete) G :=
  lift (coherentNat.precomp (Functor.whiskerRight (pairSum.inl P Q) discrete) G)
    (coherentNat.precomp (Functor.whiskerRight (pairSum.inr P Q) discrete) G)

/-- The transformations out of a sum are the pairs of those out of the summands. -/
theorem pairSum.isIso_split (P Q : D ⥤ Type) (G : D ⥤ SSet.{0}) :
    IsIso (pairSum.split P Q G) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun c => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro φ ψ h
    refine Subtype.ext (funext fun n => funext fun σ => ?_)
    ext q ⟨x, r⟩
    rcases x with x | x
    · exact congrArg (fun p => (p.1.1 n σ).app q (x, r)) h
    · exact congrArg (fun p => (p.2.1 n σ).app q (x, r)) h
  · rintro ⟨φ, ψ⟩
    let χ : CoherentFamily (pairSum P Q ⋙ discrete) G (SSet.stdSimplex.obj c.unop) := fun n σ =>
      discreteDesc (Sum.elim
        (fun x => lift (SSet.const (Y := discrete.obj (P.obj σ.left)) x) (𝟙 _) ≫ φ.1 n σ)
        fun x => lift (SSet.const (Y := discrete.obj (Q.obj σ.left)) x) (𝟙 _) ≫ ψ.1 n σ)
    have hχ : χ.IsCoherent := fun k n θ σ => by
      ext q ⟨x, r⟩
      rcases x with x | x
      · exact congrArg (fun f => f.app q (x, r)) (φ.2 k n θ σ)
      · exact congrArg (fun f => f.app q (x, r)) (ψ.2 k n θ σ)
    refine ⟨⟨χ, hχ⟩, Prod.ext (Subtype.ext (funext fun n => funext fun σ => ?_))
      (Subtype.ext (funext fun n => funext fun σ => ?_))⟩ <;>
    · ext q ⟨x, r⟩
      rfl

/-- If restriction along a functor is a weak equivalence out of two diagrams of sets, it is one
out of their sum. -/
theorem isWeakEquivalence_reindex_sum (Φ : E ⥤ D) {P Q : D ⥤ Type} {G : D ⥤ SSet.{0}}
    (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hP : IsWeakEquivalence (coherentNat.reindex Φ (P ⋙ discrete) G))
    (hQ : IsWeakEquivalence (coherentNat.reindex Φ (Q ⋙ discrete) G)) :
    IsWeakEquivalence (coherentNat.reindex Φ (pairSum P Q ⋙ discrete) G) := by
  have := pairSum.isIso_split P Q G
  have := pairSum.isIso_split (Φ ⋙ P) (Φ ⋙ Q) (Φ ⋙ G)
  have k : ∀ (R : D ⥤ Type), SSet.KanComplex (coherentNat (R ⋙ discrete) G) :=
    fun _ => coherentNat.kanComplex_of_kanComplex hG
  have k' : ∀ (R : E ⥤ Type), SSet.KanComplex (coherentNat (R ⋙ discrete) (Φ ⋙ G)) :=
    fun _ => coherentNat.kanComplex_of_kanComplex fun _ => hG _
  have := k P
  have := k Q
  have : SSet.KanComplex (coherentNat (Φ ⋙ P ⋙ discrete) (Φ ⋙ G)) := k' (Φ ⋙ P)
  have : SSet.KanComplex (coherentNat (Φ ⋙ Q ⋙ discrete) (Φ ⋙ G)) := k' (Φ ⋙ Q)
  have e : coherentNat.reindex Φ (pairSum P Q ⋙ discrete) G ≫
      pairSum.split (Φ ⋙ P) (Φ ⋙ Q) (Φ ⋙ G) = pairSum.split P Q G ≫
        (coherentNat.reindex Φ (P ⋙ discrete) G ⊗ₘ coherentNat.reindex Φ (Q ⋙ discrete) G) := rfl
  have h := (isWeakEquivalence_of_isIso (pairSum.split P Q G)).comp
    (isWeakEquivalence_tensorHom_of_kanComplex hP hQ)
  rw [← e] at h
  exact (isWeakEquivalence_of_isIso (pairSum.split (Φ ⋙ P) (Φ ⋙ Q) (Φ ⋙ G))).of_comp_right h

/-- If restriction to the operators of cells loses nothing out of each framed picture cell, it
loses nothing of the coherent transformations out of the sum of the pictures into two cells. -/
theorem isWeakEquivalence_reindex_pair {G : FramedPictureCellᵒᵖ ⥤ SSet.{0}}
    (hG : ∀ K, SSet.KanComplex (G.obj K))
    (h : ∀ K : FramedPictureCell, IsWeakEquivalence (coherentNat.reindex BoxCell.toFramed.op
      (yoneda.obj K ⋙ SimplicialObject.const Type) G)) (K L : FramedPictureCell) :
    IsWeakEquivalence (coherentNat.reindex BoxCell.toFramed.op
      (pairSum (yoneda.obj K) (yoneda.obj L) ⋙ SimplicialObject.const Type) G) :=
  isWeakEquivalence_reindex_sum _ hG (h K) (h L)

end HigherFusion
