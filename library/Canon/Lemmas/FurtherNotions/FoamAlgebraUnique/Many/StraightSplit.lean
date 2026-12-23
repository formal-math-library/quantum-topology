/-
Two lasagna algebras of foam homology agree on straight split diagrams.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Basic
import Canon.Lemmas.FurtherProofs.SplitProduct.HomologyProduct

/-!
# Straight split diagrams of two algebras of foam homology

Every two homogeneous classes of drawn links side by side have a split product.  So maps between two
lasagna algebras of foam homology that keep the classes of drawn links commute with the values of
straight split diagrams: both algebras put foams side by side.

## Main result

* `FoamCat.evaluate_comm_of_isStraightSplit`: the theorem.
-/

open FurtherTheory.TreeChart Lasagna FurtherProofs.SplitProduct

noncomputable section

namespace FoamCat

/-- **Straight split diagrams** have the same values in two algebras of foam homology. -/
theorem evaluate_comm_of_isStraightSplit {k : Type} [CommRing k] {N : ℕ} {A B : Theory.{0} k N}
    {e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
      ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p)}
    {e' : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
      ∀ p : ℤ × ℤ, B.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p)}
    (he : IsReading A e) (he' : IsReading B e') (θ : ∀ K p, A.space K p →ₗ[k] B.space K p)
    (hθ : ∀ X K hK p x, (e' X K hK p (θ K p x)).1 = (e X K hK p x).1)
    {X Y Z : DrawnLink} {L : Bool → SphereLink} {T : SphereLink}
    (hX : IsVerticalLink (L false) X.link) (hY : IsVerticalLink (L true) Y.link)
    (hZ : IsVerticalLink T Z.link) {E : Diagram L T} (hu : IsSplitUnion X Y Z)
    (hE : IsStraightSplit E) (d : Bool → ℤ × ℤ) (v : ∀ b, A.space (L b) (d b)) :
    θ T _ (A.evaluate E d v) = B.evaluate E d fun b => θ (L b) (d b) (v b) := by
  have hz := isSplitProduct_splitMul N k hu.2.2.2.1 X.uncoloured Y.uncoloured Z.uncoloured
    (e X _ hX _ (v false)).2 (e Y _ hY _ (v true)).2
  refine (e' Z T hZ _).injective (Subtype.ext ((hθ Z T hZ _ _).trans
    ((he.split X Y Z L T hX hY hZ E hu hE d v _ hz).trans
      (he'.split X Y Z L T hX hY hZ E hu hE d _ _ ?_).symm)))
  rwa [hθ, hθ]

end FoamCat

end
