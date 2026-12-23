import Canon.Lemmas.ClassicalLanglands.Curve.AffineLine
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.SectionValues

/-!
# A curve and a point on its diagonal

The commutativity constraint given by fusion is read off on the diagonal of the square of a smooth
connected curve.  Such a curve exists, for example the affine line, and its square has a rational
point on the diagonal.

## Main results

* `LanglandsSatake.exists_coord_eq`: a rational point on the diagonal.
* `LanglandsSatake.connectedSpace_affineLine`, `LanglandsSatake.isSeparated_affineLine`: the line.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.BeilinsonDrinfeld

namespace LanglandsSatake

/-- The square of a smooth connected curve has a rational point on the diagonal. -/
theorem exists_coord_eq {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [SmoothOfRelativeDimension 1 X.hom]
    [ConnectedSpace X.left] :
    ∃ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X (ULift.{u} Bool),
      coord z ⟨false⟩ = coord z ⟨true⟩ := by
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  obtain ⟨p, -⟩ := exists_ratPoint_mem (X := X) isClosed_univ Set.univ_nonempty
  exact ⟨tuple fun _ => p, by rw [coord_tuple, coord_tuple]⟩

variable (k : Type u) [Field k]

/-- The affine line over the ground field. -/
abbrev affineLine : Over (Spec (CommRingCat.of k)) := Over.mk (AffineLine.toBase k)

/-- The affine line is connected. -/
theorem connectedSpace_affineLine : ConnectedSpace (affineLine k).left :=
  inferInstanceAs (ConnectedSpace (PrimeSpectrum (MvPolynomial Unit k)))

/-- The affine line is separated. -/
theorem isSeparated_affineLine : IsSeparated (affineLine k).hom :=
  inferInstanceAs (IsSeparated (AffineLine.toBase k))

end LanglandsSatake

end
