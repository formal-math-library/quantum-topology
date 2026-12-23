/-
The homology of foams in the predicate on `gl₂` lasagna algebras.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Lemmas.Knot.ConnectedSum

/-!
# The foam readings of `gl₂` lasagna algebras

The predicate `Lasagna.Theory.IsKhRTwo` asks for isomorphisms with the homology of `gl₂` foams that
carry cobordisms in shells to the maps of movies.  The algebra of foam homology has them.

## Main results

* `Lasagna.isVerticalMirror_mirror_iff`, `Lasagna.isUprightShellOf_iff`,
  `Lasagna.foamDegree_eq_framedDegree`: the two ways to say that a link is framed vertically, that a
  cobordism is put in a shell, and how the framing moves the degrees.
* `Lasagna.exists_foamReading`: the algebra of foam homology has a functorial foam reading.
-/

open scoped Manifold ContDiff
open Knot

noncomputable section

namespace Lasagna

/-- The vertically framed mirror image of the mirror image of a link is the link itself. -/
theorem isVerticalMirror_mirror_iff {n : ℕ} {K : SphereLink}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    IsVerticalMirror K L.mirror ↔ IsVerticalLink K L := by
  rw [IsVerticalMirror, Link.mirror_mirror]
  rfl

/-- The point of the mirrored shell over the mirror image of a point is the point over it. -/
theorem shellPoint_mirrorMap (q : EuclideanSpace ℝ (Fin 3) × ℝ) :
    shellPoint (mirrorMap q.1, q.2) = radialPoint q := by
  have h : mirrorMap (mirrorMap q.1) = q.1 := by
    ext i
    fin_cases i <;> simp [mirrorMap_apply]
  simp [shellPoint, radialPoint, h]

/-- A diagram is a cobordism in a shell, with its orientation, in the sense of both notions. -/
theorem isUprightShellOf_iff {K K' : SphereLink} {D : Diagram (fun _ : Unit => K) K'} {m m' : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'}
    {S : LinkCobordism L L'} : D.IsUprightShellOf S ↔ FoamCat.IsOrientedShellOver D S := by
  have h : (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => shellPoint (mirrorMap q.1, q.2)) =
      radialPoint := funext shellPoint_mirrorMap
  unfold Diagram.IsUprightShellOf FoamCat.IsOrientedShellOver Diagram.IsShellOver
    FoamCat.OrientsShell
  rw [h, and_assoc]

/-- The bidegree of foam homology for the framed link is that of the algebras for every `N`. -/
theorem foamDegree_eq_framedDegree (X : FoamCat.DrawnLink) (p : ℤ × ℤ) :
    foamDegree X p = FoamCat.framedDegree 2 X p := by
  simp [foamDegree, FoamCat.framedDegree]

/-- The algebra of foam homology has a functorial foam reading. -/
theorem exists_foamReading {k : Type} [CommRing k] {A : Theory.{0} k 2}
    (hA : FoamCat.IsFoamKhRAlgebra A) : ∃ e : A.FoamReading, e.IsFunctorial := by
  obtain ⟨e, -, -, he⟩ := hA
  let e' : A.FoamReading := fun X K hK p => (e X K (isVerticalMirror_mirror_iff.1 hK) p).trans
    (LinearEquiv.ofEq _ _ (congrArg _ (foamDegree_eq_framedDegree X p).symm))
  have he' (X : FoamCat.DrawnLink) (K : SphereLink) (hK : IsVerticalMirror K X.link.mirror)
      (p : ℤ × ℤ) (x : A.space K p) :
      (e' X K hK p x).1 = (e X K (isVerticalMirror_mirror_iff.1 hK) p x).1 :=
    LinearEquiv.coe_ofEq_apply (congrArg _ (foamDegree_eq_framedDegree X p).symm) _
  refine ⟨e', fun X Y K K' hK hK' S f E hE hf p x => (he' Y K' hK' _ _).trans ?_⟩
  exact (he X Y K K' _ _ S f E (isUprightShellOf_iff.1 hE) hf p x).trans
    (congrArg f (he' X K hK p x).symm)

end Lasagna

end
