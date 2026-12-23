import Canon.Lemmas.LanglandsTheory.CartanPosition.Position
import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.Fibre

/-!
# The orbits partition the rational points of the affine Grassmannian

For a connected reductive group the orbits of dominant cocharacters partition the rational points
of the fibre of the Grassmannian at a rational point of the curve, so the rational points of the
closure of an orbit are those whose position is below its cocharacter.

## Main results

* `LanglandsTheory.existsUnique_mem_orbitPoints`
* `LanglandsTheory.mem_orbitClosurePoints_iff`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra
open LanglandsStatement

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ)

/-- **The orbits of the dominant cocharacters partition the rational points of the fibre.** -/
theorem existsUnique_mem_orbitPoints (hH : IsReductive k H)
    {x : testScheme (CommAlgCat.of k k) ⟶ X} (b : (grassmannianGerbeAt (H := H) x).obj)
    (hb : Nonempty ((grassmannianGerbeAt (H := H) x).p.obj b ≅ CommAlgCat.of k k)) :
    ∃! l : Λ →+ ℤ, b ∈ pointsOver x (orbitPoints P x l) := by
  obtain ⟨e⟩ := hb
  simp only [mem_pointsOver_orbitPoints]
  refine existsUnique_hasPosition P hH b.obj.obj ?_
  let e' : b.obj.obj.point.chain.algebra ≃ₐ[k] k := CommAlgCat.algEquivOfIso e
  have : ⇑(algebraMap k b.obj.obj.point.chain.algebra) = e'.symm :=
    funext fun c => (e'.symm.commutes c).symm
  rw [this]
  exact e'.symm.bijective

/-- A point lies in one orbit only. -/
theorem eq_of_mem_orbitPoints (hH : IsReductive k H) {x : testScheme (CommAlgCat.of k k) ⟶ X}
    {b : (grassmannianGerbeAt (H := H) x).obj} {l m : Λ →+ ℤ}
    (hl : b ∈ pointsOver x (orbitPoints P x l)) (hm : b ∈ pointsOver x (orbitPoints P x m)) :
    l = m :=
  (existsUnique_mem_orbitPoints P hH b (nonempty_iso_of_mem_pointsOver hl)).unique hl hm

/-- A point of the orbit of `m` lies in the closure of the orbit of a dominant `l` exactly when
`m` is below `l`. -/
theorem mem_orbitClosurePoints_iff (hH : IsReductive k H)
    {x : testScheme (CommAlgCat.of k k) ⟶ X} {b : (grassmannianGerbeAt (H := H) x).obj}
    {l m : Λ →+ ℤ} (hl : P.IsDominant l) (hb : b ∈ pointsOver x (orbitPoints P x m)) :
    b ∈ pointsOver x (orbitClosurePoints P x l) ↔ P.DominanceLE m l := by
  rw [mem_pointsOver_orbitClosurePoints]
  exact ⟨fun ⟨_, μ, hμ, hbμ⟩ => eq_of_mem_orbitPoints P hH hb hbμ ▸ hμ, fun h => ⟨hl, m, h, hb⟩⟩

end LanglandsTheory

end
