/-
Lemmas only: the signed counts of discs and triangles respect the degrees of the corners.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.EndSigns.LowerUnit
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.SignedLeibniz
import Canon.Lemmas.FurtherProofs.IntegralNaturality.Associativity.TurnUnits

/-!
# Degrees of signed counts

In frames along the tori a generator has a degree modulo two, the parity of the half turns of its
angles.  A disc with a sign changes it by one, and at the corners of a triangle with a sign the
three degrees add up to the dimension (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Section 8.4).

## Main results

* `FurtherProofs.IntegralNaturality.endParity_of_signedDiscs_ne_zero`: discs.
* `FurtherProofs.IntegralNaturality.endParity_of_signedTriangles_ne_zero`: triangles.
-/

open Set HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerTheory.TriangleLevels (signedDiscs signedTriangles)
open FloerTheory.RectangleSigns (exists_evenFraming_of_triangleSign triangleParity_eq_of_framing)
open FarFloer.ContactIndependence (TriangleOrientation)
open FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.IntegralNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {p : D.Surface}

/-- **A signed count of discs that is not zero changes the degree.** -/
theorem endParity_of_signedDiscs_ne_zero
    {G : Orientation.FramedTori (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
    (hG : G.ExtendsLocally) {𝒥 : Set D.PathOn}
    (h𝒥 : ∀ J ∈ 𝒥, IsTamedPath (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) J)
    {o : CoherentOrientation 𝒥 (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
    {J : D.PathOn} {x y : D.Generator i j} {n : ℤ} (h : signedDiscs o J p x y n ≠ 0) :
    endParity (G.angle y.1) = endParity (G.angle x.1) + 1 := by
  obtain ⟨t, ht⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero h)
  have e := endParity_add_of_levels (even_one_add_levels_of_diskSign_ne_zero o hG h𝒥 ht)
  linear_combination e - endParity (G.angle x.1) * CharTwo.two_eq_zero (R := ZMod 2)

/-- **At the corners of a signed count of triangles that is not zero** the degrees add up to the
dimension. -/
theorem endParity_of_signedTriangles_ne_zero
    {s : (Fin D.d → ℝ) → (Fin D.d → ℝ) → SignFunction D.d}
    {t : (Fin D.d → ℝ) → (Fin D.d → ℝ) → (Fin D.d → ℝ) → SignFunction D.d}
    (ht : IsTriangleSignSystem s t)
    {F : FramedTriple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l))} (hF : F.ExtendsLocally) {𝒥ab 𝒥bc 𝒥ac : Set D.PathOn}
    {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
    {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
    {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
    {Jab Jbc Jac : D.PathOn} {𝒦 : Set D.FamilyOn} {G : Set (D.Generator i j)}
    {o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G} {K : D.FamilyOn}
    (hK : IsTamedTriangleFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) K) {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} {n : ℤ} (h : signedTriangles o K p x y v n ≠ 0) :
    endParity (F.ac.angle v.1) = endParity (F.ab.angle x.1) + endParity (F.bc.angle y.1) + D.d := by
  obtain ⟨A, hA⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero h)
  obtain ⟨r, b, hr, hb, he⟩ := exists_evenFraming_of_triangleSign o hA
  have e := (triangleParity_eq_of_framing ht (fun a b c ha hb hc S f hS hf =>
    triangleParity_eq ha hb hc hS hf) hF hK hr hb).trans (ZMod.natCast_eq_zero_iff_even.2 he)
  linear_combination e - (endParity (F.ab.angle x.1) + endParity (F.bc.angle y.1) + D.d) *
    CharTwo.two_eq_zero (R := ZMod 2)

end FurtherProofs.IntegralNaturality
