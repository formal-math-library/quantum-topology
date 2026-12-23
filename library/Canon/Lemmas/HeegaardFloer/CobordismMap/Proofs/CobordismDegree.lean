/-
The degree of the map of a cobordism with a Spin^c structure.
-/
import Canon.Lemmas.HeegaardFloer.CobordismMap.Proofs.LinkTriple
import Canon.Lemmas.HeegaardFloer.CobordismMap.Proofs.OneHandle
import Canon.Lemmas.HeegaardFloer.CobordismMap.TriangleCount
import Canon.Lemmas.Manifold.LinkTrace.Cylinder
import Canon.Lemmas.FurtherProofs.FloerNaturality.Degrees.Proofs.MoveDegrees

/-!
# The degree of the map of a cobordism

In structures with torsion first Chern class the map of `HF⁺` that a cobordism `W` with a `Spin^c`
structure `s` induces raises the absolute degrees by `(c₁(s)² - 2 χ(W) - 3 σ(W)) / 4`.  This is the
property by which Ozsváth and Szabó characterise the absolute grading, together with the degree
zero of the three-sphere; `FloerAnalysis.IsAbsoluteGrading` asks for it on the pieces of cobordisms.

## Main results

* `FloerAnalysis.IsCobordismMap.shiftsDegree`: the degree.
-/

open scoped Manifold ContDiff Polynomial
open HeegaardFloer

noncomputable section

namespace FloerAnalysis

namespace IsCobordismMap

/-- **The number of a cylinder** is zero. -/
theorem hasNumber_cylinder {M : BordismB.ClosedOrientedManifold 3}
    {s : SpinCStructure (BordismB.cylinder M).orientation}
    {t t' : Manifold.VectorFieldClass (𝓡 3) M.carrier}
    (ht : HasTorsionChernClass M.orientation t) (hs : HasEnds s t t') :
    HasNumber (BordismB.cylinder M) s 0 := by
  obtain ⟨c, hc⟩ := Manifold.FramedSphere.exists_isLinkTraceWith_cylinder (k := 0) (m := 3) rfl M
    finZeroElim
  simpa using hasNumber_of_isLinkTraceWith ht hc (by simp) hs.1

variable {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg) {X X' : BasedThreeManifold}
  {t : X.SpinClass} {t' : X'.SpinClass} {n : FloerVertex X .plus t} {n' : FloerVertex X' .plus t'}
  {W : BordismB X.toClosedOrientedManifold X'.toClosedOrientedManifold}
  {s : SpinCStructure W.orientation} {F : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}
  (ht : HasTorsionChernClass X.orientation t) (ht' : HasTorsionChernClass X'.orientation t')
  (hn : 0 < n.diagram.genus) (hn' : 0 < n'.diagram.genus)
include hdeg ht ht' hn hn'

/-- **The degree of the map of two-handles** is the number of the cobordism. -/
theorem IsTwoHandleMap.exists_shiftsDegree (hs : HasEnds s t t') (h : IsTwoHandleMap W s F) :
    ∃ r, HasNumber W s r ∧ ShiftsDegree deg F r := by
  obtain ⟨r, T, c, h, e, hd, hW, hcs, hlow, hsub, hT, -, hcount⟩ := h
  obtain ⟨ρ, hρ⟩ := exists_hasNumber ht ht' hs
  exact ⟨ρ, hρ, hcount.shiftsDegree hdeg.cobordisms ht ht' hn
    (FloerTheory.TorsionGrading.gradingIndeterminacy_eq_zero ht _ subset_rfl)
    (hdeg.lifts _ t' hn' ht') hlow hT.1 fun ψ hψ =>
      IsLinkTriple.hasTriangleShift ⟨hW, hcs, hsub, hT⟩ hψ hρ⟩

end IsCobordismMap

open IsCobordismMap

/-- **The degree of the map of a cobordism**: for an absolute grading the map that `W` and `s`
induce is homogeneous of degree `(c₁(s)² - 2 χ(W) - 3 σ(W)) / 4`. -/
theorem IsCobordismMap.shiftsDegree {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
    {X X' : BasedThreeManifold} {t : X.SpinClass} {t' : X'.SpinClass} {n : FloerVertex X .plus t}
    {n' : FloerVertex X' .plus t'}
    {W : BordismB X.toClosedOrientedManifold X'.toClosedOrientedManifold}
    {s : SpinCStructure W.orientation} {F : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}
    (h : IsCobordismMap W s F) (ht : HasTorsionChernClass X.orientation t)
    (ht' : HasTorsionChernClass X'.orientation t') (hn : 0 < n.diagram.genus)
    (hn' : 0 < n'.diagram.genus) :
    HasEnds s t t' ∧ ∃ r, HasNumber W s r ∧ ShiftsDegree deg F r := by
  induction h with
  | move hs hM hF =>
    refine ⟨hs, 0, hasNumber_cylinder ht hs, fun q a hq _ => ?_⟩
    rw [add_zero]
    exact (FurtherProofs.FloerNaturality.hasPlusDegree_iff_of_isMoveMaps ht hdeg hM hF hn hn' q
      a).1 hq
  | handle hs hF =>
    refine ⟨hs, ?_⟩
    obtain hF | hF | hF := hF
    · exact IsOneHandleMap.exists_shiftsDegree hdeg ht ht' hn hs hF
    · exact hF.exists_shiftsDegree hdeg ht ht' hn hn' hs
    · exact IsThreeHandleMap.exists_shiftsDegree hdeg ht ht' hn' hs hF
  | comp hW hs hp hu _ _ ih₁ ih₂ =>
    obtain ⟨he₁, r₁, hr₁, hd₁⟩ := ih₁ ht (hu ht ht') hn hp
    obtain ⟨he₂, r₂, hr₂, hd₂⟩ := ih₂ (hu ht ht') ht' hp hn'
    obtain ⟨hr, he⟩ := HasNumber.add ht ht' hW ((hs _).1 rfl) (hu ht ht') he₁ he₂ hr₁ hr₂
    exact ⟨he, _, hr, hd₁.comp hd₂⟩

end FloerAnalysis

end
