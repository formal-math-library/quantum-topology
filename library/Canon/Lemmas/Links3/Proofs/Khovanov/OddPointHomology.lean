import Canon.Lemmas.Khovanov.Odd.AnticommutingHomology
import Canon.Lemmas.Khovanov.Odd.CubeVectorIso
import Canon.Lemmas.Khovanov.Odd.PointIndependence
import Canon.Lemmas.Links3.Proofs.Khovanov.OddSigns

/-!
# Odd Khovanov homology on the arcs of a diagram

The proofs of invariance of odd Khovanov homology work with the homology
`KhovanovOdd.pointHomology` of a cube on the arcs of a diagram. It is the official odd Khovanov
homology, in degrees that are not yet shifted by the numbers of crossings of the two signs.

## Main results

* `edgeMultiplier_eq`: the factor by which the proofs multiply at an edge of the cube is the
  official difference of circles at a split, and `1` at a merge.
* `nonempty_homology_equiv_pointHomology`: the two homologies are isomorphic, for all choices of
  arrows and signs.
-/

noncomputable section

open Diagram Function KhovanovOdd OddKhovanov

namespace Published3.Links.OddPointHomology

universe u

variable {D : PD}

/-- **The factor of an edge.** The factor of the proofs at an edge that splits a circle is the
official difference of the two new circles, and at the other edges it is `1`. -/
theorem edgeMultiplier_eq (R : Type u) [CommRing R] (a : Arrows D) (e : Edge D) :
    edgeMultiplier R a e.source e.target e.crossing =
      if e.IsSplit then splitDifference R a e else 1 := by
  rw [OddSigns.splitDifference_eq_ι_arrowDiff, ← castVec_arrowVec a (update_self ..)]
  rfl

/-- Signs that anticommute in the point model come from anticommuting signs on the edges. -/
theorem isAnticommuting_mul {k : D.Crossing → ZMod 4} {a : Arrows D} {κ : Edge D → ℤˣ}
    (hκ : IsEdgeUnit k a κ) {ε : D.State → D.Crossing → ℤˣ}
    (hε : IsOddSign ℤ D.circleOf (tailMark D k) (headMark D k) ε) :
    IsAnticommuting a fun e => ε e.source e.crossing * κ e := by
  intro f
  refine LinearMap.ext fun x => ?_
  have hinj : Injective (orsChain ℤ (D := D)) := fun x y hxy =>
    funext fun s => orsEmbed_injective s (congrFun hxy s)
  refine hinj ?_
  have hT : f.edge₄.target = f.edge₂.target := update_comm f.fst_ne_snd.symm _ _ _
  have hω : orsEmbed ℤ f.source (x f.source) ∈ pointSpace ℤ (D.circleOf f.source) :=
    (range_orsEmbed f.source).le ⟨_, rfl⟩
  have key := hε f.source f.fst f.snd f.fst_ne_snd f.source_fst f.source_snd _ hω
  have hu (u : ℤˣ) : (u : ℤ) * u = 1 := by rw [← Units.val_mul, Int.units_mul_self]; rfl
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, Face.path,
    Face.path', LinearMap.comp_apply, map_add, map_zsmul, map_zero, hκ.orsChain_edgeHom]
  rw [hT]
  simp only [show f.edge₂.source = f.edge₁.target from rfl,
    show f.edge₄.source = f.edge₃.target from rfl, Pi.single_eq_same]
  rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
  refine (congrArg (fun z => (Pi.single f.edge₂.target z :
    D.State → ExteriorAlgebra ℤ (D.Edge → ℤ))) (Eq.trans ?_ key)).trans (Pi.single_zero _)
  have hcoef (u v w t : ℤˣ) : ((u * v * (w * t) : ℤˣ) : ℤ) * ((t : ℤ) * v) = (u * w : ℤˣ) := by
    push_cast
    linear_combination (u * w : ℤ) * t * t * hu v + (u * w : ℤ) * hu t
  simp only [map_zsmul, smul_smul, hcoef]
  rfl

/-- All anticommuting signs give the same homology. -/
theorem nonempty_homology_equiv (R : Type u) [CommRing R] (o : D.Orientation) {a a' : Arrows D}
    {ε ε' : Edge D → ℤˣ} (hε : IsAnticommuting a ε) (hε' : IsAnticommuting a' ε') (i j : ℤ) :
    Nonempty (homology R D o a ε i j ≃ₗ[R] homology R D o a' ε' i j) := by
  obtain ⟨k, η, h, hk, e⟩ := exists_pointHomology_of_isAnticommuting R o a ε hε
  obtain ⟨k', η', h', hk', e'⟩ := exists_pointHomology_of_isAnticommuting R o a' ε' hε'
  obtain ⟨e₁⟩ := e i j
  obtain ⟨e₂⟩ := nonempty_pointHomology_equiv R hk hk' h h' (rawHeight ⟨D, o⟩ i)
    (rawDegree ⟨D, o⟩ j)
  obtain ⟨e₃⟩ := e' i j
  exact ⟨e₁.trans (e₂.trans e₃.symm)⟩

/-- **Homology.** For all arrows and anticommuting signs, the official homology of an oriented
diagram in bidegree `(i, j)` is the homology that the proofs use in bidegree
`(i + n₋, j - n₊ + 2 n₋)`, where `n₊` and `n₋` count the positive and the negative crossings. -/
theorem nonempty_homology_equiv_pointHomology (R : Type u) [CommRing R] (o : D.Orientation)
    {a : Arrows D} {ε : Edge D → ℤˣ} (hε : IsAnticommuting a ε) {k : D.Crossing → ZMod 4}
    {ty : Bool} {η : D.State → D.Crossing → ℤˣ} (h : IsPointSign D k ty η) (i j : ℤ) :
    Nonempty (homology R D o a ε i j ≃ₗ[R]
      pointHomology R h (i + (Finset.univ.filter fun c => D.sign o c = -1).card)
        (j - (Finset.univ.filter fun c => D.sign o c = 1).card +
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card)) := by
  obtain ⟨κ, hκ⟩ := exists_isEdgeUnit (k := k) a
  have hanti := isAnticommuting_mul hκ (h.isOddSign ℤ)
  obtain ⟨e₁⟩ := nonempty_homology_equiv R o hε hanti i j
  obtain ⟨e₂⟩ := hκ.nonempty_homologyEquiv (hκ.isOddSign (R := R) hanti) o i j
  obtain ⟨e₃⟩ := nonempty_homologyEquiv_of_involutions (isPointCube_marks D k)
    (isPointCube_marks D k) D.circleOf_surjective (hκ.isOddSign (R := R) hanti) (h.isOddSign R)
    (j - (Finset.univ.filter fun c => D.sign o c = 1).card +
      2 * (Finset.univ.filter fun c => D.sign o c = -1).card) (fun _ => LinearMap.id)
    (fun _ _ hx => ⟨hx, rfl⟩) (fun s c hc x _ => by
      simp only [cubeSign, hc, dite_true, LinearMap.id_apply, Pi.mul_apply, mul_assoc,
        Int.units_mul_self, mul_one])
    (i + (Finset.univ.filter fun c => D.sign o c = -1).card)
  exact ⟨e₁.trans (e₂.trans e₃)⟩

end Published3.Links.OddPointHomology
