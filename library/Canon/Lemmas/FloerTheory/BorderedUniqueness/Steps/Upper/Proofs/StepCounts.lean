/-
Lemmas only: the matrices of a step on the matched generators as counts on the capped pieces.
-/
import Canon.Lemmas.FloerApplications.Based.HS.SmallTranslateIso
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Finger.Proofs.Entries
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Counts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.Nearby
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.Transfer

/-!
# The matrices of a step are counts

An entry that counts triangles of a family, or discs of a path, with units at the related
generators is one there, and where it is not zero the triangle or disc gives a non-negative
domain off the basepoint.

## Main results

* `FloerTheory.BorderedUniqueness.HasTriangleUnits.exists_nhds`: units near the complex structure.
* `FloerTheory.BorderedUniqueness.isTriangleCount_of_ncard`: triangles.
* `FloerTheory.BorderedUniqueness.isDiscCount_of_hatMatrix`: discs.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {Qw : Set (GluedSurface L H)}
  {a a' : Fin H.genus → Circle → GluedSurface L H}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- **Units near the complex structure.** -/
theorem HasTriangleUnits.exists_nhds {h : IsRightNode L H Qw a} {h' : IsRightNode L H Qw a'}
    {hxx : CurveFamily.Crosses (S := (gluedBased L H).Surface) a a'}
    {h3 : ∀ i, circleSet (cappedBased L H i).lower ∩ circleSet a ∩ circleSet a' = ∅}
    {θ : Fin H.genus → GluedSurface L H}
    {R : Fin 2 → SymmetricProductSpace (GluedSurface L H) H.genus →
      SymmetricProductSpace (GluedSurface L H) H.genus → Prop}
    (htri : HasTriangleUnits h h' hxx h3 θ R) (i : Fin 2)
    (Δ : MultiAnalyticData (withTriple (isDiagramFamily_lower (cappedBased L H i))
      (capped_of_node h i).1 (capped_of_node h' i).1 (capped_of_node h i).2.1 hxx
      (capped_of_node h' i).2.1 (h3 i)))
    {T : ℝ} (hT : 1 ≤ T) :
    ∃ O ∈ nhds (X := EndomorphismFamily 𝓘(ℝ, Fin H.genus → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface H.genus))
        (fun _ => complexStructure (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
      ∃ N ∈ nhds (X := EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
          (SymmetricProductSpace (gluedBased L H).Surface H.genus))
          (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
      ∀ J ∈ N, ∀ J' ∈ N, ∀ J'' ∈ N, (Δ.pairData 0 1 (by decide)).IsPath J →
        (Δ.pairData 0 1 (by decide)).IsPath J' → (Δ.pairData 0 1 (by decide)).IsPath J'' →
        ∀ K ∈ O, IsTriangleFamily (S := (cappedBased L H i).Surface)
          (range ∘ (cappedBased L H i).lower) (range ∘ a) (range ∘ a')
          Δ.marked Δ.nearDiagonal Δ.metric J J' J'' T K →
        ∀ (z : (withCircles (isDiagramFamily_lower (cappedBased L H i))
            (capped_of_node h i).1 (capped_of_node h i).2.1).Generator)
          (z' : (withCircles (isDiagramFamily_lower (cappedBased L H i))
            (capped_of_node h' i).1 (capped_of_node h' i).2.1).Generator), R i z.1 z'.1 →
          (rigidTriangles (S := (gluedBased L H).Surface) (range ∘ (cappedBased L H i).lower)
            (range ∘ a) (range ∘ a') (cappedBased L H i).w K z.1
            (SymmetricProductSpace.mk θ) z'.1).ncard = 1 :=
  exists_nhds_of_forall_seq Δ 0 1 2 T (htri i Δ T hT)

/-- **Counts of triangles.** -/
theorem isTriangleCount_of_ncard {h : IsRightNode L H Qw a} {h' : IsRightNode L H Qw a'}
    {hxx : CurveFamily.Crosses (S := (gluedBased L H).Surface) a a'}
    {h3 : ∀ i, circleSet (cappedBased L H i).lower ∩ circleSet a ∩ circleSet a' = ∅}
    {θ : Fin H.genus → GluedSurface L H}
    {R : Fin 2 → SymmetricProductSpace (GluedSurface L H) H.genus →
      SymmetricProductSpace (GluedSurface L H) H.genus → Prop} {A : Type} {eL : A → L.Generator}
    {G : Matrix (MatchedGenerator L h.diagram eL) (MatchedGenerator L h'.diagram eL) (ZMod 2)}
    {M : Set (GluedSurface L H)}
    (Δ : (i : Fin 2) → MultiAnalyticData (withTriple (isDiagramFamily_lower (cappedBased L H i))
      (capped_of_node h i).1 (capped_of_node h' i).1 (capped_of_node h i).2.1 hxx
      (capped_of_node h' i).2.1 (h3 i)))
    (hM : ∀ i, (Δ i).marked = M)
    {J J' J'' : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus)} {T : ℝ}
    {K : EndomorphismFamily 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus)}
    (hK : ∀ i, IsTriangleFamily (S := (cappedBased L H i).Surface)
      (range ∘ (cappedBased L H i).lower) (range ∘ a) (range ∘ a') M (Δ i).nearDiagonal
      (Δ i).metric J J' J'' T K)
    (hG : ∀ (i : Fin 2) y y' (t t' : Fin H.genus → GluedSurface L H),
      i ∈ h.diagram.occupied y.1 → i ∈ h'.diagram.occupied y'.1 →
      range t = right L H '' y.1.1 → range t' = right L H '' y'.1.1 →
      G y y' = ((rigidTriangles (S := (gluedBased L H).Surface)
        (range ∘ (cappedBased L H i).lower) (range ∘ a) (range ∘ a')
        (cappedBased L H i).w K (SymmetricProductSpace.mk t) (SymmetricProductSpace.mk θ)
        (SymmetricProductSpace.mk t')).ncard : ZMod 2))
    (hunit : ∀ (i : Fin 2) (z : (withCircles (isDiagramFamily_lower (cappedBased L H i))
        (capped_of_node h i).1 (capped_of_node h i).2.1).Generator)
      (z' : (withCircles (isDiagramFamily_lower (cappedBased L H i))
        (capped_of_node h' i).1 (capped_of_node h' i).2.1).Generator), R i z.1 z'.1 →
      (rigidTriangles (S := (gluedBased L H).Surface) (range ∘ (cappedBased L H i).lower)
        (range ∘ a) (range ∘ a') (cappedBased L H i).w K z.1
        (SymmetricProductSpace.mk θ) z'.1).ncard = 1) :
    IsTriangleCount h h' θ R eL G := by
  intro i y y' z z' hy hy' hz hz'
  obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective z.1
  obtain ⟨t', ht'⟩ := SymmetricProductSpace.mk_surjective z'.1
  have key := hG i y y' t t' hy hy' (hz t ht) (hz' t' ht')
  erw [ht, ht'] at key
  refine ⟨fun hR => ?_, fun hne => ?_⟩
  · rw [key]
    exact (congrArg Nat.cast (hunit i z z' hR)).trans Nat.cast_one
  · obtain ⟨u, hu⟩ := nonempty_of_ncard_ne_zero fun h0 =>
      hne (key.trans ((congrArg Nat.cast h0).trans Nat.cast_zero))
    obtain ⟨ψ, hw, -, hu⟩ := hu
    obtain ⟨f, hf, hfw, hnn, -⟩ := HS.exists_nonneg_domain_of_mem_moduli (Δ i) (i := 0) (j := 1)
      (l := 2) (Jab := J) (Jbc := J') (Jac := J'') (T := T) (K := K)
      (by rw [hM i]; exact hK i) hw hu
    exact ⟨f, hf, hfw, hnn⟩

/-- **Counts of discs.** -/
theorem isDiscCount_of_hatMatrix {h : IsRightNode L H Qw a}
    {R : Fin 2 → SymmetricProductSpace (GluedSurface L H) H.genus →
      SymmetricProductSpace (GluedSurface L H) H.genus → Prop} {A : Type} {eL : A → L.Generator}
    {dR : Matrix (MatchedGenerator L h.diagram eL) (MatchedGenerator L h.diagram eL) (ZMod 2)}
    {J : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus)}
    (D : (i : Fin 2) → AnalyticData (withCircles (isDiagramFamily_lower (cappedBased L H i))
      (capped_of_node h i).1 (capped_of_node h i).2.1))
    (hJ : ∀ i, (D i).IsPath J)
    (hdR : ∀ (i : Fin 2) y y' (z z' : (cappedBased L h.diagram i).Generator),
      i ∈ h.diagram.occupied y.1 → i ∈ h.diagram.occupied y'.1 →
      (∀ t, SymmetricProductSpace.mk t = z.1 → range t = right L H '' y.1.1) →
      (∀ t, SymmetricProductSpace.mk t = z'.1 → range t = right L H '' y'.1.1) →
      dR y y' = hatMatrix (cappedBased L h.diagram i) J z z')
    (hunit : ∀ (i : Fin 2) (z z' : (withCircles (isDiagramFamily_lower (cappedBased L H i))
        (capped_of_node h i).1 (capped_of_node h i).2.1).Generator), R i z.1 z'.1 →
      hatMatrix (withCircles (isDiagramFamily_lower (cappedBased L H i))
        (capped_of_node h i).1 (capped_of_node h i).2.1) J z z' = 1) :
    IsDiscCount h R eL dR := by
  intro i y y' z z' hy hy' hz hz'
  have hT : torus (range ∘ a) = torus (range ∘ (cappedBased L h.diagram i).upper) :=
    torus_eq_of_perm (S := GluedSurface L H) (π := Equiv.refl _)
      fun k => (range_upper_cappedDiagram h i k).symm
  have hmem : ∀ w : (withCircles (isDiagramFamily_lower (cappedBased L H i))
      (capped_of_node h i).1 (capped_of_node h i).2.1).Generator,
      w.1 ∈ torus (range ∘ (cappedBased L h.diagram i).lower) ∩
        torus (range ∘ (cappedBased L h.diagram i).upper) := fun w => ⟨w.2.1, hT.le w.2.2⟩
  have key := hdR i y y' ⟨z.1, hmem z⟩ ⟨z'.1, hmem z'⟩ hy hy' hz hz'
  rw [← hatMatrix_cappedDiagram h i J ⟨z.1, hmem z⟩ ⟨z'.1, hmem z'⟩ z z' rfl rfl] at key
  exact ⟨fun hR => key.trans (hunit i z z' hR), fun hne =>
    Finger.exists_domain_of_hatMatrix_ne_zero (D i) (hJ i) (key ▸ hne)⟩

end FloerTheory.BorderedUniqueness
