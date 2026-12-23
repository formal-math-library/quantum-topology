/-
The hat knot Floer homology of a link is not read with every system of orientations.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.Assembly
import Canon.Lemmas.Grid.PresentationExists
import Canon.Lemmas.FurtherNotions.KnotFloer.RelativeGrading
import Canon.Models.FurtherNotions.KnotFloer.HandleUnknotHomology
import Canon.Models.FurtherNotions.KnotFloer.UnlinkKnotification

/-!
# Systems of orientations with torsion

The hat knot Floer homology of a link is read with the systems of orientations for which the
homology of the connected sum `Y` of copies of `S² × S¹` is free.  This condition is needed.  The
unlink with two components becomes the unknot of `S² × S¹`, which has a diagram with two generators
and two disks from the one to the other.  For some coherent systems of orientations the disks
cancel, and the homology has rank two.  For the others they add up, and the upper generator is not
a cycle.

## Main results

* `FurtherNotions.KnotFloer.exists_orientations_isEmpty_linearEquiv`: a coherent system of orientations
  that does not give the homology of a link.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

noncomputable section

namespace FurtherNotions.KnotFloer

/-- Without a differential there is homology in the bidegree of every generator. -/
theorem nontrivial_piece_of_eq_zero {G : Type*} {δ : Module.End ℤ (G →₀ ℤ)} (hδ : δ = 0)
    (M A : G → ℤ) (s : G) : Nontrivial (IsHatHomology.piece δ M A (M s) (A s)) := by
  have : Nonempty {x | M x = M s ∧ A x = A s} := ⟨s, rfl, rfl⟩
  obtain ⟨e⟩ := nonempty_cyclesModBoundaries_equiv (d := δ) (S := {x | M x = M s ∧ A x = A s})
    (B := {x | M x = M s + 1 ∧ A x = A s}) (by simp [hδ]) (by simp [hδ])
  exact e.toEquiv.nontrivial

/-- On two generators of different degrees the homology vanishes in the bidegree of the first if the
differential sends it to a multiple of the second other than zero. -/
theorem subsingleton_piece_of_eq_smul {G : Type*} {s t : G} (hG : ∀ x, x = s ∨ x = t)
    {δ : Module.End ℤ (G →₀ ℤ)} {n : ℤ} (hn : n ≠ 0)
    (hδ : δ = n • (Finsupp.lsingle t ∘ₗ Finsupp.lapply s)) {M : G → ℤ} (hM : M t ≠ M s)
    (A : G → ℤ) : Subsingleton (IsHatHomology.piece δ M A (M s) (A s)) := by
  refine subsingleton_cyclesModBoundaries fun c hS hc => ⟨0, zero_mem _, ?_⟩
  rw [map_zero, eq_comm]
  refine Finsupp.ext fun x => ?_
  rcases hG x with rfl | rfl
  · have := DFunLike.congr_fun ((LinearMap.congr_fun hδ c).symm.trans hc) t
    simpa [hn] using this
  · by_contra hx
    exact hM (hS (Finsupp.mem_support_iff.2 hx)).1

open HandleUnknot FurtherTheory.OrientationSystems.SphereCircle ComparisonTheorems.HatHomology

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- **The homology of a link depends on the system of orientations.**  There are a link `L` with two
components, an admissible diagram of its knot `κ(L)` in `S² × S¹` and a coherent system of
orientations on it with which the disks of a generic path do not give the hat knot Floer homology of
`L` over the integers. -/
theorem exists_orientations_isEmpty_linearEquiv :
    ∃ (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (1 + 1)) (Y : Type)
      (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (o : Manifold.Orientation (𝓡 3) Y) (K : Knot.Link (𝓡 3) Y 1)
      (D : AnalyticDiagram o) (z : D.Surface) (or : D.Orientations),
      IsKnotification o K (Manifold.sphereOrientation 3) L ∧ D.IsAdmissible ∧
      Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) (fun _ => D.inclusion D.basepoint)
        (fun _ => D.inclusion z) K ∧
      ∀ H, IsLinkHatHomology ℤ L H → D.HoldsForGenericPath fun J => ∀ M A,
        IsLinkHatHomology.IsGrading SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          D.basepoint z J M A →
        ∃ e i : ℤ, IsEmpty (H (e + 1 / 2) i ≃ₗ[ℤ] IsHatHomology.piece (IsHatHomology.differential
          SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint z J
          (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) ℤ) M A e i) := by
  have hw := inclusion_basepoint_mem (x := -1) (by norm_num)
  have hz := inclusion_basepoint_mem (x := 1) (by norm_num)
  obtain ⟨hwu, hwl⟩ := basepoint_notMem (-1)
  obtain ⟨hzu, hzl⟩ := basepoint_notMem 1
  obtain ⟨-, ⟨or₀, ⟨f₀⟩⟩, or, ⟨f⟩⟩ := areEquivalent_iff_nonempty_hat_equiv hw hwu hwl
  refine ⟨unlink, _, _, inferInstance, _, inferInstance, _, unknot, knotDiagram, basepoint 1, or,
    isKnotification, isAdmissible hw hwu hwl, isKnotDiagram_knotDiagram, fun H hH => ?_⟩
  obtain ⟨n, G, -, hG⟩ := Grid.Diagram.exists_presents_of_smooth (Nat.le_add_left 1 1) unlink
  obtain ⟨S⟩ := Grid.nonempty_signAssignment n
  choose u hu using G.comp_surjective
  obtain ⟨⟨_, _, _, _, _, _, _, hK, hR⟩, -⟩ := hH
  have hR := (isReadOn_iff_nonempty_linearEquiv_hatGroup hG S ⟨u, hu⟩ hK _).1 hR
  have h := holdsForGenericPath_nonempty_hatGroup (D := knotDiagram) (z := basepoint 1) hG S ⟨u, hu⟩
    isKnotification (isAdmissible hw hwu hwl) isKnotDiagram_knotDiagram or₀
  have h' := fun or => holdsForGenericPath hw hwu hwl hz hzu hzl or
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and (h' or)
    (AnalyticDiagram.holdsForGenericPath_and (h' or₀) h)) ?_
  rintro J ⟨⟨-, hc, ⟨g⟩⟩, ⟨-, hc₀, ⟨g₀⟩⟩, h⟩ M A hMA
  have hfree : Module.Free ℤ (knotDiagram.integralHomology or₀ J .hat univ) :=
    Module.Free.of_equiv (f₀.symm.trans g₀).toIntLinearEquiv
  have hδ := differential_eq hw hwu hwl hz hzu hzl or₀ J ℤ
  rw [hc₀.2 hfree, Int.cast_zero] at hδ
  have hM := (sub_eq_sub_of_isRelativeGrading
    (mem_offCurves_of_isKnotDiagram isKnotDiagram_knotDiagram)
    ((nonempty_generator_and_diskClass hw).2 (source hw) (target hw)) hMA.1
    (isRelativeGrading hw hwu hwl hz hzu hzl)).1
  rw [degree_source, degree_target] at hM
  have r := hR (M (source hw)) (A (source hw))
  rw [Nat.cast_one] at r
  refine ⟨M (source hw), A (source hw), ⟨fun φ => not_subsingleton_iff_nontrivial.2
    (nontrivial_piece_of_eq_zero (hδ.trans (zero_smul ℤ _)) M A (source hw))
    (((h hfree M A hMA _ _).some.trans (r.some.symm.trans φ)).toEquiv.subsingleton_congr.2
      (subsingleton_piece_of_eq_smul (eq_source_or_eq_target hw)
        (fun h => not_free_of_equiv (g.symm.trans f) (hc.1 h))
        (differential_eq hw hwu hwl hz hzu hzl or J ℤ) (fun h => by omega) A))⟩⟩

end FurtherNotions.KnotFloer

end
