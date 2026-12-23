/-
The bundles of a pair of vertices of a cube of resolutions are marked.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.MarkedCobordism
import Canon.Lemmas.FurtherProofs.SingularCube.LateStrata
import Canon.Lemmas.FurtherProofs.SingularCube.PairOrbifold

/-!
# The marking of a pair of vertices

The sheet of the cobordism between two vertices of a cube of resolutions is the line times an arc.
It marks the bundle of the model connection for each translation of the pieces.

## Main results

* `FurtherProofs.SingularCube.exists_isPreconnected_late_pair`: the strata run out to the outgoing
  end.
* `FurtherProofs.SingularCube.isMarking_pair`: the line times the arc is a marking.
* `FurtherProofs.SingularCube.isMarked_pair`: it marks the bundles.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold SingularInstanton TranslationFamily
open Metric (sphere)

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

variable {P : Diagram.PD} {o : P.Orientation} (X : ResolutionCubeData P o)
  {v u : P.Crossing → Fin 2} (h : u < v) {ψ : P.Crossing → ℍ[ℝ] → ℝ}
  (hψ : IsPartition (pieceBall X) (differing v u) ψ) (τ : P.Crossing → ℝ)
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

include hψ in
/-- **The strata of a pair of vertices** run out to the outgoing end, for each translation of the
pieces. -/
theorem exists_isPreconnected_late_pair {G : Gram4}
    (hD : IsStructureOf D (movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ) G)
    (b : ℝ) (q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ C, IsPreconnected C ∧ q ∈ C ∧ (∃ y ∈ C, b < y.1) ∧ ∀ y ∈ C, y ∈ D.zeros ↔ q ∈ D.zeros := by
  set c := X.cobordism v u h.le
  obtain ⟨D₀, hD₀⟩ := c.isOrbifoldMetricAlong.exists_isStructureOf
  let g (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    (p.1 + displacement ψ τ (toQuaternion p.2), p.2)
  have hg : Continuous g := (continuous_fst.add ((contDiff_displacement hψ τ).continuous.comp
    (contDiff_toQuaternion.continuous.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
      continuous_snd
  have hS (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : g p ∈ D.zeros ↔ p ∈ D₀.zeros := by
    rw [hD.mem_zeros_iff, hD₀.mem_zeros_iff, ← shearSet_displacement hψ
      (pairwiseDisjoint_pieceBall X _) c.isSurface.1 (isStaticOff_pairSurface X h) τ]
    exact iff_of_eq (by simp [SingularCobordism.shearSet, g])
  let q₀ := (q.1 - displacement ψ τ (toQuaternion q.2), q.2)
  have hq : g q₀ = q := Prod.ext (sub_add_cancel _ _) rfl
  obtain ⟨C, hC, hqC, ⟨y, hyC, hy⟩, hC0⟩ := exists_isPreconnected_late X h.le hD₀ q₀
  have hy' (s : ℝ) (hs : 1 ≤ s) : (s, y.2) ∈ D₀.zeros ↔ y ∈ D₀.zeros := by
    rw [hD₀.mem_zeros_iff, hD₀.mem_zeros_iff]
    exact (c.mem_iff_of_one_le s hs _).trans (c.mem_iff_of_one_le _ hy.le _).symm
  have hyl : y ∈ (fun s => (s, y.2)) '' Ici y.1 := ⟨y.1, self_mem_Ici, rfl⟩
  refine ⟨g '' (C ∪ (fun s => (s, y.2)) '' Ici y.1), (hC.union y hyC hyl
    (isPreconnected_Ici.image _ (by fun_prop))).image _ hg.continuousOn, ⟨_, .inl hqC, hq⟩, ?_, ?_⟩
  · refine ⟨_, mem_image_of_mem g (.inr ⟨max y.1 (b + 1 - displacement ψ τ (toQuaternion y.2)),
      mem_Ici.2 (le_max_left _ _), rfl⟩), ?_⟩
    linarith [le_max_right y.1 (b + 1 - displacement ψ τ (toQuaternion y.2))]
  · rintro _ ⟨p, hp | ⟨s, hs, rfl⟩, rfl⟩ <;> rw [hS, ← hq, hS]
    · exact hC0 p hp
    · exact (hy' s (hy.le.trans hs)).trans (hC0 y hyC)

variable {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
  {F : QuaternionBundle T} {B : Gram4}
  (hD : IsStructureOf D (movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ)
    (pairMetrics X h τ))

/-- The sheet of a pair of vertices is the line times the arc. -/
private theorem setOf_mem_sheet :
    {q : ConeManifold D | (q.1, toQuaternion q.2) ∈ (X.cobordism v u h.le).sheet} =
      {q : ConeManifold D | q.2 ∈ (X.ball u).arcLink.arc '' Icc 0 1} := by
  rw [X.sheet_eq]
  ext q
  exact exists_congr fun s => and_congr_right fun _ => ⟨fun e => Subtype.ext
    (Quaternion.linearIsometryEquivTuple.symm.injective e.symm), fun e => e ▸ rfl⟩

include hD

/-- The points off the surface and the sheet. -/
theorem compl_singularSet_union_pair :
    (singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) ∪ {q : ConeManifold D |
      (q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).2 ∈ (X.ball u).arcLink.arc '' Icc 0 1})ᶜ =
      {q : ConeManifold D | toQuaternion (q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).2 ∈
        pairSlices X h τ (q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1} := by
  rw [hD.singularSet_eq, ← setOf_mem_sheet X h]
  exact ext fun q => not_or.trans (and_iff_right (norm_toQuaternion_coe _)).symm

/-- The line times the arc is a marking. -/
theorem isMarking_pair : IsMarking 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) {q : ConeManifold D |
    (q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).2 ∈ (X.ball u).arcLink.arc '' Icc 0 1} := by
  rw [← setOf_mem_sheet X h]
  exact hD.isMarking (isSheet_moved X h τ)

include hψ in
/-- **The official bundles of a pair of vertices** are marked by the line times the arc. -/
theorem isMarked_pair
    (hF : IsCobordism (pairSlices X h τ) (pairMetrics X h τ) (movedModel X h ψ τ) B F
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) :
    F.IsMarked {q : ConeManifold D |
        (q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).2 ∈ (X.ball u).arcLink.arc '' Icc 0 1}
      (fun _ : Unit => (singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) ∪
        {q : ConeManifold D | (q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).2 ∈
          (X.ball u).arcLink.arc '' Icc 0 1})ᶜ) fun _ _ => 1 := by
  rw [← setOf_mem_sheet X h]
  exact hF.isMarked hD (isSheet_moved X h τ) (isSingularModelAlong_movedModel X h hψ τ)

end FurtherProofs.SingularCube
