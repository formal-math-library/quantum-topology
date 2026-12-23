/-
The torus with two circles of a system as a target of strips.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiagramTarget
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.TorusFamily
import Canon.Lemmas.FurtherProofs.NeckTriangles.TorusDiagram

/-!
# Two circles of the torus as boundary sets

Two transverse circles of the torus of two angles satisfy the hypotheses of compactness for strips,
and continuous families of structures of the torus are families for it.

## Main results

* `FurtherProofs.NeckTriangles.IsTorusSystem.isStripTarget`: the hypotheses of compactness.
* `FurtherProofs.NeckTriangles.IsTorusSystem.isStructureFamily`: families of structures.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Stab FloerAnalysis.TorusChart
open FurtherProofs.FloerNaturality
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.NeckTriangles.IsTorusSystem

variable {n : ℕ} {δ : Fin n → Circle → AngleTorus} (hδ : IsTorusSystem δ) {i j : Fin n}
include hδ

/-- The circles are continuous. -/
theorem continuous (i : Fin n) : Continuous (δ i) :=
  Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective |>.continuous_iff.2
    (hδ.contMDiff i).continuous

/-- Two of the circles have finitely many common points. -/
theorem finite_inter (hij : i ≠ j) : (range (δ i) ∩ range (δ j)).Finite := by
  have hn : 2 ≤ n := by
    by_contra h
    exact hij (Fin.ext (by omega))
  set D := torusMultiDiagram hn hδ
  exact (finite_curves_inter (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.transverse i j hij)).subset (inter_subset_inter
      (subset_iUnion (fun k => range (D.curve i k)) 0) (subset_iUnion (fun k => range (D.curve j k)) 0))

/-- Near each of its points a circle is straight in a chart. -/
theorem exists_isStraightened (i : Fin n) (t : Circle) :
    ∃ (φ : OpenPartialHomeomorph AngleTorus ℂ) (L : Submodule ℝ ℂ),
      δ i t ∈ φ.source ∧ φ (δ i t) = 0 ∧ IsStraightened φ L (range (δ i)) := by
  obtain ⟨H, h0, hH, -, hHs, hHs', h⟩ := exists_circleStraightening (hδ.contMDiff i)
    (hδ.continuous i) (hδ.injective i) (hδ.velocity_ne_zero i t)
  obtain ⟨hx, hx0⟩ := chartAt_trans_symm_centre (x := δ i t) h0 hH
  exact ⟨_, _, hx, hx0, isStraightened_chartAt_trans_symm (P := Complex.imCLM) hHs hHs' h⟩

/-- The circles have no inner points. -/
theorem dense_compl (i : Fin n) : Dense (range (δ i))ᶜ := by
  have h := dense_compl_iUnion_range (c := fun _ : Fin 1 => δ i) ?_
  · rwa [iUnion_const] at h
  · exact Diag.isCurveFamily_of_isSmoothEmbedding (fun _ =>
      have : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real _
      SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
        (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl) (hδ.injective i)
        (hδ.contMDiff i) (hδ.velocity_ne_zero i)) fun m m' h => absurd (Subsingleton.elim m m') h

/-- **Two circles of the torus as boundary sets of strips.** -/
theorem isStripTarget (hij : i ≠ j) :
    IsStripTarget (E := ℂ) (range (δ j)) (range (δ i)) torusEmbedding where
  contMDiff := contMDiff_torusEmbedding
  isClosedEmbedding := isStripTarget_torus.isClosedEmbedding
  injective_mfderiv := isStripTarget_torus.injective_mfderiv
  isClosed_zero := hδ.isClosed_range j
  isClosed_one := hδ.isClosed_range i
  finite_inter := hδ.finite_inter hij.symm
  straight_zero := forall_mem_range.2 fun t => hδ.exists_isStraightened j t
  straight_one := forall_mem_range.2 fun t => hδ.exists_isStraightened i t
  straight_inter := by
    rintro _ ⟨⟨t, rfl⟩, ⟨s, hs⟩⟩
    obtain ⟨H, h0, hH, -, hHs, hHs', h1, h2⟩ := exists_crossingStraightening (hδ.contMDiff j)
      (hδ.contMDiff i) (hδ.continuous j) (hδ.continuous i) (hδ.injective j) (hδ.injective i) hs
      (hδ.transverse j i hij.symm t s hs.symm)
    obtain ⟨hx, hx0⟩ := chartAt_trans_symm_centre (x := δ j t) h0 hH
    refine ⟨_, _, _, hx, hx0, ?_, isStraightened_chartAt_trans_symm (P := Complex.imCLM) hHs hHs' h1,
      isStraightened_chartAt_trans_symm (P := Complex.reCLM) hHs hHs' h2⟩
    refine ⟨Submodule.disjoint_def.2 fun z h h' => Complex.ext h' h, codisjoint_iff.2
      (eq_top_iff.2 fun z _ => Submodule.mem_sup.2 ⟨z.re, by simp, z.im * Complex.I, by simp,
        Complex.re_add_im z⟩)⟩

/-- **Families of structures of the torus** for the compactness of strips. -/
theorem isStructureFamily {κ : Type*} [TopologicalSpace κ] [CompactSpace κ]
    {P : κ → EndomorphismPath 𝓘(ℝ, ℂ) AngleTorus} (hP : Continuous P)
    (hac : ∀ i, IsAlmostComplexPath 𝓘(ℝ, ℂ) (P i)) :
    IsStructureFamily (range (δ j)) (range (δ i)) (pathFamily P) := by
  have key : ∀ l, ∀ (φ : OpenPartialHomeomorph AngleTorus ℂ) (L : Submodule ℝ ℂ),
      IsStraightened φ L (range (δ l)) → ∀ s ∈ Icc (0 : ℝ) 1, ∀ (m : κ), ∀ y ∈ φ.target,
        y ∈ L → ∀ v ∈ L, chartCoeff φ (pathFamily P m) ((s, 0), y) v ∈ L → v = 0 :=
    fun l φ L hφ s hs m y hy _ v hv hJ => eq_zero_of_mem_of_sq
      (chartCoeff_sq hφ.1 hy ((hac m).1 s hs _))
      (ne_top_of_isStraightened (hδ.dense_compl l) hφ ⟨y, hy⟩) hv hJ
  exact isStructureFamily_pathFamily hP hac
    (fun φ L hφ => key j φ L hφ 0 (left_mem_Icc.2 zero_le_one))
    (fun φ L hφ => key i φ L hφ 1 (right_mem_Icc.2 zero_le_one))

end FurtherProofs.NeckTriangles.IsTorusSystem

end
