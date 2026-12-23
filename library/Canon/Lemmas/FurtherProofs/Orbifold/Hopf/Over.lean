/-
Maps to orbifolds over oriented manifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.DenseMap
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic

/-!
# Maps to orbifolds over oriented manifolds

Let the frames of an orbifold be positive for an orientation of the manifold under it.  A map to the
orbifold keeps the orientation of the frames if it does so as a map to the manifold.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsOver.isPositive_of_frameSign`,
  `FurtherProofs.Orbifold.MetricFrame.IsOver.isPositive_of_preservesAt`
-/

open scoped Manifold ContDiff Topology
open Set Module

namespace FurtherProofs.Orbifold.MetricFrame.IsOver

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n}
  {o : Manifold.Orientation I M} (hT : T.IsOver o)
  (hp : ∀ y ∈ (regular : Set (Cover I M)), MDifferentiableAt I I (proj : Cover I M → M) y)
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace J X] {S : MetricFrame J X n} {j : OpenPartialHomeomorph X M}
  (hj : ∀ x ∈ j.source, ∃ e, OrbifoldSpace.IsLift (I := I) (I' := J) j x e)

include hT hp hj

/-- **A map to an orbifold over an oriented manifold** keeps the orientation of the frames if it
carries the frames to positive frames of the manifold. -/
theorem isPositive_of_frameSign (hn : finrank ℝ E = n)
    (h : ∀ y ∈ (regular : Set (Cover J X)), proj y ∈ j.source →
      Manifold.frameSign (o.toFun (j (proj y)))
        (fun i => mfderiv J I (j ∘ proj) y (S.cover.frame (Fin.cast hn i) y)) = 1) :
    S.IsPositive T j := by
  refine isPositive_of_dense (D := {x | (lift x : Cover J X) ∈ regular}) ?_ fun x hx => ?_
  · rw [show (proj ⁻¹' {x | (lift x : Cover J X) ∈ regular} : Set (Cover J X)) = regular from
      Set.ext fun y => lift_mem_regular_iff]
    exact dense_regular
  obtain ⟨e, he⟩ := hj x hx
  refine ⟨e, he, fun y hy hy' => ?_⟩
  have hr : y ∈ regular := lift_mem_regular_iff.1 hy'
  have hey : e y ∈ regular := (he.mem_regular_iff hy).2 hr
  subst hn
  obtain ⟨_, h1⟩ := hT
  have h2 : j ∘ proj =ᶠ[𝓝 y] proj ∘ e := he.comp_eventuallyEq id hy
  let w : Fin (finrank ℝ E) → E := fun i => mfderiv I I proj (e y) (T.cover.frame i (e y))
  let v : Fin (finrank ℝ E) → E := fun i => mfderiv J I (j ∘ proj) y (S.cover.frame i y)
  have h3 : Manifold.frameSign (V := E) (o.toFun (j (proj y))) v = 1 :=
    h y hr (he.proj_mem_source hy)
  have h4 : Manifold.frameSign (V := E) (o.toFun (j (proj y))) w = 1 :=
    (congrArg (fun z => Manifold.frameSign (V := E) (o.toFun z) w) (he.proj_apply hy)).symm.trans
      (h1 (e y) hey)
  have h5 (i : Fin (finrank ℝ E)) : v i = ∑ l, S.cover.derivMatrix T.cover e y i l • w l := by
    refine (congrArg (fun L : E' →L[ℝ] E => L (S.cover.frame i y)) (h2.mfderiv_eq.trans
      (mfderiv_comp y (hp _ hey) ((he.contMDiffAt hy).mdifferentiableAt (by simp))))).trans ?_
    refine (congrArg (mfderiv I I proj (e y))
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum S.cover T.cover e y i)).trans ?_
    exact (map_sum (mfderiv I I proj (e y)) _ _).trans
      (Finset.sum_congr rfl fun l _ => map_smul (mfderiv I I proj (e y)) _ _)
  obtain ⟨B, hB, hB'⟩ := InstantonKnot.exists_matrix_of_frameSign h3 h4
  obtain ⟨b, hb, -⟩ := InstantonKnot.exists_basis_of_frameSign_eq_one h4
  have h6 : S.cover.derivMatrix T.cover e y = B := funext fun i => b.equivFun.symm.injective (by
    rw [b.equivFun_symm_apply, b.equivFun_symm_apply, hb]
    exact (h5 i).symm.trans (hB' i))
  rwa [h6]

/-- **A map to an orbifold over an oriented manifold** keeps the orientation if it does so as a map
to the manifold. -/
theorem isPositive_of_preservesAt {o' : Manifold.Orientation J (Cover J X)}
    (hS : S.cover.IsOriented o')
    (h : ∀ y ∈ (regular : Set (Cover J X)), proj y ∈ j.source → o'.PreservesAt o (j ∘ proj) y) :
    S.IsPositive T j := by
  obtain ⟨hn, h1⟩ := hS
  obtain ⟨hn', -⟩ := id hT
  exact hT.isPositive_of_frameSign hp hj hn' fun y hy hyj =>
    (Manifold.frameSign_mfderiv_of_preservesAt (h y hy hyj) (hn'.trans hn.symm) _).trans (h1 y)

end FurtherProofs.Orbifold.MetricFrame.IsOver
