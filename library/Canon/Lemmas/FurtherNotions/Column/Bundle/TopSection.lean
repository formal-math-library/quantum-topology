/-
The end points of the fibres of an `I`-bundle over a simply connected set.
-/
import Canon.Lemmas.Manifold.IBundleBoundary
import Mathlib.Topology.Homotopy.Lifting

/-!
# A section of end points over a simply connected space

Let `p : W → F` and `s : F → W` be a smooth `I`-bundle with zero section.  Over the interior of `F`
the boundary of `W` consists of the end points of the fibres, and it is a covering with two sheets.
So over a simply connected space one can choose an end point of every fibre continuously.

## Main results

* `FurtherNotions.Column.isCoveringMapOn_boundary`: the boundary of `W` is a covering of the interior of
  `F`.
* `FurtherNotions.Column.exists_continuousMap_boundary`: a continuous choice of end points.
-/

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace FurtherNotions.Column

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {p : W → F} {s : F → W}

/-- **The end points of the fibres form a covering.**  Over an open set of interior points of the
base, the boundary of the total space of an `I`-bundle is a covering. -/
theorem isCoveringMapOn_boundary (h : IsIBundleWithZeroSection I J p s) {S : Set F} (hS : IsOpen S)
    (hSJ : S ∩ J.boundary F = ∅) : IsCoveringMapOn (fun x : I.boundary W => p x) S := by
  intro y hy
  obtain ⟨e, hye, he, hes, -⟩ := h y
  set U : Set F := e.baseSet ∩ S with hU
  have hUo : IsOpen U := e.open_baseSet.inter hS
  have hpc : Continuous p := h.continuous_proj
  have hmem : ∀ x : W, p x ∈ U → (x ∈ I.boundary W ↔ ((e x).2 : ℝ) = 0 ∨ ((e x).2 : ℝ) = 1) := by
    intro x hx
    rw [IsIBundleWithZeroSection.mem_boundary_iff_of_trivialization he hes (e.mem_source.2 hx.1)]
    exact or_iff_right fun hb => (hSJ.subset ⟨hx.2, hb⟩ : p x ∈ (∅ : Set F))
  have hsymm : ∀ q : U × {t : unitInterval // (t : ℝ) = 0 ∨ (t : ℝ) = 1},
      p (e.toOpenPartialHomeomorph.symm ((q.1 : F), (q.2 : unitInterval))) = q.1 ∧
        e (e.toOpenPartialHomeomorph.symm ((q.1 : F), (q.2 : unitInterval))) =
          ((q.1 : F), (q.2 : unitInterval)) := fun q =>
    ⟨e.proj_symm_apply' q.1.2.1, e.apply_symm_apply' q.1.2.1⟩
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage
    (I := {t : unitInterval // (t : ℝ) = 0 ∨ (t : ℝ) = 1}) ⟨?_, U, ⟨hye, hy⟩, hUo,
      hUo.preimage (hpc.comp continuous_subtype_val), ?_⟩
  · have hfin : {t : unitInterval | (t : ℝ) = 0 ∨ (t : ℝ) = 1}.Finite := by
      refine (Set.toFinite {0, 1}).subset fun t ht => ?_
      exact ht.imp (fun h => Subtype.ext h) fun h => Subtype.ext h
    have : Finite {t : unitInterval // (t : ℝ) = 0 ∨ (t : ℝ) = 1} := hfin
    infer_instance
  · refine ⟨⟨⟨fun x => (⟨p x, x.2⟩, ⟨(e x).2, (hmem _ x.2).1 x.1.2⟩), fun q =>
      ⟨⟨e.toOpenPartialHomeomorph.symm ((q.1 : F), (q.2 : unitInterval)), ?_⟩, ?_⟩, fun x => ?_,
        fun q => ?_⟩, ?_, ?_⟩, fun x => rfl⟩
    · rw [hmem _ (by rw [(hsymm q).1]; exact q.1.2), (hsymm q).2]
      exact q.2.2
    · show p _ ∈ U
      rw [(hsymm q).1]
      exact q.1.2
    · refine Subtype.ext (Subtype.ext ?_)
      show e.toOpenPartialHomeomorph.symm (p x, (e x).2) = x
      exact e.symm_apply_mk_proj (e.mem_source.2 x.2.1)
    · refine Prod.ext (Subtype.ext (hsymm q).1) (Subtype.ext ?_)
      exact congrArg Prod.snd (hsymm q).2
    · have hv : Continuous fun x : (fun x : I.boundary W => p x) ⁻¹' U =>
          ((x : I.boundary W) : W) := continuous_subtype_val.comp continuous_subtype_val
      have hc := e.toOpenPartialHomeomorph.continuousOn.comp_continuous hv fun x =>
        e.mem_source.2 x.2.1
      exact ((hpc.comp hv).subtype_mk _).prodMk ((continuous_snd.comp hc).subtype_mk _)
    · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous (by fun_prop)
        fun q => e.mem_target.2 q.1.2.1

/-- **A continuous choice of end points.**  Over a simply connected space which maps to the interior
of the base of an `I`-bundle one can choose an end point of every fibre continuously. -/
theorem exists_continuousMap_boundary (h : IsIBundleWithZeroSection I J p s) {A : Type*}
    [TopologicalSpace A] [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] (D : C(A, F))
    {S : Set F} (hS : IsOpen S) (hSJ : S ∩ J.boundary F = ∅) (hD : ∀ v, D v ∈ S) :
    ∃ T : C(A, W), ∀ v, p (T v) = D v ∧ T v ∈ I.boundary W := by
  have v₀ : A := Classical.arbitrary A
  obtain ⟨e, hye, he, hes, -⟩ := h (D v₀)
  have h1 := e.apply_symm_apply' (x := ((0 : unitInterval))) hye
  have h2 : e.toOpenPartialHomeomorph.symm (D v₀, (0 : unitInterval)) ∈ I.boundary W := by
    rw [IsIBundleWithZeroSection.mem_boundary_iff_of_trivialization he hes
      (e.mem_source.2 (by rw [e.proj_symm_apply' hye]; exact hye)), h1]
    exact Or.inr (Or.inl rfl)
  obtain ⟨T, ⟨-, hT⟩, -⟩ := (isCoveringMapOn_boundary h hS hSJ).existsUnique_continuousMap_lifts D
    (a₀ := v₀) (e₀ := ⟨_, h2⟩) (e.proj_symm_apply' hye) hD
  exact ⟨⟨fun v => T v, by fun_prop⟩, fun v => ⟨congrFun hT v, (T v).2⟩⟩

end FurtherNotions.Column
