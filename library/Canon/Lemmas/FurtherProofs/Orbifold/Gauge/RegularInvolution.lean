/-
Involutions of bundles over orbifolds which are given at the regular points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.DenseMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExistsBundleMap

/-!
# Involutions given at the regular points

Let an involution of a bundle of quaternion algebras be given over the regular part of an orbifold.
If near each point it extends to the bundle over the manifold over the orbifold, then it extends to
the orbifold.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isBundleMap_of_regular`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open RegularPart (val below)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- An automorphism of a bundle which is an involution over a dense set is one. -/
private theorem apply_apply_of_dense {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {T : InstantonKnot.MetricFrame I M n} {F : InstantonKnot.QuaternionBundle T}
    {s D : Set M} {hs : IsOpen s} {W : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h : F.IsCovered F.toMetricBundle (.ofSet s hs) W) (hD : Dense D)
    (hW : ∀ z ∈ s, z ∈ D → ∀ a, W z (W z a) = a) {y : M} (hy : y ∈ s) (a : ℍ[ℝ]) :
    W y (W y a) = a := by
  set k := T.index y
  have hk := T.mem_source_index y
  have h1 := (h k k y hy hk hk).continuousAt
  have h2 := tendsto_nhds_unique_of_frequently_eq (h1.clm_comp h1)
    (tendsto_const_nhds (x := ContinuousLinearMap.id ℝ ℍ[ℝ]))
    (((mem_closure_iff_frequently.1 (hD y)).and_eventually (hs.mem_nhds hy)).mono fun z hz =>
      ContinuousLinearMap.ext fun p => by
        show F.turn k z (W z ((F.turn k z).symm (F.turn k z (W z ((F.turn k z).symm p))))) = p
        rw [LinearIsometryEquiv.symm_apply_apply, hW z hz.2 hz.1,
          LinearIsometryEquiv.apply_symm_apply])
  have h3 : F.turn k y (W y ((F.turn k y).symm (F.turn k y (W y ((F.turn k y).symm
      (F.turn k y a)))))) = F.turn k y a := DFunLike.congr_fun h2 (F.turn k y a)
  simpa using h3

/-- **Involutions given at the regular points** extend to the orbifold, if they do so near each
point of the manifold over it. -/
theorem QuaternionBundle.exists_isBundleMap_of_regular {R : RegularPart I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hmul : ∀ x p q, R x (p * q) = R x p * R x q) (hR : ∀ x a, R x (R x a) = a)
    (h : ∀ y : Cover I X, ∃ (s : Set (Cover I X)) (hs : IsOpen s)
      (W : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), y ∈ s ∧ F.cover.IsCovered F.cover (.ofSet s hs) W ∧
        ∀ z ∈ s, ∀ hz : z ∈ regular, W z = R (below z hz)) :
    ∃ V b, F.IsBundleMap F (.refl X) V (fun _ => 1) b ∧ (∀ x a, V x (V x a) = a) ∧
      ∀ x : RegularPart I X, V x.val = R x := by
  choose s hs W hy hW hWR using fun x : X => h (lift x)
  let V (x : X) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := W x (lift x)
  have hV (x : RegularPart I X) : V x.val = R x :=
    (hWR _ _ (hy _) x.2).trans (congrArg R (Subtype.ext (proj_lift _)))
  have h1 (x : X) : F.toMetricBundle.IsCoveredLift F.toMetricBundle (.refl X) V x
      (.ofSet (s x) (hs x)) (W x) :=
    { contMDiffOn := contMDiffOn_id
      contMDiffOn_symm := contMDiffOn_id
      lift_mem_source := hy x
      apply_lift := rfl
      proj_mem_source := fun _ => trivial
      proj_apply := fun _ => rfl
      mem_regular_iff := fun _ => Iff.rfl
      isCovered := hW x
      apply_eq := fun {y} hy hy' => by
        rcases hy' with rfl | hr
        · rw [proj_lift]
        · exact (hWR x y hy hr).trans (hV (below y hr)).symm }
  obtain ⟨b, hb⟩ := exists_isBundleMap_one (F := F) (F' := F)
    (fun x => map_mul_of_isCoveredLift (h1 x) (fun z _ hz => by
      have h2 := hmul (below z hz)
      rwa [← hV] at h2) (hy x)) fun x => ⟨_, _, _, h1 x⟩
  refine ⟨V, b, hb, fun x => apply_apply_of_dense (F := F.onCover) (hW x) dense_regular
    (fun z hz hr => ?_) (hy x), hV⟩
  rw [hWR x z hz hr]
  exact hR _

end FurtherProofs.Orbifold
