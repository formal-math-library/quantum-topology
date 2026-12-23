/-
Maps that preserve orientation at a point: germs, and maps of signed points.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Topology.LocalDegree
import Canon.Published2.Manifold.LocalDegree
import Canon.Published2.SignedPoints

/-!
# Preserving orientation at a point

Whether a map preserves orientation at a point depends only on the map near the point.  A map of
manifolds of dimension zero, sets of points with signs, preserves orientation where it keeps the
sign.
-/

open Module Filter Topology
open scoped Manifold

namespace Published2.LocalDegree

/-- Whether a map preserves orientation at a point depends only on the map near the point. -/
theorem PreservesOrientationAt.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' 1 M'] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
    {f g : M → M'} {x : M} (h : PreservesOrientationAt o o' f x) (hfg : g =ᶠ[𝓝 x] f) :
    PreservesOrientationAt o o' g x := by
  obtain ⟨hx, hc, A, hA, hop⟩ := h
  have hgf : g x = f x := hfg.eq_of_nhds
  refine ⟨hx, hc.congr hfg.symm, A, hA.trans (by rw [hgf]), hop.congr ?_⟩
  have hs := (continuousAt_extChartAt_symm (I := I) x).eventually
    (p := fun y => g y = f y) (by rwa [extChartAt_to_inv])
  filter_upwards [hs] with v hv
  show A.symm (extChartAt I' (f x) (f ((extChartAt I x).symm v))) =
    A.symm (extChartAt I' (g x) (g ((extChartAt I x).symm v)))
  rw [hgf, hv]

/-- Changing all signs reverses the orientation. -/
theorem neg_signedPoints {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) X] [IsManifold (𝓡 0) 1 X] (ε : X → ℤˣ) :
    -SignedPoints.orientation ε = SignedPoints.orientation (-ε) := by
  refine Manifold.Orientation.ext fun x => ?_
  let e : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) := (Manifold.Orientation.euclidean 0).toFun 0
  show -(if ε x = 1 then e else -e) = if -ε x = 1 then e else -e
  rcases Int.units_eq_one_or (ε x) with h | h
  · simp [h]
  · rw [h, neg_neg, if_pos rfl, if_neg (by decide)]
    exact neg_neg e

/-- A map of signed points preserves orientation at a point exactly when it keeps the sign. -/
theorem preservesOrientationAt_signedPoints_iff {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) X] [IsManifold (𝓡 0) 1 X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) Y] [IsManifold (𝓡 0) 1 Y] {ε : X → ℤˣ} {δ : Y → ℤˣ}
    {f : X → Y} {x : X} :
    PreservesOrientationAt (SignedPoints.orientation ε) (SignedPoints.orientation δ) f x ↔
      δ (f x) = ε x := by
  have := Manifold.discreteTopology_of_chartedSpace_euclidean_zero X
  let e : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) := (Manifold.Orientation.euclidean 0).toFun 0
  have key : (SignedPoints.orientation ε).toFun x = (SignedPoints.orientation δ).toFun (f x) ↔
      δ (f x) = ε x := by
    have hne : e ≠ -e := Module.Ray.ne_neg_self e
    show (if ε x = 1 then e else -e) = (if δ (f x) = 1 then e else -e) ↔ δ (f x) = ε x
    rcases Int.units_eq_one_or (ε x) with h | h <;>
      rcases Int.units_eq_one_or (δ (f x)) with h' | h' <;> simp [h, h', hne, hne.symm]
  rw [← key]
  have hA (A : TangentSpace (𝓡 0) x ≃ₗ[ℝ] TangentSpace (𝓡 0) (f x)) :
      _root_.Orientation.reindex ℝ (TangentSpace (𝓡 0) (f x)) (finCongr A.finrank_eq)
        (_root_.Orientation.map _ A ((SignedPoints.orientation ε).toFun x)) =
          (SignedPoints.orientation ε).toFun x := by
    obtain rfl : A = LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0)) :=
      LinearEquiv.ext fun v => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
    refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
    exact DFunLike.congr_fun (_root_.Orientation.map_refl (M := EuclideanSpace ℝ (Fin 0)) _) _
  constructor
  · rintro ⟨-, -, A, h, -⟩
    exact (hA A).symm.trans h
  · intro h
    refine ⟨BoundarylessManifold.isInteriorPoint, continuous_of_discreteTopology.continuousAt,
      LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0)), (hA _).trans h, ?_⟩
    exact (isOrientationPreservingAt_id _).congr (Eventually.of_forall fun y =>
      Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)

end Published2.LocalDegree
