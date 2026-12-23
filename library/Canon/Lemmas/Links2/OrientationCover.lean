/-
First lemmas on the orientation covering of a manifold.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.OrientationCover.Smooth
import Canon.Published2.OrientationCover

/-!
# Lemmas on the orientation covering

Topological properties that the orientation covering inherits from the manifold, the canonical
orientation as an orientation of the model vector space, and a criterion for maps into the
covering to preserve orientation.
-/

open scoped Manifold Topology ContDiff
open Module Manifold

namespace Published2.OrientationCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The orientation covering of a Hausdorff manifold is Hausdorff. -/
instance [T2Space M] : T2Space (OrientationCover I M) :=
  inferInstanceAs (T2Space (TwistedIBundle.Cover I M))

/-- The orientation covering of a σ-compact manifold is σ-compact. -/
instance [SigmaCompactSpace M] : SigmaCompactSpace (OrientationCover I M) :=
  inferInstanceAs (SigmaCompactSpace (TwistedIBundle.Cover I M))

/-- The orientation covering of a compact manifold is compact. -/
instance [CompactSpace M] : CompactSpace (OrientationCover I M) :=
  ⟨TwistedIBundle.Cover.isCompact_preimage_proj isCompact_univ⟩

/-- The differential of the projection is the identity of the model vector space. -/
theorem mfderiv_proj (ξ : OrientationCover I M) :
    mfderiv I I (proj : OrientationCover I M → M) ξ = ContinuousLinearMap.id ℝ E :=
  PullbackCharts.mfderiv_eq_id isLocalHomeomorph_proj ξ

/-- A point of the orientation covering is an interior point exactly when it lies over one. -/
theorem isInteriorPoint_iff (ξ : OrientationCover I M) :
    I.IsInteriorPoint ξ ↔ I.IsInteriorPoint ξ.proj :=
  (isLocalDiffeomorph_proj 1 ξ).isInteriorPoint_iff one_ne_zero

/-- The orientation covering of a manifold without boundary has no boundary. -/
instance [BoundarylessManifold I M] : BoundarylessManifold I (OrientationCover I M) :=
  ⟨fun ξ => (isInteriorPoint_iff ξ).2 BoundarylessManifold.isInteriorPoint⟩

/-- At the point `(x, o)` the canonical orientation is `o`, as an orientation of the model vector
space, which all tangent spaces are. -/
theorem orientation_toFun (ξ : OrientationCover I M) :
    orientation.toFun ξ = (show Orientation ℝ E (Fin (finrank ℝ E)) from ξ.localOrientation) := by
  have h : ((isLocalDiffeomorph_proj 1).mfderivToContinuousLinearEquiv one_ne_zero
      ξ).toLinearEquiv = LinearEquiv.refl ℝ E := LinearEquiv.ext fun v =>
    DFunLike.congr_fun (mfderiv_proj ξ) v
  refine (congrArg (fun A : E ≃ₗ[ℝ] E => Orientation.map (Fin (finrank ℝ E)) A.symm
    ξ.localOrientation) h).trans ?_
  exact DFunLike.congr_fun (Orientation.map_refl (Fin (finrank ℝ E))) _

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J 1 N]

omit [IsManifold J 1 N] in
/-- A map into the orientation covering has the same differential as its composite with the
projection. -/
theorem mfderiv_proj_comp {f : N → OrientationCover I M} {x : N} (hf : MDifferentiableAt J I f x) :
    mfderiv J I (proj ∘ f) x = mfderiv J I f x :=
  PullbackCharts.mfderiv_comp_eq isLocalHomeomorph_proj hf

/-- A map `f` into the orientation covering preserves orientation at `x` exactly when the
differential of its composite with the projection carries the orientation at `x` to the one that
the point `f x` stands for. -/
theorem preservesAt_orientation_iff (o : Manifold.Orientation J N) {f : N → OrientationCover I M}
    {x : N} (hf : MDifferentiableAt J I f x) :
    o.PreservesAt orientation f x ↔ CarriesOrientation (E := E') (E' := E) (o.toFun x)
      (f x).localOrientation (mfderiv J I (proj ∘ f) x) := by
  rw [mfderiv_proj_comp hf, Manifold.Orientation.preservesAt_iff_carriesOrientation,
    orientation_toFun]

end Published2.OrientationCover
