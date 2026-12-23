/-
Orientable differentiable manifolds are the orientable topological manifolds of the proofs.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Lemmas.Manifold.Orientation.LinearModelChange
import Canon.Lemmas.NormalSurfaces.TorusFamily.OrientableInterior
import Canon.Other.Proofs.Lemmas.Manifold.ParametrisationSign

/-!
# Orientability of differentiable manifolds in the two parts of the library

`Manifold.IsOrientableB` asks for orientations of the tangent spaces that are constant in charts;
`Canon.IsOrientableManifold` asks for an atlas of the interior whose changes of charts have local
degree one.  On a differentiable manifold of positive dimension, with boundary or corners, the two
agree.

## Main results

* `Published3.Links.Orientable.isOrientableManifold_iff_isOrientableB`
-/

open Set Filter Topology Metric Module TopologicalSpace
open scoped Manifold

noncomputable section

namespace Published3.Links.Orientable

section Euclidean

open Canon Bridge

variable {n : ℕ} [NeZero n] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Near an interior point, the signs of the interior charts in an atlas of local degree one orient
the tangent spaces coherently. -/
theorem eventually_preservesOrientation_of_atlas
    {A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))}
    (hA : ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source,
      Canon.IsOrientationPreservingAt (e' ∘ e.symm) (e x))
    (o : M → Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))))
    (ho : ∀ x, IsPositivelyRead A (interiorChart I x).symm (extChartAt I x x) →
      o x = euclideanOrientation n)
    (ho' : ∀ x, ¬ IsPositivelyRead A (interiorChart I x).symm (extChartAt I x x) →
      o x = -euclideanOrientation n)
    {x : M} (hx : I.IsInteriorPoint x) {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ A) (hxe : x ∈ e.source) :
    ∀ᶠ y in 𝓝 x, I.IsInteriorPoint y →
      PreservesOrientation (tangentCoordChange I y x y).toLinearMap (o y) (o x) := by
  let φ := fun x : M ↦ interiorChart I x
  let P := fun x : M ↦ IsPositivelyRead A (φ x).symm (φ x x)
  have hφ : ∀ {x : M}, I.IsInteriorPoint x → x ∈ (φ x).source := fun {x} hx ↦
    ⟨mem_extChartAt_source x, ModelWithCorners.isInteriorPoint_iff.1 hx⟩
  -- the sign is read off any class
  have hP : ∀ (x : M), I.IsInteriorPoint x → ∀ e ∈ A, x ∈ e.source →
      ∀ {F : SphereToPuncturedMap n},
      HasLocalClass (e ∘ (φ x).symm) (φ x x) F → (P x ↔ IsChosenClass ⟦F⟧) := by
    intro x hxi e he hxe F hF
    have hx := (φ x).left_inv (hφ hxi)
    refine ⟨fun ⟨e', he', hxe', F', hF', hc⟩ ↦ ?_,
      fun h ↦ ⟨e, he, hx.symm ▸ hxe, F, hF, h⟩⟩
    have := hasLocalClass_chart_change hA
      ((φ x).continuousAt_symm ((φ x).map_source (hφ hxi))) he' he hxe'
      (hx.symm ▸ hxe) hF'
    rwa [Quotient.sound (this.homotopic hF : F'.Homotopic F)] at hc
  set g := (φ x).symm.trans e
  have hu : φ x x ∈ g.source :=
    ⟨(φ x).map_source (hφ hx), by
      show (φ x).symm (φ x x) ∈ e.source
      rwa [(φ x).left_inv (hφ hx)]⟩
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_ball.mem_iff.1 (g.open_source.mem_nhds hu)
  obtain ⟨F, hF⟩ := exists_hasLocalClass g.continuousOn g.injOn (g.open_source.mem_nhds hu)
  filter_upwards [((φ x).isOpen_inter_preimage isOpen_ball).mem_nhds
    (⟨hφ hx, show φ x x ∈ ball (φ x x) R from mem_ball_self hR⟩ :
      x ∈ (φ x).source ∩ φ x ⁻¹' ball (φ x x) R)] with y hy hyi
  have hxs : y ∈ (φ x).source := hy.1
  have hyy : y ∈ (φ y).source := hφ hyi
  have hye : y ∈ e.source := by
    have h := (hsub hy.2).2
    change (φ x).symm (φ x y) ∈ e.source at h
    rwa [(φ x).left_inv hxs] at h
  have hFy : HasLocalClass g (φ x y) F :=
    (hasLocalClass_iff_of_isPreconnected isOpen_ball (convex_ball (φ x x) R).isPreconnected
      (g.continuousOn.mono hsub) (g.injOn.mono hsub) (mem_ball_self hR) hy.2).1 hF
  have hbij : Function.Bijective (tangentCoordChange I y x y).toLinearMap := by
    have h1 : y ∈ (chartAt H x).source := by simpa using hxs.1
    have h2 : y ∈ (chartAt H y).source := mem_chart_source H y
    exact Function.bijective_iff_has_inverse.2 ⟨tangentCoordChange I x y y,
      Canon.tangentCoordChange_symm h1 h2, Canon.tangentCoordChange_symm h2 h1⟩
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
  set t := (φ y).symm.trans (φ x)
  have ht : φ y y ∈ t.source :=
    ⟨(φ y).map_source hyy, by
      show (φ y).symm (φ y y) ∈ (φ x).source
      rwa [(φ y).left_inv hyy]⟩
  have hL : HasFDerivAt t
      (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (φ y y) := by
    have hrange : range I ∈ 𝓝 (extChartAt I y y) :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hyy.2)
        (interior_subset.trans (extChartAt_target_subset_range y))
    exact (hasFDerivWithinAt_tangentCoordChange (I := I) (x := y) (y := x) (z := y)
      ⟨mem_extChartAt_source y, hxs.1⟩).hasFDerivAt hrange
  have hty : t (φ y y) = φ x y := by
    show φ x ((φ y).symm (φ y y)) = φ x y
    rw [(φ y).left_inv hyy]
  -- the class at `y` is that at `x` moved by the derivative of the change of charts
  have hcomp : HasLocalClass (e ∘ (φ y).symm) (φ y y)
    (sphereClassComp F (linearSphereClass L)) := by
    have hev := Canon.OpenPartialHomeomorph.eventually_continuousAt t ht
    refine HasLocalClass.congr (HasLocalClass.comp (g := g) (f := t) (hty.symm ▸ hFy)
      (hasLocalClass_of_hasFDerivAt hL hev) (t.continuousAt ht) ?_ ?_) ?_
    · rw [hty]
      exact Canon.OpenPartialHomeomorph.eventually_continuousAt g (hsub hy.2)
    · rw [hty]
      filter_upwards [mem_nhdsWithin_of_mem_nhds (g.open_source.mem_nhds (hsub hy.2)),
        self_mem_nhdsWithin] with z hz hne h' using hne (g.injOn hz (hsub hy.2) h')
    · filter_upwards [t.open_source.mem_nhds ht] with z hz
      exact congrArg e ((φ x).left_inv hz.2)
  have hPx := hP x hx e he hxe hF
  have hPy := hP y hyi e he hye hcomp
  have hne := reflectClass_ne g.open_source g.continuousOn g.injOn hu hF
  have hdet0 : (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det ≠ 0 :=
    (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  let o₀ := euclideanOrientation n
  rcases hdet0.lt_or_gt with hd | hd
  · have hc : (⟦sphereClassComp F (linearSphereClass L)⟧ : Quotient (sphereClassSetoid n)) =
        reflectClass ⟦F⟧ := Quotient.sound (sphereClassComp_homotopic (.refl F)
          (linearSphereClass_homotopic_of_det_mul_pos
            (mul_pos_of_neg_of_neg hd det_coordReflection)))
    rw [hc, isChosenClass_reflectClass hne, ← hPx] at hPy
    have hrev : PreservesOrientation (tangentCoordChange I y x y).toLinearMap o₀ (-o₀) :=
      (preservesOrientation_or_neg hbij o₀ o₀).resolve_left fun h' ↦
        hd.not_gt ((preservesOrientation_self_iff_det_pos _ o₀).1 h')
    by_cases hx : P x
    · rw [ho' y (hPy.not.2 (not_not.2 hx)), ho x hx]
      have h2 := preservesOrientation_neg_iff.2 hrev
      exact cast (congrArg (PreservesOrientation _ (-o₀)) (neg_neg o₀)) h2
    · rw [ho y (hPy.2 hx), ho' x hx]
      exact hrev
  · have hc : (⟦sphereClassComp F (linearSphereClass L)⟧ : Quotient (sphereClassSetoid n)) = ⟦F⟧ :=
      Quotient.sound ((sphereClassComp_homotopic (.refl F)
        ((linearSphereClass_homotopic_iff L).2 hd)).trans
          (by rw [sphereClassComp_sphereToPunctured]))
    rw [hc, ← hPx] at hPy
    have hkeep : PreservesOrientation (tangentCoordChange I y x y).toLinearMap o₀ o₀ :=
      (preservesOrientation_self_iff_det_pos _ o₀).2 hd
    by_cases hx : P x
    · rw [ho y (hPy.2 hx), ho x hx]
      exact hkeep
    · rw [ho' y (hPy.not.2 hx), ho' x hx]
      exact preservesOrientation_neg_iff.2 hkeep

/-- A differentiable manifold whose interior has an atlas of local degree one is orientable. -/
theorem isOrientableB_of_degreeOneAtlas
    {A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))}
    (hcov : ∀ x, I.IsInteriorPoint x → ∃ e ∈ A, x ∈ e.source)
    (hA : ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source,
      Canon.IsOrientationPreservingAt (e' ∘ e.symm) (e x)) : Manifold.IsOrientableB I M := by
  classical
  have hopen : IsOpen {x : M | I.IsInteriorPoint x} := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨e, he⟩ := (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph I x).1 hx
    exact Filter.mem_of_superset (e.open_source.mem_nhds he) fun y hy =>
      (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph I y).2 ⟨e, hy⟩
  refine NormalSurfaces.TorusFamily.isOrientableB_of_forall_isInteriorPoint_mem
    (U := ⟨_, hopen⟩) (fun z hz => hz) ?_
  let o := fun x : M => if IsPositivelyRead A (interiorChart I x).symm (extChartAt I x x) then
    euclideanOrientation n else -euclideanOrientation n
  refine ⟨Manifold.Orientation.ofOther ⟨fun x => o x, fun x => ?_⟩⟩
  obtain ⟨e, he, hxe⟩ := hcov x x.2
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (eventually_preservesOrientation_of_atlas hA o (fun _ h => if_pos h) (fun _ h => if_neg h)
      x.2 he hxe)] with y hy
  rw [Manifold.tangentCoordChange_opens]
  exact hy y.2

end Euclidean

variable {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- Changing the model vector space by a linear isomorphism and back changes nothing. -/
theorem transContinuousLinearEquiv_symm {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (I : ModelWithCorners ℝ E H) (L : E ≃L[ℝ] E') :
    (I.transContinuousLinearEquiv L).transContinuousLinearEquiv L.symm = I := by
  have h : ((I.transContinuousLinearEquiv L).transContinuousLinearEquiv L.symm).toPartialEquiv =
      I.toPartialEquiv := by
    ext x <;> simp
  generalize (I.transContinuousLinearEquiv L).transContinuousLinearEquiv L.symm = J at h
  cases I
  cases J
  cases h
  rfl

variable [FiniteDimensional ℝ E]

/-- **Orientability agrees.**  Let `M` be a differentiable manifold of positive dimension `n`, with
boundary or corners, whose space is a topological manifold with boundary.  Then
`Canon.IsOrientableManifold n M`, an atlas of the interior with changes of charts of local degree
one, is the same as `Manifold.IsOrientableB I M`, coherent orientations of the tangent spaces. -/
theorem isOrientableManifold_iff_isOrientableB (hn : finrank ℝ E = n) (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (hM : Canon.IsTopologicalManifoldWithBoundary n M) :
    Canon.IsOrientableManifold n M ↔ Manifold.IsOrientableB I M := by
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearEquiv.ofFinrankEq (by simp [hn])
  let J := I.transContinuousLinearEquiv L
  have hJ : Manifold.IsOrientableB I M ↔ Manifold.IsOrientableB J M := by
    refine ⟨fun h => h.transContinuousLinearEquiv L, fun h => ?_⟩
    obtain ⟨o⟩ := h.transContinuousLinearEquiv L.symm
    have key : ∀ K : ModelWithCorners ℝ E H, K = I → ∀ [IsManifold K 1 M],
        Manifold.Orientation K M → Manifold.IsOrientableB I M := by
      rintro _ rfl _ o
      exact ⟨o⟩
    exact key _ (transContinuousLinearEquiv_symm I L) o
  have hint (x : M) : J.IsInteriorPoint x ↔ x ∈ Canon.manifoldInterior n M :=
    Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph J x
  rw [hJ]
  constructor
  · rintro ⟨-, A, hcov, hA⟩
    exact isOrientableB_of_degreeOneAtlas (fun x hx => hcov x ((hint x).1 hx)) hA
  · rintro ⟨o⟩
    obtain ⟨A, hcov, hA⟩ := Bridge.exists_degreeOneAtlas J o
    exact ⟨hM, A, fun x hx => hcov x ((hint x).2 hx), hA⟩

end Published3.Links.Orientable
