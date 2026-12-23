/-
Closed 3-manifolds that are cut along a surface and glued again.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.BundleSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Weights
import Canon.Lemmas.Surface.DiscType
import Canon.Surface.ClosedOriented

/-!
# Regluing along an odd surface

A surface on which the bundle is odd makes its manifold a marked one.  The surface of a closure is
of this kind.  Closures of a sutured manifold are compared by cutting along their surfaces and
gluing again.

## Main definitions

* `InstantonKnot.IsOddSurface.ungraded`: the marked manifold of an odd surface, without a grading.
* `InstantonKnot.AreReglued oY oZ g θ η Ψ`: a regluing along a surface of genus `g`.

## Main results

* `InstantonKnot.AreReglued.symm`: regluing can be undone.
-/

open scoped Manifold ContDiff
open Set Topology Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S Y Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {θ : Y → ℂ} {η : Z → ℂ} {g : ℕ}

/-- A manifold with a surface on which the bundle is odd, as a marked manifold without a grading. -/
def IsOddSurface.ungraded [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] {w : Set Y}
    (h : IsOddSurface w θ g) (o : Manifold.Orientation (𝓡 3) Y) : Marked :=
  { h.marked o with
    grading := fun _ => -1
    contMDiff_grading := contMDiff_const
    norm_grading := by simp }

variable {oY : Manifold.Orientation (𝓡 3) Y} {oZ : Manifold.Orientation (𝓡 3) Z} {Ψ : Y ≃ Z}

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Z] in
/-- The inverse of a bijection that is a local diffeomorphism at a point. -/
theorem isLocalDiffeomorphAt_symm {y : Y} (h : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ y) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ.symm (Ψ y) :=
  Manifold.isLocalDiffeomorphAt_of_comp_right h <| by
    rw [Ψ.symm_comp_self]
    exact (Diffeomorph.refl (𝓡 3) Y ∞).isLocalDiffeomorph y

section Collars

variable {oS : Manifold.Orientation (𝓡 2) S} {f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S} {u : S × ℝ → Y} {v : S × ℝ → Z}

/-- The collar of a reglued manifold keeps the orientation if the diffeomorphism of the surface does
so. -/
theorem IsSmoothlyReglued.preserves_target (h : IsSmoothlyReglued oY oZ u v f Ψ)
    (hu : (oS.prod Manifold3.realLine).Preserves oY u) (hf : oS.Preserves oS f) :
    (oS.prod Manifold3.realLine).Preserves oZ v := fun ⟨p, t⟩ => by
  refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp)
    (h.isLocalDiffeomorph_target _) (closure_mono ?_ (image_closure_subset_closure_image
      (Continuous.prodMk_right p) ⟨t, dense_compl_singleton (0 : ℝ) t, rfl⟩))
  rintro _ ⟨s, hs, rfl⟩
  rcases lt_or_gt_of_ne hs with hs | hs
  · have h1 : u (p, s) ∉ range fun p => u (p, 0) := fun ⟨p', hp⟩ =>
      hs.ne' (congrArg Prod.snd (h.isOpenEmbedding_source.injective hp))
    refine ((h.preservesAt _ h1).comp (hu (p, s))
      ((h.isLocalDiffeomorphAt _ h1).mdifferentiableAt (by simp))
      ((h.isLocalDiffeomorph_source _).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds
      (show (p, s).2 ∈ Iio (0 : ℝ) from hs)] with w hw
    exact h.apply_of_nonpos w.1 w.2 (le_of_lt hw)
  · exact h.preservesAt_target hu hf p hs

omit [IsManifold (𝓡 2) ∞ S] in
/-- Regluing can be undone. -/
theorem IsSmoothlyReglued.symm (h : IsSmoothlyReglued oY oZ u v f Ψ) :
    IsSmoothlyReglued oZ oY v u f.symm Ψ.symm where
  toIsReglued := h.toIsReglued.symm
  isLocalDiffeomorph_source := h.isLocalDiffeomorph_target
  isLocalDiffeomorph_target := h.isLocalDiffeomorph_source
  isLocalDiffeomorphAt z hz := by
    obtain ⟨y, rfl⟩ := Ψ.surjective z
    exact isLocalDiffeomorphAt_symm
      (h.isLocalDiffeomorphAt y fun hy => hz ((h.apply_mem_iff y).2 hy))
  preservesAt z hz := by
    obtain ⟨y, rfl⟩ := Ψ.surjective z
    have hy : y ∉ range fun p => u (p, 0) := fun hy => hz ((h.apply_mem_iff y).2 hy)
    have h1 := h.isLocalDiffeomorphAt y hy
    refine (h.preservesAt y hy).of_comp_right ((oY.preservesAt_id y).congr_of_eventuallyEq
      (.of_forall fun x => (Ψ.symm_apply_apply x).symm))
      ((isLocalDiffeomorphAt_symm h1).mdifferentiableAt (by simp))
      (h1.mdifferentiableAt (by simp))

end Collars

/-- The surface dual to `θ` is closed, connected and of genus `g`.  The manifold `Z` is `Y`, cut
along it and glued again after a diffeomorphism that preserves its orientation, and the surface
becomes the one dual to `η`. -/
def AreReglued (oY : Manifold.Orientation (𝓡 3) Y) (oZ : Manifold.Orientation (𝓡 3) Z) (g : ℕ)
    (θ : Y → ℂ) (η : Z → ℂ) (Ψ : Y ≃ Z) : Prop :=
  ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S)
    (_ : IsManifold (𝓡 2) ∞ S) (s : Surface.ClosedOriented S g) (u : S × ℝ → Y) (v : S × ℝ → Z)
    (f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S), (s.orientation.prod Manifold3.realLine).Preserves oY u ∧
      s.orientation.Preserves s.orientation f ∧ IsSmoothlyReglued oY oZ u v f Ψ ∧ IsDual θ u ∧
        IsDual η v

/-- The surfaces correspond. -/
theorem AreReglued.apply_eq_one_iff (h : AreReglued oY oZ g θ η Ψ) (y : Y) :
    η (Ψ y) = 1 ↔ θ y = 1 := by
  obtain ⟨S, _, _, _, s, u, v, f, -, -, h1, h2, h3⟩ := h
  rw [h2.eq_one_iff, h3.eq_one_iff, h1.apply_mem_iff]

/-- Off the surface nothing is torn. -/
theorem AreReglued.continuousAt (h : AreReglued oY oZ g θ η Ψ) {y : Y} (hy : θ y ≠ 1) :
    ContinuousAt Ψ y := by
  obtain ⟨S, _, _, _, s, u, v, f, -, -, h1, h2, h3⟩ := h
  exact h1.continuousAt y fun h => hy ((h2.eq_one_iff y).2 h)

/-- The genus of the surface. -/
theorem AreReglued.isOfType (h : AreReglued oY oZ g θ η Ψ) :
    Surface.IsOfType {z | η z = 1} g 0 0 := by
  obtain ⟨S, _, _, _, s, u, v, f, -, -, h1, h2, h3⟩ := h
  exact s.isOfType.of_homeomorph
    ((h1.isOpenEmbedding_target.isEmbedding.comp (isEmbedding_prodMkLeft 0)).toHomeomorph.trans
      (.setCongr (ext fun z => (h3.eq_one_iff z).symm)))

/-- Regluing can be undone. -/
theorem AreReglued.symm (h : AreReglued oY oZ g θ η Ψ) : AreReglued oZ oY g η θ Ψ.symm := by
  obtain ⟨S, _, _, _, s, u, v, f, hu, hf, h1, h2, h3⟩ := h
  exact ⟨S, inferInstance, inferInstance, inferInstance, s, v, u, f.symm, h1.preserves_target hu hf,
    hf.diffeomorph_symm, h1.symm, h3, h2⟩

end FurtherProofs.InstantonKnot
