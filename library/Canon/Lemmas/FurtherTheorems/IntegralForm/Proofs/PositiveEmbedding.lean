/-
Positive embeddings of space into a 3-manifold.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorPicture
import Canon.Bridge.Proofs.Manifold.FundamentalCycle
import Canon.Bridge.Proofs.Skein.CrossingField
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis

/-!
# Positive embeddings of space

Pictures of links are drawn in coordinates of a 3-manifold: an embedding of space which takes the
standard frame to positive frames.  These embeddings are the smooth injective maps which preserve
the orientation.  So they stay positive under maps which preserve the orientation, and such maps
do not hide that coordinates are positive.

## Main results

* `FurtherTheorems.IntegralForm.isPositiveEmbedding_iff`: smooth, injective, orientation preserving.
* `FurtherTheorems.IntegralForm.isPositiveEmbedding_comp`: the image of positive coordinates.
-/

noncomputable section

open Function Module
open Canon.Skein (IsPositiveEmbedding)
open Canon.Skein.LineKink (Space)
open scoped Manifold ContDiff Topology

namespace FurtherTheorems.IntegralForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Canon.ManifoldOrientation I M} {φ : Space → M}

/-- A linear map takes the standard frame of space to a positive frame exactly when it carries the
standard orientation to the given one. -/
theorem isPositiveFrame_single_iff {r : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    (h : finrank ℝ E = 3) (A : Space →L[ℝ] E) :
    Canon.IsPositiveFrame r (fun i => A (EuclideanSpace.single (Fin.cast h i) 1)) ↔
      ∃ e : Space ≃ₗ[ℝ] E, (∀ v, e v = A v) ∧
        _root_.Orientation.reindex ℝ E (finCongr e.finrank_eq)
          (_root_.Orientation.map (Fin (finrank ℝ Space)) e
            (_root_.Orientation.reindex ℝ Space
              (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
              (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation)) = r := by
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis with hb
  have key : ∀ e : Space ≃ₗ[ℝ] E, _root_.Orientation.reindex ℝ E (finCongr e.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ Space)) e (_root_.Orientation.reindex ℝ Space
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm) b.orientation)) =
      ((b.map e).reindex (finCongr h.symm)).orientation := fun e => by
    rw [← Basis.orientation_reindex, ← Basis.orientation_map, ← Basis.orientation_reindex]
    exact congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => by simp)
  constructor
  · intro hA
    obtain ⟨c, hc, rfl⟩ := Manifold.exists_basis_of_isPositiveFrame hA
    have he : ∀ j, b.equiv c (finCongr h.symm) (b j) = A (b j) := fun j => by
      rw [Basis.equiv_apply, hc]
      simp [hb]
    refine ⟨b.equiv c (finCongr h.symm), fun v => ?_, ?_⟩
    · exact LinearMap.congr_fun (b.ext (f₁ := (b.equiv c (finCongr h.symm)).toLinearMap)
        (f₂ := A.toLinearMap) he) v
    · rw [key]
      exact congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => by simp)
  · rintro ⟨e, he, rfl⟩
    rw [key]
    convert (Canon.isPositiveFrame_basis_iff _ ((b.map e).reindex (finCongr h.symm))).2 rfl using 1
    funext i
    simp [hb, he]

/-- A smooth map of space which preserves the orientation is a local diffeomorphism. -/
theorem isLocalDiffeomorph_of_preserves (hφ : ContMDiff (𝓡 3) I ∞ φ)
    (h : (Manifold.Orientation.euclidean 3).Preserves (.ofOther o) φ) :
    IsLocalDiffeomorph (𝓡 3) I ∞ φ := fun p => by
  obtain ⟨e, he, -⟩ := h p
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun _ => hφ.contMDiffAt) ?_
  rw [← show ⇑e = mfderiv (𝓡 3) I φ p from funext he]
  exact e.bijective

/-- **Positive embeddings of space** are the smooth injective maps which preserve the
orientation. -/
theorem isPositiveEmbedding_iff : IsPositiveEmbedding o φ ↔ ContMDiff (𝓡 3) I ∞ φ ∧ Injective φ ∧
    (Manifold.Orientation.euclidean 3).Preserves (.ofOther o) φ := by
  constructor
  · rintro ⟨h1, h2, h, h3⟩
    exact ⟨h2, h1.injective, fun p => (isPositiveFrame_single_iff h _).1 (h3 p)⟩
  · rintro ⟨h1, h2, h3⟩
    have h : finrank ℝ E = 3 := by
      obtain ⟨e, -⟩ := h3 0
      exact e.finrank_eq.symm.trans finrank_euclideanSpace_fin
    exact ⟨.of_continuous_injective_isOpenMap h1.continuous h2
      (isLocalDiffeomorph_of_preserves h1 h3).isOpenMap, h1, h, fun p =>
        (isPositiveFrame_single_iff h _).2 (h3 p)⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {o' : Canon.ManifoldOrientation J N}

/-- **Images of positive coordinates.**  An injective map which is smooth and preserves the
orientation where the coordinates are takes them to positive coordinates. -/
theorem isPositiveEmbedding_comp (hφ : IsPositiveEmbedding o φ) {f : M → N} (hi : Injective f)
    (hf : ∀ p, ContMDiffAt I J ∞ f (φ p))
    (ho : ∀ p, (Manifold.Orientation.ofOther o).PreservesAt (.ofOther o') f (φ p)) :
    IsPositiveEmbedding o' (f ∘ φ) := by
  obtain ⟨h1, h2, h3⟩ := isPositiveEmbedding_iff.1 hφ
  exact isPositiveEmbedding_iff.2 ⟨fun p => (hf p).comp p (h1 p), hi.comp h2, fun p =>
    (ho p).comp (h3 p) ((hf p).mdifferentiableAt (by simp)) ((h1 p).mdifferentiableAt (by simp))⟩

/-- A change of the coordinates which preserves the orientation of space. -/
theorem isPositiveEmbedding_change (hφ : IsPositiveEmbedding o φ) {ψ : Space → Space}
    (hψ : IsPositiveEmbedding (Canon.standardOrientation 3) ψ) : IsPositiveEmbedding o (φ ∘ ψ) := by
  rw [← Manifold.Orientation.toOther_euclidean] at hψ
  exact isPositiveEmbedding_comp hψ hφ.1.injective (fun p => hφ.2.1 _) fun p =>
    (isPositiveEmbedding_iff.1 hφ).2.2 _

/-- Translations are positive coordinates of space. -/
theorem isPositiveEmbedding_add_left (c : Space) :
    IsPositiveEmbedding (Canon.standardOrientation 3) fun p : Space => c + p := by
  rw [← Manifold.Orientation.toOther_euclidean]
  exact isPositiveEmbedding_iff.2 ⟨(contDiff_const.add contDiff_id).contMDiff,
    add_right_injective c, Manifold.Orientation.euclidean_preserves_add_left c⟩

/-- The slab over the plane is positive coordinates of space. -/
theorem isPositiveEmbedding_slab :
    IsPositiveEmbedding (Canon.standardOrientation 3) (Canon.BHMVPlanar.slabMap id) := by
  have e : Canon.BHMVPlanar.slabMap id = fun p : Space =>
      p + (1 / 2 + p 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := funext fun p => by
    ext k
    fin_cases k <;> simp [Canon.BHMVPlanar.slabMap]
    ring
  have hd : ∀ x : Space, HasFDerivAt (Canon.BHMVPlanar.slabMap id) (.id ℝ Space +
      (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) x := fun x => e ▸ (hasFDerivAt_id x).add
    (((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.const_add _).smul_const _)
  rw [← Manifold.Orientation.toOther_euclidean]
  refine isPositiveEmbedding_iff.2 ⟨?_, fun p q h => ?_, fun x => ?_⟩
  · rw [e]
    exact (contDiff_id.add ((contDiff_const.add
      (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff).smul contDiff_const)).contMDiff
  · have hk : ∀ k : Fin 3, Canon.BHMVPlanar.slabMap id p k = Canon.BHMVPlanar.slabMap id q k :=
      fun k => by rw [h]
    ext k
    have := hk k
    fin_cases k <;> simpa [Canon.BHMVPlanar.slabMap] using this
  · refine Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 ?_
    rw [(hd x).fderiv, Basis.det_apply, Matrix.det_fin_three]
    simp [Basis.toMatrix_apply]

end FurtherTheorems.IntegralForm
