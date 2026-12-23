/-
Relations between curves in the skein module of a union of two solid tori.
-/
import Canon.Lemmas.FurtherNotions.LensSkein.OrientedLens
import Canon.Lemmas.FurtherNotions.LensSkein.TensorFormula
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Skein.SolidTorusStacking

/-!
# Curves on the torus between two solid tori

For a union of two solid tori glued by the matrix `(a p; b q)` the curve `(m, n)_T` pushed into the
first solid torus is the curve `(a m + p n, b m + q n)_T` pushed into the second.  The meridian of a
solid torus bounds a disc, and a curve that runs once along the core and once around it is the core
with a full twist.  For `p = 1` the union is the sphere, whose skein module is free on the empty
link.

## Main results

* `FurtherNotions.solidTorusPush_meridian`, `FurtherNotions.solidTorusPush_twist`: the solid torus.
* `FurtherNotions.IsTorusGluing.map_solidTorusPush`: the gluing.
* `FurtherNotions.IsTorusGluing.exists_linearEquiv_sphere`: the sphere.
-/

open Set Function Skein Skein.Lens Skein.QuantumTorus
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The empty link of the thickened torus is the empty link of the solid torus. -/
theorem solidTorusPush_one : solidTorusPush R A 1 = 1 :=
  (SkeinModule.map_mk contMDiff_shell injective_shell preserves_shell ∅).trans
    (congrArg _ (FramedLink.map_empty shell))

/-- The meridian of the solid torus bounds a disc. -/
theorem solidTorusPush_meridian : solidTorusPush R A (torusThreaded R A (0, 1)) =
    -((A ^ 2 + A⁻¹ ^ 2 : R) • 1) := by
  have h : solidTorusPush R A
      (torusThreaded R A (0, 1) + algebraMap R _ (A ^ 2 + A⁻¹ ^ 2 : R)) = 0 :=
    (map_shell_eq_zero_iff R A (torusIdentification R A) (torusIdentification_torusThreaded R A)
      _).2 (by
        rw [map_add, torusIdentification_torusThreaded, AlgEquiv.commutes]
        exact Submodule.subset_span (mem_insert _ _))
  rwa [map_add, Algebra.algebraMap_eq_smul_one, map_smul, solidTorusPush_one,
    add_eq_zero_iff_eq_neg] at h

/-- A curve that runs once along the core of the solid torus and once around it is the core with a
full twist of its framing. -/
theorem solidTorusPush_twist : solidTorusPush R A (torusThreaded R A (1, 1)) =
    -((A⁻¹ ^ 3 : R) • solidTorusPush R A (torusThreaded R A (1, 0))) := by
  have h : solidTorusPush R A
      (torusThreaded R A (1, 1) + (A⁻¹ ^ 3 : R) • torusThreaded R A (1, 0)) = 0 :=
    (map_shell_eq_zero_iff R A (torusIdentification R A) (torusIdentification_torusThreaded R A)
      _).2 (by
        rw [map_add, map_smul, torusIdentification_torusThreaded,
          torusIdentification_torusThreaded]
        exact Submodule.subset_span (mem_insert_of_mem _ (mem_singleton _)))
  rwa [map_add, map_smul, add_eq_zero_iff_eq_neg] at h

/-- The longitude of the solid torus is its core. -/
theorem solidTorusPush_longitude :
    solidTorusPush R A (torusThreaded R A (1, 0)) = annulusCoreClass R A := by
  have h := map_shell_torusThreaded_one_zero_pow R A 1
  rwa [pow_one, pow_one] at h

namespace IsTorusGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {i₁ i₂ : (Circle × ℝ) × ℝ → M} {a b p q : ℤ}

/-- A skein element of the thickened torus, pushed into the first solid torus, is the skein element
carried over by the gluing map, pushed into the second. -/
theorem map_solidTorusPush [T2Space M] (h : IsTorusGluing o i₁ i₂ a b p q)
    (γ : SkeinAlgebra Surface.torusOrientation R A) :
    SkeinModule.map (thickenedOrientation annulusOrientation) o R A i₁ (solidTorusPush R A γ) =
      SkeinModule.map (thickenedOrientation annulusOrientation) o R A i₂
        (solidTorusPush R A (skeinFlip R A a p b q γ)) := by
  have h1 := SkeinModule.map_comp (R := R) (A := A) h.contMDiff₁ h.injective₁ h.preserves₁
    contMDiff_shell injective_shell preserves_shell
  have h2 := SkeinModule.map_comp (R := R) (A := A) h.contMDiff₂ h.injective₂ h.preserves₂
    contMDiff_shell injective_shell preserves_shell
  exact (LinearMap.congr_fun h1 γ).symm.trans ((h.map_shell R A γ).trans (LinearMap.congr_fun h2 _))

/-- The curve `(m, n)_T` of the first solid torus is the curve `(a m + p n, b m + q n)_T` of the
second. -/
theorem map_solidTorusPush_torusThreaded [T2Space M] (h : IsTorusGluing o i₁ i₂ a b p q) (m n : ℤ) :
    SkeinModule.map (thickenedOrientation annulusOrientation) o R A i₁
        (solidTorusPush R A (torusThreaded R A (m, n))) =
      SkeinModule.map (thickenedOrientation annulusOrientation) o R A i₂
        (solidTorusPush R A (torusThreaded R A (a * m + p * n, b * m + q * n))) := by
  rw [h.map_solidTorusPush R A, map_torusFlip_torusThreaded R A h.det]

/-- The meridian of the first solid torus, a curve of the second that bounds a disc. -/
theorem map_meridian [T2Space M] (h : IsTorusGluing o i₁ i₂ a b p q) :
    SkeinModule.map (thickenedOrientation annulusOrientation) o R A i₂
        (solidTorusPush R A (torusThreaded R A (p, q))) =
      -((A ^ 2 + A⁻¹ ^ 2 : R) • SkeinModule.mk o R A ∅) := by
  have h1 := h.map_solidTorusPush_torusThreaded R A 0 1
  have h2 : SkeinModule.map (thickenedOrientation annulusOrientation) o R A i₁
      (1 : SkeinAlgebra annulusOrientation R A) = SkeinModule.mk o R A ∅ :=
    (SkeinModule.map_mk h.contMDiff₁ h.injective₁ h.preserves₁ ∅).trans
      (congrArg _ (FramedLink.map_empty i₁))
  rw [solidTorusPush_meridian, map_neg, map_smul, h2, mul_zero, mul_zero, mul_one, mul_one,
    zero_add, zero_add] at h1
  exact h1.symm

/-- **The sphere.**  For `p = 1` the union of the two solid tori is the sphere, and its skein module
is free on the empty link. -/
theorem exists_linearEquiv_sphere [FiniteDimensional ℝ E] [T2Space M]
    (h : IsTorusGluing o i₁ i₂ a b 1 q) :
    ∃ e : SkeinModule o R A ≃ₗ[R] R, e (SkeinModule.mk o R A ∅) = 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hc : IsCover 1 q (Manifold.sphereOrientation 3)
      (id : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) := by
    refine ⟨contMDiff_id, surjective_id, Manifold.Orientation.Preserves.id _, fun x y => ?_⟩
    have e : Circle.exp (2 * Real.pi / (1 : ℕ)) = 1 := by simp
    simp only [e, one_zpow, Circle.coe_one, one_mul, exists_const, id_eq]
    exact ⟨fun hxy => by simp [hxy], fun hxy => Subtype.ext (ext_coords hxy.1.symm hxy.2.symm)⟩
  obtain ⟨Φ, hΦ, -⟩ := (isTorusGluing_tubeChart hc one_ne_zero h.det).exists_diffeomorph h
  obtain ⟨e, -, -, he, -⟩ := SkeinModule.exists_linearEquiv_sphere (Manifold.sphereOrientation 3) A
  refine ⟨(SkeinModule.mapEquiv Φ hΦ).symm.trans e, ?_⟩
  have h1 : SkeinModule.mapEquiv (R := R) (A := A) Φ hΦ (SkeinModule.mk _ R A ∅) =
      SkeinModule.mk o R A ∅ :=
    (SkeinModule.map_mk Φ.contMDiff Φ.injective hΦ ∅).trans (congrArg _ (FramedLink.map_empty Φ))
  rw [LinearEquiv.trans_apply, ← h1, LinearEquiv.symm_apply_apply, he]

end IsTorusGluing

end FurtherNotions
