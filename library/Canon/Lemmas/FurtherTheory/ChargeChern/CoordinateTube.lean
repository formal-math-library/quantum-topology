/-
The coordinates of a solid torus about a knot as a tube of the knot.
-/
import Canon.EulerStructure.Opposite
import Canon.Lemmas.EulerStructure.ConjBoundaryless
import Canon.Lemmas.FurtherTheory.ChargeChern.StructureDegree
import Canon.Lemmas.FurtherTheory.ChargeChern.TubeTorus
import Canon.Lemmas.Manifold3.SurgeryGroupLink
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Metrizable

/-!
# Coordinates of a solid torus in a three-manifold without boundary

The coordinates `(θ, w)` of a solid torus about a knot are a tube of the knot, and a field twisted
in these coordinates is twisted along the knot in the sense of
`Manifold3.IsChargeStructure.IsTwistOn` on the whole manifold.  So the degree of the structures of
the surgery framed by `0` moves by the winding of the angle along the knot.

## Main results

* `FurtherTheory.ChargeChern.exists_tube_of_coordinates`: the coordinates are a tube.
* `FurtherTheory.ChargeChern.isTwistOn_univ_iff`: the twists in the coordinates of a tube.
* `FurtherTheory.ChargeChern.exists_coordinateDegree`: the degree and its laws.
* `FurtherTheory.ChargeChern.exists_coordinateTwist`: a twist from any structure to any other.
* `Manifold3.IsSurgeryMap.compactSpace_and_metrizableSpace`: surgeries are closed manifolds.
-/

universe u

open scoped Manifold ContDiff
open Set Metric AlgebraicTopology SmoothEulerStructure Manifold3.IsChargeStructure

noncomputable section

namespace FurtherTheory.ChargeChern

section Tube

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {l : Knot.Link (𝓡 3) M 1} {V : ℝ × ℂ → M}
  {u v : ∀ x : M, TangentSpace (𝓡 3) x}

/-- Coordinates of a solid torus about a knot are a tube of the knot. -/
theorem exists_tube_of_coordinates [T2Space M]
    (hV : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ V)
    (hp : ∀ p q, V p = V q ↔ p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi)) :
    ∃ (l : Knot.Link (𝓡 3) M 1) (T : Knot.Tube l), T 0 = V := by
  have hper : ∀ t w, V (t + 2 * Real.pi, w) = V (t, w) := fun t w =>
    (hp _ _).2 ⟨rfl, 1, by simp⟩
  have hinj : ∀ p, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) V p) := fun p => by
    have h := (hV p).mfderivToContinuousLinearEquiv_coe (by simp)
    have h' : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) V p) :=
      h ▸ ((hV p).mfderivToContinuousLinearEquiv (by simp)).injective
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h'
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ V := by
    have h := hV.contMDiff
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  let l : Knot.Link (𝓡 3) M 1 :=
    { toFun := fun _ t => V (t, 0)
      contMDiff' := fun _ => Knot.Tube.contMDiff_comp_curve hsm contDiff_id contDiff_const
      periodic' := fun _ t => hper t 0
      mfderiv_ne_zero' := fun _ t => Knot.Tube.mfderiv_comp_ne_zero hsm (hasDerivAt_id t)
        (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (hinj _)
      injective' := fun _ _ s t h => ⟨Subsingleton.elim _ _, ((hp _ _).1 h).2⟩ }
  exact ⟨l,
    { toFun := fun _ => V
      contMDiff' := fun _ => hsm
      periodic' := fun _ t w => hper t w
      mfderiv_injective' := fun _ => hinj
      injective' := fun _ _ s t w w' h => ⟨Subsingleton.elim _ _, (hp _ _).1 h⟩
      core' := fun _ _ => rfl }, rfl⟩

end Tube

section Surgery

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oN : Manifold.Orientation (𝓡 3) N} {n : ℕ} {L : Knot.Link (𝓡 3) N n} {Tb : Knot.Tube L}
  {φ : N → M}

/-- Surgery on a closed 3-manifold gives a compact and metrisable manifold. -/
theorem _root_.Manifold3.IsSurgeryMap.compactSpace_and_metrizableSpace {p q : Fin n → ℤ}
    (h : Manifold3.IsSurgeryMap oN Tb p q o φ) :
    CompactSpace M ∧ TopologicalSpace.MetrizableSpace M := by
  obtain ⟨hN, -, h, r', s', he, hes, heo, hhs, hho, hcov, hdet, hglue, -⟩ := h
  have : CompactSpace M := Manifold3.SurgeryData.compactSpace he.isEmbedding hhs
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue
  exact ⟨this, Manifold.metrizableSpace (𝓡 3) M⟩

end Surgery

section ZeroSurgery

open Knot.SphereTube Manifold3.UnknotSurgery

variable {M : Type} [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ ℤ}

/-- **The degree of the structures of the surgery framed by `0`**, with the twists in the
coordinates of solid tori. -/
theorem exists_coordinateDegree
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ)
    {f : C(M, Circle)}
    (hf : ∀ y ∈ greatCircle.complement,
      (f (φ y) : ℂ) = phase (wCoord (y : EuclideanSpace ℝ (Fin 4))))
    (hα : IsWindingHom (fun x => (f x : ℂ)) α) :
    ∃ D : SmoothEulerStructure (𝓡 3) M → ℤ, Function.Injective D ∧
      (∀ σ : SmoothEulerStructure (𝓡 3) M, D σ.conj = -D σ) ∧
      (∀ (V : ℝ × ℂ → M) (γ : C(stdSimplex ℝ (Fin 2), M))
        (u v : ∀ x : M, TangentSpace (𝓡 3) x) (hu : IsRelativeVectorField (𝓡 3) u)
        (hv : IsRelativeVectorField (𝓡 3) v),
        ((IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ V ∧
          ∀ p q, V p = V q ↔ p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi)) ∧
        (∀ (θ : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
          u (V (θ, w)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) V (θ, w) (-1, 0) ∧
          v (V (θ, w)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) V (θ, w)
            (Real.cos (Real.pi * ‖w‖), ((Real.sin (Real.pi * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w)) ∧
        ∀ x, (∀ p, ‖p.2‖ ≤ 1 → V p ≠ x) → v x = u x) →
        (∀ x, γ x = V (2 * Real.pi * (x : Fin 2 → ℝ) 1, 0)) →
        D (SmoothEulerStructure.mk v hv) = D (SmoothEulerStructure.mk u hu) +
          α (cycleClass ℤ (singularChainComplexB ℤ M) 1
            (singularChainComplexB.ofSimplex ℤ 1 γ))) ∧
      ∀ (k : Fin 1 → ℤ) (σ : SmoothEulerStructure (𝓡 3) M),
        Manifold3.IsChargeStructure o (tube 0) φ k σ → k 0 = 2 * D σ + 1 := by
  obtain ⟨D, hinj, hneg, htwist, hcharge⟩ := exists_structureDegree hφ hf hα
  refine ⟨D, hinj, fun σ => ?_, ?_, hcharge⟩
  · obtain ⟨⟨w, hw⟩, rfl⟩ := Quotient.exists_rep σ
    exact (congrArg D (conj_mk_eq_mk_neg hw)).trans (hneg w hw hw.neg)
  · rintro V γ u v hu hv ⟨⟨hV, hp⟩, huv⟩ hγ
    obtain ⟨l, T, rfl⟩ := exists_tube_of_coordinates hV hp
    exact htwist l T γ u v hu hv (fun x => (hγ x).trans (T.core 0 _))
      ((isTwistOn_univ_iff T).2 huv)

omit [TopologicalSpace.MetrizableSpace M] in
/-- On the surgery framed by `0` a twist along some knot leads from any structure to any other, in
the coordinates of a solid torus. -/
theorem exists_coordinateTwist
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ)
    (s t : SmoothEulerStructure (𝓡 3) M) :
    ∃ (V : ℝ × ℂ → M) (γ : C(stdSimplex ℝ (Fin 2), M))
      (u v : ∀ x : M, TangentSpace (𝓡 3) x) (hu : IsRelativeVectorField (𝓡 3) u)
      (hv : IsRelativeVectorField (𝓡 3) v),
      ((IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ V ∧
        ∀ p q, V p = V q ↔ p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi)) ∧
      (∀ (θ : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
        u (V (θ, w)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) V (θ, w) (-1, 0) ∧
        v (V (θ, w)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) V (θ, w)
          (Real.cos (Real.pi * ‖w‖), ((Real.sin (Real.pi * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w)) ∧
      ∀ x, (∀ p, ‖p.2‖ ≤ 1 → V p ≠ x) → v x = u x) ∧
      (∀ x, γ x = V (2 * Real.pi * (x : Fin 2 → ℝ) 1, 0)) ∧
      SmoothEulerStructure.mk u hu = s ∧ SmoothEulerStructure.mk v hv = t := by
  obtain ⟨l, T, γ, u, v, hu, hv, hγ, ha, huv, hb⟩ := exists_twist_between hφ s t
  exact ⟨T 0, γ, u, v, hu, hv, ⟨coordinates_of_tube T, (isTwistOn_univ_iff T).1 huv⟩,
    fun x => (hγ x).trans (T.core 0 _).symm, ha, hb⟩

end ZeroSurgery

end FurtherTheory.ChargeChern
