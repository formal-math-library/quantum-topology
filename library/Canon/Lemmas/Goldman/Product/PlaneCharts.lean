/-
A closed surface over any model, read with charts in the plane.
-/
import Canon.Goldman.CupPairing
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.FiniteGauge.CylinderAmplitude
import Canon.Lemmas.Goldman.Loops.LieAlgebra
import Canon.Lemmas.Manifold.FundamentalCyclePushDense

/-!
# Goldman's structures in charts over the plane

A surface without boundary over a model with corners is, with the same points, a surface charted
over the plane.  Fundamental cycles, their classes in the bar complex and Goldman's bracket of
free classes are the same for the two.

## Main results

* `Goldman.isFundamentalGroupCycle_overVectorSpace_iff`: the fundamental classes agree.
* `Goldman.classPairing_overVectorSpace`: the brackets agree.
-/

open Set AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold J ∞ S]
  [BoundarylessManifold J S] (o : Manifold.Orientation J S)

/-- A chain is a fundamental cycle of the surface exactly when it is one of the surface charted
over the plane. -/
theorem isFundamentalCycle_overVectorSpace_iff (z : singularChain S 2) :
    Manifold.IsFundamentalCycle (Manifold.OverVectorSpace.orientation o)
        (z : singularChain (Manifold.OverVectorSpace J S) 2) ↔
      Manifold.IsFundamentalCycle o z := by
  have : IsManifold J 1 S := IsManifold.of_le (n := ∞) (by simp)
  have : LocallyConnectedSpace S := by
    have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners J S
    infer_instance
  set Φ := Manifold.OverVectorSpace.diffeomorph J S ∞
  have hn := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)
  have hpres := Manifold.OverVectorSpace.preserves_equiv o
  constructor <;> intro h
  · have h' := h.push_of_dense (o := o) hn ⟨Φ.symm, Φ.symm.continuous⟩ (by
        erw [singularChainBoundary_singularChainPush, h.boundary_eq_zero, map_zero]
        exact Submodule.zero_mem _) (S := univ) (fun y _ => subset_closure (mem_univ y))
      fun y _ _ => ⟨Φ y, Φ.symm_apply_apply y, BoundarylessManifold.isInteriorPoint,
        Φ.symm.contMDiff.mdifferentiableAt (by simp),
        hpres.diffeomorph_symm (f := Φ) (Φ y),
        fun x' hx => by rw [← hx]; exact (Φ.apply_symm_apply x').symm⟩
    erw [show (⟨Φ.symm, Φ.symm.continuous⟩ : C(Manifold.OverVectorSpace J S, S)) =
      ContinuousMap.id S from rfl, singularChainPush_id] at h'
    exact h'
  · have : LocallyConnectedSpace (Manifold.OverVectorSpace J S) :=
      ‹LocallyConnectedSpace S›
    have h' := h.push_of_dense (o := Manifold.OverVectorSpace.orientation o) hn
      ⟨Φ, Φ.continuous⟩ (by
        erw [singularChainBoundary_singularChainPush, h.boundary_eq_zero, map_zero]
        exact Submodule.zero_mem _) (S := univ) (fun y _ => subset_closure (mem_univ y))
      fun y _ _ => ⟨Φ.symm y, Φ.apply_symm_apply y, BoundarylessManifold.isInteriorPoint,
        Φ.contMDiff.mdifferentiableAt (by simp), hpres (Φ.symm y),
        fun x' hx => by rw [← hx]; exact (Φ.symm_apply_apply x').symm⟩
    erw [show (⟨Φ, Φ.continuous⟩ : C(S, Manifold.OverVectorSpace J S)) =
      ContinuousMap.id S from rfl, singularChainPush_id] at h'
    exact h'

/-- The classes that represent the fundamental class are the same. -/
theorem isFundamentalGroupCycle_overVectorSpace_iff (x : S)
    (c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ) :
    IsFundamentalGroupCycle (Manifold.OverVectorSpace.orientation o)
        (x : Manifold.OverVectorSpace J S) c ↔ IsFundamentalGroupCycle o x c :=
  exists_congr fun z => exists_congr fun _ =>
    and_congr_left fun _ => isFundamentalCycle_overVectorSpace_iff o z

/-- The bracket of two free classes is the same. -/
theorem classPairing_overVectorSpace (u v : FreeLoopClass S →₀ ℤ) :
    classPairing (Manifold.OverVectorSpace.orientation o)
        (u : FreeLoopClass (Manifold.OverVectorSpace J S) →₀ ℤ) v = classPairing o u v := by
  have : IsManifold J 1 S := IsManifold.of_le (n := ∞) (by simp)
  set Φ := Manifold.OverVectorSpace.diffeomorph J S ∞
  let f : C^∞⟮J, S; 𝓡 2, Manifold.OverVectorSpace J S⟯ := ⟨Φ, Φ.contMDiff⟩
  have hpres := Manifold.OverVectorSpace.preserves_equiv o
  have hinj : Function.Injective f := Φ.injective
  have hd : ∀ y, Function.Injective (mfderiv J (𝓡 2) f y) := fun y => by
    obtain ⟨A, hA, -⟩ := hpres y
    intro v w hvw
    exact A.injective ((hA v).trans (hvw.trans (hA w).symm))
  have hid : FreeLoopClass.map (⟨f, f.contMDiff.continuous⟩ :
      C(S, Manifold.OverVectorSpace J S)) = id := funext fun a => by
    induction a using Quotient.inductionOn with | _ l => rfl
  refine LinearMap.congr_fun (LinearMap.congr_fun (?_ :
    (classPairing (S := Manifold.OverVectorSpace J S) (Manifold.OverVectorSpace.orientation o) :
      (FreeLoopClass S →₀ ℤ) →ₗ[ℤ] (FreeLoopClass S →₀ ℤ) →ₗ[ℤ] (FreeLoopClass S →₀ ℤ)) =
      classPairing o) u) v
  refine Finsupp.lhom_ext fun a i => Finsupp.lhom_ext fun b j => ?_
  obtain ⟨α, β, hαβ, rfl, rfl⟩ := exists_isGenericPair o a b
  erw [← Finsupp.smul_single_one (curveClass α) i, ← Finsupp.smul_single_one (curveClass β) j]
  erw [map_smul, map_smul, LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply]
  erw [(hasWellDefinedBracket o).classPairing_eq hαβ]
  refine congrArg (j • ·) (congrArg (i • ·) ?_)
  have h := (hasWellDefinedBracket (Manifold.OverVectorSpace.orientation o)).classPairing_eq
    ((isGenericPair_comp_iff hinj hd).2 hαβ)
  rw [loopBracket_comp o _ f hinj hpres, hid] at h
  erw [Finsupp.mapDomain_id] at h
  exact h

end Goldman
