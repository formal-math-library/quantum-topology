/-
The torus in its thickening, as a surface with non-trivial second homology class.
-/
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.Lasagna.Filling
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.AlgebraicTopology.LocalHomologyChain
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace
import Canon.Lemmas.Manifold.RealFundamentalClass
import Canon.Lemmas.Manifold.RealFundamentalClass.Basic
import Canon.Lemmas.Manifold.TopHomologyNonzero
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.SingularHomology.CycleClass

/-!
# The slice `T × 0` of a thickened torus

The torus `T × 0` of `T × ℝ`, framed along the line, is an embedded surface, and no non-zero
multiple of its fundamental class vanishes in the thickened torus.

## Main results

* `Lasagna.exists_surface_torusSlice`: the slice as a framed oriented surface.
* `Lasagna.cycleClass_push_torusSlice_ne_zero`: non-zero multiples of its class are non-zero.
-/

noncomputable section

namespace Lasagna

open scoped Manifold ContDiff
open CategoryTheory Simplicial Opposite AlgebraicTopology Module

/-- The inclusion of the torus as the slice at `0` of its thickening. -/
def torusSlice : C(Manifold.TorusOverHalfSpace,
    Manifold.TorusOverHalfSpace × EuclideanSpace ℝ (Fin 1)) :=
  ⟨fun t => (t, 0), continuous_id.prodMk continuous_const⟩

/-- The slice is smooth. -/
theorem contMDiff_torusSlice : ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod (𝓡 1)) ∞ torusSlice :=
  contMDiff_id.prodMk contMDiff_const

/-- The slice is injective. -/
theorem injective_torusSlice : Function.Injective torusSlice :=
  fun _ _ h => congrArg Prod.fst h

/-- The differential of the slice. -/
theorem mfderiv_torusSlice (t : Manifold.TorusOverHalfSpace) (w : TangentSpace (𝓡∂ 2) t) :
    mfderiv (𝓡∂ 2) ((𝓡∂ 2).prod (𝓡 1)) torusSlice t w = (w, 0) := by
  have h := ((hasMFDerivAt_id (I := 𝓡∂ 2) t).prodMk
    (hasMFDerivAt_const (I := 𝓡∂ 2) (I' := 𝓡 1) (0 : EuclideanSpace ℝ (Fin 1)) t)).mfderiv
  exact congrArg (fun φ => φ w) h

/-- The slice, framed along the line, is a surface without boundary with the orientation of the
torus. -/
theorem exists_surface_torusSlice :
    ∃ S : Surface ((𝓡∂ 2).prod (𝓡 1))
        (Manifold.TorusOverHalfSpace × EuclideanSpace ℝ (Fin 1)),
      S.carrier = Set.range torusSlice ∧ S.boundary = ∅ ∧
      ∀ s (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
          (Manifold.TorusOverHalfSpace.orientation.toFun s) →
        ((⟨torusSlice s, mfderiv (𝓡∂ 2) ((𝓡∂ 2).prod (𝓡 1)) torusSlice s (b 0)⟩ :
            TangentBundle ((𝓡∂ 2).prod (𝓡 1))
              (Manifold.TorusOverHalfSpace × EuclideanSpace ℝ (Fin 1))),
          (⟨torusSlice s, mfderiv (𝓡∂ 2) ((𝓡∂ 2).prod (𝓡 1)) torusSlice s (b 1)⟩ :
            TangentBundle ((𝓡∂ 2).prod (𝓡 1))
              (Manifold.TorusOverHalfSpace × EuclideanSpace ℝ (Fin 1)))) ∈ S.frames := by
  let T := Manifold.TorusOverHalfSpace
  let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let ν : T → TangentBundle ((𝓡∂ 2).prod (𝓡 1)) (T × EuclideanSpace ℝ (Fin 1)) := fun t =>
    (equivTangentBundleProd (𝓡∂ 2) T (𝓡 1) (EuclideanSpace ℝ (Fin 1))).symm
      (Bundle.zeroSection (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2) : T → Type) t,
        (⟨0, e₁⟩ : TangentBundle (𝓡 1) (EuclideanSpace ℝ (Fin 1))))
  refine ⟨{
    carrier := Set.range torusSlice
    boundary := torusSlice '' (𝓡∂ 2).boundary T
    frames := {p | ∃ (s : T) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
        (Manifold.TorusOverHalfSpace.orientation.toFun s) ∧
      p = (⟨torusSlice s, mfderiv (𝓡∂ 2) ((𝓡∂ 2).prod (𝓡 1)) torusSlice s (b 0)⟩,
        ⟨torusSlice s, mfderiv (𝓡∂ 2) ((𝓡∂ 2).prod (𝓡 1)) torusSlice s (b 1)⟩)}
    normal := Set.range ν
    exists_parametrization' := ⟨T, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, Manifold.TorusOverHalfSpace.orientation, torusSlice, ν,
      contMDiff_torusSlice, injective_torusSlice, fun s u w h => ?_,
      contMDiff_equivTangentBundleProd_symm.comp
        ((Bundle.contMDiff_zeroSection ℝ _).prodMk contMDiff_const),
      fun _ => rfl, fun s w h => ?_, rfl, rfl, rfl, rfl⟩ }, rfl, ?_,
    fun s b hb => ⟨s, b, hb, rfl⟩⟩
  · rw [mfderiv_torusSlice, mfderiv_torusSlice] at h
    exact congrArg Prod.fst h
  · have h2 := eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2
    have h3 : e₁ = 0 := congrArg Prod.snd (h2.trans (mfderiv_torusSlice s w))
    simpa [e₁] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h3
  · simp [Manifold.TorusOverHalfSpace.boundary_eq_empty, T]

/-- The boundary of the pushed fundamental cycle is zero. -/
theorem boundary_push_torusSlice {z : singularChain Manifold.TorusOverHalfSpace 2}
    (hz : Manifold.IsFundamentalCycle Manifold.TorusOverHalfSpace.orientation z) :
    singularChainBoundary (Manifold.TorusOverHalfSpace × EuclideanSpace ℝ (Fin 1)) 2
      (singularChainPush 2 torusSlice z) = 0 := by
  rw [singularChainBoundary_singularChainPush, hz.boundary_eq_zero, map_zero]

/-- A non-zero multiple of the class of the slice is not zero in the thickened torus. -/
theorem cycleClass_push_torusSlice_ne_zero {z : singularChain Manifold.TorusOverHalfSpace 2}
    (hz : Manifold.IsFundamentalCycle Manifold.TorusOverHalfSpace.orientation z) {n : ℤ}
    (hn : n ≠ 0) :
    n • cycleClass ℤ
        (singularChainComplexB ℤ (Manifold.TorusOverHalfSpace × EuclideanSpace ℝ (Fin 1))) 2
        ((singularChainLinearEquivFinsupp ℤ _ 2).symm (singularChainPush 2 torusSlice z)) ≠ 0 := by
  intro h0
  have hc := isCycle_singularChainLinearEquivFinsupp_symm _ (boundary_push_torusSlice hz)
  have hb : singularChainBoundary (Manifold.TorusOverHalfSpace × EuclideanSpace ℝ (Fin 1)) 2
      (n • singularChainPush 2 torusSlice z) = 0 := by
    rw [map_zsmul, boundary_push_torusSlice hz, smul_zero]
  rw [← (AlgebraicTopology.cycleClass_zsmul _ 2 n _ hc).2, ← map_zsmul] at h0
  obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff ℤ 2 _
    (isCycle_singularChainLinearEquivFinsupp_symm _ hb)).1 h0
  have hw' : singularChainBoundary _ 3 (singularChainLinearEquivFinsupp ℤ _ 3 w) =
      n • singularChainPush 2 torusSlice z := by
    apply (singularChainLinearEquivFinsupp ℤ _ 2).symm.injective
    rw [singularChainLinearEquivFinsupp_symm_singularChainBoundary, LinearEquiv.symm_apply_apply]
    exact hw
  let p : C(Manifold.TorusOverHalfSpace × EuclideanSpace ℝ (Fin 1), Manifold.TorusOverHalfSpace) :=
    ⟨Prod.fst, continuous_fst⟩
  refine hz.zsmul_ne_boundary hn
    (singularChainPush 3 p (singularChainLinearEquivFinsupp ℤ _ 3 w)) ?_
  rw [singularChainBoundary_singularChainPush, hw', map_zsmul, ← singularChainPush_comp]
  exact congrArg (n • ·) Finsupp.mapDomain_id

end Lasagna

end
