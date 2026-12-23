/-
Vector fields and quadratic differentials on the covers in a curve.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.FieldValue
import Canon.Lemmas.GromovWitten.FixedMaps.QuadraticMap
import Canon.Lemmas.GromovWitten.FixedMaps.SphereQuadratic
import Canon.Lemmas.RiemannSurface.InverseHolomorphic

/-!
# Vector fields and quadratic differentials on covers

The components of a curve on which a fixed stable map is not constant are spheres.  Their special
points lie over `0` and `∞`.  Here such a sphere is a holomorphic open embedding `j` of the sphere.

## Main results

* `GromovWitten.FixedMaps.quadraticDifferential_cover`: quadratic differentials with simple poles at
  the special points vanish on covers.
* `GromovWitten.FixedMaps.exists_cover_field`: the vector fields are `(a + b z + c z²) ∂/∂z` there.
* `GromovWitten.FixedMaps.tensorMap_lieDerivative_cover`: a torus acts on them.
* `GromovWitten.FixedMaps.exists_tensorMap_eq`: they extend by zero to the curve.
-/

open Filter Set Topology Canon.Models.RiemannSphereOnePoint OnePoint RiemannSurface
open scoped Manifold

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {j : OnePoint ℂ → X} {S : Set X} {q v ξ : atlas ℂ X → ℂ → ℂ}

/-- The inverse of a holomorphic open embedding of the sphere is holomorphic. -/
theorem mdifferentiableOn_cover_symm (hj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j) (ho : IsOpenEmbedding j) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (ho.toOpenPartialHomeomorph j).symm
      (ho.toOpenPartialHomeomorph j).target :=
  RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn isOpen_univ
    (ho.toOpenPartialHomeomorph j).open_target hj.mdifferentiableOn
    (by simpa using (ho.toOpenPartialHomeomorph j).bijOn)
    ⟨fun _ _ => ho.toOpenPartialHomeomorph_left_inv j,
      fun _ hx => (ho.toOpenPartialHomeomorph j).right_inv hx⟩
    (ho.toOpenPartialHomeomorph j).continuousOn_symm

/-- **Covers have no quadratic differentials**: a quadratic differential of a surface with simple
poles vanishes on every sphere in it on which the poles are two points at most. -/
theorem quadraticDifferential_cover (hj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j) (ho : IsOpenEmbedding j)
    (hS : IsClosed S) (hSj : j ⁻¹' S ⊆ {((0 : ℂ) : OnePoint ℂ), ∞})
    (hq : q ∈ quadraticDifferentials S) {e : atlas ℂ X} {z : ℂ} (hz : e.1.symm z ∈ range j) :
    q e z = 0 := by
  set E := ho.toOpenPartialHomeomorph j with hE
  by_cases hze : z ∈ e.1.target
  swap
  · exact (hq.1 e e).2.1 fun h => hze h.1
  have h1 : tensorMap 2 E.symm q ∈ quadraticDifferentials (j ⁻¹' S) := by
    refine tensorMap_mem_quadraticDifferentials hS hq ?_ ?_ fun x hx => ?_
    · exact hj.mdifferentiableOn (s := univ)
    · simp [hE]
    · rw [mem_preimage]
      exact Eq.to_iff (congrArg (· ∈ S) (E.right_inv hx))
  rw [quadraticDifferentials_sphere hSj, Submodule.mem_bot] at h1
  have h2 := tensorMap_symm_tensorMap (E := E.symm) (k := 2) (t := q) (e := e) (z := z)
    (mdifferentiableOn_cover_symm hj ho) (hj.mdifferentiableOn (s := univ)) hze
    (by simpa [hE] using hz) (isTensorAt_of_mem_quadraticDifferentials hq _)
  have h3 := tensorMap_smul (k := 2) (E := E) 0 (0 : atlas ℂ (OnePoint ℂ) → ℂ → ℂ)
  rw [zero_smul, zero_smul] at h3
  rw [← h2, h1]
  exact congrFun (congrFun h3 e) z

/-- **The vector fields on a cover.** -/
theorem exists_cover_field (hj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j) (ho : IsOpenEmbedding j)
    (hv : v ∈ vectorFields X) :
    ∃ a b c, tensorMap (-1) (ho.toOpenPartialHomeomorph j).symm v = sphereField a b c := by
  exact exists_eq_sphereField (tensorMap_mem_vectorFields (hj.mdifferentiableOn (s := univ))
    (by simp) (fun _ _ _ => differentiableAt_of_mem_vectorFields hv)
    fun x _ => isTensorAt_of_mem_vectorFields hv x)

/-- **The torus on the vector fields on a cover.**  It acts by the field `ξ`, which is `u z ∂/∂z` on
the cover. -/
theorem tensorMap_lieDerivative_cover (hj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j) (ho : IsOpenEmbedding j)
    (hξ : ξ ∈ vectorFields X) (hv : v ∈ vectorFields X) {u a b c : ℂ}
    (hξu : tensorMap (-1) (ho.toOpenPartialHomeomorph j).symm ξ = sphereField 0 u 0)
    (hvc : tensorMap (-1) (ho.toOpenPartialHomeomorph j).symm v = sphereField a b c) :
    tensorMap (-1) (ho.toOpenPartialHomeomorph j).symm (lieDerivative (-1) ξ v) =
      sphereField (-u * a) 0 (u * c) := by
  rw [← lieDerivative_sphereField, ← hξu, ← hvc]
  funext f z
  have hf : f.1.target = univ := by
    rcases show f.1 = chartZero ∨ f.1 = chartInfty from f.2 with h | h
    · rw [h, chartZero_target]
    · rw [h, chartInfty_target]
  exact tensorMap_lieDerivative (hj.mdifferentiableOn (s := univ)) hξ ⟨hf ▸ mem_univ z, by simp⟩
    (Eventually.of_forall (isTensorAt_of_mem_vectorFields hv))
    (differentiableAt_of_mem_vectorFields hv (mem_chart_source ℂ _))

/-- **The extension by zero** of vector fields on disjoint covers. -/
theorem exists_tensorMap_eq {ι : Type*} [Finite ι] {j : ι → OnePoint ℂ → X}
    (hj : ∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (j k)) (ho : ∀ k, IsOpenEmbedding (j k))
    (hd : ∀ k l, k ≠ l → Disjoint (range (j k)) (range (j l)))
    {v : ι → atlas ℂ (OnePoint ℂ) → ℂ → ℂ} (hv : ∀ k, v k ∈ vectorFields (OnePoint ℂ))
    (hS : ∀ k p, j k p ∈ S → fieldValue p (v k) = 0) :
    ∃ ξ ∈ vectorFieldsVanishing S,
      (∀ k, tensorMap (-1) ((ho k).toOpenPartialHomeomorph (j k)).symm ξ = v k) ∧
      ∀ (e : atlas ℂ X) z, (∀ k, e.1.symm z ∉ range (j k)) → ξ e z = 0 := by
  have := Fintype.ofFinite ι
  have hE (k : ι) := mdifferentiableOn_cover_symm (hj k) (ho k)
  have hc (k : ι) : IsClosed ((ho k).toOpenPartialHomeomorph (j k)).target := by
    simpa using (isCompact_range (hj k).continuous).isClosed
  set V : ι → atlas ℂ X → ℂ → ℂ := fun k =>
    tensorMap (-1) ((ho k).toOpenPartialHomeomorph (j k)) (v k) with hV
  have hVm (k : ι) : V k ∈ vectorFields X := tensorMap_mem_vectorFields (hE k) (hc k)
    (fun _ _ _ => differentiableAt_of_mem_vectorFields (hv k))
    fun x _ => isTensorAt_of_mem_vectorFields (hv k) x
  have hV0 (k : ι) (e : atlas ℂ X) (z : ℂ) (hz : e.1.symm z ∉ range (j k)) : V k e z = 0 :=
    indicator_of_notMem (fun h' => hz (by simpa using h'.2)) _
  refine ⟨∑ k, V k, ⟨Submodule.sum_mem _ fun k _ => hVm k, fun x hx => ?_⟩, fun k => ?_,
    fun e z hz => ?_⟩
  · rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hxk : x ∈ range (j k)
    · obtain ⟨p, rfl⟩ := hxk
      exact (tensorMap_apply_chartAt (k := -1) (E := (ho k).toOpenPartialHomeomorph (j k))
        (x := p) (by simp) _).trans (mul_eq_zero_of_left (hS k p hx) _)
    · exact hV0 k _ _ (by rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)])
  · let L : (atlas ℂ X → ℂ → ℂ) →ₗ[ℂ] atlas ℂ (OnePoint ℂ) → ℂ → ℂ :=
      { toFun := tensorMap (-1) ((ho k).toOpenPartialHomeomorph (j k)).symm
        map_add' := tensorMap_add
        map_smul' := tensorMap_smul }
    refine (map_sum L V Finset.univ).trans ((Finset.sum_eq_single k (fun l _ hl => ?_)
      fun h => absurd (Finset.mem_univ k) h).trans ?_)
    · funext f z
      refine indicator_apply_eq_zero.2 fun _ => mul_eq_zero_of_left (hV0 l _ _ ?_) _
      rw [(chartAt ℂ _).left_inv (mem_chart_source ℂ _)]
      exact disjoint_left.1 (hd k l hl.symm) (mem_range_self _)
    · funext f z
      by_cases hz : z ∈ f.1.target
      · exact tensorMap_symm_tensorMap ((hj k).mdifferentiableOn (s := univ)) (hE k) hz (by simp)
          (isTensorAt_of_mem_vectorFields (hv k) _)
      · exact (indicator_of_notMem (fun h' => hz h'.1) _).trans ((hv k f f).2.1 hz).symm
  · rw [Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_eq_zero fun k _ => hV0 k e z (hz k)

end GromovWitten.FixedMaps
