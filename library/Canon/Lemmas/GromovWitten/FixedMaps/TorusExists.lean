/-
The torus acts on the domain of every assembled map.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Components
import Canon.Lemmas.GromovWitten.FixedMaps.Rotation
import Canon.Lemmas.GromovWitten.FixedMaps.TorusField
import Canon.Lemmas.GromovWitten.FixedMaps.Vertices

/-!
# The torus on the domain of an assembled map

A torus that turns the sphere acts on the domain of every stable map that is put together from
contracted curves and covers: there is a vector field on the domain that lifts the field `t z ∂/∂z`
of the sphere and vanishes at the nodes and marked points.

## Main result

* `GromovWitten.FixedMaps.IsAssembly.exists_torusField`.
-/

open Function Set Topology Canon.Models.RiemannSphereOnePoint OnePoint RiemannSurface
open scoped Manifold

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {g d h n a b e : ℕ} {Γ : TorusKnotBrane.FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {N : Fin a ⊕ Fin b → ℕ} {C : ∀ v, StableNodalCurve (Γ.genus v) (N v)}
  {f : StableMap g (h + n) d} {i : ∀ v, (C v).carrier → f.curve.carrier}
  {j : Fin e → OnePoint ℂ → f.curve.carrier}

/-- **The torus acts on the domain** of an assembled map.  It turns the covers, a cover of degree
`d` with the weight `t / d`, and leaves the contracted curves alone. -/
theorem IsAssembly.exists_torusField (hA : IsAssembly Γ m C f i j) (t : ℂ) :
    ∃ ζ, IsTorusField f.curve.node f.toFun t ζ ∧
      IsRotation f.curve.specialSet j (fun k => t / (Γ.degree k : ℕ)) ζ := by
  obtain ⟨ζ, hζ⟩ := exists_isRotation (S := f.curve.specialSet) (fun k => (hA.cover k).1)
    (fun k => (hA.cover k).2.1) (fun k l hkl => disjoint_left.2 (by
      rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
      exact hkl (congrArg Prod.fst (Sum.inr_injective
        (hA.bijective.1 (a₁ := .inr (k, z)) (a₂ := .inr (l, w)) hw.symm)))))
    (fun k x hx => (StableMap.toFun_eq_of_mem_specialSet hA.toModuli_mem_fixedLocus hx).imp
      (hA.toFun_cover_eq_iff (s := false)).1 (hA.toFun_cover_eq_iff (s := true)).1)
    fun k => t / (Γ.degree k : ℕ)
  refine ⟨ζ, ⟨hζ.mem.1, fun e z hz hx => apply_eq_zero_of_mem hζ.mem e hz (Or.inl ?_),
    fun y z hy => ?_⟩, hζ⟩
  · rcases hx with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨(k, false), hk⟩
    · exact ⟨(k, true), hk⟩
  · obtain ⟨⟨v, x⟩ | ⟨k, x⟩, rfl⟩ := hA.bijective.2 y
    · have h0 : ζ ⟨chartAt ℂ (i v.1 x), chart_mem_atlas ℂ _⟩ (chartAt ℂ (i v.1 x) (i v.1 x)) = 0 :=
        hζ.eq_zero _ _ fun k ⟨p, hp⟩ => by
          rw [(chartAt ℂ _).left_inv (mem_chart_source ℂ _)] at hp
          exact absurd (hA.bijective.1 (a₁ := .inr (k, p)) (a₂ := .inl ⟨v, x⟩) hp) (by simp)
      have hz : z = 0 := by
        have h1 := ((hA.curve v.1 v.2).2.2 x).symm.trans hy
        rw [endPoint] at h1
        split_ifs at h1
        · exact absurd h1.symm (OnePoint.coe_ne_infty z)
        · exact (OnePoint.coe_injective h1).symm
      exact (mul_eq_zero_of_left h0 _).trans (by rw [hz, mul_zero])
    · have h1 := fieldDerivative_tensorMap (hA.cover k).1 (hA.cover k).2.1 hζ.mem.1
        (mdifferentiableAt_chartZero f.mdifferentiable
          fun h => OnePoint.coe_ne_infty z (hy.symm.trans h))
      refine h1.symm.trans ?_
      rw [hζ.tensorMap_eq k, Function.comp_assoc,
        show f.toFun ∘ j k = OnePoint.map fun z : ℂ => z ^ (Γ.degree k : ℕ) from
          funext (hA.cover k).2.2]
      exact (isTorusField_sphereField (node := fun k : Empty => k.elim) (Γ.degree_pos k).ne' t
        (by simp [branches])).fieldDerivative_eq x z (((hA.cover k).2.2 x).symm.trans hy)

end GromovWitten.FixedMaps
