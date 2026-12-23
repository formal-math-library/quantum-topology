/-
Maps of stable curves to the sphere with three marked fibres.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.Space

/-!
# Maps with marked fibres

A stable map `f` of degree `d` has `d` points over each of three points `q i` of the sphere.  With
these as marked points its domain is a stable curve `C`, and `f` is a map of `C` to the sphere.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.IsFibreMap`: maps of `C` that have the last marks as fibres.
-/

open Function Set StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {g n d : ℕ} {f : StableMap g n d} {q : Fin 3 → OnePoint ℂ}
  {C D : StableNodalCurve g (n + 3 * d)} {φ : D.carrier → OnePoint ℂ}

/-- A **map of degree `d`** of the stable curve `C` to the sphere that has the last `3 d` marked
points of `C` **as its fibres** over the points `q i`. -/
structure IsFibreMap (C : StableNodalCurve g (n + 3 * d)) (q : Fin 3 → OnePoint ℂ)
    (φ : C.carrier → OnePoint ℂ) : Prop where
  mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ
  node_eq : ∀ k, φ (C.node k).1 = φ (C.node k).2
  finite_ncard_ne : {p | (φ ⁻¹' {p}).ncard ≠ d}.Finite
  preimage_eq : ∀ i, φ ⁻¹' {q i} = range fun j => C.mark (Fin.natAdd n (finProdFinEquiv (i, j)))

/-- A function with equal values at two points has equal values at the same two points. -/
theorem apply_eq_of_mk_eq {X Y : Type*} {F : X → Y} {a b a' b' : X} (h : s(a, b) = s(a', b'))
    (hF : F a = F b) : F a' = F b' := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hF, hF.symm]

/-- A stable map is a map of its domain, marked by the fibres. -/
theorem isFibreMap_comp {e : RiemannSurface.Biholomorph C.carrier f.curve.carrier}
    (h1 : Sym2.map e.toEquiv '' C.nodePairs = f.curve.nodePairs)
    (h2 : ∀ i, f.toFun ⁻¹' {q i} =
      range fun j => e.toEquiv (C.mark (Fin.natAdd n (finProdFinEquiv (i, j))))) :
    IsFibreMap C q (f.toFun ∘ e.toEquiv) := by
  refine ⟨f.mdifferentiable.comp e.mdifferentiable_toFun, fun k => ?_, ?_, fun i => ?_⟩
  · obtain ⟨k', hk'⟩ : s(e.toEquiv (C.node k).1, e.toEquiv (C.node k).2) ∈ f.curve.nodePairs :=
      h1 ▸ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact apply_eq_of_mk_eq (F := f.toFun) hk' (f.toFun_node k')
  · simpa only [preimage_comp, ← Equiv.image_symm_eq_preimage, ncard_image_of_injective _
      e.toEquiv.symm.injective] using f.finite_ncard_ne
  · rw [preimage_comp, h2, ← Equiv.image_symm_eq_preimage, ← range_comp]
    exact congrArg range (funext fun j => e.toEquiv.symm_apply_apply _)

/-- A stable map is a map of each of its domains marked by the fibres. -/
theorem IsFibreCurve.exists_isFibreMap (h : IsFibreCurve f q C) :
    ∃ e : RiemannSurface.Biholomorph C.carrier f.curve.carrier,
      Sym2.map e.toEquiv '' C.nodePairs = f.curve.nodePairs ∧
        (∀ i, e.toEquiv (C.mark (Fin.castAdd (3 * d) i)) = f.curve.mark i) ∧
          IsFibreMap C q (f.toFun ∘ e.toEquiv) :=
  let ⟨e, h1, h2, h3⟩ := h
  ⟨e, h1, h2, isFibreMap_comp h1 h3⟩

/-- Isomorphic curves have the same maps. -/
theorem IsFibreMap.comp (h : IsFibreMap D q φ) {e : RiemannSurface.Biholomorph C.carrier D.carrier}
    (he : IsNodalIso C D e) : IsFibreMap C q (φ ∘ e.toEquiv) := by
  refine ⟨h.mdifferentiable.comp e.mdifferentiable_toFun, fun k => ?_, ?_, fun i => ?_⟩
  · obtain ⟨k', hk'⟩ : s(e.toEquiv (C.node k).1, e.toEquiv (C.node k).2) ∈ D.nodePairs :=
      he.1 ▸ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact apply_eq_of_mk_eq (F := φ) hk' (h.node_eq k')
  · simpa only [preimage_comp, ← Equiv.image_symm_eq_preimage, ncard_image_of_injective _
      e.toEquiv.symm.injective] using h.finite_ncard_ne
  · rw [preimage_comp, h.preimage_eq, ← Equiv.image_symm_eq_preimage, ← range_comp]
    refine congrArg range (funext fun j => ?_)
    rw [comp_apply, he.2, Equiv.symm_apply_apply]

end GromovWitten.FixedMaps.StableMap
