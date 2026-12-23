/-
The intersection number of a chain with a set of zeros, read off from any chain near the zeros.
-/
import Canon.Published2.SingularHomology.ZeroIndex

/-!
# The intersection number with a set of zeros

## Main results

* `Published2.SingularHomology.zeroIndex_eq`: the number is the local degree of the image of any
  homologous chain of the neighbourhood.
* `Published2.SingularHomology.zeroIndex_map`: it is natural.
-/

open Set TopologicalSpace

noncomputable section

namespace Published2.SingularHomology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {U : Opens X} {V : Opens Y} {n : ℕ}
  {f : C(U, EuclideanSpace ℝ (Fin n))}

/-- The intersection number is the local degree at zero of the image of any relative cycle of the
neighbourhood that is homologous to the given one. -/
theorem zeroIndex_eq (hf : IsClosed (zeros f)) {z : relativeCycles ℤ (zeros f)ᶜ n}
    {w : relativeCycles ℤ (f ⁻¹' {0})ᶜ n}
    (h : z.1 - (mapRelativeCycles ℤ (inclusion U) (mapsTo_inclusion f) n w).1 ∈
      relativeBoundaries ℤ (zeros f)ᶜ n) :
    zeroIndex f hf z = localDegree 0 (mapRelativeCycles ℤ f (mapsTo_compl_zero f) n w) :=
  (existsUnique_localDegree_map f hf z).unique (existsUnique_localDegree_map f hf z).choose_spec.1
    ⟨w, h, rfl⟩

/-- **Naturality.** Let `g` be a map from `Y` to `X` and `f'` a map on an open subset of `Y` which
is the restriction of `f ∘ g` and has all zeros of `f ∘ g` among its own. Then the intersection
number of a chain of `Y` with the zeros of `f'` is that of its image with the zeros of `f`. -/
theorem zeroIndex_map (hf : IsClosed (zeros f)) (g : C(Y, X))
    {f' : C(V, EuclideanSpace ℝ (Fin n))} (hf' : IsClosed (zeros f'))
    (hg : ∀ y : V, ∃ h : g y ∈ U, f' y = f ⟨g y, h⟩) (hz : MapsTo g (zeros f')ᶜ (zeros f)ᶜ)
    (z : relativeCycles ℤ (zeros f')ᶜ n) :
    zeroIndex f hf (mapRelativeCycles ℤ g hz n z) = zeroIndex f' hf' z := by
  obtain ⟨-, ⟨w, hw, -⟩, -⟩ := existsUnique_localDegree_map f' hf' z
  let k : C(V, U) := ⟨fun y => ⟨g y, (hg y).1⟩, by fun_prop⟩
  have hk : f.comp k = f' := ContinuousMap.ext fun y => (hg y).2.symm
  have hkz : MapsTo k (f' ⁻¹' {0})ᶜ (f ⁻¹' {0})ᶜ := fun y hy h =>
    hy ((DFunLike.congr_fun hk y).symm.trans h)
  have hc : (inclusion U).comp k = g.comp (inclusion V) := rfl
  have e : mapRelativeCycles ℤ (inclusion U) (mapsTo_inclusion f) n
      (mapRelativeCycles ℤ k hkz n w) =
        mapRelativeCycles ℤ g hz n (mapRelativeCycles ℤ (inclusion V) (mapsTo_inclusion f') n w) :=
    (mapRelativeCycles_comp hc hkz (mapsTo_inclusion f) (hz.comp (mapsTo_inclusion f')) w).trans
      (mapRelativeCycles_comp (m := g.comp (inclusion V)) rfl (mapsTo_inclusion f') hz _ w).symm
  rw [zeroIndex_eq hf' hw, zeroIndex_eq hf (w := mapRelativeCycles ℤ k hkz n w),
    mapRelativeCycles_comp hk]
  rw [e, ← Submodule.coe_sub, ← map_sub]
  exact map_mem_relativeBoundaries g hz hw

end Published2.SingularHomology

end
