import Canon.DerivedGeometry.AmpleSheaf
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorPairs

/-!
# The values of the tensor product

The value of the tensor product of a symmetric monoidal infinity-category, as a functor of two
variables, at two objects is a tensor product of them.

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.IsTensorProduct.isTensorOf_app`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶ underlying C.proj}

/-- **The value of the tensor product** at two objects is a tensor product of them. -/
theorem SymmetricMonoidalInfinityCategory.IsTensorProduct.isTensorOf_app (hT : C.IsTensorProduct T)
    (x y : (underlying C.proj : SSet.{u}) _⦋0⦌) :
    IsTensorOf C.proj ![x.1, y.1] (T.app _ (x, y)).1 := by
  obtain ⟨w, r, t, hw, ht, hc⟩ := SatakeTheory.exists_isPointwiseTensorOf_pair hT
    (P := (SSet.const x : (Δ[0] : SSet.{u}) ⟶ _)) (Q := SSet.const y) (areNaturallyEquivalent_refl _)
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hx := const_app_vertex x o
  have hy := const_app_vertex y o
  have key {s b : NFin.{u} _⦋0⦌} {e : Edge s b} {h : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ C.total}
      {f g : (Δ[0] : SSet.{u}) ⟶ C.total} (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g)
      (hh : IsCoCartesianTransformation C.proj e.edge h) {v : C.total _⦋0⦌} (hv : g.app _ o = v) :
      ∃ e' : Edge (f.app _ o) v, IsCoCartesianEdge C.proj e'.edge ∧
        C.proj.app _ e'.edge = e.edge := by
    subst hv
    refine ⟨MapEdge.component h h₀ h₁ o, hh.2 o, (SSet.yonedaEquiv_comp _ _).symm.trans ?_⟩
    rw [Category.assoc, hh.1, lift_snd_assoc, Category.id_comp]
    exact Equiv.apply_symm_apply _ _
  exact ⟨w.app _ o, Fin.forall_fin_two.2
    ⟨key (hw.ι₀_proj 0) (hw.ι₁_proj 0) (hw.isCoCartesian 0) (congrArg Subtype.val hx),
      key (hw.ι₀_proj 1) (hw.ι₁_proj 1) (hw.isCoCartesian 1) (congrArg Subtype.val hy)⟩,
    key ht.ι₀_eq ht.ι₁_eq hc (congrArg (fun p => (T.app _ p).1) (Prod.ext hx hy))⟩

end InfinityCat
