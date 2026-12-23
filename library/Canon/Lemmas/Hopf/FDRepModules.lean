import Canon.Hopf.FDRep
import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# Finite-dimensional representations are modules of finite dimension

A representation of an algebra `A` over a field `k` on a finite-dimensional space is the same as a
left `A`-module of finite dimension over `k`: the element `a` acts on the module as `ρ a`.

## Main result

* `Hopf.FDRep.exists_fullyFaithful_moduleCat`.
-/

open CategoryTheory
open scoped ModuleCat

universe u v

namespace Hopf.FDRep

variable (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A]

/-- The module of a representation. -/
def toModuleCat : FDRep k A ⥤ ModuleCat.{u} A where
  obj M := @ModuleCat.of A _ M.V _ (Module.compHom M.V M.ρ.toRingHom)
  map {M N} f := @ModuleCat.ofHom A _ M.V N.V _ (Module.compHom M.V M.ρ.toRingHom) _
    (Module.compHom N.V N.ρ.toRingHom)
    (@LinearMap.mk _ _ _ _ _ _ _ _ _ (_) (_) f.1.toAddHom fun a v => LinearMap.congr_fun (f.2 a) v)

/-- **Finite-dimensional representations are the modules of finite dimension**: an element `a` of
the algebra acts on the module of the representation `ρ` as `ρ a`, the homomorphisms are the same,
and every module of finite dimension over `k` is one of these. -/
theorem exists_fullyFaithful_moduleCat :
    ∃ F : FDRep k A ⥤ ModuleCat.{u} A, F.Full ∧ F.Faithful ∧
      (∀ M, ∃ e : M.V ≃+ F.obj M, ∀ a v, e (M.ρ a v) = a • e v) ∧
      ∀ N, F.essImage N ↔ FiniteDimensional k N := by
  refine ⟨toModuleCat k A, ⟨fun {M N} φ => ?_⟩, ⟨fun {M N f g} h => ?_⟩,
    fun M => ⟨AddEquiv.refl _, fun _ _ => rfl⟩, fun N => ⟨fun ⟨M, ⟨e⟩⟩ => ?_, fun h => ?_⟩⟩
  · have hφ (a : A) (v : M.V) : φ.hom (M.ρ a v) = N.ρ a (φ.hom v) := φ.hom.map_smul a v
    refine ⟨⟨{ φ.hom.toAddHom with map_smul' := fun c v => ?_ }, mem_intertwiners fun a =>
      LinearMap.ext fun v => hφ a v⟩, rfl⟩
    have h := hφ (algebraMap k A c) v
    rwa [AlgHom.commutes, AlgHom.commutes] at h
  · exact hom_ext (LinearMap.ext fun v => congrArg (fun t => t.hom v) h)
  · have he (c : k) (v : M.V) : e.hom.hom (c • v) = c • e.hom.hom v := by
      have h : e.hom.hom (M.ρ (algebraMap k A c) v) = algebraMap k A c • e.hom.hom v :=
        e.hom.hom.map_smul (algebraMap k A c) v
      rwa [AlgHom.commutes, Module.algebraMap_end_apply] at h
    exact Module.Finite.of_surjective { e.hom.hom.toAddHom with map_smul' := he : M.V →ₗ[k] N }
      e.toLinearEquiv.surjective
  · let M : FDRep k A := { V := N, ρ := Algebra.lsmul k k N }
    let _ : Module A M.V := Module.compHom M.V M.ρ.toRingHom
    let e : M.V ≃ₗ[A] N := { AddEquiv.refl N with map_smul' := fun _ _ => rfl }
    exact ⟨M, ⟨e.toModuleIso⟩⟩

end Hopf.FDRep
