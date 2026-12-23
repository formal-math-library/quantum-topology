import Canon.Lemmas.RingTheory.CentralQuotientExt.Reduce
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Inflation into a module acyclic for the invariants

For a ring homomorphism `π : H →+* Q` the restriction of scalars `F` has the coextension `R` as
right adjoint.  When all higher `Ext`s from `F Q` to `M` vanish, `y ↦ F y ≫ counit` is a bijection
`Ext_Q(X, R M) ≅ Ext_H(F X, M)` for every finite `Q`-module `X`.

## Main results

* `GarsideBaxter.FiniteGeneration.inflate_bijective`: the bijection.
* `GarsideBaxter.FiniteGeneration.inflate_comp`: it commutes with precomposition.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits
open scoped ModuleCat

namespace GarsideBaxter.FiniteGeneration

variable {H Q : Type u} [Ring H] [Ring Q] (π : H →+* Q) {M : ModuleCat.{u} H}

/-- The inflation of a class with coefficients in the coextended module. -/
def inflate {X : ModuleCat.{u} Q} {n : ℕ}
    (y : Ext.{u} X ((ModuleCat.coextendScalars π).obj M) n) :
    Ext.{u} ((ModuleCat.restrictScalars π).obj X) M n :=
  (y.mapExactFunctor (ModuleCat.restrictScalars π)).comp
    (Ext.mk₀ ((ModuleCat.restrictCoextendScalarsAdj π).counit.app M)) (add_zero n)

/-- Inflation commutes with precomposition. -/
theorem inflate_comp {X Y : ModuleCat.{u} Q} {i n m : ℕ} (a : Ext.{u} X Y i)
    (y : Ext.{u} Y ((ModuleCat.coextendScalars π).obj M) n) (h : i + n = m) :
    inflate π (a.comp y h) =
      (a.mapExactFunctor (ModuleCat.restrictScalars π)).comp (inflate π y) h := by
  rw [inflate, Ext.mapExactFunctor_comp, inflate]
  exact Ext.comp_assoc _ _ _ h (add_zero n) (by omega)

/-- Inflation is additive. -/
theorem inflate_add {X : ModuleCat.{u} Q} {n : ℕ}
    (y z : Ext.{u} X ((ModuleCat.coextendScalars π).obj M) n) :
    inflate π (y + z) = inflate π y + inflate π z := by
  rw [inflate, Ext.mapExactFunctor_add, Ext.add_comp]
  rfl

/-- In degree zero inflation is the adjunction. -/
theorem inflate_mk₀ {X : ModuleCat.{u} Q} (f : X ⟶ (ModuleCat.coextendScalars π).obj M) :
    inflate π (Ext.mk₀ f) =
      Ext.mk₀ (((ModuleCat.restrictCoextendScalarsAdj π).homEquiv _ _).symm f) := by
  rw [inflate, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Adjunction.homEquiv_counit]

/-- In degree zero inflation is bijective. -/
theorem inflate_bijective_zero (X : ModuleCat.{u} Q) :
    Function.Bijective (inflate π : Ext.{u} X ((ModuleCat.coextendScalars π).obj M) 0 → _) := by
  refine ⟨fun y z h => ?_, fun x => ?_⟩
  · obtain ⟨f, rfl⟩ := Ext.mk₀_bijective _ _ |>.2 y
    obtain ⟨g, rfl⟩ := Ext.mk₀_bijective _ _ |>.2 z
    rw [inflate_mk₀, inflate_mk₀] at h
    exact congrArg _ (Equiv.injective _ ((Ext.mk₀_bijective _ _).1 h))
  · obtain ⟨f, rfl⟩ := Ext.mk₀_bijective _ _ |>.2 x
    exact ⟨Ext.mk₀ ((ModuleCat.restrictCoextendScalarsAdj π).homEquiv _ _ f),
      by rw [inflate_mk₀, Equiv.symm_apply_apply]⟩

/-- The higher `Ext`s out of a finite power of `Q` vanish if those out of `Q` do. -/
theorem ext_restrictScalars_pi_eq_zero {n : ℕ}
    (hM : ∀ x : Ext.{u} ((ModuleCat.restrictScalars π).obj (ModuleCat.of Q Q)) M n, x = 0)
    (r : ℕ) (x : Ext.{u} ((ModuleCat.restrictScalars π).obj (ModuleCat.of Q (Fin r → Q))) M n) :
    x = 0 := by
  classical
  let F := ModuleCat.restrictScalars.{u} π
  let p : Fin r → (ModuleCat.of Q (Fin r → Q) ⟶ ModuleCat.of Q Q) := fun i =>
    ModuleCat.ofHom (LinearMap.proj i)
  let j : Fin r → (ModuleCat.of Q Q ⟶ ModuleCat.of Q (Fin r → Q)) := fun i =>
    ModuleCat.ofHom (LinearMap.single Q (fun _ => Q) i)
  have hid : (∑ i, F.map (p i) ≫ F.map (j i)) = 𝟙 _ := by
    simp only [← F.map_comp, ← F.map_sum]
    rw [← F.map_id]
    congr 1
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    simp only [ModuleCat.hom_sum, LinearMap.coe_sum, Finset.sum_apply, ModuleCat.hom_id,
      LinearMap.id_apply]
    exact Finset.univ_sum_single v
  calc x = (Ext.mk₀ (𝟙 _)).comp x (zero_add n) := (Ext.mk₀_id_comp x).symm
    _ = 0 := by
      rw [← hid, Ext.mk₀_sum, Ext.sum_comp]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
        hM ((Ext.mk₀ (F.map (j i))).comp x (zero_add n)), Ext.comp_zero]

/-- **Inflation is bijective** into a module which is acyclic for the coextension. -/
theorem inflate_bijective [IsNoetherianRing Q]
    (hM : ∀ n (x : Ext.{u} ((ModuleCat.restrictScalars π).obj (ModuleCat.of Q Q)) M (n + 1)),
      x = 0)
    (X : ModuleCat.{u} Q) [Module.Finite Q X] (n : ℕ) :
    Function.Bijective (inflate π : Ext.{u} X ((ModuleCat.coextendScalars π).obj M) n → _) := by
  induction n generalizing X with
  | zero => exact inflate_bijective_zero π X
  | succ n ih =>
    obtain ⟨r, g, hg⟩ := Module.Finite.exists_fin' Q X
    let S := ShortComplex.mk (X₁ := ModuleCat.of Q g.ker) (X₂ := ModuleCat.of Q (Fin r → Q))
      (X₃ := X) (ModuleCat.ofHom g.ker.subtype) (ModuleCat.ofHom g)
      (ModuleCat.hom_ext (LinearMap.ext fun v => v.2))
    have hS : S.ShortExact := ShortComplex.ShortExact.mk'
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).2 fun v =>
        ⟨fun hv => ⟨⟨v, hv⟩, rfl⟩, by rintro ⟨w, rfl⟩; exact w.2⟩)
      ((ModuleCat.mono_iff_injective _).2 Subtype.val_injective)
      ((ModuleCat.epi_iff_surjective _).2 hg)
    have hFS := hS.map_of_exact (ModuleCat.restrictScalars.{u} π)
    have : Projective S.X₂ := inferInstanceAs (Projective (ModuleCat.of Q (Fin r → Q)))
    have : Module.Finite Q S.X₁ := inferInstanceAs (Module.Finite Q g.ker)
    have h1 := ih S.X₁
    have h2 := ih S.X₂
    have conn : ∀ z : Ext.{u} S.X₁ ((ModuleCat.coextendScalars π).obj M) n,
        inflate π (hS.extClass.comp z (add_comm 1 n)) =
          hFS.extClass.comp (inflate π z) (add_comm 1 n) := fun z => by
      rw [inflate_comp, Ext.mapExactFunctor_extClass]
      rfl
    refine ⟨?_, fun x => ?_⟩
    · intro y y' hy
      rw [← sub_eq_zero]
      have hd : inflate π (y - y') = 0 := by
        have h := inflate_add π (y - y') y'
        rw [sub_add_cancel, hy] at h
        exact right_eq_add.1 h
      obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₃ hS _ (y - y')
        (Ext.eq_zero_of_projective _) (add_comm 1 n)
      rw [← hz, conn] at hd
      obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₁ hFS _ _ (add_comm 1 n) hd
      obtain ⟨v, rfl⟩ := h2.2 w
      have : z = (Ext.mk₀ S.f).comp v (zero_add n) := h1.1 (by
        rw [inflate_comp, Ext.mapExactFunctor_mk₀]
        exact hw.symm)
      rw [← hz, this, ← Ext.comp_assoc _ _ _ (add_zero 1) (zero_add n) (by omega),
        hS.extClass_comp, Ext.zero_comp]
    · obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₃ hFS _ x
        (ext_restrictScalars_pi_eq_zero π (hM n) r _) (add_comm 1 n)
      obtain ⟨z, rfl⟩ := h1.2 z
      exact ⟨hS.extClass.comp z (add_comm 1 n), (conn z).trans hz⟩

end GarsideBaxter.FiniteGeneration
