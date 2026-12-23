/-
Complexes of graded modules are direct sums of cochain complexes, one in each degree.
-/
import Canon.LinkPoly.FoamEvaluation.Complex
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Complexes of graded modules and families of cochain complexes

Maps between modules with pieces form a complex of graded modules (`GlFoam.IsGradedComplex`)
exactly when they are the direct sum of cochain complexes of modules, one in each degree.

## Main results

* `GlFoam.isGradedComplex_iff_exists_cochainComplex`.
-/

open DirectSum

universe v

namespace GlFoam

/-- **A complex of graded modules is a family of cochain complexes**: the pieces of each degree
form a cochain complex of modules, and the maps are the direct sums of their differentials. -/
theorem isGradedComplex_iff_exists_cochainComplex {R k : Type*} [CommRing R] [CommRing k]
    [Algebra k R] {C : ℤ → Type v} [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    [∀ i, Module k (C i)] [∀ i, IsScalarTower k R (C i)] {d : ∀ i i', C i →ₗ[R] C i'}
    {P : ∀ i, ℤ → Submodule k (C i)} :
    IsGradedComplex d P ↔ ∃ (G : ℤ → CochainComplex (ModuleCat.{v} k) ℤ)
      (e : ∀ i, (⨁ j, (G j).X i) ≃ₗ[k] C i),
      (∀ i j c, c ∈ P i j ↔ ∃ x, e i (lof k ℤ (fun j => (G j).X i) j x) = c) ∧
        ∀ i i' j x, d i i' (e i (lof k ℤ (fun j => (G j).X i) j x)) =
          e i' (lof k ℤ (fun j => (G j).X i') j (((G j).d i i').hom x)) := by
  constructor
  · intro h
    have hm : ∀ i i' j, ∀ x ∈ P i j, (d i i').restrictScalars k x ∈ P i' j := fun i i' j x hx => by
      by_cases hi : i' = i + 1
      · subst hi
        exact h.2.1 i j ⟨x, hx, rfl⟩
      · simp [h.2.2.2 i i' hi]
    let G : ℤ → CochainComplex (ModuleCat.{v} k) ℤ := fun j =>
      { X := fun i => ModuleCat.of k (P i j)
        d := fun i i' => ModuleCat.ofHom (((d i i').restrictScalars k).restrict (hm i i' j))
        shape := fun i i' hi => ModuleCat.hom_ext <| LinearMap.ext fun x => Subtype.ext <|
          LinearMap.congr_fun (h.2.2.2 i i' fun e => hi e.symm) (x : C i)
        d_comp_d' := by
          rintro i _ _ rfl rfl
          exact ModuleCat.hom_ext <| LinearMap.ext fun x => Subtype.ext <|
            LinearMap.congr_fun (h.1 i) (x : C i) }
    refine ⟨G, fun i => LinearEquiv.ofBijective (coeLinearMap (P i)) (h.2.2.1 i),
      fun i j c => ⟨fun hc => ⟨⟨c, hc⟩, coeLinearMap_lof (P i) j ⟨c, hc⟩⟩, ?_⟩, fun i i' j x => ?_⟩
    · rintro ⟨x, rfl⟩
      exact (coeLinearMap_lof (P i) j x).symm ▸ x.2
    · exact (congrArg (d i i') (coeLinearMap_lof (P i) j x)).trans
        (coeLinearMap_lof (P i') j (((G j).d i i').hom x)).symm
  · rintro ⟨G, e, hP, hd⟩
    have hext : ∀ {i i'} {f g : C i →ₗ[R] C i'},
        (∀ j x, f (e i (lof k ℤ (fun j => (G j).X i) j x)) =
          g (e i (lof k ℤ (fun j => (G j).X i) j x))) → f = g := fun {i i' f g} hfg => by
      have hk : f.restrictScalars k ∘ₗ (e i).toLinearMap =
          g.restrictScalars k ∘ₗ (e i).toLinearMap :=
        DirectSum.linearMap_ext k fun j => LinearMap.ext fun x => hfg j x
      exact LinearMap.ext fun c => by simpa using LinearMap.congr_fun hk ((e i).symm c)
    refine ⟨fun i => hext fun j x => ?_, fun i j => ?_, fun i => ?_,
      fun i i' hi => hext fun j x => ?_⟩
    · have h0 : ((G j).d (i + 1) (i + 1 + 1)).hom (((G j).d i (i + 1)).hom x) = 0 :=
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((G j).d_comp_d i (i + 1) (i + 1 + 1))) x
      rw [LinearMap.comp_apply, hd, hd, h0]
      simp
    · rintro _ ⟨c, hc, rfl⟩
      obtain ⟨x, rfl⟩ := (hP i j c).1 hc
      exact (hP (i + 1) j _).2 ⟨_, (hd i (i + 1) j x).symm⟩
    · let f : ∀ j, (G j).X i →ₗ[k] P i j := fun j =>
        ((e i).toLinearMap ∘ₗ lof k ℤ (fun j => (G j).X i) j).codRestrict (P i j)
          fun x => (hP i j _).2 ⟨x, rfl⟩
      have hf : ∀ j, Function.Bijective (f j) := fun j =>
        ⟨fun x y hxy => DirectSum.of_injective (β := fun j => (G j).X i) j
          ((e i).injective (congrArg Subtype.val hxy)), fun c => by
          obtain ⟨x, hx⟩ := (hP i j c).1 c.2
          exact ⟨x, Subtype.ext hx⟩⟩
      have hcomp : coeLinearMap (P i) ∘ₗ lmap f = (e i).toLinearMap :=
        DirectSum.linearMap_ext k fun j => LinearMap.ext fun x => by simp [f]
      have hb : Function.Bijective (coeLinearMap (P i) ∘ lmap f) := by
        rw [← LinearMap.coe_comp, hcomp]
        exact (e i).bijective
      have hl : Function.Bijective (lmap f) :=
        ⟨(lmap_injective f).2 fun j => (hf j).1, (lmap_surjective f).2 fun j => (hf j).2⟩
      exact (Function.Bijective.of_comp_iff _ hl).1 hb
    · rw [hd, (G j).shape i i' fun e => hi e.symm]
      simp

end GlFoam
