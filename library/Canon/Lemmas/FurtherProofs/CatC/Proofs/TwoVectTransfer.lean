import Canon.Lemmas.FurtherProofs.CatC.TwoVect
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Transfer

/-!
# Simple bases along fully faithful functors

## Main results

* `FurtherProofs.CatC.exists_isSimpleBasis`
-/

open CategoryTheory

universe v₁ v₂ u₁ u₂

namespace FurtherProofs.CatC

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A fully faithful functor carries a linear structure with a simple basis back. -/
theorem exists_isSimpleBasis [Preadditive D] [Linear ℂ D] (G : C ⥤ D) [G.Full] [G.Faithful]
    {σ : Type*} {s : σ → C} {t : σ → D} (e : ∀ r, G.obj (s r) ≅ t r) (h : IsSimpleBasis t) :
    ∃ (_ : Preadditive C) (_ : Linear ℂ C), IsSimpleBasis s := by
  have hG := Functor.FullyFaithful.ofFullyFaithful G
  let _ := Preadditive.ofFullyFaithful hG
  have : G.Additive := hG.additive_ofFullyFaithful
  let _ : Linear ℂ C :=
    { homModule := fun x y => Equiv.module _ hG.homEquiv
      smul_comp := fun x y z r f g => hG.map_injective (by simp [Equiv.smul_def])
      comp_smul := fun x y z f r g => hG.map_injective (by simp [Equiv.smul_def]) }
  have : G.Linear ℂ := ⟨by simp [Equiv.smul_def]⟩
  refine ⟨_, _, fun r hr => h.id_ne_zero r ?_, fun r f => ?_, fun r r' hr f => ?_, fun x => ?_⟩
  · calc
      𝟙 (t r) = (e r).inv ≫ G.map (𝟙 (s r)) ≫ (e r).hom := by simp
      _ = 0 := by rw [hr]; simp
  · obtain ⟨z, hz⟩ := h.exists_smul r ((e r).inv ≫ G.map f ≫ (e r).hom)
    refine ⟨z, G.map_injective ?_⟩
    rw [Iso.inv_comp_eq, ← Iso.eq_comp_inv] at hz
    simp [hz]
  · have := h.eq_zero r r' hr ((e r).inv ≫ G.map f ≫ (e r').hom)
    rw [Iso.inv_comp_eq, ← Iso.eq_comp_inv] at this
    exact G.map_injective (by simp [this])
  · obtain ⟨n, k, i, p, h₁, h₂, h₃⟩ := h.exists_sum (G.obj x)
    refine ⟨n, k, fun j => G.preimage ((e _).hom ≫ i j), fun j => G.preimage (p j ≫ (e _).inv),
      fun j => G.map_injective ?_, fun j l hjl => G.map_injective ?_, G.map_injective ?_⟩
    · simp [reassoc_of% h₁ j]
    · simp [reassoc_of% h₂ j l hjl]
    · simp [h₃]

end FurtherProofs.CatC
