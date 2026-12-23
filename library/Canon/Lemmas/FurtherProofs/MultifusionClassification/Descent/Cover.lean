/-
Finitely many super fibre functors cover a symmetric multifusion category.
-/
import Canon.Lemmas.Grothendieck.BasedRing
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.UniversalArrow
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.EnoughPoints
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Restriction

/-!
# Coverings of symmetric multifusion categories

A super fibre functor `t` of a symmetric multifusion category has an algebra of functions: the
object `A` that represents the maps from the values of `t` to the unit.

* `FurtherProofs.MultifusionClassification.exists_cover`: the unit is a summand of the sum of
  the algebras of functions of finitely many super fibre functors.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat Limits

namespace FurtherProofs.MultifusionClassification

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (E : Type (u + 1)) [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [SymmetricCategory E] [IsMultifusion k E]

/-- Finitely many super fibre functors see all of a symmetric multifusion category: the unit is a
summand of the sum of their algebras of functions. -/
theorem exists_cover : ∃ (n : ℕ) (t : Fin n → SuperFiberFunctor k E) (A : Fin n → E)
    (ε : ∀ i, (t i).functor.obj (A i) ⟶ 𝟙_ (SuperVec k).1) (c : ∀ i, 𝟙_ E ⟶ A i)
    (r : ∀ i, A i ⟶ 𝟙_ E), (∀ i, IsUniversalArrow (t i).functor (ε i)) ∧
      (∀ i, (t i).functor.map (c i) ≫ ε i = Functor.OplaxMonoidal.η (t i).functor) ∧
      ∑ i, c i ≫ r i = 𝟙 (𝟙_ E) := by
  have := SuperVec.isFusion k
  have : ∀ a b : (SuperVec k).1, Module.Finite k (a ⟶ b) := IsLocallyFinite.finite_hom
  have : HasKernels E := IsLocallyFinite.hasKernels k E
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k (𝟙_ E)
  choose t ht using fun i => exists_superFiberFunctor_not_isZero (k := k) (Simple.not_isZero (S i))
  choose A ε hε using fun i => exists_isUniversalArrow (k := k) (t i).functor (𝟙_ (SuperVec k).1)
  choose c hc using fun i => (hε i (𝟙_ E)).2 (Functor.OplaxMonoidal.η (t i).functor)
  have hj (i : Fin n) : (b.ι i ≫ e.inv) ≫ e.hom ≫ b.π i = 𝟙 (S i) := by simp
  have hne (i : Fin n) : (b.ι i ≫ e.inv) ≫ c i ≠ 0 := fun h => ht i <| by
    have h1 := congrArg (fun f => (t i).functor.map f ≫ ε i ≫ Functor.LaxMonoidal.ε (t i).functor) h
    have h2 := reassoc_of% hc i
    rw [Functor.map_comp, Category.assoc, h2, Functor.Monoidal.η_ε, Functor.map_zero, zero_comp,
      Category.comp_id] at h1
    rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← hj i, Functor.map_comp, h1,
      zero_comp]
  have (i : Fin n) : Mono ((b.ι i ≫ e.inv) ≫ c i) := mono_of_nonzero_from_simple (hne i)
  choose r hr using fun i => exists_retraction k ((b.ι i ≫ e.inv) ≫ c i)
  have hs (i : Fin n) : c i ≫ r i ≫ b.ι i ≫ e.inv = e.hom ≫ (b.π i ≫ b.ι i) ≫ e.inv := by
    have h := unit_end_comm (c i ≫ r i ≫ b.ι i ≫ e.inv) ((e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv)
    have h1 := reassoc_of% hj i
    have h2 := reassoc_of% hr i
    simp only [Category.assoc] at h h1 h2 ⊢
    rwa [h1, h2] at h
  refine ⟨n, t, A, ε, c, fun i => r i ≫ b.ι i ≫ e.inv, hε, hc, ?_⟩
  rw [Finset.sum_congr rfl fun i _ => hs i, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    IsBilimit.total hb]
  simp

end FurtherProofs.MultifusionClassification
