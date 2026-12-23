/-
A Cauchy complete linear category with a dual is finite semisimple.
-/
import Canon.Lemmas.HandleCalculus.Dualizable.RegularCompleted
import Canon.Lemmas.Semisimple.RegularGenerators

/-!
# Dualizable Cauchy complete linear categories are finite semisimple

Let `A` be a Cauchy complete linear category over an algebraically closed field with a dual for the
completed tensor product.  The identity of `A` is a direct summand of a finite sum of functors
`G i ∘ F i` through the unit category, the category of finite-dimensional vector spaces.  So the
functors `F i` are jointly faithful and morphism spaces are finite-dimensional, all morphisms have
generalised inverses, and every non-zero object receives a non-zero morphism from one of the values
of the `G i` at the generator of the unit category.

## Main results

* `HandleCalculus.isFiniteSemisimpleCategory_of_snake`: the category is finite semisimple.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory

universe u

namespace HandleCalculus

open CompletedTensor

variable {k : Type u} [Field k] {V : CompletedSymMonBicat k}

/-- The morphism spaces of the unit category are finite-dimensional. -/
theorem finite_hom_unit (z z' : Ob V.monoidal.tensorUnit.unit) : Module.Finite k (z ⟶ z') := by
  obtain ⟨n, into, back, hz⟩ := V.unitObj_generates z
  obtain ⟨n', into', back', hz'⟩ := V.unitObj_generates z'
  let L : (Fin n → Fin n' → k) →ₗ[k] (z ⟶ z') :=
    { toFun := fun c => ∑ i, ∑ j, c i j • (into i ≫ back' j)
      map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c d => by simp [mul_smul, Finset.smul_sum] }
  refine Module.Finite.of_surjective L fun f => ?_
  choose c hc using fun i j => V.exists_smul_unitObj (back i ≫ f ≫ into' j)
  refine ⟨c, ?_⟩
  show ∑ i, ∑ j, c i j • (into i ≫ back' j) = f
  have h : ∀ i j, c i j • (into i ≫ back' j) = into i ≫ (back i ≫ f ≫ into' j) ≫ back' j :=
    fun i j => by rw [hc, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
  simp only [h, Category.assoc, ← Preadditive.comp_sum, hz', Category.comp_id]
  conv_rhs => rw [← Category.id_comp f, ← hz, Preadditive.sum_comp]
  simp

/-- When endomorphisms have generalised inverses, all morphisms have. -/
theorem exists_genInverse_of_end {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    (h : ∀ {a : C} (f : a ⟶ a), ∃ g, f ≫ g ≫ f = f) {a b : C} (f : a ⟶ b) :
    ∃ g : b ⟶ a, f ≫ g ≫ f = f := by
  obtain ⟨g, hg⟩ := h (biprod.fst ≫ f ≫ biprod.inr : a ⊞ b ⟶ a ⊞ b)
  refine ⟨biprod.inr ≫ g ≫ biprod.fst, ?_⟩
  simpa using congrArg (fun t => biprod.inl ≫ t ≫ biprod.snd) hg

/-- **A Cauchy complete linear category with a dual is finite semisimple.** -/
theorem isFiniteSemisimpleCategory_of_snake [IsAlgClosed k] {A A' : TwoVect.{u, u, u + 1} k}
    (coev : V.monoidal.tensorUnit.unit ⟶ V.monoidal.tensorObj A A')
    (ev : V.monoidal.tensorObj A' A ⟶ V.monoidal.tensorUnit.unit)
    (Φ : V.monoidal.tensorHom coev (𝟙 A) ≫ V.monoidal.assocApp A A' A ≫
      V.monoidal.tensorHom (𝟙 A) ev ≫ V.monoidal.tensorUnit.rApp A ≅
        V.monoidal.tensorUnit.lApp A) : IsFiniteSemisimpleCategory (Ob A) k := by
  obtain ⟨n, F, G, p, s, hF, hG, hps⟩ := exists_split_of_snake coev ev Φ
  have := hasBinaryBiproducts_of_finite_biproducts (Ob A)
  refine isFiniteSemisimpleCategory_of_regular k
    (exists_genInverse_of_end (exists_genInverse_of_snake coev ev Φ)) (fun a b => ?_)
    (fun i => (G i).obj V.unitObj) fun a ha => ?_
  · choose hF hF' using hF
    have (i : Fin n) := finite_hom_unit (V := V) ((F i).obj a) ((F i).obj b)
    refine Module.Finite.of_injective
      (LinearMap.pi fun i => (F i).mapLinearMap k : (a ⟶ b) →ₗ[k] _) fun f g h => ?_
    have hs : ∀ f : a ⟶ b, f = ∑ i, (p i).app a ≫ (G i).map ((F i).map f) ≫ (s i).app b :=
      fun f => by
        have hs := fun i => (s i).naturality f
        simp only [Functor.id_map, Functor.comp_map] at hs
        simp only [hs]
        conv_lhs => rw [← Category.id_comp f, ← hps, Preadditive.sum_comp]
        simp
    rw [hs f, hs g]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show (F i).map f = (F i).map g from congrFun h i]
  · obtain ⟨i, hi⟩ : ∃ i, (s i).app a ≠ 0 := by
      by_contra! h
      exact ha (by rw [← hps]; exact Finset.sum_eq_zero fun i _ => by rw [h, comp_zero])
    obtain ⟨m, into, back, hz⟩ := V.unitObj_generates ((F i).obj a)
    obtain ⟨j, hj⟩ : ∃ j, (G i).map (back j) ≫ (s i).app a ≠ 0 := by
      by_contra! h
      refine hi ?_
      have := hG i
      have h' := congrArg (fun t => (G i).map t ≫ (s i).app a) hz
      simpa [Functor.map_sum, Preadditive.sum_comp, h] using h'.symm
    exact ⟨i, _, hj⟩

end HandleCalculus
