/-
The nonzero finite-dimensional vector spaces as a braided tensor category without an initial
object.
-/
import Canon.Lemmas.PrTensor.IndCompletion
import Canon.PrTensor.IndCompletion
import Canon.TensorCat.LinearFunctor
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Order.ULift

/-!
# Nonzero finite-dimensional vector spaces

They are closed under the tensor product and under internal homs and contain the unit, so they
form a braided category with tensor product right exact in each variable. Every vector space is a
filtered colimit of them, so all vector spaces are their ind-completion, but they have no initial
object.

## Main results

* `HigherFusion.isIndCompletion_nonzeroFinite`: all vector spaces are their ind-completion.
* `HigherFusion.isRightExactBilinear_nonzeroFinite`: their tensor product is right exact.
* `HigherFusion.not_hasInitial_nonzeroFinite`: they have no initial object.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

noncomputable section

universe u

namespace HigherFusion

variable (k : Type u) [Field k]

/-- The nonzero finite-dimensional vector spaces. -/
def nonzeroFinite : ObjectProperty (ModuleCat.{u} k) :=
  fun V => Module.Finite k V ∧ Nontrivial V

instance : (nonzeroFinite k).IsMonoidal where
  prop_unit := ⟨Module.Finite.self k, inferInstanceAs (Nontrivial k)⟩
  prop_tensor := fun V W ⟨_, _⟩ ⟨_, _⟩ => ⟨inferInstanceAs (Module.Finite k (TensorProduct k V W)),
    Module.nontrivial_of_finrank_pos (R := k) (by
      have h : Module.finrank k (TensorProduct k V W) =
          Module.finrank k V * Module.finrank k W := Module.finrank_tensorProduct
      exact h ▸ Nat.mul_pos Module.finrank_pos Module.finrank_pos)⟩

instance : (nonzeroFinite k).IsMonoidalClosed where
  prop_ihom := fun V W ⟨_, _⟩ ⟨_, _⟩ =>
    ⟨Module.Finite.equiv (ModuleCat.homLinearEquiv (M := V) (N := W) (S := k)).symm,
      Module.nontrivial_of_finrank_pos (R := k) (by
        refine lt_of_lt_of_eq ?_ (ModuleCat.homLinearEquiv (M := V) (N := W) (S := k)).symm.finrank_eq
        rw [Module.finrank_linearMap]
        exact Nat.mul_pos Module.finrank_pos Module.finrank_pos)⟩

/-- The nonzero finite-dimensional spaces have no initial object: an endomorphism of it would be
both the identity and zero. -/
theorem not_hasInitial_nonzeroFinite : ¬ HasInitial (nonzeroFinite k).FullSubcategory := fun _ => by
  obtain ⟨x, hx⟩ := @exists_ne _ (⊥_ (nonzeroFinite k).FullSubcategory).property.2 0
  exact hx (LinearMap.congr_fun (congrArg (fun f => f.hom.hom)
    (initialIsInitial.hom_ext (𝟙 (⊥_ (nonzeroFinite k).FullSubcategory)) 0)) x)

/-- The tensor product of nonzero finite-dimensional spaces is right exact in each variable. -/
theorem isRightExactBilinear_nonzeroFinite :
    TensorCat.IsRightExactBilinear k (curriedTensor (nonzeroFinite k).FullSubcategory) := by
  have hl : ∀ X : (nonzeroFinite k).FullSubcategory, PreservesFiniteColimits (tensorLeft X) :=
    fun X => inferInstance
  refine ⟨fun X => ⟨inferInstanceAs (tensorLeft X).Additive,
    inferInstanceAs ((tensorLeft X).Linear k), hl X⟩, fun Y =>
    ⟨inferInstanceAs (tensorRight Y).Additive, inferInstanceAs ((tensorRight Y).Linear k), ?_⟩⟩
  have := hl Y
  exact PreservesFiniteColimits.mk fun J _ _ =>
    have := (hl Y).preservesFiniteColimits J
    preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)

/-- All vector spaces are the ind-completion of the nonzero finite-dimensional ones: a space that
is the colimit of finite-dimensional spaces is also the colimit of their products with the line,
the line being sent to zero at every step. -/
theorem isIndCompletion_nonzeroFinite : IsIndCompletion (nonzeroFinite k).ι where
  full := inferInstance
  faithful := inferInstance
  isFinitelyPresentable_obj X :=
    have := X.property.1
    PrTensorLemmas.isFinitelyPresentable_of_finite k X.obj
  hasFilteredColimits := inferInstanceAs (HasFilteredColimitsOfSize.{u, u} (ModuleCat.{u} k))
  exists_isColimit Y := by
    classical
    obtain ⟨J, _, _, F, c, ⟨hc⟩, he⟩ := PrTensorLemmas.exists_filtered_isColimit_fgModuleCat k Y
    let σ : ULift.{u} ℕ → ULift.{u} ℕ → (k →ₗ[k] k) := fun n m =>
      if n = m then LinearMap.id else 0
    have hσ : ∀ {n m l : ULift.{u} ℕ}, n ≤ m → m ≤ l → σ n l = (σ m l).comp (σ n m) := by
      intro n m l h₁ h₂
      by_cases h : n = m
      · subst h; simp [σ]
      · have : n ≠ l := fun h' => h (le_antisymm h₁ (h' ▸ h₂))
        simp [σ, h, this]
    let G : J × ULift.{u} ℕ ⥤ (nonzeroFinite k).FullSubcategory :=
      { obj := fun p => ⟨ModuleCat.of k ((F.obj p.1) × k),
          inferInstanceAs (Module.Finite k ((F.obj p.1) × k)),
          inferInstanceAs (Nontrivial ((F.obj p.1) × k))⟩
        map := fun {p q} f => ObjectProperty.homMk
          (ModuleCat.ofHom ((F.map f.1).hom.hom.prodMap (σ p.2 q.2)))
        map_id := fun p => by
          ext x <;> simp [σ]
        map_comp := fun {p q r} f g => by
          ext x <;> simp [hσ (leOfHom f.2) (leOfHom g.2)] }
    let d : Cocone (G ⋙ (nonzeroFinite k).ι) :=
      { pt := c.pt
        ι :=
          { app := fun p => ModuleCat.ofHom ((c.ι.app p.1).hom.comp (LinearMap.fst k _ k))
            naturality := fun p q f => by
              apply ModuleCat.hom_ext
              apply LinearMap.ext
              intro x
              exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (c.w f.1)) x.1 } }
    have hzero : ∀ (s : Cocone (G ⋙ (nonzeroFinite k).ι)) (j : J) (n : ULift.{u} ℕ) (a : k),
        (s.ι.app (j, n)).hom (0, a) = 0 := fun s j n a => by
      have hle : n ≤ ⟨n.down + 1⟩ := Nat.le_succ n.down
      have hne : n ≠ ⟨n.down + 1⟩ := fun h => Nat.succ_ne_self n.down (congrArg ULift.down h).symm
      have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (s.w ((𝟙 j, homOfLE hle) : (j, n) ⟶ (j, (⟨n.down + 1⟩ : ULift.{u} ℕ))))) (0, a)
      refine h.symm.trans ?_
      simp [G, σ, hne]
      exact map_zero _
    let cs : Cocone (G ⋙ (nonzeroFinite k).ι) → Cocone (F ⋙ forget₂ _ (ModuleCat.{u} k)) :=
      fun s =>
      { pt := s.pt
        ι :=
          { app := fun j => ModuleCat.ofHom ((s.ι.app (j, ⟨0⟩)).hom.comp (LinearMap.inl k _ k))
            naturality := fun i j f => by
              apply ModuleCat.hom_ext
              apply LinearMap.ext
              intro x
              have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
                (s.w ((f, 𝟙 _) : (i, (⟨0⟩ : ULift.{u} ℕ)) ⟶ (j, ⟨0⟩)))) (x, 0)
              refine Eq.trans ?_ h
              simp [G]
              rfl } }
    refine ⟨J × ULift.{u} ℕ, inferInstance, inferInstance, G, d,
      ⟨{ desc := fun s => hc.desc (cs s), fac := fun s p => ?_, uniq := fun s m hm => ?_ }⟩,
      ⟨eqToIso he⟩⟩
    · obtain ⟨j, n⟩ := p
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      rintro ⟨x, a⟩
      have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hc.fac (cs s) j)) x
      refine h1.trans ?_
      have hle : (⟨0⟩ : ULift.{u} ℕ) ≤ n := Nat.zero_le n.down
      have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (s.w ((𝟙 j, homOfLE hle) : (j, (⟨0⟩ : ULift.{u} ℕ)) ⟶ (j, n)))) (x, 0)
      refine h2.symm.trans ?_
      have hx : ((x, a) : F.obj j × k) = (x, 0) + (0, a) := by simp
      rw [hx, map_add, hzero, add_zero]
      simp [G]
    · refine hc.uniq (cs s) m fun j => ?_
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hm (j, ⟨0⟩))) (x, 0)

end HigherFusion

end
