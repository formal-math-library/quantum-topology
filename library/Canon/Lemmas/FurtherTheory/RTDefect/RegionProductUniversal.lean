/-
The universal property of the products of the categories of regions.
-/
import Canon.Lemmas.CategoryTheory.AdditiveDense
import Canon.Lemmas.FurtherTheory.RTDefect.RegionProductUnique

/-!
# A product of the categories of regions is universal

The functor `(X i) ↦ ⊗ᵢ X i` from the families of objects of the regions to their product is
universal among the functors of families that are linear in each variable: this is Deligne's
definition of `C 0 ⊠ ⋯ ⊠ C (n - 1)`
(`FurtherTheory.RTDefect.regionProduct_universal`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT.RTDefect
open PiTensorProduct
open scoped TensorProduct

universe v u w

namespace FurtherTheory.RTDefect

attribute [local instance] TensorCat.matCompletionLinear

variable {k : Type v} [Field k] {n : ℕ} {C : Fin n → Type u}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}

/-- **The universal property of Deligne's product.**  Let `P` be the functor `(X i) ↦ ⊗ᵢ X i` into a
product `R` of regions.  Every functor of the families `(X i)` to a linear category with finite
direct sums that is linear in each variable factors through `P` by a linear functor on `R`, and the
natural transformations between two linear functors on `R` are those between their composites with
`P`.  As the regions are semisimple, no exactness has to be asked. -/
theorem regionProduct_universal (R : RegionProduct k θ) {A : Type w} [Category.{v} A]
    [Preadditive A] [Linear k A] [HasFiniteBiproducts A] :
    (∀ G : (∀ i, C i) ⥤ A, (∀ X Y, ∃ m : MultilinearMap k (fun i => X i ⟶ Y i) (G.obj X ⟶ G.obj Y),
        ∀ f : X ⟶ Y, m f = G.map f) → ∃ F : R.carrier ⥤ A, F.Additive ∧ F.Linear k ∧
          Nonempty (orderedFunctor (fun i => Pi.eval C i ⋙ R.slot i) ⋙ F ≅ G)) ∧
      ∀ F F' : R.carrier ⥤ A, F.Additive → F.Linear k → F'.Additive → F'.Linear k →
        Function.Bijective fun α : F ⟶ F' =>
          Functor.whiskerLeft (orderedFunctor fun i => Pi.eval C i ⋙ R.slot i) α := by
  have := R.hasFiniteBiproducts
  set P : (∀ i, C i) ⥤ R.carrier := orderedFunctor fun i => Pi.eval C i ⋙ R.slot i
  have hR : ∀ X Y : ∀ i, C i, ∃ e : (⨂[k] i, (X i ⟶ Y i)) ≃ₗ[k] (P.obj X ⟶ P.obj Y),
      ∀ f : ∀ i, X i ⟶ Y i, e (tprod k f) = P.map f := R.exists_homEquiv
  have hH : ∀ X Y : ∀ i, C i, ∃ e : (⨂[k] i, (X i ⟶ Y i)) →ₗ[k] (P.obj X ⟶ P.obj Y),
      ∀ f : ∀ i, X i ⟶ Y i, e (tprod k f) = P.map f := fun X Y =>
    let ⟨e, he⟩ := hR X Y
    ⟨e.toLinearMap, he⟩
  let J := multilinearLift hH
  have hJ : ∀ p q, Function.Bijective (J.map : (p ⟶ q) → _) := fun p q =>
    let ⟨e, he⟩ := hR p.obj q.obj
    bijective_multilinearLift_map hH e he
  have : J.Full := ⟨fun {p q} => (hJ p q).2⟩
  have : J.Faithful := ⟨fun {p q} _ _ h => (hJ p q).1 h⟩
  have hgen : ∀ Z : R.carrier, ∃ (n : ℕ) (a : Fin n → PiLinearProduct k C)
      (b : Bicone fun i => J.obj (a i)), Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z) := fun Z =>
    let ⟨m, X, b, hb, hZ⟩ := R.exists_biproduct Z
    ⟨m, fun i => ⟨X i⟩, b, hb, hZ⟩
  have hsum : ∀ Z : R.carrier, ∃ (I : Type) (_ : Fintype I) (X : I → PiLinearProduct k C)
      (a : ∀ i, Z ⟶ J.obj (X i)) (b : ∀ i, J.obj (X i) ⟶ Z), ∑ i, a i ≫ b i = 𝟙 Z := fun Z => by
    obtain ⟨m, a, b, ⟨hb⟩, ⟨e⟩⟩ := hgen Z
    refine ⟨Fin m, inferInstance, a, fun i => e.inv ≫ b.π i, fun i => b.ι i ≫ e.hom, ?_⟩
    have := IsBilimit.total hb
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc, ← Preadditive.sum_comp]
    simp [this]
  refine ⟨fun G hG => ?_, fun F F' _ _ _ _ => ⟨fun α β e => ?_, fun σ => ?_⟩⟩
  · have hG' : ∀ X Y : ∀ i, C i, ∃ e : (⨂[k] i, (X i ⟶ Y i)) →ₗ[k] (G.obj X ⟶ G.obj Y),
        ∀ f : ∀ i, X i ⟶ Y i, e (tprod k f) = G.map f := fun X Y =>
      let ⟨m, hm⟩ := hG X Y
      ⟨lift m, fun f => (lift.tprod f).trans (hm f)⟩
    have := matLift_isEquivalence J hgen
    let e := (matLift J).asEquivalence
    have : e.functor.Additive := inferInstanceAs (matLift J).Additive
    have : e.functor.Linear k := inferInstanceAs ((matLift J).Linear k)
    let L := matLift (multilinearLift hG')
    let ψ : J ⋙ e.inverse ⋙ L ≅ multilinearLift hG' :=
      (Functor.isoWhiskerRight (embeddingMatLiftIso J).symm (e.inverse ⋙ L) :) ≪≫
        (Functor.isoWhiskerLeft (Mat_.embedding _) (Functor.isoWhiskerRight e.unitIso.symm L) :) ≪≫
          embeddingMatLiftIso (multilinearLift hG')
    refine ⟨e.inverse ⋙ L, inferInstance, inferInstance,
      ⟨NatIso.ofComponents (fun X => ψ.app ⟨X⟩) fun {X Y} f => ?_⟩⟩
    have h := ψ.hom.naturality (X := ⟨X⟩) (Y := ⟨Y⟩) (PiLinearProduct.homMk f)
    rw [Functor.comp_map, multilinearLift_map_homMk, multilinearLift_map_homMk] at h
    exact h
  · exact Functor.natTrans_ext_of_sum_comp_eq_id J hsum fun p => congrArg (fun τ => τ.app p.obj) e
  · let τ : ∀ p, (J ⋙ F).obj p ⟶ (J ⋙ F').obj p := fun p => σ.app p.obj
    have hτ : ∀ {p q} (f : ∀ i, p.obj i ⟶ q.obj i), (J ⋙ F).map (PiLinearProduct.homMk f) ≫ τ q =
        τ p ≫ (J ⋙ F').map (PiLinearProduct.homMk f) := fun {p q} f => by
      rw [Functor.comp_map, Functor.comp_map, multilinearLift_map_homMk]
      exact σ.naturality (X := p.obj) (Y := q.obj) f
    obtain ⟨ρ, hρ⟩ := Functor.exists_natTrans_whiskerLeft_eq J hsum ⟨τ, fun p q s => by
      induction s using PiLinearProduct.hom_induction with
      | add s t hs ht =>
        rw [Functor.map_add, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, hs, ht]
      | smul_homMk a f =>
        rw [Functor.map_smul, Functor.map_smul, Linear.smul_comp, Linear.comp_smul, hτ]⟩
    exact ⟨ρ, NatTrans.ext (funext fun X => congrArg (fun τ => τ.app ⟨X⟩) hρ)⟩

end FurtherTheory.RTDefect
