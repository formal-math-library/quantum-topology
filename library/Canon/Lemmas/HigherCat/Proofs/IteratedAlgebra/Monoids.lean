import Canon.Lemmas.HigherCat.ContractibleBase
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.Cells
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.Products
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.Splitting

/-!
# Iterated monoids are products over the cells

A diagram of complete k-fold Segal spaces indexed by `n` simplices is a monoid in each of its `n`
directions exactly when, in the homotopy category, its value at `(a_1, …, a_n)` is the product of
copies of its value at `(1, …, 1)` over the cells.

## Main result

* `HigherCat.isIteratedMonoid_joinLevels_iff`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {n k : ℕ} (F : (Fin n → SimplexCategory)ᵒᵖ ⥤ InftyNCat.{u} k)

/-- The conditions on a monoid in each direction, in terms of the levels of the diagram. -/
theorem isIteratedMonoid_joinLevels_iff_levels :
    IsIteratedMonoid n ((joinLevels n k).obj (F ⋙ ObjectProperty.ι _)) ↔
      (∀ (i : Fin n) (a : Fin n → SimplexCategory), a i = ⦋0⦌ → ∀ b : Fin k → SimplexCategory,
        IsWeakEquivalence (toUnit ((F.obj (op a)).obj.obj (op b)))) ∧
      ∀ (i : Fin n) (a : Fin n → SimplexCategory) (p q : ℕ) (b : Fin k → SimplexCategory),
        IsWeakEquivalence (lift
          ((F.map ((sliceFunctor i a).map
            (SimplexCategory.subinterval (n := p + q) 0 p (by omega))).op).hom.app (op b))
          ((F.map ((sliceFunctor i a).map
            (SimplexCategory.subinterval (n := p + q) p q le_rfl)).op).hom.app (op b))) := by
  have hall {P : (Fin n → SimplexCategory) → (Fin k → SimplexCategory) → Prop} :
      (∀ x : Fin (n + k) → SimplexCategory,
        P (fun i => x (Fin.castAdd k i)) fun j => x (Fin.natAdd n j)) ↔ ∀ a b, P a b := by
    refine ⟨fun h a b => ?_, fun h x => h _ _⟩
    have := h ((prependIndexFunctor a k).obj b)
    simpa only [prependIndexFunctor_obj_castAdd, prependIndexFunctor_obj_natAdd] using this
  have h₁ (a : Fin n → SimplexCategory) : IsInftyNCategory
      ((prependIndexFunctor a k).op ⋙ (joinLevels n k).obj (F ⋙ ObjectProperty.ι _)) := by
    rw [← splitLevels_obj, splitLevels_joinLevels_obj]
    exact (F.obj (op a)).property
  have h₂ : (∀ (i : Fin n) (x : Fin (n + k) → SimplexCategory), x (Fin.castAdd k i) = ⦋0⦌ →
      IsWeakEquivalence
        (toUnit (((joinLevels n k).obj (F ⋙ ObjectProperty.ι _)).obj (op x)))) ↔
      ∀ (i : Fin n) (a : Fin n → SimplexCategory), a i = ⦋0⦌ → ∀ b : Fin k → SimplexCategory,
        IsWeakEquivalence (toUnit ((F.obj (op a)).obj.obj (op b))) := by
    refine forall_congr' fun i => ?_
    refine Iff.trans (hall (P := fun a b => a i = ⦋0⦌ →
      IsWeakEquivalence (toUnit ((F.obj (op a)).obj.obj (op b))))) ?_
    exact forall_congr' fun a => forall_comm
  have hK (a : (Fin n → SimplexCategory)ᵒᵖ) (b : Fin k → SimplexCategory) :
      SSet.KanComplex ((F.obj a).obj.obj (op b)) := (F.obj a).property.2.1 b
  have h₃ : (∀ (i : Fin n) (x : Fin (n + k) → SimplexCategory), IsSegalSpace
      (((joinLevels n k).obj (F ⋙ ObjectProperty.ι _)).slice (Fin.castAdd k i) x)) ↔
      ∀ (i : Fin n) (a : Fin n → SimplexCategory) (b : Fin k → SimplexCategory), IsSegalSpace
        ((sliceFunctor i a).op ⋙ (F ⋙ ObjectProperty.ι _) ⋙ (evaluation _ _).obj (op b)) := by
    refine forall_congr' fun i => Iff.trans (forall_congr' fun x => ?_) (hall (P := fun a b =>
      IsSegalSpace
        ((sliceFunctor i a).op ⋙ (F ⋙ ObjectProperty.ι _) ⋙ (evaluation _ _).obj (op b))))
    rw [slice_joinLevels_obj]
  have hz (i : Fin n) (a : Fin n → SimplexCategory) : (sliceFunctor i a).obj ⦋0⦌ i = ⦋0⦌ :=
    SimplexCategory.ext (by rw [sliceFunctor_len, if_pos rfl])
  rw [IsIteratedMonoid, h₂, h₃]
  refine ⟨fun h => ⟨h.2.1, fun i a p q b => ?_⟩, fun h => ⟨h₁, h.1, fun i a b =>
    ⟨fun _ => hK _ b, fun p q => ?_⟩⟩⟩
  · exact isWeakEquivalence_lift_of_isHomotopyPullback_of_isWeakEquivalence_toUnit
      (h.2.1 i _ (hz i a) b) ((h.2.2 i a b).2 p q)
  · let X := (sliceFunctor i a).op ⋙ (F ⋙ ObjectProperty.ι _) ⋙ (evaluation _ _).obj (op b)
    have (m : ℕ) : SSet.KanComplex (X.obj (op ⦋m⦌)) := hK _ b
    exact IsHomotopyPullback.of_isWeakEquivalence_lift_tensor (h.1 i _ (hz i a) b)
      (map_subinterval_comp_map_const X p q) (h.2 i a p q b)

/-- **Iterated monoids.** A diagram of (∞,k)-categories is a monoid in each of its `n` directions
exactly when, in the homotopy category, its values are the products over the cells of copies of its
value at `(1, …, 1)`. -/
theorem isIteratedMonoid_joinLevels_iff {H : Type*} [Category H] (G : InftyNCat.{u} k ⥤ H)
    [G.IsLocalization (levelwiseWeakEquivalences k)] :
    IsIteratedMonoid n ((joinLevels n k).obj (F ⋙ ObjectProperty.ι _)) ↔
      ∀ (a : Fin n → SimplexCategory) (Y : H), Function.Bijective
        fun (g : Y ⟶ G.obj (F.obj (op a))) (c : InfinityCat.DeltaN.Cell a) =>
          g ≫ G.map (F.map (gridCell a c).op) := by
  rw [isIteratedMonoid_joinLevels_iff_levels]
  have h := forall_congr' fun Y : H =>
    forall_bijective_cellValues_iff (F ⋙ G ⋙ coyoneda.obj (op Y))
  refine Iff.trans ?_ (h.symm.trans forall_comm)
  rw [forall_and]
  exact and_congr
    ⟨fun h Y i a ha => (forall_unique_hom_iff G (F.obj (op a))).2 (h i a ha) Y,
      fun h i a ha => (forall_unique_hom_iff G (F.obj (op a))).1 fun Y => h Y i a ha⟩
    ⟨fun h Y i a p q => (forall_bijective_comp_map_pair_iff G _ _).2 (h i a p q) Y,
      fun h i a p q => (forall_bijective_comp_map_pair_iff G _ _).1 fun Y => h Y i a p q⟩

end HigherCat
