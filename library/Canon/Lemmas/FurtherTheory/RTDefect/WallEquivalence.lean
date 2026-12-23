/-
The functor of a wall between two different regions.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.MonoidalExtension
import Canon.Lemmas.FurtherTheory.RTDefect.RegionOrder
import Canon.Lemmas.FurtherTheory.RTDefect.TwoRegions

/-!
# Walls between two different regions

The product of two different regions is `C ⊠ D^rev` as a monoidal category: the functor of a wall
between them is an equivalence.

* `FurtherTheory.RTDefect.isEquivalence_of_pairing_iso`: functors between two Deligne products.
* `FurtherTheory.RTDefect.isEquivalence_wallFunctor`
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect

noncomputable section

universe w v u₁ u₂ u₃ u₄

namespace FurtherTheory.RTDefect

section Pairs

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P]
  {E : Type u₄} [Category.{v} E] [Preadditive E] [Linear k E]

/-- A linear functor between two Deligne products of the same categories that keeps the pairs is an
equivalence. -/
theorem isEquivalence_of_pairing_iso {T : C × D ⥤ P} {T' : C × D ⥤ E} (h : IsDeligneProduct k T)
    (h' : IsDeligneProduct k T') (F : P ⥤ E) [F.Additive] [F.Linear k] (e : T ⋙ F ≅ T') :
    F.IsEquivalence := by
  have := h.hasFiniteBiproducts
  have := h'.hasFiniteBiproducts
  have hT : IsBilinear k T := fun X X' Y Y' =>
    (h.exists_homEquiv X X' Y Y').imp' LinearEquiv.toLinearMap fun _ he => he
  obtain ⟨G, _, _, ⟨i⟩⟩ := h'.generates.exists_linear_extension (hT.isLinearOver h')
  obtain ⟨η, -⟩ := h.generates.exists_iso (𝟭 P) (F ⋙ G)
    (i.symm ≪≫ (Functor.isoWhiskerRight e.symm G :))
  obtain ⟨ε, -⟩ := h'.generates.exists_iso (G ⋙ F) (𝟭 E)
    ((Functor.isoWhiskerRight i F :) ≪≫ e)
  exact (CategoryTheory.Equivalence.mk F G η ε).isEquivalence_functor

end Pairs

/-- A monoidal functor carries the products of the values of two functors to the products of their
images. -/
def prodTensorIso {C D E E' : Type*} [Category* C] [Category* D] [Category* E] [Category* E']
    [MonoidalCategory E] [MonoidalCategory E'] {F : C ⥤ E} {F' : D ⥤ E} {H : C ⥤ E'} {H' : D ⥤ E'}
    (G : E ⥤ E') [G.Monoidal] (s : F ⋙ G ≅ H) (t : F' ⋙ G ≅ H') :
    (F.prod F' ⋙ tensor E) ⋙ G ≅ H.prod H' ⋙ tensor E' :=
  NatIso.ofComponents (fun p => (Functor.Monoidal.μIso G _ _).symm ≪≫ (s.app p.1 ⊗ᵢ t.app p.2))
    fun {p q} f => by
      have hs : G.map (F.map f.1) ≫ s.hom.app q.1 = s.hom.app p.1 ≫ H.map f.1 :=
        s.hom.naturality f.1
      have ht : G.map (F'.map f.2) ≫ t.hom.app q.2 = t.hom.app p.2 ≫ H'.map f.2 :=
        t.hom.naturality f.2
      change G.map (F.map f.1 ⊗ₘ F'.map f.2) ≫ Functor.OplaxMonoidal.δ G _ _ ≫
          (s.hom.app q.1 ⊗ₘ t.hom.app q.2) =
        (Functor.OplaxMonoidal.δ G _ _ ≫ (s.hom.app p.1 ⊗ₘ t.hom.app p.2)) ≫
          (H.map f.1 ⊗ₘ H'.map f.2)
      rw [← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom, hs, ht,
        Category.assoc, tensorHom_comp_tensorHom]

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- Between two different regions the functor of a wall is an equivalence. -/
theorem isEquivalence_wallFunctor {S : Finset ι} {i j : ι} (hij : i ≠ j)
    (hS : ∀ a, a ∈ S ↔ a = i ∨ a = j) :
    (wallFunctor P E S ((hS i).2 (.inl rfl)) ((hS j).2 (.inr rfl))).IsEquivalence := by
  have hi := (hS i).2 (.inl rfl)
  have hj := (hS j).2 (.inr rfl)
  have hf : (![i, j] : Fin 2 → ι).Injective := fun a b h => by
    match a, b, h with
    | 0, 0, _ => rfl
    | 0, 1, h => exact (hij h).elim
    | 1, 0, h => exact (hij h.symm).elim
    | 1, 1, _ => rfl
  have hr : Set.range (![i, j] : Fin 2 → ι) = S := Set.ext fun a => by
    simp [hS, eq_comm, or_comm]
  obtain ⟨G, _, _, _, _, hs, -⟩ := exists_braidedEquivalence_regionProduct E hf hr
  obtain ⟨s⟩ := hs hi (a := 0) rfl
  obtain ⟨t⟩ := hs hj (a := 1) rfl
  have := isEquivalence_of_pairing_iso (P i j).isDeligneProduct
    (isDeligneProduct_sides (E ![i, j])) (wallFunctor P E S hi hj ⋙ G)
    ((Functor.isoWhiskerRight (wallFunctorIso P E S hi hj) G :) ≪≫ prodTensorIso G s t)
  exact Functor.isEquivalence_of_comp_right (wallFunctor P E S hi hj) G

end FurtherTheory.RTDefect

end
