import Canon.Lemmas.InfinityCat.CoproductPairing
import Canon.Lemmas.InfinityCat.LeftFibrationWeakPushout
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.UniversalArrowEdges
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Coproducts with their two transformations

A quasicategory in which any two slices have a fibre product with a strongly initial vertex has a
coproduct functor with transformations from the two projections, whose components are coproducts
in the homotopy category.

## Main results

* `InfinityCat.IsUniversalArrow.existsUnique_pair`: universal arrows to the diagonal.
* `InfinityCat.exists_coproductTransformations`: the functor and its transformations.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {P : SSet.{u}} [Quasicategory P]

/-- **A universal arrow to the diagonal is a coproduct.** -/
theorem IsUniversalArrow.existsUnique_pair {x y c : P _⦋0⦌}
    {e : Edge ((x, y) : (P ⊗ P : SSet.{u}) _⦋0⦌) ((lift (𝟙 P) (𝟙 P)).app _ c)}
    (he : IsUniversalArrow (lift (𝟙 P) (𝟙 P)) e) {a : Edge x c} {b : Edge y c}
    (ha : a.edge = (fst P P).app _ e.edge) (hb : b.edge = (snd P P).app _ e.edge) (z : P _⦋0⦌)
    (p₁ : hoObj x ⟶ hoObj z) (p₂ : hoObj y ⟶ hoObj z) :
    ∃! t : hoObj c ⟶ hoObj z, edgeClass a ≫ t = p₁ ∧ edgeClass b ≫ t = p₂ := by
  have := quasicategory_tensorObj P P
  obtain ⟨f₁, rfl⟩ := TwoCells.exists_homMk_eq p₁
  obtain ⟨f₂, rfl⟩ := TwoCells.exists_homMk_eq p₂
  let f : Edge ((x, y) : (P ⊗ P : SSet.{u}) _⦋0⦌) ((lift (𝟙 P) (𝟙 P)).app _ z) :=
    Edge.mk ((f₁.edge, f₂.edge) : (P ⊗ P : SSet.{u}) _⦋1⦌) (Prod.ext f₁.src_eq f₂.src_eq)
      (Prod.ext f₁.tgt_eq f₂.tgt_eq)
  obtain ⟨g, ⟨s⟩⟩ := he.exists_compStruct f
  have h₁ : edgeClass a ≫ edgeClass g = edgeClass f₁ := HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (e₀₁ := a) (e₁₂ := g) (e₀₂ := f₁) s.simplex.1
      ((congrArg Prod.fst s.d₂).trans ha.symm) (congrArg Prod.fst s.d₀)
      (congrArg Prod.fst s.d₁)).toTruncated
  have h₂ : edgeClass b ≫ edgeClass g = edgeClass f₂ := HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (e₀₁ := b) (e₁₂ := g) (e₀₂ := f₂) s.simplex.2
      ((congrArg Prod.snd s.d₂).trans hb.symm) (congrArg Prod.snd s.d₀)
      (congrArg Prod.snd s.d₁)).toTruncated
  refine ⟨edgeClass g, ⟨h₁, h₂⟩, fun t ht => ?_⟩
  obtain ⟨g', rfl⟩ := TwoCells.exists_homMk_eq t
  obtain ⟨s₁⟩ := (TwoCells.nonempty_compStruct_iff a g' f₁).2 ht.1
  obtain ⟨s₂⟩ := (TwoCells.nonempty_compStruct_iff b g' f₂).2 ht.2
  exact he.homotopic ⟨Edge.CompStruct.mk (e₀₁ := e) (e₁₂ := g'.map (lift (𝟙 P) (𝟙 P))) (e₀₂ := f)
    ((s₁.simplex, s₂.simplex) : (P ⊗ P : SSet.{u}) _⦋2⦌) (Prod.ext (s₁.d₂.trans ha) (s₂.d₂.trans hb))
    (Prod.ext s₁.d₀ s₂.d₀) (Prod.ext s₁.d₁ s₂.d₁)⟩ ⟨s⟩

/-- **The coproduct functor with its two transformations.** -/
theorem exists_coproductTransformations
    (h : ∀ x y : P _⦋0⦌, ∃ w : (pullback (altSlice.forget (SSet.const y : Δ[0] ⟶ P))
      (altSlice.forget (SSet.const x : Δ[0] ⟶ P))) _⦋0⦌, IsStronglyInitial w) :
    ∃ (μ : P ⊗ P ⟶ P) (α β : (P ⊗ P) ⊗ Δ[1] ⟶ P) (α₀ : ι₀ ≫ α = fst P P) (α₁ : ι₁ ≫ α = μ)
      (β₀ : ι₀ ≫ β = snd P P) (β₁ : ι₁ ≫ β = μ), ∀ (x y z : P _⦋0⦌) (p₁ : hoObj x ⟶ hoObj z)
        (p₂ : hoObj y ⟶ hoObj z), ∃! t : hoObj (μ.app _ (x, y)) ⟶ hoObj z,
          (edgeClass (MapEdge.component α α₀ α₁ (x, y)) : hoObj x ⟶ _) ≫ t = p₁ ∧
            (edgeClass (MapEdge.component β β₀ β₁ (x, y)) : hoObj y ⟶ _) ≫ t = p₂ := by
  let G : (⟨P, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨P ⊗ P, quasicategory_tensorObj P P⟩ :=
    ObjectProperty.homMk (lift (𝟙 P) (𝟙 P))
  obtain ⟨F, hF⟩ := exists_isLeftAdjoint_of_underObjects G fun ⟨x, y⟩ => by
    obtain ⟨s, hs, hsy⟩ := DerivedGeometry.exists_slice_vertex y
    exact exists_isStronglyInitial_underObjects_diagonal x y
      (hsy ▸ (DerivedGeometry.exists_isStronglyInitial_pullback_iff
        (altSlice.leftFibrations_forget _) hs _).1 (h x y))
  obtain ⟨v, h₀, h₁, hv⟩ := hF
  have α₀ : ι₀ ≫ v ≫ fst P P = fst P P := by rw [← Category.assoc, h₀, Category.id_comp]
  have β₀ : ι₀ ≫ v ≫ snd P P = snd P P := by rw [← Category.assoc, h₀, Category.id_comp]
  have α₁ : ι₁ ≫ v ≫ fst P P = F.hom := by
    rw [← Category.assoc, h₁, Category.assoc]
    exact (congrArg (F.hom ≫ ·) (lift_fst (𝟙 P) (𝟙 P))).trans (Category.comp_id _)
  have β₁ : ι₁ ≫ v ≫ snd P P = F.hom := by
    rw [← Category.assoc, h₁, Category.assoc]
    exact (congrArg (F.hom ≫ ·) (lift_snd (𝟙 P) (𝟙 P))).trans (Category.comp_id _)
  refine ⟨F.hom, v ≫ fst P P, v ≫ snd P P, α₀, α₁, β₀, β₁, fun x y z p₁ p₂ => ?_⟩
  obtain ⟨e, he, hu⟩ := hv (x, y)
  have ha : (MapEdge.component (v ≫ fst P P) α₀ α₁ (x, y)).edge = (fst P P).app _ e.edge :=
    (congrArg ((fst P P).app _) he).symm
  have hb : (MapEdge.component (v ≫ snd P P) β₀ β₁ (x, y)).edge = (snd P P).app _ e.edge :=
    (congrArg ((snd P P).app _) he).symm
  exact hu.existsUnique_pair ha hb z p₁ p₂

end InfinityCat

end
