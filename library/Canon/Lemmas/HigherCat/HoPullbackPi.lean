import Canon.Lemmas.HigherCat.HoPullbackSegal
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Homotopy fibre products and products

Homotopy fibre products of simplicial sets commute with products: for families of maps
`f i : X i ⟶ Z i` and `g i : Y i ⟶ Z i`, the homotopy fibre product of the product maps is the
product of the homotopy fibre products. A product of Kan complexes is a Kan complex. Hence, for
maps from one cospan of Kan complexes to a family of cospans of Kan complexes, if the three maps
into the products of the components are weak homotopy equivalences, so is the map from the
homotopy fibre product into the product of the homotopy fibre products.

## Main definitions and results

* `HigherCat.kanComplex_pi`: a product of Kan complexes is a Kan complex.
* `HigherCat.pathSpace.pi`: a family of paths in a product from families of paths in the factors.
* `HigherCat.hoPullbackPiIso f g`: the homotopy fibre product of product maps is the product of
  the homotopy fibre products.
* `HigherCat.isWeakEquivalence_pi_lift_hoPullback_map`: the invariance statement.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen Opposite

namespace HigherCat

variable {ι : Type} {P Q : SSet.{u}}

/-! ### Products of Kan complexes -/

/-- A product of terminal simplicial sets is terminal. -/
noncomputable def isTerminalPi (T : ι → SSet.{u}) (hT : ∀ i, IsTerminal (T i)) :
    IsTerminal (∏ᶜ T) :=
  IsTerminal.ofUniqueHom (fun Y => Pi.lift fun i => (hT i).from Y)
    (fun _ _ => Limits.Pi.hom_ext _ _ fun i => (hT i).hom_ext _ _)

/-- A product of Kan complexes is a Kan complex. -/
theorem kanComplex_pi (X : ι → SSet.{u}) [∀ i, SSet.KanComplex (X i)] :
    SSet.KanComplex (∏ᶜ X) := by
  refine (isFibrant_iff_of_isTerminal (Limits.Pi.map fun i => terminal.from (X i))
    (isTerminalPi _ fun _ => terminalIsTerminal)).2 ?_
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  have := fun j => (SSet.modelCategoryQuillen.fibration_iff (terminal.from (X j))).1
    (inferInstance : IsFibrant (X j)) i hi
  infer_instance

/-! ### Paths in a product -/

section Paths

variable {Z : ι → SSet.{u}}

/-- The family of paths in a product `∏ᶜ Z` with given families of paths in the factors as
components. -/
noncomputable def pathSpace.pi (p : ∀ i, P ⟶ pathSpace (Z i)) : P ⟶ pathSpace (∏ᶜ Z) :=
  MonoidalClosed.curry (Pi.lift fun i => MonoidalClosed.uncurry (p i))

/-- The components of a family of paths in a product. -/
@[reassoc]
theorem pathSpace.pi_map_π (p : ∀ i, P ⟶ pathSpace (Z i)) (i : ι) :
    pathSpace.pi p ≫ (ihom (Δ[1] : SSet.{u})).map (Pi.π Z i) = p i := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, pathSpace.pi, MonoidalClosed.uncurry_curry,
    Pi.lift_π]

/-- A family of paths in a product is determined by its components. -/
theorem pathSpace.pi_hom_ext {φ ψ : P ⟶ pathSpace (∏ᶜ Z)}
    (h : ∀ i, φ ≫ (ihom (Δ[1] : SSet.{u})).map (Pi.π Z i) =
      ψ ≫ (ihom (Δ[1] : SSet.{u})).map (Pi.π Z i)) : φ = ψ := by
  apply MonoidalClosed.uncurry_injective
  refine Limits.Pi.hom_ext _ _ fun i => ?_
  have := congrArg MonoidalClosed.uncurry (h i)
  rwa [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_right] at this

/-- The end points of a family of paths in a product are the families of the end points of its
components. -/
theorem pathSpace.pi_ev (p : ∀ i, P ⟶ pathSpace (Z i)) (j : Fin 2) :
    pathSpace.pi p ≫ pathSpace.ev (∏ᶜ Z) j = Pi.lift fun i => p i ≫ pathSpace.ev (Z i) j := by
  refine Limits.Pi.hom_ext _ _ fun i => ?_
  rw [Category.assoc, ← pathSpace.map_ev, pathSpace.pi_map_π_assoc, Pi.lift_π]

/-- Pairing of families of paths is compatible with reparametrisation of the family. -/
theorem pathSpace.comp_pi (k : Q ⟶ P) (p : ∀ i, P ⟶ pathSpace (Z i)) :
    k ≫ pathSpace.pi p = pathSpace.pi fun i => k ≫ p i :=
  pathSpace.pi_hom_ext fun i => by
    rw [Category.assoc, pathSpace.pi_map_π, pathSpace.pi_map_π]

end Paths

/-! ### Homotopy fibre products of product maps -/

section Comparison

variable {X Y Z : ι → SSet.{u}} (f : ∀ i, X i ⟶ Z i) (g : ∀ i, Y i ⟶ Z i)

/-- The map from the homotopy fibre product of two product maps to the product of the homotopy
fibre products, with the maps induced by the projections as components. -/
noncomputable def hoPullbackPiHom :
    hoPullback (Limits.Pi.map f) (Limits.Pi.map g) ⟶ ∏ᶜ fun i => hoPullback (f i) (g i) :=
  Pi.lift fun i => hoPullback.map (Pi.π X i) (Pi.π Y i) (Pi.π Z i)
    (Limits.Pi.map_π f i) (Limits.Pi.map_π g i)

/-- The map from the product of the homotopy fibre products to the homotopy fibre product of the
product maps. -/
noncomputable def hoPullbackPiInv :
    (∏ᶜ fun i => hoPullback (f i) (g i)) ⟶ hoPullback (Limits.Pi.map f) (Limits.Pi.map g) :=
  hoPullback.mk (Limits.Pi.map fun i => hoPullback.fst (f i) (g i))
    (Limits.Pi.map fun i => hoPullback.snd (f i) (g i))
    (pathSpace.pi fun i => Pi.π _ i ≫ hoPullback.path (f i) (g i))
    (by
      rw [pathSpace.pi_ev]
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      rw [Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc, Pi.lift_π, Category.assoc,
        hoPullback.condition₀])
    (by
      rw [pathSpace.pi_ev]
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      rw [Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc, Pi.lift_π, Category.assoc,
        hoPullback.condition₁])

/-- Homotopy fibre products commute with products: the homotopy fibre product of two product
maps is the product of the homotopy fibre products. -/
noncomputable def hoPullbackPiIso :
    hoPullback (Limits.Pi.map f) (Limits.Pi.map g) ≅ ∏ᶜ fun i => hoPullback (f i) (g i) where
  hom := hoPullbackPiHom f g
  inv := hoPullbackPiInv f g
  hom_inv_id := by
    apply hoPullback.hom_ext
    · rw [Category.assoc, hoPullbackPiInv, hoPullback.mk_fst, Category.id_comp]
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      rw [Category.assoc, Limits.Pi.map_π, hoPullbackPiHom, Pi.lift_π_assoc, hoPullback.map_fst]
    · rw [Category.assoc, hoPullbackPiInv, hoPullback.mk_snd, Category.id_comp]
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      rw [Category.assoc, Limits.Pi.map_π, hoPullbackPiHom, Pi.lift_π_assoc, hoPullback.map_snd]
    · rw [Category.assoc, hoPullbackPiInv, hoPullback.mk_path, Category.id_comp,
        pathSpace.comp_pi]
      refine pathSpace.pi_hom_ext fun i => ?_
      rw [pathSpace.pi_map_π, hoPullbackPiHom, Pi.lift_π_assoc, hoPullback.map_path]
  inv_hom_id := by
    refine Limits.Pi.hom_ext _ _ fun i => ?_
    rw [Category.assoc, hoPullbackPiHom, Pi.lift_π, Category.id_comp]
    apply hoPullback.hom_ext
    · rw [Category.assoc, hoPullback.map_fst, hoPullbackPiInv, hoPullback.mk_fst_assoc,
        Limits.Pi.map_π]
    · rw [Category.assoc, hoPullback.map_snd, hoPullbackPiInv, hoPullback.mk_snd_assoc,
        Limits.Pi.map_π]
    · rw [Category.assoc, hoPullback.map_path, hoPullbackPiInv, hoPullback.mk_path_assoc,
        pathSpace.pi_map_π]

end Comparison

/-! ### Invariance -/

section Invariance

variable {X₁ X₂ X₀ : SSet.{u}} {Y₁ Y₂ Y₀ : ι → SSet.{u}} {a : X₁ ⟶ X₀} {b : X₂ ⟶ X₀}
  {f : ∀ i, Y₁ i ⟶ Y₀ i} {g : ∀ i, Y₂ i ⟶ Y₀ i} (α : ∀ i, X₁ ⟶ Y₁ i) (β : ∀ i, X₂ ⟶ Y₂ i)
  (γ : ∀ i, X₀ ⟶ Y₀ i) (hf : ∀ i, a ≫ γ i = α i ≫ f i) (hg : ∀ i, b ≫ γ i = β i ≫ g i)

include hf in
/-- A family of maps of cospans gives a map into the cospan of product maps. -/
theorem comp_pi_lift_eq_pi_lift_comp_pi_map_left :
    a ≫ Pi.lift γ = Pi.lift α ≫ Limits.Pi.map f :=
  Limits.Pi.hom_ext _ _ fun i => by
    rw [Category.assoc, Pi.lift_π, Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc, hf]

/-- The map into the product of homotopy fibre products induced by a family of maps of cospans
factors through the homotopy fibre product of the product maps. -/
theorem pi_lift_hoPullback_map :
    Pi.lift (fun i => hoPullback.map (α i) (β i) (γ i) (hf i) (hg i)) =
      hoPullback.map (Pi.lift α) (Pi.lift β) (Pi.lift γ)
          (comp_pi_lift_eq_pi_lift_comp_pi_map_left α γ hf)
          (comp_pi_lift_eq_pi_lift_comp_pi_map_left β γ hg) ≫
        (hoPullbackPiIso f g).hom := by
  refine Limits.Pi.hom_ext _ _ fun i => ?_
  rw [Pi.lift_π, Category.assoc]
  refine Eq.trans ?_ (congrArg (hoPullback.map (Pi.lift α) (Pi.lift β) (Pi.lift γ)
      (comp_pi_lift_eq_pi_lift_comp_pi_map_left α γ hf)
      (comp_pi_lift_eq_pi_lift_comp_pi_map_left β γ hg) ≫ ·)
    (Pi.lift_π (fun i => hoPullback.map (Pi.π Y₁ i) (Pi.π Y₂ i) (Pi.π Y₀ i)
      (Limits.Pi.map_π f i) (Limits.Pi.map_π g i)) i).symm)
  rw [hoPullback.map_comp]
  apply hoPullback.hom_ext
  · rw [hoPullback.map_fst, hoPullback.map_fst, Pi.lift_π]
  · rw [hoPullback.map_snd, hoPullback.map_snd, Pi.lift_π]
  · rw [hoPullback.map_path, hoPullback.map_path, Pi.lift_π]

/-- Homotopy fibre products and products of Kan complexes. Let a cospan of Kan complexes map to
each member of a family of cospans of Kan complexes. If the three maps into the products of the
components are weak homotopy equivalences, so is the map from the homotopy fibre product into
the product of the homotopy fibre products. -/
theorem isWeakEquivalence_pi_lift_hoPullback_map [SSet.KanComplex X₁] [SSet.KanComplex X₂]
    [SSet.KanComplex X₀] [∀ i, SSet.KanComplex (Y₁ i)] [∀ i, SSet.KanComplex (Y₂ i)]
    [∀ i, SSet.KanComplex (Y₀ i)] (hα : IsWeakEquivalence (Pi.lift α))
    (hβ : IsWeakEquivalence (Pi.lift β)) (hγ : IsWeakEquivalence (Pi.lift γ)) :
    IsWeakEquivalence (Pi.lift fun i => hoPullback.map (α i) (β i) (γ i) (hf i) (hg i)) := by
  have := kanComplex_pi Y₁
  have := kanComplex_pi Y₂
  have := kanComplex_pi Y₀
  rw [pi_lift_hoPullback_map]
  exact (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hα hβ hγ _ _).comp
    (isWeakEquivalence_of_isIso _)

end Invariance

/-! ### Binary products -/

section Tensor

variable {X₁ X₂ Y₁ Y₂ : SSet.{u}}

/-- The product of a weak homotopy equivalence of Kan complexes with an identity map of a Kan
complex is a weak homotopy equivalence. -/
theorem isWeakEquivalence_whiskerRight_of_kanComplex {α : X₁ ⟶ Y₁} (hα : IsWeakEquivalence α)
    (W : SSet.{u}) [SSet.KanComplex X₁] [SSet.KanComplex Y₁] [SSet.KanComplex W] :
    IsWeakEquivalence (α ▷ W) := by
  obtain ⟨c, hαc, hcα⟩ := hα.exists_homotopyInverse
  have := fibration_fst Y₁ W
  have sq : IsPullback (α ▷ W) (fst X₁ W) (fst Y₁ W) α := by
    refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => lift s.snd (s.fst ≫ snd Y₁ W))
      ?_ ?_ ?_⟩⟩
    · intro s
      ext : 1
      · simpa using s.condition.symm
      · simp
    · intro s
      simp
    · intro s m h₁ h₂
      ext : 1
      · simpa using h₂
      · have := congrArg (· ≫ snd Y₁ W) h₁
        simpa using this
  exact isWeakEquivalence_of_isPullback_of_homotopyInverse c hαc hcα sq

/-- The product of an identity map of a Kan complex with a weak homotopy equivalence of Kan
complexes is a weak homotopy equivalence. -/
theorem isWeakEquivalence_whiskerLeft_of_kanComplex (W : SSet.{u}) {β : X₂ ⟶ Y₂}
    (hβ : IsWeakEquivalence β) [SSet.KanComplex X₂] [SSet.KanComplex Y₂] [SSet.KanComplex W] :
    IsWeakEquivalence (W ◁ β) := by
  have e : W ◁ β = (β_ W X₂).hom ≫ β ▷ W ≫ (β_ Y₂ W).hom := by
    ext : 1 <;> simp
  rw [e]
  exact (isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_whiskerRight_of_kanComplex hβ W).comp (isWeakEquivalence_of_isIso _))

/-- The product of two weak homotopy equivalences of Kan complexes is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_tensorHom_of_kanComplex {α : X₁ ⟶ Y₁} {β : X₂ ⟶ Y₂}
    (hα : IsWeakEquivalence α) (hβ : IsWeakEquivalence β) [SSet.KanComplex X₁]
    [SSet.KanComplex Y₁] [SSet.KanComplex X₂] [SSet.KanComplex Y₂] :
    IsWeakEquivalence (α ⊗ₘ β) := by
  rw [tensorHom_def]
  exact (isWeakEquivalence_whiskerRight_of_kanComplex hα X₂).comp
    (isWeakEquivalence_whiskerLeft_of_kanComplex Y₁ hβ)

end Tensor

/-! ### Products of binary products -/

section PiTensor

variable {X₁ X₂ : SSet.{u}} (Y₁ Y₂ : ι → SSet.{u})

/-- A product of binary products is the binary product of the products. -/
noncomputable def piTensorIso : (∏ᶜ Y₁) ⊗ (∏ᶜ Y₂) ≅ ∏ᶜ fun i => Y₁ i ⊗ Y₂ i where
  hom := Pi.lift fun i => Pi.π Y₁ i ⊗ₘ Pi.π Y₂ i
  inv := lift (Limits.Pi.map fun i => fst (Y₁ i) (Y₂ i))
    (Limits.Pi.map fun i => snd (Y₁ i) (Y₂ i))
  hom_inv_id := by
    ext : 1
    · refine Limits.Pi.hom_ext _ _ fun i => ?_
      simp
    · refine Limits.Pi.hom_ext _ _ fun i => ?_
      simp
  inv_hom_id := by
    refine Limits.Pi.hom_ext _ _ fun i => ?_
    ext : 1 <;> simp

variable {Y₁ Y₂} (α : ∀ i, X₁ ⟶ Y₁ i) (β : ∀ i, X₂ ⟶ Y₂ i)

/-- If the maps of two Kan complexes into two products of Kan complexes are weak homotopy
equivalences, so is the map of their product into the product of the binary products of the
factors. -/
theorem isWeakEquivalence_pi_lift_tensorHom [SSet.KanComplex X₁] [SSet.KanComplex X₂]
    [∀ i, SSet.KanComplex (Y₁ i)] [∀ i, SSet.KanComplex (Y₂ i)]
    (hα : IsWeakEquivalence (Pi.lift α)) (hβ : IsWeakEquivalence (Pi.lift β)) :
    IsWeakEquivalence (Pi.lift fun i => α i ⊗ₘ β i) := by
  have := kanComplex_pi Y₁
  have := kanComplex_pi Y₂
  have e : Pi.lift (fun i => α i ⊗ₘ β i) =
      (Pi.lift α ⊗ₘ Pi.lift β) ≫ (piTensorIso Y₁ Y₂).hom := by
    refine Limits.Pi.hom_ext _ _ fun i => ?_
    simp [piTensorIso, tensorHom_comp_tensorHom]
  rw [e]
  exact (isWeakEquivalence_tensorHom_of_kanComplex hα hβ).comp (isWeakEquivalence_of_isIso _)

/-- The map from a terminal simplicial set to a product of terminal simplicial sets is a weak
homotopy equivalence. -/
theorem isWeakEquivalence_pi_lift_of_isTerminal {T : SSet.{u}} {T' : ι → SSet.{u}}
    (hT : IsTerminal T) (hT' : ∀ i, IsTerminal (T' i)) (τ : ∀ i, T ⟶ T' i) :
    IsWeakEquivalence (Pi.lift τ) := by
  have : IsIso (Pi.lift τ) :=
    ⟨(hT.from _), hT.hom_ext _ _, (isTerminalPi T' hT').hom_ext _ _⟩
  exact isWeakEquivalence_of_isIso _

end PiTensor

end HigherCat
