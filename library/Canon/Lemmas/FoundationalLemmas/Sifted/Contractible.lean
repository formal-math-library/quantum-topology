import Canon.Lemmas.FoundationalLemmas.Cofinal.Basic
import Canon.Lemmas.InfinityCat.ColimitTwoCocycles
import Canon.Lemmas.InfinityCat.ComponentsProduct
import Canon.Lemmas.InfinityCat.TwoCocyclesNotContractible
import Canon.Lemmas.SSet.DiscreteOfNullSpheres

/-!
# Sifted Kan complexes are contractible

The projection `Z ⊗ T ⟶ T` from a product with a Kan complex `Z` is a right fibration, and its
sections are the maps `T ⟶ Z`. So two maps to a Kan complex that agree after composition with a
cofinal map are homotopic. The two projections `K ⊗ K ⟶ K` agree on the diagonal; hence a sifted
Kan complex is contractible, and `K(ℤ/2, 2)` is not sifted, although it has one vertex and one
edge.

## Main results

* `FoundationalLemmas.Sifted.isRightFibration_snd`: the projection is a right fibration.
* `FoundationalLemmas.Sifted.nonempty_homotopy_of_isCofinal`: maps to a Kan complex that agree
  after composition with a cofinal map are homotopic.
* `FoundationalLemmas.Sifted.nonempty_homotopy_const_of_isSifted`: maps from a sifted simplicial
  set to a Kan complex are null-homotopic.
* `FoundationalLemmas.Sifted.nonempty_homotopy_const_id_of_isSifted`: a sifted Kan complex is
  contractible.
* `FoundationalLemmas.Sifted.not_isSifted_twoCocycles`: `K(ℤ/2, 2)` is not sifted.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat
open InfinityCat

noncomputable section

namespace FoundationalLemmas.Sifted

variable {S T : SSet.{u}}

/-- The projection of a product with a Kan complex to the other factor is a right fibration. -/
theorem isRightFibration_snd (Z T : SSet.{u}) [SSet.KanComplex Z] :
    InfinityCat.IsRightFibration (snd Z T) := fun n i _ σ₀ τ h => by
  obtain ⟨z, hz⟩ := KanComplex.hornFilling (σ₀ ≫ fst Z T)
  refine ⟨lift z τ, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_, lift_snd _ _⟩
  · rw [Category.assoc, lift_fst, hz]
  · rw [Category.assoc, lift_snd, h]

/-- Two maps to a Kan complex that agree after composition with a cofinal map are homotopic. -/
theorem nonempty_homotopy_of_isCofinal {p : S ⟶ T} (hp : IsCofinal p) {Z : SSet.{u}}
    [SSet.KanComplex Z] {f g : T ⟶ Z} (h : p ≫ f = p ≫ g) :
    Nonempty (SSet.Homotopy f g) := by
  have hq := isRightFibration_snd Z T
  let x : (T ⟶ Z) → mapOver (𝟙 T) (snd Z T) _⦋0⦌ := fun k =>
    ⟨fst T _ ≫ lift k (𝟙 T), by rw [Category.assoc, lift_snd]⟩
  have hres : (mapOver.restrict p (snd Z T)).app (op ⦋0⦌) (x f) =
      (mapOver.restrict p (snd Z T)).app (op ⦋0⦌) (x g) := by
    refine Subtype.ext ?_
    have hfg : p ≫ lift f (𝟙 T) = p ≫ lift g (𝟙 T) := by rw [comp_lift, comp_lift, h]
    change (p ▷ _) ≫ fst T _ ≫ lift f (𝟙 T) = (p ▷ _) ≫ fst T _ ≫ lift g (𝟙 T)
    rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, hfg]
  have := Cofinal.kanComplex_mapOver hq (𝟙 T)
  have hπ : π₀.mk (x f) = π₀.mk (x g) :=
    (hp _ _ hq).bijective_mapπ₀.1 (congrArg π₀.mk hres)
  obtain ⟨e⟩ := exists_edge_of_π₀_eq hπ
  have h0 : (T ◁ stdSimplex.δ 1) ≫ e.edge.1 = (x f).1 := congrArg Subtype.val e.src_eq
  have h1 : (T ◁ stdSimplex.δ 0) ≫ e.edge.1 = (x g).1 := congrArg Subtype.val e.tgt_eq
  have v0 : (ι₀ : T ⟶ _) = lift (𝟙 T) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
      (T ◁ stdSimplex.δ (1 : Fin 2)) := rfl
  have v1 : (ι₁ : T ⟶ _) = lift (𝟙 T) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
      (T ◁ stdSimplex.δ (0 : Fin 2)) := rfl
  exact ⟨{
    h := e.edge.1 ≫ fst Z T
    h₀ := by
      change ι₀ ≫ e.edge.1 ≫ fst Z T = f
      rw [v0, Category.assoc, reassoc_of% h0]
      exact lift_fst f (𝟙 T)
    h₁ := by
      change ι₁ ≫ e.edge.1 ≫ fst Z T = g
      rw [v1, Category.assoc, reassoc_of% h1]
      exact lift_fst g (𝟙 T)
    rel := by
      ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx }⟩

/-- A map from a sifted simplicial set to a Kan complex is homotopic to each of its values. -/
theorem nonempty_homotopy_const_of_isSifted {K : SSet.{u}} (hK : IsSifted K) {Z : SSet.{u}}
    [SSet.KanComplex Z] (f : K ⟶ Z) (v : K _⦋0⦌) :
    Nonempty (SSet.Homotopy (const (f.app _ v) : K ⟶ Z) f) := by
  obtain ⟨H⟩ := nonempty_homotopy_of_isCofinal hK.2 (f := fst K K ≫ f) (g := snd K K ≫ f)
    (by rw [lift_fst_assoc, lift_snd_assoc])
  refine ⟨?_⟩
  have := homotopyPrecomp (lift (const v) (𝟙 K)) H
  rwa [lift_fst_assoc, lift_snd_assoc, const_comp, Category.id_comp] at this

/-- A sifted Kan complex is contractible: each constant map is homotopic to the identity. -/
theorem nonempty_homotopy_const_id_of_isSifted {K : SSet.{u}} [SSet.KanComplex K]
    (hK : IsSifted K) (v : K _⦋0⦌) : Nonempty (SSet.Homotopy (const v : K ⟶ K) (𝟙 K)) :=
  nonempty_homotopy_const_of_isSifted hK (𝟙 K) v

/-- The simplicial set of two-cocycles, a model of `K(ℤ/2, 2)`, is not sifted. -/
theorem not_isSifted_twoCocycles : ¬ IsSifted (twoCocycles : SSet.{0}) := by
  intro hK
  have := kanComplex_twoCocycles
  obtain ⟨v⟩ := hK.1
  obtain ⟨H⟩ := nonempty_homotopy_const_id_of_isSifted hK v
  exact (TwoCocyclesMapSpace.isEmpty_homotopy_const_id v).false H

/-- The simplicial set of two-cocycles has one edge. -/
theorem subsingleton_edge_twoCocycles : Subsingleton ((twoCocycles : SSet.{0}) _⦋1⦌) :=
  ⟨fun a b => Subtype.ext ((subsingleton_twoCochains 1 (by decide)).elim _ _)⟩

end FoundationalLemmas.Sifted
