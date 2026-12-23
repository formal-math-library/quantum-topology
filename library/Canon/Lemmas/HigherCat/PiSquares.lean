import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.PiAnodyne
import Canon.Lemmas.HigherCat.Strictification
import Canon.Lemmas.HigherCat.UnderlyingSegalTerminal

/-!
# Homotopy pullbacks and contractible factors of products

## Main results

* `HigherCat.isWeakEquivalence_pi_π`: the projection of a product to a factor is a weak equivalence
  if the other factors are contractible.
* `HigherCat.IsHomotopyPullback.pi`: products of homotopy pullbacks are homotopy pullbacks.
* `HigherCat.isWeakEquivalence_pi_lift_kanReplacement_map`: Kan replacement preserves finite
  products.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  SSet.modelCategoryQuillen

universe u

namespace HigherCat

noncomputable section

variable {ι κ : Type}

/-- The projection of a finite product to a factor is a weak equivalence if the other factors are
contractible. -/
theorem isWeakEquivalence_pi_π [Finite ι] {X : ι → SSet.{u}} [∀ i, SSet.KanComplex (X i)] (j : ι)
    (h : ∀ i ≠ j, IsWeakEquivalence (toUnit (X i))) : IsWeakEquivalence (Pi.π X j) := by
  classical
  have : SSet.KanComplex (𝟙_ SSet.{u}) := kanComplex_of_isTerminal isTerminalTensorUnit
  have hp (i) : ∃ f : X j ⟶ X i, ∃ g : X i ⟶ X i, HomotopyClass.mk g = HomotopyClass.mk (𝟙 (X i)) ∧
      Pi.π X j ≫ f = Pi.π X i ≫ g ∧ (∀ e : i = j, f = eqToHom (e ▸ rfl)) := by
    obtain rfl | hi := eq_or_ne i j
    · exact ⟨𝟙 _, 𝟙 _, rfl, rfl, fun _ => rfl⟩
    · obtain ⟨p, hp, -⟩ := (h i hi).exists_homotopyInverse
      exact ⟨toUnit _ ≫ p, toUnit _ ≫ p, hp, by simp [← Category.assoc, toUnit_unique _ (toUnit _)],
        fun e => (hi e).elim⟩
  choose f g hg hfg hf using hp
  refine isWeakEquivalence_of_homotopyInverse _ (Pi.lift f) ?_ ?_
  · have e : Pi.π X j ≫ Pi.lift f = Limits.Pi.map g := Limits.Pi.hom_ext _ _ fun i => by
      rw [Category.assoc, Pi.lift_π, Limits.Pi.map_π, hfg]
    rw [e, ← Limits.Pi.map_id]
    exact HomotopyClass.mk_pi_map_congr hg
  · rw [Pi.lift_π, hf j rfl, eqToHom_refl]

/-- Products of homotopy pullbacks are homotopy pullbacks. -/
theorem IsHomotopyPullback.pi [Finite ι] {W X Y Z : ι → SSet.{u}} [∀ i, SSet.KanComplex (W i)]
    [∀ i, SSet.KanComplex (X i)] [∀ i, SSet.KanComplex (Y i)] [∀ i, SSet.KanComplex (Z i)]
    {a : ∀ i, W i ⟶ X i} {b : ∀ i, W i ⟶ Y i} {f : ∀ i, X i ⟶ Z i} {g : ∀ i, Y i ⟶ Z i}
    (h : ∀ i, IsHomotopyPullback (a i) (b i) (f i) (g i)) :
    IsHomotopyPullback (Limits.Pi.map a) (Limits.Pi.map b) (Limits.Pi.map f) (Limits.Pi.map g) := by
  have := kanComplex_pi X
  have := kanComplex_pi Y
  have := kanComplex_pi Z
  have (i : ι) := kanComplex_hoPullback (f i) (g i)
  have w : Limits.Pi.map a ≫ Limits.Pi.map f = Limits.Pi.map b ≫ Limits.Pi.map g := by
    simp only [Limits.Pi.map_comp_map, (h _).w]
  have e : hoPullback.lift w =
      Limits.Pi.map (fun i => hoPullback.lift (h i).w) ≫ (hoPullbackPiIso f g).inv := by
    refine (Iso.eq_comp_inv _).2 (Limits.Pi.hom_ext _ _ fun i => ?_)
    rw [Category.assoc, show (hoPullbackPiIso f g).hom ≫ Pi.π _ i = _ from Pi.lift_π _ i]
    refine (hoPullback.lift_map w _ _ _ _ _).trans (.trans ?_
      (Limits.Pi.map_π (fun i => hoPullback.lift (h i).w) i).symm)
    rw [hoPullback.comp_lift]
    congr 1 <;> simp
  refine .of_isWeakEquivalence_lift w ?_
  rw [e]
  exact (isWeakEquivalence_pi_map fun i => (h i).isWeakEquivalence_lift).comp
    (isWeakEquivalence_of_isIso _)

/-- A product of weak equivalences into products, with the factors of the targets sorted by the
second index. -/
theorem isWeakEquivalence_pi_lift_pi_map [Finite ι] {X : ι → SSet.{u}} {Y : ι → κ → SSet.{u}}
    [∀ i, SSet.KanComplex (X i)] [∀ i j, SSet.KanComplex (Y i j)] {f : ∀ i j, X i ⟶ Y i j}
    (h : ∀ i, IsWeakEquivalence (Pi.lift (f i))) :
    IsWeakEquivalence (Pi.lift fun j => Limits.Pi.map fun i => f i j) := by
  have (i : ι) := kanComplex_pi (Y i)
  let s : (∏ᶜ fun i => ∏ᶜ Y i) ⟶ ∏ᶜ fun j => ∏ᶜ fun i => Y i j :=
    Pi.lift fun j => Limits.Pi.map fun i => Pi.π _ j
  have : IsIso s := ⟨Pi.lift fun i => Limits.Pi.map fun j => Pi.π _ i, by
    refine Limits.Pi.hom_ext _ _ fun i => Limits.Pi.hom_ext _ _ fun j => ?_
    simp [s], by
    refine Limits.Pi.hom_ext _ _ fun j => Limits.Pi.hom_ext _ _ fun i => ?_
    simp [s]⟩
  have e : (Pi.lift fun j => Limits.Pi.map fun i => f i j) =
      Limits.Pi.map (fun i => Pi.lift (f i)) ≫ s := by
    refine Limits.Pi.hom_ext _ _ fun j => Limits.Pi.hom_ext _ _ fun i => ?_
    simp [s]
  rw [e]
  exact (isWeakEquivalence_pi_map h).comp (isWeakEquivalence_of_isIso s)

/-- A finite product of contractible Kan complexes is contractible. -/
theorem isWeakEquivalence_toUnit_pi [Finite ι] {X : ι → SSet.{u}} [∀ i, SSet.KanComplex (X i)]
    (h : ∀ i, IsWeakEquivalence (toUnit (X i))) : IsWeakEquivalence (toUnit (∏ᶜ X)) := by
  have : SSet.KanComplex (𝟙_ SSet.{u}) := kanComplex_of_isTerminal isTerminalTensorUnit
  let t := isTerminalPi (fun _ : ι => 𝟙_ SSet.{u}) fun _ => isTerminalTensorUnit
  rw [toUnit_unique (toUnit (∏ᶜ X)) (Limits.Pi.map (fun i => toUnit (X i)) ≫
    (t.uniqueUpToIso isTerminalTensorUnit).hom)]
  exact (isWeakEquivalence_pi_map h).comp (isWeakEquivalence_of_isIso _)

/-- Kan replacement preserves finite products. -/
theorem isWeakEquivalence_pi_lift_kanReplacement_map {m : ℕ} {X : SSet.{u}} {Y : Fin m → SSet.{u}}
    {f : ∀ i, X ⟶ Y i} (h : IsWeakEquivalence (Pi.lift f)) :
    IsWeakEquivalence (Pi.lift fun i => kanReplacement.map (f i)) := by
  refine (isWeakEquivalence_kanReplacementUnit_app X).of_comp_left ?_
  have e : kanReplacementUnit.app X ≫ (Pi.lift fun i => kanReplacement.map (f i)) =
      Pi.lift f ≫ Limits.Pi.map fun i => kanReplacementUnit.app (Y i) :=
    Limits.Pi.hom_ext _ _ fun i => by
      rw [Category.assoc, Category.assoc, Pi.lift_π, Limits.Pi.map_π, Pi.lift_π_assoc]
      exact (kanReplacementUnit.naturality _).symm
  rw [e]
  exact h.comp (isWeakEquivalence_pi_map_of_kanComplex_target fun i =>
    isWeakEquivalence_kanReplacementUnit_app _)

end

end HigherCat
