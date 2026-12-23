import Canon.Lemmas.Links2.SegalSpace.Replacement
import Canon.Published2.SegalSpace.TwoArrows

/-!
# The Segal condition for chains of a given length

The Segal condition for a given number of arrows does not depend on the simplicial space with Kan
levels in which it is formed, and every simplicial space has a weakly equivalent one. For two arrows
it says that a triangle is, up to homotopy, the same as two composable edges.

## Main results

* `Published2.hasComposites_iff_segalMap`: the condition for Kan levels.
* `Published2.hasComposites_one_iff`: the condition for two arrows.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace Published2

variable {X : SimplicialObject SSet.{u}}

/-- The spaces of chains of weakly equivalent simplicial spaces with Kan levels are weakly
equivalent, compatibly with the Segal maps. -/
private theorem exists_chainSpace_map {Y : SimplicialObject SSet.{u}} (f : X ⟶ Y)
    (hX : ∀ k, SSet.KanComplex (X.obj k))
    (hY : ∀ k, SSet.KanComplex (Y.obj k)) (hf : ∀ k, IsWeakEquivalence (f.app k)) (m : ℕ) :
    SSet.KanComplex (chainSpace X m) ∧ SSet.KanComplex (chainSpace Y m) ∧
      ∃ φ : chainSpace X m ⟶ chainSpace Y m, IsWeakEquivalence φ ∧
        chainSpace.target X m ≫ f.app (op ⦋0⦌) = φ ≫ chainSpace.target Y m ∧
          segalMap X m ≫ φ = f.app (op ⦋m + 1⦌) ≫ segalMap Y m := by
  have := hX
  have := hY
  induction m with
  | zero =>
    have hX' := isIso_segalMap_zero X
    have hY' := isIso_segalMap_zero Y
    have key : ∀ Z : SimplicialObject SSet.{u}, segalMap Z 0 ≫ chainSpace.target Z 0 = Z.δ 0 :=
      fun Z ↦ (congrArg (· ≫ Z.δ 0) (segalMap_zero_last Z)).trans
        (Category.id_comp _)
    refine ⟨@kanComplex_of_isIso _ _ (inv (segalMap X 0)) _ (hX (op ⦋1⦌)),
      @kanComplex_of_isIso _ _ (inv (segalMap Y 0)) _ (hY (op ⦋1⦌)),
      inv (segalMap X 0) ≫ f.app (op ⦋1⦌) ≫ segalMap Y 0, ?_, ?_, IsIso.hom_inv_id_assoc _ _⟩
    · exact (isWeakEquivalence_of_isIso _).comp ((hf _).comp (isWeakEquivalence_of_isIso _))
    · rw [Category.assoc, Category.assoc, key, IsIso.eq_inv_comp, ← Category.assoc, key]
      exact f.naturality (SimplexCategory.δ 0).op
  | succ m ih =>
    obtain ⟨kX, kY, φ, hφ, h₁, h₂⟩ := ih
    have hX' := chainSpace.isIso_toHoPullback X m
    have hY' := chainSpace.isIso_toHoPullback Y m
    have e : X.δ 1 ≫ f.app (op ⦋0⦌) = f.app (op ⦋1⦌) ≫ Y.δ 1 :=
      f.naturality (SimplexCategory.δ 1).op
    let ψ := hoPullback.map φ (f.app (op ⦋1⦌)) (f.app (op ⦋0⦌)) h₁ e
    have hψ : IsWeakEquivalence ψ :=
      isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hφ (hf _) (hf _) h₁ e
    have k₁ := kanComplex_hoPullback (chainSpace.target X m) (X.δ 1)
    have k₂ := kanComplex_hoPullback (chainSpace.target Y m) (Y.δ 1)
    refine ⟨kanComplex_of_isIso (chainSpace.toHoPullback X m),
      kanComplex_of_isIso (chainSpace.toHoPullback Y m),
      chainSpace.toHoPullback X m ≫ ψ ≫ inv (chainSpace.toHoPullback Y m), ?_, ?_, ?_⟩
    · exact (isWeakEquivalence_of_isIso _).comp (hψ.comp (isWeakEquivalence_of_isIso _))
    · have h : ∀ Z : SimplicialObject SSet.{u}, chainSpace.target Z (m + 1) =
          chainSpace.toHoPullback Z m ≫ hoPullback.snd _ _ ≫ Z.δ 0 := fun Z ↦ by
        rw [chainSpace.toHoPullback_snd_assoc, chainSpace.last_target]
      have e' : X.δ 0 ≫ f.app (op ⦋0⦌) = f.app (op ⦋1⦌) ≫ Y.δ 0 :=
        f.naturality (SimplexCategory.δ 0).op
      rw [h, h, Category.assoc, Category.assoc, e', Category.assoc, Category.assoc,
        IsIso.inv_hom_id_assoc, hoPullback.map_snd_assoc]
    · rw [← Category.assoc, ← Category.assoc, IsIso.comp_inv_eq]
      have n : ∀ {a b : SimplexCategory} (g : a ⟶ b),
          X.map g.op ≫ f.app (op a) = f.app (op b) ≫ Y.map g.op := fun g ↦ f.naturality g.op
      have h₃ : segalMap X (m + 1) ≫ chainSpace.init X m ≫ φ =
          f.app (op ⦋m + 1 + 1⦌) ≫ segalMap Y (m + 1) ≫ chainSpace.init Y m := by
        rw [reassoc_of% segalMap_init X m, h₂, reassoc_of% n, segalMap_init]
      refine hoPullback.hom_ext ?_ ?_ ?_
      · simp [ψ, h₃]
      · simp [ψ, segalMap_last, reassoc_of% segalMap_last X (m + 1), n]
      · simp only [Category.assoc, ψ, hoPullback.map_path, chainSpace.toHoPullback_path_assoc,
          chainSpace.toHoPullback_path, segalMap_lastPath, reassoc_of% segalMap_lastPath X m,
          pathSpace.const_map, reassoc_of% h₁, reassoc_of% h₃]

/-- For a simplicial space with Kan levels the Segal condition for `m + 1` arrows, formed in any
weakly equivalent simplicial space with Kan levels, says that its own Segal map is a weak
equivalence. -/
theorem hasComposites_iff_segalMap (hX : ∀ k, SSet.KanComplex (X.obj k)) (m : ℕ) :
    (∃ (Y : SimplicialObject SSet.{u}) (f : X ⟶ Y), (∀ k, SSet.KanComplex (Y.obj k)) ∧
      (∀ k, IsWeakEquivalence (f.app k)) ∧ IsWeakEquivalence (segalMap Y m)) ↔
    IsWeakEquivalence (segalMap X m) := by
  refine ⟨fun ⟨Y, f, hY, hf, h⟩ ↦ ?_,
    fun h ↦ ⟨X, 𝟙 X, hX, fun k ↦ isWeakEquivalence_id (X.obj k), h⟩⟩
  obtain ⟨_, _, φ, hφ, _, e⟩ := exists_chainSpace_map f hX hY hf m
  have h' : IsWeakEquivalence (segalMap X m ≫ φ) := by
    rw [e]
    exact (hf _).comp h
  exact .of_comp_right hφ h'

variable (X) in
/-- The Segal condition for two arrows, formed in a weakly equivalent simplicial space with Kan
levels, is `HasComposites X`: the faces `{0, 1}` and `{1, 2}` of a triangle make `X₂` the
homotopy fibre product `X₁ ×_{X₀} X₁` of the pairs of composable arrows. -/
theorem hasComposites_one_iff : (∃ (Y : SimplicialObject SSet.{u}) (f : X ⟶ Y),
    (∀ k, SSet.KanComplex (Y.obj k)) ∧ (∀ k, IsWeakEquivalence (f.app k)) ∧
      IsWeakEquivalence (segalMap Y 1)) ↔
    IsHomotopyPullback (X.δ (2 : Fin 3)) (X.δ (0 : Fin 3)) (X.δ (0 : Fin 2)) (X.δ (1 : Fin 2)) :=
  exists_segalMap_one_iff X

end Published2
