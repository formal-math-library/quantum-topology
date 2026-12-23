/-
Maps of diagrams with paths of their images.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.HeadedLift
import Canon.Lemmas.HigherCat.HomotopicFibres

/-!
# Maps with paths of their images

For a map of diagrams `Γ` and a map `φ` into its target, the maps into its source with a path of
their images to `φ` form a homotopy fibre.  It pulls back along maps of the sources, by a
bijection of components along levelwise weak equivalences, and moves along paths of maps into the
target.

## Main definitions

* `HigherCat.sourceFibre`: the maps with paths of their images.
* `HigherCat.sourceFibre.map`: pulling back.
* `HigherCat.sourceFibre.move`: moving along a path.

## Main results

* `HigherCat.sourceFibre.bijective_mapπ₀_map`: **pulling back along weak equivalences.**
* `HigherCat.sourceFibre.move_map`: **naturality of moving.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace HigherCat

variable {J : Type} [SmallCategory J] {X X' X'' M N : J ⥤ SSet.{0}} {Γ : M ⟶ N}

variable (Γ) in
/-- Maps with paths of their images to `φ`. -/
abbrev sourceFibre (φ : X ⟶ N) : SSet.{0} :=
  hoFiber (Canon.mapSpace.postcomp X Γ) (Canon.mapSpace.ofHom φ)

namespace sourceFibre

variable {φ φ₁ : X ⟶ N} {φ' φ₁' : X' ⟶ N}

/-- Pulling back along a map of the sources. -/
def map (f : X' ⟶ X) (hf : f ≫ φ = φ') : sourceFibre Γ φ ⟶ sourceFibre Γ φ' :=
  hoPullback.map (Canon.mapSpace.precomp f M) (𝟙 _) (Canon.mapSpace.precomp f N)
    (by ext l x; rfl)
    (by rw [Category.id_comp, SSet.const_comp, Canon.mapSpace.precomp_ofHom, hf])

/-- Pulling back twice is pulling back along the composite. -/
theorem map_comp (f : X' ⟶ X) (hf : f ≫ φ = φ') (g : X'' ⟶ X') {φ'' : X'' ⟶ N}
    (hg : g ≫ φ' = φ'') :
    map (Γ := Γ) f hf ≫ map g hg = map (g ≫ f) (by rw [Category.assoc, hf, hg]) := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.map_fst _ _ _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.map_fst _ _ _ _ _)).trans
        ((Category.assoc _ _ _).trans (Eq.trans ?_ (hoPullback.map_fst _ _ _ _ _).symm)))))
    rw [Canon.mapSpace.precomp_comp]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.map_snd _ _ _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.map_snd _ _ _ _ _)).trans
        ((Category.assoc _ _ _).trans (Eq.trans ?_ (hoPullback.map_snd _ _ _ _ _).symm)))))
    rw [Category.comp_id]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.map_path _ _ _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.map_path _ _ _ _ _)).trans
        ((Category.assoc _ _ _).trans (Eq.trans ?_ (hoPullback.map_path _ _ _ _ _).symm)))))
    rw [Canon.mapSpace.precomp_comp, ← Functor.map_comp]

/-- Pulling back commutes with the maps. -/
theorem map_fst (f : X' ⟶ X) (hf : f ≫ φ = φ') :
    map (Γ := Γ) f hf ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ Canon.mapSpace.precomp f M :=
  hoPullback.map_fst _ _ _ _ _

/-- **Pulling back along weak equivalences** is bijective on components. -/
theorem bijective_mapπ₀_map (hM : Canon.IsInjectivelyFibrant M) (hN : Canon.IsInjectivelyFibrant N)
    (f : X' ⟶ X) (hfw : Canon.IsLevelwiseWeakEquivalence f) (hf : f ≫ φ = φ') :
    Function.Bijective (SSet.mapπ₀ (map (Γ := Γ) f hf)) :=
  have := Canon.mapSpace.kanComplex (X := X) hM
  have := Canon.mapSpace.kanComplex (X := X) hN
  have := Canon.mapSpace.kanComplex (X := X') hM
  have := Canon.mapSpace.kanComplex (X := X') hN
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    ((Bridge.isWeakEquivalence_iff _).1
      (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise hfw hM))
    (isWeakEquivalence_id _)
    ((Bridge.isWeakEquivalence_iff _).1
      (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise hfw hN)) _ _).bijective_mapπ₀

variable (hM : Canon.IsInjectivelyFibrant M) (hN : Canon.IsInjectivelyFibrant N)

/-- Moving along a path of maps into the target. -/
def move (Q : (Δ[1] : SSet.{0}) ⟶ Canon.mapSpace X N)
    (h₀ : pathSpace.ofHom Q ≫ pathSpace.ev _ 0 = SSet.const (Canon.mapSpace.ofHom φ))
    (h₁ : pathSpace.ofHom Q ≫ pathSpace.ev _ 1 = SSet.const (Canon.mapSpace.ofHom φ₁)) :
    SSet.π₀ (sourceFibre Γ φ) ≃ SSet.π₀ (sourceFibre Γ φ₁) :=
  have := Canon.mapSpace.kanComplex (X := X) hM
  have := Canon.mapSpace.kanComplex (X := X) hN
  hoPullback.homotopyEquiv (Canon.mapSpace.postcomp X Γ ≫ pathSpace.const _) Q
    (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id])
    (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id]) h₀ h₁

/-- Moving keeps the maps. -/
theorem move_fst (Q : (Δ[1] : SSet.{0}) ⟶ Canon.mapSpace X N)
    (h₀ : pathSpace.ofHom Q ≫ pathSpace.ev _ 0 = SSet.const (Canon.mapSpace.ofHom φ))
    (h₁ : pathSpace.ofHom Q ≫ pathSpace.ev _ 1 = SSet.const (Canon.mapSpace.ofHom φ₁))
    (c : SSet.π₀ (sourceFibre Γ φ)) :
    SSet.mapπ₀ (hoPullback.fst _ _) (move hM hN Q h₀ h₁ c) =
      SSet.mapπ₀ (hoPullback.fst _ _) c :=
  have := Canon.mapSpace.kanComplex (X := X) hM
  have := Canon.mapSpace.kanComplex (X := X) hN
  hoPullback.homotopyEquiv_fst _ Q
    (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id])
    (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id]) h₀ h₁ c

/-- **Moving commutes with pulling back.** -/
theorem move_map (f : X' ⟶ X) (hf : f ≫ φ = φ') (hf₁ : f ≫ φ₁ = φ₁')
    (Q : (Δ[1] : SSet.{0}) ⟶ Canon.mapSpace X N) (Q' : (Δ[1] : SSet.{0}) ⟶ Canon.mapSpace X' N)
    (hQ : Q ≫ Canon.mapSpace.precomp f N = Q')
    (h₀ : pathSpace.ofHom Q ≫ pathSpace.ev _ 0 = SSet.const (Canon.mapSpace.ofHom φ))
    (h₁ : pathSpace.ofHom Q ≫ pathSpace.ev _ 1 = SSet.const (Canon.mapSpace.ofHom φ₁))
    (h₀' : pathSpace.ofHom Q' ≫ pathSpace.ev _ 0 = SSet.const (Canon.mapSpace.ofHom φ'))
    (h₁' : pathSpace.ofHom Q' ≫ pathSpace.ev _ 1 = SSet.const (Canon.mapSpace.ofHom φ₁'))
    (c : SSet.π₀ (sourceFibre Γ φ)) :
    move hM hN Q' h₀' h₁' (SSet.mapπ₀ (map f hf) c) =
      SSet.mapπ₀ (map f hf₁) (move hM hN Q h₀ h₁ c) := by
  have := Canon.mapSpace.kanComplex (X := X) hM
  have := Canon.mapSpace.kanComplex (X := X) hN
  have := Canon.mapSpace.kanComplex (X := X') hM
  have := Canon.mapSpace.kanComplex (X := X') hN
  have hk : Canon.mapSpace.postcomp X Γ ≫ Canon.mapSpace.precomp f N =
      Canon.mapSpace.precomp f M ≫ Canon.mapSpace.postcomp X' Γ := by ext l x; rfl
  unfold move map
  exact hoPullback.homotopyEquiv_map _ _ _ _ _ _ _ _ _ _ h₀' h₁' (Canon.mapSpace.precomp f M)
    (Canon.mapSpace.precomp f N)
    (by rw [Category.assoc, pathSpace.const_map, ← Category.assoc, hk, Category.assoc])
    hQ hk _ hk _ c

end sourceFibre

end HigherCat

end
