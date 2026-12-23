/-
Movies of isomorphisms run backwards.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.EndMoves
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WindowChains
import Canon.Lemmas.FoamCategories.Kirby.Invariance.PassWindows
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloGenMap

/-!
# Movies run backwards

All moves of an annulus dying but the first and the last are isomorphisms of windows.  So this
middle of the movie is inverse to a sequence of local moves through the same states in the
opposite order, as for an annulus born, and what is known of such sequences up to scalars holds
of it up to units with the inverse maps.

## Main results

* `FoamCat.TangleMarking.exists_inv_deathStep`: the middle steps of a death.
* `FoamCat.exists_seqComp_reverse`: **composites backwards**.
* `FoamCat.eqUpToUnit_reverse`: **squares backwards**.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {n b : ℕ}

/-- The inverse of a non-zero isomorphism of windows of three stages is a local move. -/
theorem IsLift.exists_inv_move {pos m c : ℕ} {x y z x' y' z' : TowerStage}
    {hB : towerAfter m [x, y, z] = c} {hB' : towerAfter m [x', y', z'] = c}
    {g : towerArrow k m [x, y, z] hB ⟶ towerArrow k m [x', y', z'] hB'}
    {S S' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (h : IsLift pos g f) (hg : g ≠ 0)
    [IsIso g] :
    ∃ f', f ≫ f' = 𝟙 _ ∧ f' ≫ f = 𝟙 _ ∧ IsStageMove pos S' S hS' hS f' := by
  have : IsIso f := IsWindowIso.isIso ⟨_, _, _, _, hB, hB', g, rfl, rfl, inferInstance, h⟩
  refine ⟨CategoryTheory.inv f, IsIso.hom_inv_id f, IsIso.inv_hom_id f,
    h.inv.isStageMove fun h0 => hg ?_⟩
  rw [← Category.id_comp g, ← IsIso.hom_inv_id g, h0, Limits.comp_zero, Limits.zero_comp]

/-- **A composite of isomorphisms is inverse to a composite of local moves backwards.** -/
theorem exists_seqComp_reverse {S : ℕ → List TowerStage} {hS : ∀ p, towerAfter n (S p) = b}
    {pos : ℕ → ℕ} {N : ℕ}
    {F : ∀ p, towerArrow k n (S p) (hS p) ⟶ towerArrow k n (S (p + 1)) (hS (p + 1))}
    (hF : ∀ p < N, ∃ f', F p ≫ f' = 𝟙 _ ∧ f' ≫ F p = 𝟙 _ ∧
      IsStageMove (pos p) (S (p + 1)) (S p) (hS (p + 1)) (hS p) f') :
    ∃ G : ∀ p, towerArrow k n (S (N - p)) (hS (N - p)) ⟶
        towerArrow k n (S (N - (p + 1))) (hS (N - (p + 1))),
      (∀ p < N, IsStageMove (pos (N - (p + 1))) _ _ (hS (N - p)) (hS (N - (p + 1))) (G p) ∧
        IsIso (G p)) ∧
      ∀ p ≤ N, seqComp (X := fun q => towerArrow k n (S q) (hS q)) F N ≫
          seqComp (X := fun q => towerArrow k n (S (N - q)) (hS (N - q))) G p =
        seqComp (X := fun q => towerArrow k n (S q) (hS q)) F (N - p) := by
  choose! F' h₁ h₂ h₃ using hF
  have step : ∀ {A j : ℕ} (e : A = j + 1), j < N →
      IsStageMove (pos j) (S A) (S j) (hS A) (hS j)
        (eqToHom (by rw! [e]; rfl) ≫ F' j) ∧
      IsIso (eqToHom (by rw! [e]; rfl) ≫ F' j :
        towerArrow k n (S A) (hS A) ⟶ towerArrow k n (S j) (hS j)) ∧
      seqComp (X := fun q => towerArrow k n (S q) (hS q)) F A ≫
          (eqToHom (by rw! [e]; rfl) ≫ F' j) =
        seqComp (X := fun q => towerArrow k n (S q) (hS q)) F j := by
    rintro A j rfl hj
    erw [eqToHom_refl, Category.id_comp]
    refine ⟨h₃ j hj, ⟨F j, h₂ j hj, h₁ j hj⟩, ?_⟩
    rw [seqComp, Category.assoc, h₁ j hj, Category.comp_id]
  refine ⟨fun p => if h : p < N then eqToHom (by
      rw! [show N - p = N - (p + 1) + 1 by omega]; rfl) ≫ F' (N - (p + 1)) else 0,
    fun p hp => ?_, fun p => ?_⟩
  · simp only [dif_pos hp]
    exact ⟨(step (by omega) (by omega)).1, (step (by omega) (by omega)).2.1⟩
  · induction p with
    | zero => exact fun _ => Category.comp_id _
    | succ p ih =>
      intro hp
      rw [seqComp, ← Category.assoc, ih (by omega), dif_pos (show p < N by omega)]
      exact (step (by omega) (by omega)).2.2

/-- **Squares backwards**: a scalar square of isomorphisms gives the square of the inverse moves
up to a unit. -/
theorem eqUpToUnit_reverse {C : Type*} [Category C] [Preadditive C] [Linear k C] {A A' X X' : C}
    {θ : A ⟶ X} {θ' : A' ⟶ X'} [IsIso θ] {χ : A ⟶ A'} [IsIso χ] {G : X ⟶ X'} {F : X' ⟶ X}
    (h : G ≫ F = 𝟙 X) {c : k} (e : θ ≫ G = c • (χ ≫ θ')) :
    EqUpToUnit k (θ' ≫ F) (inv χ ≫ θ) := by
  obtain ⟨u, hu⟩ := eqUpToUnit_of_eq_smul e
    (.inl ⟨F ≫ inv θ, by rw [Category.assoc, reassoc_of% h, IsIso.hom_inv_id]⟩)
  refine ⟨u⁻¹, ?_⟩
  have hF : θ = (u : k) • (χ ≫ θ' ≫ F) := by
    rw [← Category.comp_id θ, ← h, ← Category.assoc θ, hu, Linear.smul_comp, Category.assoc]
  rw [hF, Linear.comp_smul, IsIso.inv_hom_id_assoc, smul_smul, Units.inv_mul, one_smul]

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)
  {tX tY : Fin r → ℤ} {mX mY : Fin r → ℕ} (i : Fin r) {a p : ℕ}

/-- **The middle steps of a death are undone by local moves.** -/
theorem exists_inv_deathStep (ha : a ≤ mX i) (hi : mY i = mX i + 2) (hti : tY i = tX i)
    (hne : ∀ c, c ≠ i → tY c = tX c ∧ mY c = mX c) (hp : 0 < p)
    (hpL : p + 1 < (M.path i).length)
    {h : towerAfter u.length (M.deathTower tY tX mY mX i a p) = v.length}
    {h' : towerAfter u.length (M.deathTower tY tX mY mX i a (p + 1)) = v.length}
    {f : towerArrow k u.length _ h ⟶ towerArrow k u.length _ h'}
    (hf : IsStageMove (junctionPosition (((M.path i)[(M.path i).length - 1 - p]?).getD (0, 0)).1)
      _ _ h h' f) :
    ∃ f', f ≫ f' = 𝟙 _ ∧ f' ≫ f = 𝟙 _ ∧
      IsStageMove (junctionPosition (((M.path i)[(M.path i).length - 1 - p]?).getD (0, 0)).1)
        _ _ h' h f' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, g, hg, hne₀, hiso⟩ :=
    M.exists_death_window i ha hi hti hne (by omega) hf
  have := hiso ⟨hp, hpL⟩
  exact hg.exists_inv_move hne₀

end TangleMarking

end FoamCat

end
