/-
Passes commute with region maps, and so do movies cut into moves and passes.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.RegionMoves

/-!
# Passes and movies

A pass of a turnback is one map of the window that holds a region.  It commutes with region maps
up to a unit, once the maps between the windows on the second tower are the multiples of one; for
a pass between isomorphic windows those of either window to itself suffice.  A movie cut into
pieces that commute commutes.

## Main results

* `FoamCat.IsRegionMap.eqUpToUnit_pass`: the square of a pass.
* `FoamCat.spanned_of_isIso`: spanned windows along isomorphisms.
* `FoamCat.eqUpToUnit_pieces`: movies in pieces.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

variable {k : Type} [Field k]

/-- **Maps along an isomorphism are the multiples of one** if those of one of its ends to itself
are. -/
theorem spanned_of_isIso {C : Type*} [Category C] [Preadditive C] [Linear k C] {X Y : C}
    (g : X ⟶ Y) [IsIso g]
    (h : (∃ D : X ⟶ X, ∀ u, ∃ a : k, u = a • D) ∨ ∃ D : Y ⟶ Y, ∀ u, ∃ a : k, u = a • D) :
    ∃ D : X ⟶ Y, ∀ u, ∃ a : k, u = a • D := by
  rcases h with ⟨D, hD⟩ | ⟨D, hD⟩
  · refine ⟨D ≫ g, fun u => ?_⟩
    obtain ⟨a, ha⟩ := hD (u ≫ inv g)
    exact ⟨a, by rw [← Linear.smul_comp, ← ha, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  · refine ⟨g ≫ D, fun u => ?_⟩
    obtain ⟨a, ha⟩ := hD (inv g ≫ u)
    exact ⟨a, by rw [← Linear.comp_smul, ← ha, IsIso.hom_inv_id_assoc]⟩

variable {n b lo d d' : ℕ}

/-- **A pass across the region passes up to a unit.** -/
theorem IsRegionMap.eqUpToUnit_pass {S S' S₂ S₂' : List TowerStage} {hS : towerAfter n S = b}
    {hS' : towerAfter n S' = b} {hS₂ : towerAfter n S₂ = b} {hS₂' : towerAfter n S₂' = b}
    {E : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    {E₂ : towerArrow k n S₂ hS₂ ⟶ towerArrow k n S₂' hS₂'}
    (hE : IsRegionMap lo d d' E) (hE₂ : IsRegionMap lo d d' E₂)
    {f : towerArrow k n S hS ⟶ towerArrow k n S₂ hS₂}
    {f' : towerArrow k n S' hS' ⟶ towerArrow k n S₂' hS₂'}
    {l e : ℕ} {W W₂ : List TowerStage} {hW : towerAfter l W = e} {hW₂ : towerAfter l W₂ = e}
    {g : towerArrow k l W hW ⟶ towerArrow k l W₂ hW₂}
    {l' e' : ℕ} {W' W₂' : List TowerStage} {hW' : towerAfter l' W' = e'}
    {hW₂' : towerAfter l' W₂' = e'} {g' : towerArrow k l' W' hW' ⟶ towerArrow k l' W₂' hW₂'}
    (hg : IsLift lo g f) (hg' : IsLift lo g' f') (hlen : W.length = d + 2)
    (hlen₂ : W₂.length = d + 2) (hlen' : W'.length = d' + 2) (hlen₂' : W₂'.length = d' + 2)
    (hf : f ≠ 0) (hf' : f' ≠ 0)
    (hspan : ∃ D : towerArrow k l' W' hW' ⟶ towerArrow k l' W₂' hW₂', ∀ u, ∃ a : k, u = a • D) :
    EqUpToUnit k (f ≫ E₂) (E ≫ f') := by
  obtain ⟨P, R, hP, hR, eS, eS₂, hl, -⟩ := id hg
  obtain ⟨P', R', hP', hR', eS', eS₂', hl', -⟩ := id hg'
  have h₁ : towerAfter n P' = towerAfter n P := by
    rcases Nat.eq_zero_or_pos lo with h0 | h0
    · obtain rfl : P = [] := List.length_eq_zero_iff.1 (hl.trans h0)
      obtain rfl : P' = [] := List.length_eq_zero_iff.1 (hl'.trans h0)
      rfl
    · exact (hE.exists_common_below (P := P) (P' := P') (W := []) (W' := []) (R := W ++ R)
        (R' := W' ++ R') (by simpa using eS) (by simpa using eS') (hl'.trans hl.symm) rfl
        (by omega) (by simp; omega)).2
  obtain rfl : l = l' := by rw [← hP, ← hP', h₁]
  have h₂ := (hE.exists_common_above (P := P ++ W) (P' := P' ++ W') (W := []) (W' := []) (R := R)
    (R' := R') (by simpa using eS) (by simpa using eS') (by simp; omega) rfl (by simp; omega)).2
  rw [towerAfter_append, towerAfter_append, hP, hP', hW, hW'] at h₂
  subst h₂
  exact hE.eqUpToUnit_across hE₂ hg hg' hlen hlen₂ hlen' hlen₂'
    (fun h0 => hf (hg.eq_zero h0)) (fun h0 => hf' (hg'.eq_zero h0)) hspan

/-- **Movies in pieces**: if every piece passes the comparisons at its ends up to a unit, so does
the movie.  A piece of a movie that does not vanish does not vanish. -/
theorem eqUpToUnit_pieces {C : Type*} [Category C] [Preadditive C] [Linear k C] {X X' : ℕ → C}
    (f : ∀ t, X t ⟶ X (t + 1)) (f' : ∀ t, X' t ⟶ X' (t + 1)) {p p' : ℕ → ℕ}
    (E : ∀ j, X (p j) ⟶ X' (p' j)) (len len' : ℕ → ℕ) (hp : ∀ j, p (j + 1) = p j + len j)
    (hp' : ∀ j, p' (j + 1) = p' j + len' j) (h₀ : p 0 = 0) (h₀' : p' 0 = 0) : ∀ N : ℕ,
    seqComp f (p N) ≠ 0 → seqComp f' (p' N) ≠ 0 →
    (∀ j < N, seqComp (X := fun t => X (p j + t)) (fun t => f (p j + t)) (len j) ≠ 0 →
      seqComp (X := fun t => X' (p' j + t)) (fun t => f' (p' j + t)) (len' j) ≠ 0 →
      EqUpToUnit k
        (seqComp (X := fun t => X (p j + t)) (fun t => f (p j + t)) (len j) ≫
          eqToHom (congrArg X (hp j).symm) ≫ E (j + 1))
        (E j ≫ seqComp (X := fun t => X' (p' j + t)) (fun t => f' (p' j + t)) (len' j) ≫
          eqToHom (congrArg X' (hp' j).symm))) →
    EqUpToUnit k (seqComp f (p N) ≫ E N)
      (eqToHom (congrArg X h₀.symm) ≫ E 0 ≫ eqToHom (congrArg X' h₀') ≫ seqComp f' (p' N))
  | 0, _, _, _ => by
    have key : ∀ {q q' : ℕ} (F : X q ⟶ X' q') (e : q = 0) (e' : q' = 0), seqComp f q ≫ F =
        eqToHom (congrArg X e.symm) ≫ F ≫ eqToHom (congrArg X' e') ≫ seqComp f' q' := by
      intro q q' F e e'
      subst e e'
      simp [seqComp]
    exact .of_eq (key (E 0) h₀ h₀')
  | N + 1, hne, hne', hsq => by
    have cut : ∀ {Y : ℕ → C} (g : ∀ t, Y t ⟶ Y (t + 1)) {q q₁ L : ℕ} (e : q₁ = q + L),
        seqComp g q₁ = seqComp g q ≫ seqComp (X := fun t => Y (q + t)) (fun t => g (q + t)) L ≫
          eqToHom (congrArg Y e.symm) := by
      intro Y g q q₁ L e
      subst e
      rw [eqToHom_refl, Category.comp_id]
      exact seqComp_add g q L
    rw [cut f (hp N)] at hne ⊢
    rw [cut f' (hp' N)] at hne' ⊢
    obtain ⟨c, hc⟩ := eqUpToUnit_pieces f f' E len len' hp hp' h₀ h₀' N
      (fun h0 => hne (by rw [h0, Limits.zero_comp]))
      (fun h0 => hne' (by rw [h0, Limits.zero_comp])) fun j hj => hsq j (hj.trans N.lt_succ_self)
    obtain ⟨c', hc'⟩ := hsq N N.lt_succ_self
      (fun h0 => hne (by rw [h0, Limits.zero_comp, Limits.comp_zero]))
      fun h0 => hne' (by rw [h0, Limits.zero_comp, Limits.comp_zero])
    refine ⟨c' * c, ?_⟩
    rw [Category.assoc, Category.assoc, hc', Linear.comp_smul, reassoc_of% hc, Linear.smul_comp,
      smul_smul, Units.val_mul]
    simp only [Category.assoc]

end FoamCat

end
