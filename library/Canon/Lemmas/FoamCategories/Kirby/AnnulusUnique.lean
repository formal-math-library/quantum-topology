/-
The maps of annuli are unique up to a unit.
-/
import Canon.Lemmas.FoamCategories.Kirby.AnnulusMaps

/-!
# Uniqueness of the maps of annuli

Only the associativity of stacking rebrackets naturally by isotopies.  So over a field two local
moves of blocks with a free class of maps differ by a unit, and so do two composites of such
moves: two maps of an annulus born, or dying, differ by a unit.

## Main results

* `FoamCat.exists_unit_of_isStageMove`: two local moves at one place.
* `FoamCat.TangleMarking.exists_unit_of_isBirthMovie`,
  `FoamCat.TangleMarking.exists_unit_of_isDeathMovie`: two maps of an annulus.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [Field k]

/-- **Two local moves at one place differ by a unit**, when the classes of maps of the three
stages are free on one. -/
theorem exists_unit_of_isStageMove {n b pos : ℕ} {S S' pre post : List TowerStage}
    {x y z x' y' z' : TowerStage} (eS : S = pre ++ x :: y :: z :: post)
    (eS' : S' = pre ++ x' :: y' :: z' :: post) (hpre : pre.length = pos)
    {hB : towerAfter (towerAfter n pre) [x', y', z'] = towerAfter (towerAfter n pre) [x, y, z]}
    (hfree : HasFreeHom (towerComplex k (towerAfter n pre) [x, y, z])
      (castTop hB (towerComplex k (towerAfter n pre) [x', y', z'])))
    {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {f f' : towerObj k n S hS ⟶ towerObj k n S' hS'}
    (h : IsStageMove pos S S' hS hS' f) (h' : IsStageMove pos S S' hS hS' f') :
    ∃ c : kˣ, f = (c : k) • f' := by
  obtain ⟨p₁, q₁, x₁, y₁, z₁, x₁', y₁', z₁', e₁, e₁', k₀, k₁, k₁', α, g, hp₁, hn, hp, hg, rfl⟩ := h
  obtain ⟨p₂, q₂, x₂, y₂, z₂, x₂', y₂', z₂', e₂, e₂', l₀, l₁, l₁', β, g', hp₂, hn', hp', hg', rfl⟩ :=
    h'
  obtain ⟨rfl, u₁⟩ := List.append_inj (eS.symm.trans e₁) (hpre.trans hp₁.symm)
  obtain ⟨-, v₁⟩ := List.append_inj (eS'.symm.trans e₁') rfl
  obtain ⟨rfl, u₂⟩ := List.append_inj (eS.symm.trans e₂) (hpre.trans hp₂.symm)
  obtain ⟨-, v₂⟩ := List.append_inj (eS'.symm.trans e₂') rfl
  simp only [List.cons.injEq] at u₁ v₁ u₂ v₂
  obtain ⟨rfl, rfl, rfl, rfl⟩ := u₁
  obtain ⟨rfl, rfl, rfl, -⟩ := v₁
  obtain ⟨rfl, rfl, rfl, rfl⟩ := u₂
  obtain ⟨rfl, rfl, rfl, -⟩ := v₂
  obtain rfl := StackRebracketing.eq_of_isPlanar hn hp hn' hp'
  obtain ⟨g₀, -, hall⟩ := hfree.exists_essential
  obtain ⟨c, hc⟩ := (hall g).2 hg
  obtain ⟨c', hc'⟩ := (hall g').2 hg'
  refine ⟨c * c'⁻¹, ?_⟩
  have hgg : toHtpy.map g = ((c * c'⁻¹ : kˣ) : k) • toHtpy.map g' := by
    rw [hc, hc', smul_smul, ← Units.val_mul, inv_mul_cancel_right]
  exact comp_smul_comp _ _ (α.map_extend pre post hB k₁ k₁' (e₁ ▸ hS) (e₁' ▸ hS') hgg)

/-- Composites of local moves that each are unique up to a unit are unique up to a unit. -/
theorem exists_unit_of_isMoveSequence {n b : ℕ} {pos : ℕ → ℕ} {S : ℕ → List TowerStage} :
    ∀ (t : ℕ), (∀ p < t, ∀ (h : towerAfter n (S p) = b) (h' : towerAfter n (S (p + 1)) = b)
        (g g' : towerObj k n (S p) h ⟶ towerObj k n (S (p + 1)) h'),
        IsStageMove (pos p) (S p) (S (p + 1)) h h' g →
          IsStageMove (pos p) (S p) (S (p + 1)) h h' g' → ∃ c : kˣ, g = (c : k) • g') →
      ∀ (h₀ : towerAfter n (S 0) = b) (h : towerAfter n (S t) = b)
        (f f' : towerObj k n (S 0) h₀ ⟶ towerObj k n (S t) h),
        IsMoveSequence pos S t h₀ h f → IsMoveSequence pos S t h₀ h f' →
          ∃ c : kˣ, f = (c : k) • f'
  | 0, _, _, _, f, f', hf, hf' => ⟨1, by
      simp only [IsMoveSequence] at hf hf'
      rw [hf, hf', Units.val_one, one_smul]⟩
  | t + 1, hstep, h₀, h', f, f', hf, hf' => by
    obtain ⟨h, f₁, g, hf₁, hg, rfl⟩ := hf
    obtain ⟨_, f₁', g', hf₁', hg', rfl⟩ := hf'
    obtain ⟨c, rfl⟩ := exists_unit_of_isMoveSequence t (fun p hp => hstep p (by omega)) h₀ h
      f₁ f₁' hf₁ hf₁'
    obtain ⟨c', rfl⟩ := hstep t (by omega) h h' g g' hg hg'
    exact ⟨c * c', by rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Units.val_mul]⟩

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)
  {tX tY : Fin r → ℤ} {mX mY : Fin r → ℕ} (i : Fin r) {a : ℕ}

/-- **The map of an annulus born is unique up to a unit.** -/
theorem exists_unit_of_isBirthMovie (ha : a ≤ mX i) (hi : mY i = mX i + 2)
    (hti : tY i = tX i) (hne : ∀ c, c ≠ i → tY c = tX c ∧ mY c = mX c)
    {hX : towerAfter u.length (M.colourTower tX mX) = v.length}
    {hY : towerAfter u.length (M.colourTower tY mY) = v.length}
    {f f' : towerObj k u.length (M.colourTower tX mX) hX ⟶
      towerObj k u.length (M.colourTower tY mY) hY}
    (h : IsBirthMovie M tX tY mX mY i a hX hY f)
    (h' : IsBirthMovie M tX tY mX mY i a hX hY f') : ∃ c : kˣ, f = (c : k) • f' := by
  obtain ⟨-, -, -, _, _, g, _, _, ⟨hg, -⟩, rfl⟩ := h
  obtain ⟨-, -, -, _, _, g', _, _, ⟨hg', -⟩, rfl⟩ := h'
  obtain ⟨c, rfl⟩ := exists_unit_of_isMoveSequence _ (fun p hp h h' x x' hx hx' => by
    obtain ⟨pre, post, _, _, _, _, _, _, e, e', hB, hpre, hfree, -⟩ :=
      M.exists_birth_step tX mX i k ha hi hti hne hp
    exact exists_unit_of_isStageMove e e' hpre hfree hx hx') _ _ g g' hg hg'
  exact ⟨c, by simp only [Linear.smul_comp, Linear.comp_smul]⟩

/-- **The map of an annulus dying is unique up to a unit.** -/
theorem exists_unit_of_isDeathMovie (ha : a ≤ mX i) (hi : mY i = mX i + 2)
    (hti : tY i = tX i) (hne : ∀ c, c ≠ i → tY c = tX c ∧ mY c = mX c)
    {hY : towerAfter u.length (M.colourTower tY mY) = v.length}
    {hX : towerAfter u.length (M.colourTower tX mX) = v.length}
    {f f' : towerObj k u.length (M.colourTower tY mY) hY ⟶
      towerObj k u.length (M.colourTower tX mX) hX}
    (h : IsDeathMovie M tY tX mY mX i a hY hX f)
    (h' : IsDeathMovie M tY tX mY mX i a hY hX f') : ∃ c : kˣ, f = (c : k) • f' := by
  obtain ⟨-, -, -, _, _, g, _, _, ⟨hg, -⟩, rfl⟩ := h
  obtain ⟨-, -, -, _, _, g', _, _, ⟨hg', -⟩, rfl⟩ := h'
  obtain ⟨c, rfl⟩ := exists_unit_of_isMoveSequence _ (fun p hp h h' x x' hx hx' => by
    obtain ⟨pre, post, _, _, _, _, _, _, e, e', hB, hpre, hfree, -⟩ :=
      M.exists_death_step tX mX i k ha hi hti hne hp
    exact exists_unit_of_isStageMove e e' hpre hfree hx hx') _ _ g g' hg hg'
  exact ⟨c, by simp only [Linear.smul_comp, Linear.comp_smul]⟩

/-- **Every composite of local moves along the movie of a birth spans**, over a field. -/
theorem isSpanningMovie_birth (ha : a ≤ mX i) (hi : mY i = mX i + 2)
    (hti : tY i = tX i) (hne : ∀ c, c ≠ i → tY c = tX c ∧ mY c = mX c)
    {h₀ : towerAfter u.length (M.birthTower tX tY mX mY i a 0) = v.length}
    {hL : towerAfter u.length (M.birthTower tX tY mX mY i a (M.path i).length) = v.length}
    {f : towerObj k u.length _ h₀ ⟶ towerObj k u.length _ hL}
    (hf : IsMoveSequence (fun q => junctionPosition (((M.path i)[q]?).getD (0, 0)).1)
      (M.birthTower tX tY mX mY i a) (M.path i).length h₀ hL f) :
    IsSpanningMovie (fun q => junctionPosition (((M.path i)[q]?).getD (0, 0)).1)
      (M.birthTower tX tY mX mY i a) (M.path i).length h₀ hL f := by
  refine ⟨hf, fun g hg => ?_⟩
  obtain ⟨c, hc⟩ := exists_unit_of_isMoveSequence _ (fun p hp h h' x x' hx hx' => by
    obtain ⟨pre, post, _, _, _, _, _, _, e, e', hB, hpre, hfree, -⟩ :=
      M.exists_birth_step tX mX i k ha hi hti hne hp
    exact exists_unit_of_isStageMove e e' hpre hfree hx hx') _ _ g f hg hf
  exact ⟨c, hc⟩

/-- **Every composite of local moves along the movie of a death spans**, over a field. -/
theorem isSpanningMovie_death (ha : a ≤ mX i) (hi : mY i = mX i + 2)
    (hti : tY i = tX i) (hne : ∀ c, c ≠ i → tY c = tX c ∧ mY c = mX c)
    {h₀ : towerAfter u.length (M.deathTower tY tX mY mX i a 0) = v.length}
    {hL : towerAfter u.length (M.deathTower tY tX mY mX i a (M.path i).length) = v.length}
    {f : towerObj k u.length _ h₀ ⟶ towerObj k u.length _ hL}
    (hf : IsMoveSequence
      (fun q => junctionPosition (((M.path i)[(M.path i).length - 1 - q]?).getD (0, 0)).1)
      (M.deathTower tY tX mY mX i a) (M.path i).length h₀ hL f) :
    IsSpanningMovie
      (fun q => junctionPosition (((M.path i)[(M.path i).length - 1 - q]?).getD (0, 0)).1)
      (M.deathTower tY tX mY mX i a) (M.path i).length h₀ hL f := by
  refine ⟨hf, fun g hg => ?_⟩
  obtain ⟨c, hc⟩ := exists_unit_of_isMoveSequence _ (fun p hp h h' x x' hx hx' => by
    obtain ⟨pre, post, _, _, _, _, _, _, e, e', hB, hpre, hfree, -⟩ :=
      M.exists_death_step tX mX i k ha hi hti hne hp
    exact exists_unit_of_isStageMove e e' hpre hfree hx hx') _ _ g f hg hf
  exact ⟨c, hc⟩

/-- **A composite of local moves along the movie of a birth is the map of the annulus**, over a
field. -/
theorem isBirthMovie_of_moves (ha : a ≤ mX i) (hmY : mY = Function.update mX i (mX i + 2))
    (htY : tY = tX)
    {hX : towerAfter u.length (M.colourTower tX mX) = v.length}
    {hY : towerAfter u.length (M.colourTower tY mY) = v.length}
    {f : towerObj k u.length (M.colourTower tX mX) hX ⟶
      towerObj k u.length (M.colourTower tY mY) hY}
    (hf : ∃ (h₀ : towerAfter u.length (M.birthTower tX tY mX mY i a 0) = v.length)
      (hL : towerAfter u.length (M.birthTower tX tY mX mY i a (M.path i).length) = v.length)
      (f' : towerObj k u.length _ h₀ ⟶ towerObj k u.length _ hL)
      (e₀ : towerObj k u.length (M.colourTower tX mX) hX = towerObj k u.length _ h₀)
      (eL : towerObj k u.length _ hL = towerObj k u.length (M.colourTower tY mY) hY),
      IsMoveSequence (fun q => junctionPosition (((M.path i)[q]?).getD (0, 0)).1)
          (M.birthTower tX tY mX mY i a) (M.path i).length h₀ hL f' ∧
        f = eqToHom e₀ ≫ f' ≫ eqToHom eL) :
    IsBirthMovie M tX tY mX mY i a hX hY f := by
  obtain ⟨h₀, hL, f', e₀, eL, hf', e⟩ := hf
  exact ⟨ha, htY, hmY, h₀, hL, f', e₀, eL, M.isSpanningMovie_birth i ha (by simp [hmY])
    (congrFun htY i) (fun c hc => ⟨congrFun htY c, by simp [hmY, hc]⟩) hf', e⟩

/-- **A composite of local moves along the movie of a death is the map of the annulus**, over a
field. -/
theorem isDeathMovie_of_moves (ha : a ≤ mX i) (hmY : mY = Function.update mX i (mX i + 2))
    (htY : tY = tX)
    {hY : towerAfter u.length (M.colourTower tY mY) = v.length}
    {hX : towerAfter u.length (M.colourTower tX mX) = v.length}
    {f : towerObj k u.length (M.colourTower tY mY) hY ⟶
      towerObj k u.length (M.colourTower tX mX) hX}
    (hf : ∃ (h₀ : towerAfter u.length (M.deathTower tY tX mY mX i a 0) = v.length)
      (hL : towerAfter u.length (M.deathTower tY tX mY mX i a (M.path i).length) = v.length)
      (f' : towerObj k u.length _ h₀ ⟶ towerObj k u.length _ hL)
      (e₀ : towerObj k u.length (M.colourTower tY mY) hY = towerObj k u.length _ h₀)
      (eL : towerObj k u.length _ hL = towerObj k u.length (M.colourTower tX mX) hX),
      IsMoveSequence
          (fun q => junctionPosition (((M.path i)[(M.path i).length - 1 - q]?).getD (0, 0)).1)
          (M.deathTower tY tX mY mX i a) (M.path i).length h₀ hL f' ∧
        f = eqToHom e₀ ≫ f' ≫ eqToHom eL) :
    IsDeathMovie M tY tX mY mX i a hY hX f := by
  obtain ⟨h₀, hL, f', e₀, eL, hf', e⟩ := hf
  exact ⟨ha, htY, hmY, h₀, hL, f', e₀, eL, M.isSpanningMovie_death i ha (by simp [hmY])
    (congrFun htY i) (fun c hc => ⟨congrFun htY c, by simp [hmY, hc]⟩) hf', e⟩

end TangleMarking

end FoamCat

end
