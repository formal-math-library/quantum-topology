/-
The maps of annuli born and dying exist.
-/
import Canon.Lemmas.FoamCategories.Kirby.AssociatorUnique
import Canon.Lemmas.FoamCategories.Kirby.LocalMoveClasses
import Canon.Lemmas.FoamCategories.Kirby.TowerSteps

/-!
# Maps of annuli

At every step of the movie of an annulus the classes of maps of the three stages are free on one,
so one local move spans the others, and the composite of these moves is a map of the annulus.

## Main results

* `FoamCat.exists_isSpanningMovie`: spanning local moves compose to a spanning movie.
* `FoamCat.TangleMarking.exists_isBirthMovie`, `FoamCat.TangleMarking.exists_isDeathMovie`:
  the maps of annuli born and dying.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k]

/-- There is one natural rebracketing by isotopies. -/
theorem StackRebracketing.eq_of_isPlanar [Nontrivial k] {α β : StackRebracketing k}
    (hn : α.IsNatural) (hp : α.IsPlanar) (hn' : β.IsNatural) (hp' : β.IsPlanar) : α = β := by
  funext a b c d P Q R
  exact (eq_stackComplexAssocIso_symm hn hp P Q R).trans
    (eq_stackComplexAssocIso_symm hn' hp' P Q R).symm

/-- A scalar in the middle of a composite. -/
theorem comp_smul_comp {C : Type*} [Category C] [Preadditive C] [Linear k C] {X Y Z W : C}
    (i : X ⟶ Y) (j : Z ⟶ W) {t t' : Y ⟶ Z} {s : k} (h : t = s • t') :
    i ≫ t ≫ j = s • (i ≫ t' ≫ j) := by
  rw [h, Linear.smul_comp, Linear.comp_smul]

/-- **A free class of maps of three stages gives a local move that spans the others.** -/
theorem exists_spanning_isStageMove [Nontrivial k] {n b pos : ℕ}
    {S S' pre post : List TowerStage} {x y z x' y' z' : TowerStage}
    (eS : S = pre ++ x :: y :: z :: post) (eS' : S' = pre ++ x' :: y' :: z' :: post)
    (hpre : pre.length = pos) (hS : towerAfter n S = b) (hS' : towerAfter n S' = b)
    {hB : towerAfter (towerAfter n pre) [x', y', z'] = towerAfter (towerAfter n pre) [x, y, z]}
    (hfree : HasFreeHom (towerComplex k (towerAfter n pre) [x, y, z])
      (castTop hB (towerComplex k (towerAfter n pre) [x', y', z']))) :
    ∃ f, IsStageMove pos S S' hS hS' (k := k) f ∧
      ∀ f', IsStageMove pos S S' hS hS' f' → ∃ c : k, f' = c • f := by
  obtain ⟨D, hspan, hinj⟩ := hfree
  obtain ⟨g, rfl⟩ := toHtpy.map_surjective D
  have hg : IsEmpty (Homotopy g 0) := ⟨fun H => one_ne_zero (α := k) (hinj 1
    (by rw [one_smul]; exact (HomotopyCategory.eq_of_homotopy _ _ H).trans (toHtpy.map_zero _ _)))⟩
  obtain ⟨α, hα, hα'⟩ := exists_rebracketing (k := k)
  subst eS eS'
  have h : towerAfter (towerAfter n pre) (x' :: y' :: z' :: post) =
      towerAfter (towerAfter n pre) (x :: y :: z :: post) := by
    rw [show x' :: y' :: z' :: post = [x', y', z'] ++ post from rfl, towerAfter_append, hB,
      ← towerAfter_append]
    rfl
  refine ⟨_, ⟨pre, post, x, y, z, x', y', z', rfl, rfl, hB, h, hS'.trans hS.symm, α, g, hpre,
    hα, hα', hg, rfl⟩, ?_⟩
  rintro f' ⟨p₁, q₁, x₁, y₁, z₁, x₁', y₁', z₁', e₁, e₁', k₀, k₁, k₁', β, g', hp₁, hn, hp, -, rfl⟩
  obtain ⟨rfl, u₁⟩ := List.append_inj e₁ (hpre.trans hp₁.symm)
  obtain ⟨-, v₁⟩ := List.append_inj e₁' rfl
  simp only [List.cons.injEq] at u₁ v₁
  obtain ⟨rfl, rfl, rfl, rfl⟩ := u₁
  obtain ⟨rfl, rfl, rfl, -⟩ := v₁
  obtain rfl := StackRebracketing.eq_of_isPlanar hn hp hα hα'
  obtain ⟨c, hc⟩ := hspan (toHtpy.map g')
  refine ⟨c, ?_⟩
  have hc' : toHtpy.map g' = c • toHtpy.map g := hc
  exact comp_smul_comp _ _ (β.map_extend pre post hB k₁ k₁' (e₁ ▸ hS) (e₁' ▸ hS') hc')

/-- **Spanning local moves compose** to a spanning movie. -/
theorem exists_isSpanningMovie {n b : ℕ} {pos : ℕ → ℕ} {S : ℕ → List TowerStage} :
    ∀ (t : ℕ), (∀ p ≤ t, towerAfter n (S p) = b) →
      (∀ p < t, ∀ (h : towerAfter n (S p) = b) (h' : towerAfter n (S (p + 1)) = b),
        ∃ g, IsStageMove (k := k) (pos p) (S p) (S (p + 1)) h h' g ∧
          ∀ g', IsStageMove (pos p) (S p) (S (p + 1)) h h' g' → ∃ c : k, g' = c • g) →
      ∀ (h₀ : towerAfter n (S 0) = b) (h : towerAfter n (S t) = b),
        ∃ f, IsSpanningMovie (k := k) pos S t h₀ h f
  | 0, _, _, h₀, _ => ⟨𝟙 (towerObj k n (S 0) h₀), rfl, fun g hg =>
      ⟨1, hg.trans (one_smul k (𝟙 (towerObj k n (S 0) h₀))).symm⟩⟩
  | t + 1, hS, hstep, h₀, h' => by
    obtain ⟨f₁, hf₁, hspan₁⟩ := exists_isSpanningMovie t (fun p hp => hS p (hp.trans t.le_succ))
      (fun p hp => hstep p (hp.trans t.lt_succ_self)) h₀ (hS t t.le_succ)
    obtain ⟨g, hg, hspan⟩ := hstep t t.lt_succ_self (hS t t.le_succ) h'
    refine ⟨f₁ ≫ g, ⟨hS t t.le_succ, f₁, g, hf₁, hg, rfl⟩, ?_⟩
    rintro _ ⟨h, f₁', g', hf₁', hg', rfl⟩
    obtain ⟨c, rfl⟩ := hspan₁ f₁' hf₁'
    obtain ⟨d, rfl⟩ := hspan g' hg'
    exact ⟨c * d, by rw [Linear.smul_comp, Linear.comp_smul, smul_smul]⟩

namespace TangleMarking

variable [Nontrivial k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)
  {tX tY : Fin r → ℤ} {mX mY : Fin r → ℕ} (i : Fin r) {a : ℕ}

/-- **The map of an annulus that is born exists.** -/
theorem exists_isBirthMovie (ha : a ≤ mX i) (hi : mY i = mX i + 2) (hti : tY i = tX i)
    (hne : ∀ c, c ≠ i → tY c = tX c ∧ mY c = mX c)
    (hX : towerAfter u.length (M.colourTower tX mX) = v.length)
    (hY : towerAfter u.length (M.colourTower tY mY) = v.length) :
    ∃ f, IsBirthMovie (k := k) M tX tY mX mY i a hX hY f := by
  have hS : ∀ p, towerAfter u.length (M.birthTower tX tY mX mY i a p) = v.length :=
    M.towerAfter_birthTower tX tY mX mY i a
  obtain ⟨f', hf'⟩ := exists_isSpanningMovie (k := k)
    (pos := fun q => 2 * (((M.path i)[q]?).getD (0, 0)).1) (S := M.birthTower tX tY mX mY i a)
    (M.path i).length (fun p _ => hS p) (fun p hp h h' => by
      obtain ⟨pre, post, x, y, z, x', y', z', e, e', hB, hpre, hfree, -⟩ :=
        M.exists_birth_step tX mX i k ha hi hti hne hp
      exact exists_spanning_isStageMove e e' hpre h h' hfree) (hS 0) (hS _)
  have e₀ : towerObj k u.length (M.colourTower tX mX) hX =
      towerObj k u.length (M.birthTower tX tY mX mY i a 0) (hS 0) :=
    towerObj_congr (by simp [birthTower]) _ _
  have eL : towerObj k u.length (M.birthTower tX tY mX mY i a (M.path i).length) (hS _) =
      towerObj k u.length (M.colourTower tY mY) hY :=
    towerObj_congr (by
      have := M.one_lt_length_path i
      rw [birthTower, if_neg (by omega), if_pos le_rfl]) _ _
  refine ⟨_, ha, funext fun c => ?_, funext fun c => ?_, hS 0, hS _, f', e₀, eL, hf', rfl⟩ <;>
    rcases eq_or_ne c i with rfl | hc <;> simp [*]

/-- **The map of an annulus that dies exists.** -/
theorem exists_isDeathMovie (ha : a ≤ mX i) (hi : mY i = mX i + 2) (hti : tY i = tX i)
    (hne : ∀ c, c ≠ i → tY c = tX c ∧ mY c = mX c)
    (hY : towerAfter u.length (M.colourTower tY mY) = v.length)
    (hX : towerAfter u.length (M.colourTower tX mX) = v.length) :
    ∃ f, IsDeathMovie (k := k) M tY tX mY mX i a hY hX f := by
  have hS : ∀ p, towerAfter u.length (M.deathTower tY tX mY mX i a p) = v.length :=
    M.towerAfter_deathTower tY tX mY mX i a
  obtain ⟨f', hf'⟩ := exists_isSpanningMovie (k := k)
    (pos := fun q => 2 * (((M.path i)[(M.path i).length - 1 - q]?).getD (0, 0)).1)
    (S := M.deathTower tY tX mY mX i a)
    (M.path i).length (fun p _ => hS p) (fun p hp h h' => by
      obtain ⟨pre, post, x, y, z, x', y', z', e, e', hB, hpre, hfree, -⟩ :=
        M.exists_death_step tX mX i k ha hi hti hne hp
      exact exists_spanning_isStageMove e e' hpre h h' hfree) (hS 0) (hS _)
  have e₀ : towerObj k u.length (M.colourTower tY mY) hY =
      towerObj k u.length (M.deathTower tY tX mY mX i a 0) (hS 0) :=
    towerObj_congr (by simp [deathTower]) _ _
  have eL : towerObj k u.length (M.deathTower tY tX mY mX i a (M.path i).length) (hS _) =
      towerObj k u.length (M.colourTower tX mX) hX :=
    towerObj_congr (by
      have := M.one_lt_length_path i
      rw [deathTower, if_neg (by omega), if_pos le_rfl]) _ _
  refine ⟨_, ha, funext fun c => ?_, funext fun c => ?_, hS 0, hS _, f', e₀, eL, hf', rfl⟩ <;>
    rcases eq_or_ne c i with rfl | hc <;> simp [*]

end TangleMarking

end FoamCat

end
