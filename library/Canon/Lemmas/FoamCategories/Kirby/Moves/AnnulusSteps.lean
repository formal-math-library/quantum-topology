/-
The steps of the movie of an annulus.
-/
import Canon.Lemmas.FoamCategories.Kirby.Moves.DirectedWindows
import Canon.Lemmas.FoamCategories.Kirby.Normalisation.Writhe

/-!
# The steps that stretch a circle

The movie of an annulus between two parallels begins with a small circle at the marked point,
stretches it along the component and ends with a gap between two turnbacks.  Each step changes
three consecutive stages, whose complexes are homotopy equivalent.

## Main results

* `FoamCat.exists_annulus_step`: every step of the movie.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

variable {r : ℕ} {a : ℕ}

section Marking

variable {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) (t : Fin r → ℤ)
  (m : Fin r → ℕ) (i : Fin r)

/-- The towers of the movie, with the marked junction. -/
theorem movieTower_eq (δ : ℤ) (p : ℕ) : M.movieTower t m i a δ p =
    (M.turnbackTower t m i ((M.path i).take p) a δ).modify (2 * (M.point i).1)
      fun x => withWord x (markedWord M m i a p x.2.2) := by
  rcases eq_or_ne p 0 with rfl | h₀
  · simp only [markedWord, if_true]
    rw [movieTower_zero, List.take_zero, turnbackTower_nil_shift]
  rcases le_or_gt (M.path i).length p with hp | hp
  · simp only [markedWord, if_neg h₀, if_pos hp]
    rw [movieTower_last M hp, List.take_of_length_le hp, turnbackTower_path_shift]
  · simp only [markedWord, if_neg h₀, if_neg (Nat.not_le.2 hp)]
    exact (movieTower_of_lt M h₀ hp).trans (List.modify_id _ _).symm

/-- A window of the movie: three stages around a layer, with the marked junction. -/
theorem movieTower_window (δ : ℤ) {q j : ℕ}
    (hq : 0 < q ∧ q < (M.path i).length ∨ (M.point i).1 = j ∨ (M.point i).1 = j + 1)
    {pre post : List TowerStage} {x z : TowerStage} {y : TowerStage} (hpre : pre.length = 2 * j)
    (h : M.turnbackTower t m i ((M.path i).take q) a δ = pre ++ x :: y :: z :: post)
    (hx : x.word = reachedRow M m i a q j) (hz : z.word = reachedRow M m i a q (j + 1)) :
    M.movieTower t m i a δ q = pre ++ withWord x (annulusRow M m i a q j) :: y ::
      withWord z (annulusRow M m i a q (j + 1)) :: post := by
  rw [movieTower_eq, h]
  have hx' : withWord x (reachedRow M m i a q j) = x := by rw [← hx]
  have hz' : withWord z (reachedRow M m i a q (j + 1)) = z := by rw [← hz]
  rcases hq with ⟨h₀, h₁⟩ | h₁ | h₁
  · have e : ∀ w, markedWord M m i a q w = w := fun w => by
      rw [markedWord, if_neg (by omega), if_neg (by omega)]
    simp only [e, annulusRow, ite_self, hx', hz']
    exact List.modify_id _ _
  · refine (modify_cut _ (hpre.trans (congrArg _ h₁.symm)) _ x).trans ?_
    simp only [annulusRow, h₁, if_pos, if_neg (Nat.succ_ne_self j), hz', ← hx]
  · have e := modify_cut (fun x => withWord x (markedWord M m i a q x.2.2)) (L₁ := pre ++ [x, y])
      (n := 2 * (M.point i).1) (by simp [hpre, h₁, Nat.mul_succ]) post z
    simp only [List.append_assoc, List.cons_append, List.nil_append] at e
    rw [e]
    simp only [annulusRow, h₁, if_pos, if_neg (Nat.succ_ne_self j).symm, hx', ← hz]

/-- The three stages that one step of the movie changes, in any normalisation. -/
theorem exists_annulus_stages (ha : a ≤ m i) {p : ℕ} (hp : p < (M.path i).length) (δ : ℤ)
    (ν : Option (ℤ → ℤ × ℤ)) {j : ℕ} (hj : j = ((M.path i)[p]).1) {l : TangleLayer r}
    (hl : T.layers[j]? = some l) :
    ∃ (pre post : List TowerStage) (x y z x' y' z' : TowerStage)
      (_ : M.movieTower t m i a δ p ν = pre ++ x :: y :: z :: post)
      (_ : M.movieTower t m i a δ (p + 1) ν = pre ++ x' :: y' :: z' :: post)
      (_ : towerAfter (towerAfter u.length pre) [x', y', z'] =
        towerAfter (towerAfter u.length pre) [x, y, z]),
      (pre.length = 2 * j ∧ post.length + 2 * (j + 1) = 2 * T.layers.length ∧
        towerAfter u.length pre =
          (belowMultiplicities u T.layers (cableBase m) (M.reachedMultiplicity m i p) j).sum) ∧
      AreIsotopic (towerAfter u.length pre) [x, y, z] [x', y', z'] ∧
      (x.word = annulusRow M m i a p j ∧
        y.word = (layerStage (M.reachedMultiplicity m i p) l j).word ∧
        z.word = annulusRow M m i a p (j + 1)) ∧
      (x'.word = annulusRow M m i a (p + 1) j ∧
        y'.word = (layerStage (M.reachedMultiplicity m i (p + 1)) l j).word ∧
        z'.word = annulusRow M m i a (p + 1) (j + 1)) ∧
      z.hShift + y.hShift + x.hShift + (wordCrossings (x.word ++ y.word ++ z.word) / 2 : ℕ) =
        z'.hShift + y'.hShift + x'.hShift +
          (wordCrossings (x'.word ++ y'.word ++ z'.word) / 2 : ℕ) ∧
      z.qShift + y.qShift + x.qShift + (wordCrossings (x.word ++ y.word ++ z.word) / 2 : ℕ) =
        z'.qShift + y'.qShift + x'.qShift +
          (wordCrossings (x'.word ++ y'.word ++ z'.word) / 2 : ℕ) := by
  obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  set μ := M.reachedMultiplicity m i p with hμd
  set μ' := M.reachedMultiplicity m i (p + 1) with hμd'
  set base := cableBase m
  set Q := M.levelShift fun c => -t c + if c = i then δ else 0
  have hμ : ∀ c t, c ≠ j → μ (c, t) = μ' (c, t) := fun c t hc => by
    simp only [μ, μ', TangleMarking.reachedMultiplicity,
      TangleMarking.mem_take_succ_iff hp (s := (c, t)) (hj ▸ hc)]
  obtain ⟨pre, post, hpre, h, h'⟩ := levelTower_surgery (u := u) (base := base) (μ := μ)
    (μ' := μ') (a := a) (q := Q) (q' := Q) hjl hμ fun _ _ _ => rfl
  have hpre' : pre = (List.range j).flatMap (levelStages u T.layers base μ a Q) := by
    have e : levelTower u T.layers base μ a Q =
        (List.range (T.layers.length + 1)).flatMap (levelStages u T.layers base μ a Q) := rfl
    rw [h, range_eq_append_pair hjl, List.flatMap_append, List.append_assoc] at e
    exact (List.append_inj e (by
      rw [hpre, length_flatMap_levelStages _ _ _ _ hjl.le])).1
  have hn : towerAfter u.length pre = (belowMultiplicities u T.layers base μ j).sum := by
    rw [hpre']
    exact towerAfter_levels T.isPath (M.isGrown_reached m i p) (i := i) ha rfl hjl.le
  have hpost : post.length + 2 * (j + 1) = 2 * T.layers.length := by
    have e := (congrArg List.length h).symm.trans length_levelTower
    simp only [List.length_append, List.length_cons, List.length_nil] at e
    omega
  have hpt := (M.path_layer i hp).2
  have h2 := M.one_lt_length_path i
  have hw := movieTower_window M t m i δ (q := p) (j := j)
    (x := junctionStage u T.layers base μ a Q j) (y := layerStage μ T.layers[j] j)
    (z := junctionStage u T.layers base μ a Q (j + 1)) (post := post) (by omega) hpre
    ((M.turnbackTower_eq ..).trans (h.trans (by simp))) rfl rfl
  have hw' := movieTower_window M t m i δ (q := p + 1) (j := j)
    (x := junctionStage u T.layers base μ' a Q j) (y := layerStage μ' T.layers[j] j)
    (z := junctionStage u T.layers base μ' a Q (j + 1)) (post := post) (by omega) hpre
    ((M.turnbackTower_eq ..).trans (h'.trans (by simp))) rfl rfl
  have hc : ∀ q j', wordCrossings (annulusRow M m i a q j') = 0 := fun q j' => by
    unfold annulusRow markedWord
    split_ifs
    exacts [rfl, rfl, wordCrossings_junctionWord _ _ _, wordCrossings_junctionWord _ _ _]
  obtain ⟨sh, sq⟩ := shift_levelBlock u T.layers base μ a Q T.layers[j] j
  obtain ⟨sh', sq'⟩ := shift_levelBlock u T.layers base μ' a Q T.layers[j] j
  have e : ∀ q (y : TowerStage),
      wordCrossings (annulusRow M m i a q j ++ y.word ++ annulusRow M m i a q (j + 1)) =
        wordCrossings y.word := fun q y => by simp [hc]
  have e' : ∀ (ν : ℕ × ℕ → ℕ) (y : TowerStage),
      wordCrossings ((junctionStage u T.layers base ν a Q j).word ++ y.word ++
        (junctionStage u T.layers base ν a Q (j + 1)).word) = wordCrossings y.word := fun ν y => by
    rw [wordCrossings_append, wordCrossings_append,
      show wordCrossings (junctionStage u T.layers base ν a Q j).word = 0 from
        wordCrossings_junctionWord _ _ _,
      show wordCrossings (junctionStage u T.layers base ν a Q (j + 1)).word = 0 from
        wordCrossings_junctionWord _ _ _, Nat.zero_add, Nat.add_zero]
  rw [e'] at sh sq sh' sq'
  have hh := (congrArg (fun c : ℕ => _ + ((c / 2 : ℕ) : ℤ)) (e p _)).trans ((sh.trans
    sh'.symm).trans (congrArg (fun c : ℕ => _ + ((c / 2 : ℕ) : ℤ)) (e (p + 1) _)).symm)
  have hq := (congrArg (fun c : ℕ => _ + ((c / 2 : ℕ) : ℤ)) (e p _)).trans ((sq.trans
    sq'.symm).trans (congrArg (fun c : ℕ => _ + ((c / 2 : ℕ) : ℤ)) (e (p + 1) _)).symm)
  have H := fun p => (M.isHeadShift_movieTower none ν t (m := m) rfl i a δ p).2
  have H₁ := H p
  have H₂ := H (p + 1)
  rw [hw] at H₁
  rw [hw'] at H₂
  have haft : ∀ (n : ℕ) (x y z : TowerStage),
      towerAfter n [x, y, z] = wordAfter n (x.word ++ y.word ++ z.word) := fun n _ _ _ => by
    rw [wordAfter_append, wordAfter_append]; rfl
  let w (q : ℕ) := annulusRow M m i a q j ++
    (layerStage (M.reachedMultiplicity m i q) T.layers[j] j).word ++ annulusRow M m i a q (j + 1)
  have hB : ∀ {n : ℕ}, n = (belowMultiplicities u T.layers base μ j).sum →
      ∀ {x y z x' y' z' : TowerStage}, x.word ++ y.word ++ z.word = w p →
        x'.word ++ y'.word ++ z'.word = w (p + 1) →
          towerAfter n [x', y', z'] = towerAfter n [x, y, z] := by
    rintro _ rfl x y z x' y' z' hx hx'
    rw [haft, haft, hx, hx']
    exact (wordMove_window M m i ha hp hj hl).wordAfter_eq
  have hi : ∀ {n : ℕ}, n = (belowMultiplicities u T.layers base μ j).sum →
      ∀ {x y z x' y' z' : TowerStage}, x.word ++ y.word ++ z.word = w p →
        x'.word ++ y'.word ++ z'.word = w (p + 1) → AreIsotopic n [x, y, z] [x', y', z'] := by
    rintro _ rfl x y z x' y' z' hx hx'
    obtain ⟨e, e₁, D, D', he, hD, hD', hDD'⟩ := exists_regularIsotopic_window M m i ha hp hj hl
    exact ⟨r, e, e₁, D, D', he, hD.trans (hx.symm.trans (by simp)),
      hD'.trans (hx'.symm.trans (by simp)), hDD'⟩
  rcases pre with _ | ⟨s, pre⟩
  · have add : ∀ {b c d b' c' d' h : ℤ}, b + c + d = b' + c' + d' →
        b + (c + h) + d = b' + (c' + h) + d' := by omega
    exact ⟨[], post, _, _, _, _, _, _, H₁, H₂, hB hn rfl rfl, ⟨hpre, hpost, hn⟩, hi hn rfl rfl,
      ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, add hh, add hq⟩
  · have hn' := fun h q => (towerAfter_addShift _ h q s pre).trans hn
    exact ⟨_ :: pre, post, _, _, _, _, _, _, H₁, H₂, hB (hn' _ _) rfl rfl, ⟨hpre, hpost, hn' _ _⟩,
      hi (hn' _ _) rfl rfl, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, hh, hq⟩

/-- **Every step of the movie**: three stages change, and their complexes are homotopy
equivalent. -/
theorem exists_annulus_step (k : Type) [CommRing k] (ha : a ≤ m i) {p : ℕ}
    (hp : p < (M.path i).length) (δ : ℤ) :
    ∃ (pre post : List TowerStage) (x y z x' y' z' : TowerStage)
      (_ : M.movieTower t m i a δ p = pre ++ x :: y :: z :: post)
      (_ : M.movieTower t m i a δ (p + 1) = pre ++ x' :: y' :: z' :: post)
      (hB : towerAfter (towerAfter u.length pre) [x', y', z'] =
        towerAfter (towerAfter u.length pre) [x, y, z]),
      pre.length = 2 * ((M.path i)[p]).1 ∧
      AreIsotopic (towerAfter u.length pre) [x, y, z] [x', y', z'] ∧
      Nonempty (HomotopyEquiv (towerComplex k (towerAfter u.length pre) [x, y, z]).1
        (castTop hB (towerComplex k (towerAfter u.length pre) [x', y', z'])).1) := by
  have hl := List.getElem?_eq_getElem (M.path_layer i hp).1
  obtain ⟨pre, post, x, y, z, x', y', z', hw, hw', hB, ⟨hpre, -, hn⟩, hi, hx, hx', hh, hq⟩ :=
    exists_annulus_stages M t m i ha hp δ none rfl hl
  have hm := wordMove_window M m i ha hp rfl hl
  rw [← hn, ← hx.1, ← hx.2.1, ← hx.2.2, ← hx'.1, ← hx'.2.1, ← hx'.2.2] at hm
  obtain ⟨E⟩ := nonempty_iso_block (k := k) hm rfl hB (by
    rw [wordAfter_append, wordAfter_append]; rfl) hh hq
  exact ⟨pre, post, x, y, z, x', y', z', hw, hw', hB, hpre, hi,
    ⟨HomotopyCategory.homotopyEquivOfIso E⟩⟩

end Marking

end FoamCat

end
