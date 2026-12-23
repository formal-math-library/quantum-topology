/-
A circle born anywhere in a word has a retraction.
-/
import Canon.Lemmas.FoamCategories.Kirby.RegionHoms
import Canon.Lemmas.FoamCategories.Kirby.Windows.FreeWindow
import Canon.Lemmas.FoamCategories.Kirby.Windows.PutCircles
import Canon.Lemmas.FoamCategories.Kirby.Windows.CircleBlock

/-!
# Births with retractions

A small circle put anywhere into the word of some stages is born by a map with a left inverse:
by delooping the empty stage is a summand of the stage of the circle in either of the two degrees,
as at a birth and as at a dotted birth, whose left inverse is the death, and this is kept by
stages below and above.  So nothing is asked about other circles or crossings of the word.  Where
the classes of maps are free, a map with a left inverse is not zero.

## Main results

* `FoamCat.exists_retraction_circleStage`: the circle alone.
* `FoamCat.exists_retraction_insert`: the circle in a word.
* `FoamCat.exists_retraction_circles`: no circle or one.
* `FoamCat.HasFreeHom.ne_zero_of_retraction`: free windows.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

/-- In a free window a map with a retraction is different from zero. -/
theorem HasFreeHom.ne_zero_of_retraction {k : Type} [Field k] {a b : ℕ}
    {X Y : (⟨a⟩ : TangleBicat k) ⟶ ⟨b⟩} (h : HasFreeHom (k := k) X Y) {f : X ⟶ Y} {r : Y ⟶ X}
    (hr : f ≫ r = 𝟙 X) : f ≠ 0 := fun e => by
  obtain ⟨D, -, hz⟩ := h
  rw [e, Limits.zero_comp] at hr
  refine one_ne_zero (hz 1 ?_)
  have : (D : X ⟶ Y) = 0 :=
    (Category.id_comp (X := X) (Y := Y) D).symm.trans ((congrArg (· ≫ (D : X ⟶ Y)) hr.symm).trans
      Limits.zero_comp)
  exact (congrArg ((1 : k) • ·) this).trans (smul_zero _)

/-- A retraction after an isomorphism and before another. -/
theorem exists_retraction_conj {C : Type*} [Category C] {X X' Y Y' : C} (i : X ≅ X') (j : Y ≅ Y')
    (h : ∃ (f : X' ⟶ Y') (r : Y' ⟶ X'), f ≫ r = 𝟙 X') :
    ∃ (f : X ⟶ Y) (r : Y ⟶ X), f ≫ r = 𝟙 X :=
  let ⟨f, r, hr⟩ := h
  ⟨i.hom ≫ f ≫ j.inv, j.hom ≫ r ≫ i.inv, by simp [reassoc_of% hr]⟩

variable {k : Type} [CommRing k] [Nontrivial k] {n m c : ℕ}

/-- **A circle alone is born with a retraction**, without dot (`e = 0`) or with one (`e = -2`),
when the retraction is the death. -/
theorem exists_retraction_circleStage {j b : ℕ} (hj : j ≤ b) {e : ℤ} (he : e = 0 ∨ e = -2)
    {h₀ : towerAfter b [((0 : ℤ), e, [])] = b}
    {h₁ : towerAfter b [((0 : ℤ), (-1 : ℤ), [PlanarPiece.cup j, PlanarPiece.cap j])] = b} :
    ∃ (f : towerArrow k b [((0 : ℤ), e, [])] h₀ ⟶
        towerArrow k b [((0 : ℤ), (-1 : ℤ), [PlanarPiece.cup j, PlanarPiece.cap j])] h₁)
      (r : towerArrow k b [((0 : ℤ), (-1 : ℤ), [PlanarPiece.cup j, PlanarPiece.cap j])] h₁ ⟶
        towerArrow k b [((0 : ℤ), e, [])] h₀), f ≫ r = 𝟙 _ := by
  have hu : HasSmoothing k b [] (TemperleyLiebB.Diagram.id b) 0 := HasSmoothing.nil b
  have hc := (CirclesIn.insert (n := b) (u := []) (v := []) (x := []) (j := j) .refl hj)
    |>.hasSmoothing (k := k) trivial hu
  simp only [List.nil_append, List.append_nil] at hc
  have key : ∀ {z : TowerStage} {hz : towerAfter b [z] = b} {l : ℕ}, z.hShift = 0 →
      HasSmoothing k b z.word (TemperleyLiebB.Diagram.id b) l →
      ∃ O : Smoothing (b + b), O.toDiagram = TemperleyLiebB.Diagram.id b ∧ O.loopCount = l ∧
        Nonempty (toHtpy.obj (castTop hz (towerComplex k b [z])).1 ≅
          toHtpy.obj (summandKom 0 (ShiftedDotted.of k O z.qShift)).1) := by
    intro z hz l hh hw
    have hw' : wordAfter b (stagesWord [z]) = b := (wordAfter_stagesWord b [z]).trans hz
    obtain ⟨F⟩ := nonempty_stagesIso (k := k) b [z] hz hw'
    have e : stagesWord [z] = z.word := by simp [stagesWord]
    obtain ⟨O, hO, hl, G⟩ := (e ▸ hw : HasSmoothing k b (stagesWord [z]) _ l).nonempty_shifted hw'
    obtain ⟨G⟩ := G (stagesHShift [z]) (stagesQShift [z])
    refine ⟨O, hO, hl, ⟨HomotopyCategory.isoOfHomotopyEquiv F ≪≫ G ≪≫ eqToIso ?_⟩⟩
    simp [stagesHShift, stagesQShift, hh]
  obtain ⟨O, hO, hl, ⟨F⟩⟩ := key (hz := h₀) rfl hu
  obtain ⟨B, hB, hBl, ⟨G⟩⟩ := key (hz := h₁) rfl hc
  have : IsEmpty O.Loop := Fintype.card_eq_zero_iff.1 hl
  obtain ⟨T, -, -⟩ := ShiftedDotted.exists_twoSummands_disks (R := k) (O := O) (O' := O) (B := B)
    (Smoothing.nonempty_iso rfl rfl).some
    (fun q => congrFun (pair_eq_of_toDiagram_eq (hB.trans hO.symm)) q)
    (Fintype.equivFinOfCardEq hBl).symm (m := -2) (m' := -1) (m'' := 0) rfl rfl
  obtain ⟨i, p, hip⟩ : ∃ (i : ShiftedDotted.of k O e ⟶ ShiftedDotted.of k B (-1))
      (p : ShiftedDotted.of k B (-1) ⟶ ShiftedDotted.of k O e), i ≫ p = 𝟙 _ := by
    rcases he with rfl | rfl
    exacts [⟨T.inr, T.snd, T.inr_snd⟩, ⟨T.inl, T.fst, T.inl_fst⟩]
  refine exists_retraction_conj (tangleKomIso F) (tangleKomIso G)
    ⟨toHtpy.map (oneSummandHom 0 i), toHtpy.map (oneSummandHom 0 p), ?_⟩
  refine (toHtpy.map_comp _ _).symm.trans ((congrArg toHtpy.map ?_).trans (toHtpy.map_id _))
  refine HomologicalComplex.hom_ext _ _ fun l => ?_
  funext x z
  obtain rfl : x = z := Subsingleton.elim (α := PLift (l = (0 : ℤ))) _ _
  refine (Fintype.sum_subsingleton (fun _ : PLift (l = (0 : ℤ)) => i ≫ p) x).trans ?_
  rw [hip]
  exact (Mat_.id_apply_self ((oneSummand (ComplexShape.up ℤ) 0 _).X l) x).symm

/-- **A circle put into a word is born with a retraction**, whatever the word, in either degree. -/
theorem exists_retraction_insert {S S' : List TowerStage} {v x : List PlanarPiece} {j : ℕ}
    (hS : IsotopyMove n (stagesWord S) (v ++ x))
    (hS' : IsotopyMove n (stagesWord S') (v ++ [PlanarPiece.cup j, PlanarPiece.cap j] ++ x))
    (hj : j ≤ wordAfter n v) (hb : towerAfter n S = c) (hb' : towerAfter n S' = c)
    (hh : 2 * stagesHShift S + wordCrossings (stagesWord S) =
      2 * stagesHShift S' + wordCrossings (stagesWord S'))
    {δ : ℤ} (hδ : δ = 1 ∨ δ = -1)
    (hq : stagesQShift S - stagesQShift S' - (stagesHShift S - stagesHShift S') = δ) :
    ∃ (f : towerArrow k n S hb ⟶ towerArrow k n S' hb')
      (r : towerArrow k n S' hb' ⟶ towerArrow k n S hb), f ≫ r = 𝟙 _ := by
  obtain ⟨d, hd, e⟩ := hS.exists_isShiftEquiv (k := k)
  obtain ⟨d', hd', e'⟩ := hS'.exists_isShiftEquiv (k := k)
  have hc : wordAfter n (v ++ x) = c := by
    obtain ⟨h, -⟩ := e
    rw [← hb, ← wordAfter_stagesWord, h]
  have hcr : (wordCrossings (v ++ [PlanarPiece.cup j, PlanarPiece.cap j] ++ x) : ℤ) =
      wordCrossings (v ++ x) := by simp [PlanarPiece.crossings]
  have hv : towerAfter n [(stagesHShift S + d, stagesQShift S + d - (δ - 1), v)] = wordAfter n v :=
    rfl
  have h₀ : towerAfter (wordAfter n v) [((0 : ℤ), δ - 1, [])] = wordAfter n v := rfl
  have h₁ : towerAfter (wordAfter n v)
      [((0 : ℤ), (-1 : ℤ), [PlanarPiece.cup j, PlanarPiece.cap j])] = wordAfter n v :=
    wordAfter_circle
  have hx : towerAfter (wordAfter n v) [((0 : ℤ), (0 : ℤ), x)] = c := by
    rw [← hc, wordAfter_append]
    rfl
  obtain ⟨F⟩ := nonempty_iso_stages (k := k) (S := S)
    (S' := [(stagesHShift S + d, stagesQShift S + d - (δ - 1), v)] ++
      ([((0 : ℤ), δ - 1, [])] ++ [((0 : ℤ), (0 : ℤ), x)]))
    (by simpa [stagesWord, TowerStage.word] using hS) hb
    (towerAfter_window hv (towerAfter_window h₀ hx))
    (by simp [stagesHShift, stagesWord, TowerStage.word, TowerStage.hShift] at hd ⊢; omega)
    (by simp [stagesHShift, stagesQShift, TowerStage.hShift, TowerStage.qShift] at hd ⊢)
  obtain ⟨G⟩ := nonempty_iso_stages (k := k) (S := S')
    (S' := [(stagesHShift S + d, stagesQShift S + d - (δ - 1), v)] ++
      ([((0 : ℤ), (-1 : ℤ), [PlanarPiece.cup j, PlanarPiece.cap j])] ++ [((0 : ℤ), (0 : ℤ), x)]))
    (by simpa [stagesWord, TowerStage.word] using hS') hb'
    (towerAfter_window hv (towerAfter_window h₁ hx))
    (by
      simp [stagesHShift, stagesWord, TowerStage.word, TowerStage.hShift,
        PlanarPiece.crossings] at hd hd' hh hq hcr ⊢
      omega)
    (by
      simp [stagesHShift, stagesQShift, TowerStage.hShift, TowerStage.qShift,
        PlanarPiece.crossings] at hd hd' hh hq hcr ⊢
      omega)
  obtain ⟨f, r, hr⟩ := exists_retraction_circleStage (k := k) hj
    (show δ - 1 = 0 ∨ δ - 1 = -2 by omega) (h₀ := h₀) (h₁ := h₁)
  refine exists_retraction_conj
    (tangleKomIso F ≪≫ joinIso _ _ hv (towerAfter_window h₀ hx) _ ≪≫
      whiskerLeftIso _ (joinIso _ _ h₀ hx _))
    (tangleKomIso G ≪≫ joinIso _ _ hv (towerAfter_window h₁ hx) _ ≪≫
      whiskerLeftIso _ (joinIso _ _ h₁ hx _))
    ⟨_ ◁ (f ▷ _), _ ◁ (r ▷ _), ?_⟩
  rw [← whiskerLeft_comp, ← comp_whiskerRight, hr, id_whiskerRight, whiskerLeft_id]

/-- **No circle or one**: stages whose words differ by `d` circles, with the shifts of `d`
births, or of `d` deaths the other way, are joined by a map with a retraction. -/
theorem exists_retraction_circles {S S' : List TowerStage} {U U' C : List PlanarPiece} {d : ℕ}
    (hd : d ≤ 1) (hU : CirclesIn n U U' d) (hS : IsotopyMove n (stagesWord S) (U ++ C))
    (hS' : IsotopyMove n (stagesWord S') (U' ++ C)) (hb : towerAfter n S = c)
    (hb' : towerAfter n S' = c)
    (hh : 2 * stagesHShift S + wordCrossings (stagesWord S) =
      2 * stagesHShift S' + wordCrossings (stagesWord S'))
    (hq : stagesQShift S - stagesQShift S' - (stagesHShift S - stagesHShift S') = d ∨
      stagesQShift S - stagesQShift S' - (stagesHShift S - stagesHShift S') = -(d : ℤ)) :
    ∃ (f : towerArrow k n S hb ⟶ towerArrow k n S' hb')
      (r : towerArrow k n S' hb' ⟶ towerArrow k n S hb), f ≫ r = 𝟙 _ := by
  cases hU with
  | refl =>
    obtain ⟨F⟩ := nonempty_iso_stages (k := k) (hS.trans hS'.symm) hb hb' hh
      (by push_cast at hq; omega)
    exact ⟨F.hom, F.inv, F.hom_inv_id⟩
  | @insert v x j l h hj =>
    obtain rfl : l = 0 := by omega
    obtain rfl : U = v ++ x := by
      generalize v ++ x = w at h
      cases h
      rfl
    exact exists_retraction_insert (x := x ++ C) (by simpa using hS) (by simpa using hS') hj hb
      hb' hh (δ := stagesQShift S - stagesQShift S' - (stagesHShift S - stagesHShift S'))
      (by simpa using hq) rfl

end FoamCat

end
