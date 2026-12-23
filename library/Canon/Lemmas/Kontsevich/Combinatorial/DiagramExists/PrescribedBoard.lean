/-
A framed link as the link of a closed tangle whose blackboard numbers are the framings.
-/
import Canon.Knot.IntFramed
import Canon.Lemmas.Kontsevich.Combinatorial.LinkBox
import Canon.Lemmas.Kontsevich.Combinatorial.WordIsotopy
import Canon.Lemmas.Tangle.CircleNumbering
import Canon.Lemmas.Tangle.MarkSum
import Canon.Lemmas.Tangle.MorseFamily
import Canon.Lemmas.Tangle.MorseWordPieces
import Canon.Lemmas.Tangle.Ribbon.WordClassBlackboard
import Canon.Lemmas.Tangle.WordStack

/-!
# A diagram with prescribed blackboard framing

Every framed link is isotopic to the link of a closed tangle whose diagram has a word and whose
blackboard numbers are the framings: curls are read into the word of a diagram of the link, the
word is drawn again without marks, and the components are numbered as those of the link.

* `Kontsevich.exists_isMorseWord_boardNumber_eq`: the closed tangle of a framed link.
-/

open Set Autonomous.WordCat TangleB
open scoped Manifold

namespace Kontsevich

/-- Closed tangles that read, one with marks and one without, one word have the same number of
components. -/
theorem card_eq_of_isWordIn_of_isMorseWord {c c' : ℕ} {S : TangleB 0 c} {M : List (Mark 0 c)}
    {W : List (Slab RibbonCat.sig)} {w : List (Slab RibbonCat.sig)} (hS : S.IsMorseWord w)
    (hM : M.Nodup) (hW : S.IsWordIn 0 S.width 0 S.height M W) {T : FramedTangleB 0 c'}
    (hT : T.IsBlackboard) (hv : T.toTangleB.HasVerticalEnds) (hTW : T.toTangleB.IsMorseWord W) :
    c = c' := by
  have hi : S.IsProjImmersed := fun j hj => hS.proj_ne_zero hj
  obtain ⟨harc, hcircle⟩ := (isProjImmersed_iff _).1 hi
  let F := FramedTangleB.markFrame S harc hcircle M (ρ := 1 / 4) (by norm_num) (by norm_num)
    fun m _ i => i.elim0
  have hF : F.toTangleB = S := FramedTangleB.markFrame_toTangle _ _ _ _ _ _ _
  have hsl : ∀ j, F.selfLinking j = boardNumber S (Sum.inr j) + markSum M (Sum.inr j) := by
    intro j
    rw [FramedTangleB.selfLinking_markFrame, boardNumber_of_isProjImmersed hi]
    rfl
  have hp : IsPath F.botWord W F.topWord := by
    rw [hF]
    exact hW.isPath S.height_pos.le le_rfl le_rfl hS.isLevelWord_botWord hS.isLevelWord_topWord
  have hcl : (FramedHom.stacking.wordClass W hp).IsClassOf F :=
    FramedHom.Stacking.isClassOf_wordClass FramedHom.stacking
      (T := F) (fun i => i.elim0) hM (fun m _ => by
        rcases m.comp with i | j
        · exact i.elim0
        · exact mem_univ _)
      (by rw [hF]; exact hW) (fun i => i.elim0) (by rw [hF]; exact hsl) hp
  have hcl' : (FramedHom.stacking.wordClass W hTW.isPath).IsClassOf T :=
    FramedHom.Stacking.isClassOf_wordClass_of_isBlackboard FramedHom.stacking hT hv hTW
  have hcast : ∀ {v v' u u' : List Bool} (_ : v = v') (_ : u = u') (h : IsPath v W u)
      (h' : IsPath v' W u'), (FramedHom.stacking.wordClass W h).IsClassOf T →
      (FramedHom.stacking.wordClass W h').IsClassOf T := by
    rintro v _ u _ rfl rfl h h' hc
    exact hc
  have hnil : ∀ {n : ℕ} (U : TangleB 0 n), U.botWord = [] ∧ U.topWord = [] := fun U =>
    ⟨TangleB.faceWord_of_no_arcs _ false, TangleB.faceWord_of_no_arcs _ true⟩
  exact (hcl.components (hcast ((hnil _).1.trans (hnil _).1.symm) ((hnil _).2.trans (hnil _).2.symm)
    hTW.isPath hp hcl')).2

/-- Renumbering the closed curves of a tangle renumbers its blackboard numbers. -/
theorem boardNumber_renumberCircles {a c : ℕ} (T : FramedTangleB a c) (ρ : Equiv.Perm (Fin c))
    (h : T.toTangleB.IsProjImmersed) (h' : (T.renumberCircles ρ).toTangleB.IsProjImmersed)
    (j : Fin c) :
    boardNumber (T.renumberCircles ρ).toTangleB (Sum.inr j) =
      boardNumber T.toTangleB (Sum.inr (ρ j)) := by
  rw [boardNumber_of_isProjImmersed h', boardNumber_of_isProjImmersed h]
  rfl

/-- **A diagram of a framed link in which the framing is the blackboard framing.** Every framed
link is isotopic, component by component, to the link of a closed tangle whose diagram has a word
and whose blackboard numbers are the framings of the link. -/
theorem exists_isMorseWord_boardNumber_eq {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    ∃ (T : TangleB 0 k) (W : List (Slab RibbonCat.sig)), T.IsMorseWord W ∧
      (∀ c, boardNumber T (Sum.inr c) = (L.framing c : ℝ)) ∧
      L.toLink.IsotopicB (circleLink3 T) := by
  obtain ⟨T₀, -, -, -, -, -, h₀⟩ := exists_boxTangle L.toLink
  obtain ⟨S, hS₀, hMorse, hSv⟩ :=
    TangleB.exists_fixedEndIsotopic_isMorseAt T₀ fun i => i.elim0
  obtain ⟨w, hw⟩ := IsMorseAt.exists_isMorseWord (G := fun _ => S) (u := 0) hMorse hSv
  obtain ⟨σ, hσ⟩ := hS₀.equivalent_circleLink
  choose b hb using fun j => S.exists_int_boardNumber (Sum.inr j)
  obtain ⟨M, W, hM, -, hsum, hW⟩ :=
    hw.exists_marks (Sum.elim (fun i => i.elim0) fun j => L.framing (σ j) - b j)
  have hnil : ∀ {n : ℕ} (U : TangleB 0 n), U.botWord = [] ∧ U.topWord = [] := fun U =>
    ⟨TangleB.faceWord_of_no_arcs _ false, TangleB.faceWord_of_no_arcs _ true⟩
  have hp : IsPath [] W [] := by
    have := hW.isPath S.height_pos.le le_rfl le_rfl hw.isLevelWord_botWord hw.isLevelWord_topWord
    rwa [(hnil S).1, (hnil S).2] at this
  obtain ⟨a, c, T, hTb, hTv, ⟨hbot, htop⟩, hTW⟩ := TangleB.exists_isMorseWord_of_isPath W hp
  obtain rfl : a = 0 := by
    have h : T.toTangleB.topWord.length + T.toTangleB.botWord.length = 2 * a :=
      T.toTangleB.length_topWord_add_length_botWord
    rw [show T.toTangleB.botWord = [] from hbot, show T.toTangleB.topWord = [] from htop] at h
    simp at h
    omega
  obtain rfl : k = c := card_eq_of_isWordIn_of_isMorseWord hw hM hW hTb hTv hTW
  obtain ⟨τ, hτ, hiso⟩ :=
    Plat.exists_perm_of_ofWord_eq hM (List.nodup_nil) hW hTW hp hp rfl
  -- number the components as those of the link
  set ρ : Equiv.Perm (Fin k) := σ.symm.trans τ with hρ
  have himm : T.toTangleB.IsProjImmersed := fun j hj => hTW.proj_ne_zero hj
  set T' := (T.renumberCircles ρ).toTangleB with hT'
  have horiented : T.toTangleB.orientedCarrier = T'.orientedCarrier := by
    ext q
    simp only [TangleB.orientedCarrier, hT', FramedTangleB.renumberCircles, mem_union,
      mem_ofPred_eq]
    exact or_congr Iff.rfl
      ⟨fun ⟨j, r⟩ => ⟨ρ.symm j, by simpa using r⟩, fun ⟨j, r⟩ => ⟨ρ j, r⟩⟩
  have hTW' : T'.IsMorseWord W := hTW.of_orientedCarrier_eq rfl rfl horiented
  refine ⟨T', W, hTW', fun j => ?_, ?_⟩
  · rw [hT', boardNumber_renumberCircles T ρ himm fun j hj => hTW'.proj_ne_zero hj]
    have h := hτ (σ.symm j)
    rw [hsum, hb] at h
    simpa [hρ, markSum] using h
  · have e₁ : (T₀.circleLink.reindex (σ * τ.symm)).IsotopicB T.toTangleB.circleLink := by
      have := (hσ.reindex τ.symm).trans hiso
      rwa [Knot.Link.reindex_reindex] at this
    have e₂ : (T₀.circleLink).IsotopicB T'.circleLink := by
      have := e₁.reindex ρ
      rw [Knot.Link.reindex_reindex,
        show σ * τ.symm * ρ = 1 from Equiv.ext fun j => by simp [hρ], Knot.Link.reindex_one]
        at this
      exact this.trans (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun j t => rfl))
    exact h₀.symm.trans (e₂.map ofBoxSpace ofBoxSpace.contDiff.contMDiff ofBoxSpace_injective
      fun x => by rw [mfderiv_eq_fderiv, ofBoxSpace.fderiv]; exact ofBoxSpace_injective)

end Kontsevich
