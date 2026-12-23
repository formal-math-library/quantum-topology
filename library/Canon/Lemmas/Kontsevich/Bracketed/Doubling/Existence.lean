/-
Every string link has a double along each of its strands.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.RealisedClass
import Canon.Lemmas.FiniteTypeFoundations.QTangle.StrandOrder
import Canon.Lemmas.Kontsevich.Bracketed.Doubling
import Canon.Lemmas.Tangle.StringLinkClass
import Canon.Lemmas.Tangle.StringLinkEnds

/-!
# Doubles of string links exist

A string link is drawn by a word of crossings, maxima and minima. The marks on the two ends of a
strand run along the strand, and the word with two parallel strands for the marked one draws a
string link again: the two copies cross one another an even number of times, so they keep their
order.

## Main results

* `FurtherNotions.BracketedIntegral.exists_marked_isClassOf`: a strand of a string link can be marked.
* `FurtherNotions.BracketedIntegral.exists_isDoubled`: every string link has a double along each strand.
-/

open FiniteTypeFoundations StrandChord TangleB
open Autonomous.WordCat (Slab Gen IsPath)
open TangleB.RibbonCat (GenAdmits admits_slabClass_iff)

noncomputable section

namespace FurtherNotions.BracketedIntegral

variable {m : ℕ}

/-- A generator that admits marks is one without its marks. -/
theorem exists_plainGen_eq {g : Gen RibbonCat.sig} {α β : List Bool} (h : GenAdmits g α β) :
    ∃ g' : Gen markedSig, plainGen g' = g ∧ g'.dom = g.dom.zip α ∧ g'.cod = g.cod.zip β := by
  rcases g with ⟨p, s, t⟩ | s | s
  · obtain ⟨x, y, rfl, rfl⟩ := h
    exact ⟨.box (p, (s, x), (t, y)), rfl, rfl, rfl⟩
  · obtain ⟨x, rfl, rfl⟩ := h
    exact ⟨.cup (s, x), rfl, rfl, rfl⟩
  · obtain ⟨x, rfl, rfl⟩ := h
    exact ⟨.cap (s, x), rfl, rfl, rfl⟩

/-- **Marks on the end points run along the strands** of a word. -/
theorem exists_map_plainSlab_eq {W₀ : List (Slab RibbonCat.sig)} {v w : List Bool}
    (hp : IsPath v W₀ w) {α β : List Bool}
    (h : (FramedHom.stacking.wordClass W₀ hp).Admits α β) :
    ∃ W : List (Slab markedSig), W.map plainSlab = W₀ ∧ IsPath (v.zip α) W (w.zip β) := by
  induction W₀ generalizing v α with
  | nil =>
    obtain rfl : v = w := hp
    obtain ⟨rfl, -⟩ := (FramedHom.admits_strands_iff v).1 h
    exact ⟨[], rfl, rfl⟩
  | cons s W₀ ih =>
    obtain ⟨rfl, hp'⟩ := hp
    obtain ⟨γ, h1, h2⟩ := (FramedHom.stacking.admits_comp_iff (FramedHom.stacking.slabClass s)
      (FramedHom.stacking.wordClass W₀ hp')).1 h
    obtain ⟨W, hW, hWp⟩ := ih hp' h2
    obtain ⟨l, k, k', r, rfl, rfl, hl, hr, hg⟩ := (admits_slabClass_iff _ s).1 h1
    obtain ⟨g, hg', hd, hc⟩ := exists_plainGen_eq hg
    have hlen : k.length = s.gen.dom.length ∧ k'.length = s.gen.cod.length := by
      obtain ⟨_, g, _⟩ := s
      rcases g with _ | _ | _
      · obtain ⟨x, y, rfl, rfl⟩ := hg
        exact ⟨rfl, rfl⟩
      · obtain ⟨x, rfl, rfl⟩ := hg
        exact ⟨rfl, rfl⟩
      · obtain ⟨x, rfl, rfl⟩ := hg
        exact ⟨rfl, rfl⟩
    refine ⟨⟨s.left.zip l, g, s.right.zip r⟩ :: W, ?_, ?_, ?_⟩
    · rw [List.map_cons, hW, plainSlab, List.map_fst_zip hl.ge, List.map_fst_zip hr.ge, hg']
    · rw [Slab.src, Slab.src, hd, List.zip_append hl.symm, List.zip_append hlen.1.symm]
    · rw [Slab.tgt, List.zip_append hl.symm, List.zip_append hlen.2.symm, ← hc] at hWp
      exact hWp

/-- The coloured words of a string link numbered from the left. -/
theorem colWord_of_isStringLink {p : Fin m → ℝ} (hp : StrictMono p) {T : TangleB m 0}
    (hT : T.IsStringLink p) {S : Type*} (col : Fin m → S) (top : Bool) :
    T.colWord col top = List.ofFn fun i => (col i, true) := by
  have hend : ∀ i c, T.endPoint (i, c) = (p i, 0, if c then 0 else T.height) := fun i c => by
    cases c
    exacts [(hT.2 i).1, (hT.2 i).2]
  have htop : ∀ i c, T.IsTopEnd (i, c) ↔ c = false := fun i c => by
    rw [IsTopEnd, hend]
    cases c <;> simp [T.height_pos.ne]
  have h : (List.finRange m).map (fun i => (i, !top)) = T.faceEnds top := by
    refine T.eq_faceEnds top ?_ ?_
    · rintro ⟨i, c⟩
      rw [htop]
      cases c <;> cases top <;> simp
    · rw [List.pairwise_map]
      refine (List.pairwise_lt_finRange m).imp fun {i j} hij => ?_
      rw [hend, hend]
      exact hp hij
  rw [colWord, ← h, List.map_map, List.ofFn_eq_map]
  refine List.map_congr_left fun i _ => ?_
  have := htop i (!top)
  cases top <;> simp_all [endSign]

/-- A strand of a string link can be marked in a word that draws it. -/
theorem exists_marked_isClassOf {p : Fin m → ℝ} (hp : StrictMono p) {L : FramedTangleB m 0}
    (hL : L.toTangleB.IsStringLink p) (i : Fin m) :
    ∃ (W : List (Slab markedSig)) (h : IsPath (oneMarked i) W (oneMarked i)),
      (FramedHom.stacking.wordClass (W.map plainSlab) (isPath_plainSlab h)).IsClassOf L := by
  obtain ⟨b, hb⟩ := exists_length_eq i
  have hlen := length_faceWord_of_isStringLink hL
  obtain ⟨D, hD, -⟩ := QTangleDecomposition.exists_presents_unsigned
    (Equiv.sumEmpty (Fin m) (Fin 0)).symm L (u := b) (v := b) (hb.trans (hlen true).symm)
    (hb.trans (hlen false).symm)
  have hc := hD.isClassOf_slabWord
  have hadm := hc.admits_iff.2 (L.toTangleB.admits_colWord fun j => decide (j = i))
  obtain ⟨W, hW, hWp⟩ := exists_map_plainSlab_eq _ hadm
  have hface : ∀ top, L.toTangleB.faceWord top = List.ofFn fun _ : Fin m => true := fun top => by
    rw [← L.toTangleB.colWord_map_snd (fun j => decide (j = i)), colWord_of_isStringLink hp hL,
      List.map_ofFn]
    rfl
  have hzip : ∀ top, (L.toTangleB.faceWord top).zip ((L.toTangleB.colWord
      (fun j => decide (j = i)) top).map Prod.fst) = oneMarked i := fun top => by
    rw [hface, colWord_of_isStringLink hp hL]
    exact List.ext_getElem (by simp [oneMarked]) fun k h1 h2 => by simp [oneMarked]
  obtain ⟨ht, hb'⟩ := hD.boundarySigns_eq
  have key : ∀ {v w : List Bool} {W₀ : List (Slab RibbonCat.sig)} (h : IsPath v W₀ w),
      (FramedHom.stacking.wordClass W₀ h).IsClassOf L → ∀ {v' w' : List Bool}
        {W₁ : List (Slab RibbonCat.sig)} (h' : IsPath v' W₁ w'), v = v' → w = w' → W₀ = W₁ →
          (FramedHom.stacking.wordClass W₁ h').IsClassOf L := by
    rintro v w W₀ h hc _ _ _ h' rfl rfl rfl
    exact hc
  have hWp' : IsPath (oneMarked i) W (oneMarked i) := by
    rwa [hb', ht, show L.botWord = L.toTangleB.faceWord false from rfl, hzip false,
      show L.topWord = L.toTangleB.faceWord true from rfl, hzip true] at hWp
  have hfst : (oneMarked i).map Prod.fst = List.ofFn fun _ : Fin m => true := by
    rw [oneMarked, List.map_ofFn]
    rfl
  exact ⟨W, hWp', key _ hc _ ((hb'.trans (hface false)).trans hfst.symm)
    ((ht.trans (hface true)).trans hfst.symm) hW.symm⟩

/-- The number of strands of a double. -/
theorem length_flatMap_copies (i : Fin m) : ((oneMarked i).flatMap copies).length = m + 1 := by
  rw [oneMarked_eq]
  simp [copies]
  omega

/-- **The strands of a double** run from the points on the top line to those below them. -/
theorem exists_places_of_isDouble {K : Type*} [Field K] [Algebra ℚ K]
    {Φ : CompletedChordAlgebra K (Fin 3)} (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ)
    {χ : (CompletedChordAlgebra K (Fin 2))ˣ} {i : Fin m} {b : FreeMagma Unit} (hb : b.length = m)
    {n : ℕ} {D : QTangleDecomposition (Fin m)} {D' : QTangleDecomposition (Fin n)}
    (h : D.IsDouble Φ χ (markedBrackets b i) (markedBrackets b i) D')
    (hD : ∀ x : Fin m, D.entryPlace x = (true, (x : ℕ)) ∧ D.exitPlace x = (false, (x : ℕ))) :
    ∃ k : Fin n → Fin (m + 1), Function.Bijective k ∧
      ∀ y, D'.entryPlace y = (true, (k y : ℕ)) ∧ D'.exitPlace y = (false, (k y : ℕ)) := by
  obtain ⟨f, hf, hx, -⟩ := h.exists_over
  have hs := markedSigns_markedBrackets hb i
  have h0 : D.halfTurns = 0 := funext fun x => by simp [QTangleDecomposition.halfTurns, hD x]
  have ht : ∀ y, (D'.entryPlace y).1 = true := fun y =>
    (congrArg Prod.fst (hf y)).symm.trans (congrArg Prod.fst (hD _).1)
  have hb' : ∀ y, (D'.exitPlace y).1 = false := fun y =>
    (congrArg Prod.fst (hx y)).symm.trans (congrArg Prod.fst (hD _).2)
  have hk : ∀ y, (D'.entryPlace y).2 < m + 1 := fun y => by
    have := D'.entryPlace_snd_lt (h.arc' y)
    rwa [if_pos (ht y), h.top', QTangleDecomposition.length_signList_doubleWord, hs,
      length_flatMap_copies] at this
  have hl : ∀ y, (D'.exitPlace y).2 < m + 1 := fun y => by
    have := D'.exitPlace_snd_lt (h.arc' y)
    rwa [if_neg (by simp [hb' y]), h.bottom', QTangleDecomposition.length_signList_doubleWord, hs,
      length_flatMap_copies] at this
  let k : Fin n → Fin (m + 1) := fun y => ⟨_, hk y⟩
  let l : Fin n → Fin (m + 1) := fun y => ⟨_, hl y⟩
  have hfk : ∀ y, i.predAbove (k y) = f y := fun y => Fin.ext <| by
    have := congrArg Prod.snd (hf y)
    rwa [(hD _).1, sourcePlace, ite_self, hs, source_oneMarked i (k y), eq_comm] at this
  have hfl : ∀ y, i.predAbove (l y) = f y := fun y => Fin.ext <| by
    have := congrArg Prod.snd (hx y)
    rwa [(hD _).2, sourcePlace, ite_self, hs, source_oneMarked i (l y), eq_comm] at this
  have hkey : ∀ y, D'.entryPlace y = (true, (k y : ℕ)) := fun y => Prod.ext (ht y) rfl
  have hley : ∀ y, D'.exitPlace y = (false, (l y : ℕ)) := fun y => Prod.ext (hb' y) rfl
  have hkinj : Function.Injective k := fun y z e =>
    D'.eq_of_entryPlace_eq (h.arc' y) (h.arc' z) (by rw [hkey, hkey, e])
  have hlinj : Function.Injective l := fun y z e =>
    D'.eq_of_exitPlace_eq (h.arc' y) (h.arc' z) (by rw [hley, hley, e])
  have hksurj : Function.Surjective k := fun j => by
    obtain ⟨y, hy, -⟩ := D'.covers (0, j) ((D'.boundary_mem_points_iff true j).2 (by
      rw [if_pos rfl, h.top', QTangleDecomposition.length_signList_doubleWord, hs,
        length_flatMap_copies]
      exact j.2))
    exact ⟨y, Fin.ext (congrArg Prod.snd (D'.entryPlace_eq_of_mem (hb' y) hy))⟩
  refine ⟨k, ⟨hkinj, hksurj⟩, fun y => ⟨hkey y, ?_⟩⟩
  have hval : ∀ a : Fin (m + 1), (i.predAbove a : ℕ) = if (i : ℕ) < a then (a : ℕ) - 1 else a :=
    fun a => by
      rw [Fin.predAbove]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1 h2
      · exact absurd h2 h1
      · rfl
  have hkl : k y = l y := by
    by_contra hne
    obtain ⟨z, hz⟩ := hksurj (l y)
    have hzy : y ≠ z := fun e => hne (by rw [← hz, e])
    have hfz : f y = f z := by rw [← hfk z, hz, hfl]
    have hlz : l z = k y := by
      have h1 := congrArg Fin.val ((hfl z).trans (hfz.symm.trans (hfk y).symm))
      have h2 := congrArg Fin.val ((hfl y).trans (hfk y).symm)
      have h3 : (l z : ℕ) ≠ l y := fun e => hzy (hlinj (Fin.ext e)).symm
      have h4 : (k y : ℕ) ≠ l y := fun e => hne (Fin.ext e)
      rw [hval, hval] at h1 h2
      refine Fin.ext ?_
      split_ifs at h1 h2 <;> omega
    have hw := writhe_of_isDouble hΦ hG h hf h0 hfz
    rw [if_neg hzy] at hw
    have := (D'.even_writhe_iff h.arc' ht hb' hzy).1 (hw ▸ even_two_mul _)
    rw [hkey, hkey, hley, hley, hz, hlz] at this
    simp only [Fin.val_fin_lt] at this
    exact hne (le_antisymm (not_lt.1 fun h => lt_asymm h (this.2 h))
      (not_lt.1 fun h => lt_asymm h (this.1 h)))
  rw [hley, hkl]

/-- **Every string link has a double** along each of its strands, over any points. -/
theorem exists_isDoubled {p : Fin m → ℝ} (hp : StrictMono p) {L : FramedTangleB m 0}
    (hL : L.toTangleB.IsStringLink p) (i : Fin m) {p' : Fin (m + 1) → ℝ} (hp' : StrictMono p')
    (h01 : ∀ j, p' j ∈ Set.Ioo 0 1) :
    ∃ L' : FramedTangleB (m + 1) 0, L'.toTangleB.IsStringLink p' ∧ IsDoubled i L L' := by
  obtain ⟨W, hW, hWL⟩ := exists_marked_isClassOf hp hL i
  obtain ⟨n, c, T, hT⟩ := FramedHom.exists_isClassOf
    (FramedHom.stacking.wordClass _ (isPath_doubleSlab hW))
  obtain ⟨Φ, hΦ, hG⟩ := exists_isAssociator_isGroupLike ℚ
  obtain ⟨b, hb⟩ := exists_length_eq i
  obtain ⟨_, D₁, -, hD₁, hd₁⟩ := exists_isDouble_of_isClassOf hΦ hW hWL hT (Equiv.refl _) hb
  obtain rfl : c = 0 := by
    by_contra hc
    have := hd₁.arc' (Sum.inr ⟨0, Nat.pos_of_ne_zero hc⟩)
    obtain ⟨T₁, z, hT₁, -⟩ := hD₁.exists_endsMatch
    rw [hT₁.closed] at this
    simp at this
  obtain ⟨D, D', hD, hD', hd⟩ := exists_isDouble_of_isClassOf hΦ hW hWL hT
    (Equiv.sumEmpty (Fin n) (Fin 0)).symm hb
  obtain ⟨k, hk, hkp⟩ := exists_places_of_isDouble hΦ hG hb hd (place_of_presents hp hL hD)
  let σ := Equiv.ofBijective k hk
  obtain rfl : n = m + 1 := by simpa using Fintype.card_congr σ
  have hend : ∀ y c, (T.IsTopEnd (y, c) ↔ c = false) ∧ endRank T.toTangleB (y, c) = k y :=
    fun y c => by
      cases c
      · obtain ⟨h1, h2⟩ := hD'.entryPlace_eq (x := y) (i := y) rfl
        rw [(hkp y).1] at h1 h2
        exact ⟨by simpa using h1.symm, h2.symm⟩
      · obtain ⟨h1, h2⟩ := hD'.exitPlace_eq (x := y) (i := y) rfl
        rw [(hkp y).2] at h1 h2
        exact ⟨by simpa using h1.symm, h2.symm⟩
  obtain ⟨S, hS, hTS⟩ := T.exists_isStringLink (p := p' ∘ k) (fun y => h01 _)
    (fun y c => (hend y c).1) fun y z c hyz => hp' <| by
      have := (endRank_lt_endRank T.toTangleB ((hend y c).1.trans (hend z c).1.symm)).2 hyz
      rwa [(hend y c).2, (hend z c).2] at this
  refine ⟨renumbered S σ.symm (Equiv.refl _), ⟨hS.1, fun j => ?_⟩, W, hW, hWL,
    (hT.of_freeEndIsotopic hTS).of_freeEndIsotopic (freeEndIsotopic_renumbered _ _ _)⟩
  have h := hS.2 (σ.symm j)
  rwa [Function.comp_apply, show k (σ.symm j) = j from σ.apply_symm_apply j] at h

end FurtherNotions.BracketedIntegral

end
