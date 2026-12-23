/-
The doubling formula for the integral of a string link.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Doubling.AllGenerators
import Canon.Lemmas.Jacobi.StrandResolution.Pull
import Canon.Lemmas.Kontsevich.Bracketed.Doubling.ChordCount
import Canon.Lemmas.Kontsevich.Bracketed.Stacked
import Canon.Lemmas.FurtherNotions.BracketedIntegral

/-!
# The doubling formula for the integral of a string link

A strand of a framed string link is doubled by putting two parallel strands in its place, side by
side in a picture whose framing is the blackboard framing. The integral of the double is that of the
string link, with every end of a diagram on the strand moved to one of the two copies in all ways.
The bracket of the strand becomes a pair of brackets for the two copies.

## Main definitions

* `FurtherNotions.BracketedIntegral.IsDoubled`: a framed string link is the double of another one along
  a strand.

## Main results

* `FurtherNotions.BracketedIntegral.IsDoubled.framingNumber_eq`: the framing numbers of a double.
* `FurtherNotions.BracketedIntegral.IsDoubled.framedStringLinkIntegral_eq`: the doubling formula.
-/

open FiniteTypeFoundations Jacobi Supplements StrandChord TangleB
open Autonomous.WordCat (Slab Gen IsPath)
open Kontsevich (Level)
open NonAssocWord (substAt)

noncomputable section

namespace FurtherNotions.BracketedIntegral

variable {m : ℕ}

/-- The signs of `m` strands directed downwards, the strand `i` being marked. -/
def oneMarked (i : Fin m) : List (Bool × Bool) := List.ofFn fun j => (true, decide (j = i))

/-- The framed string link `L'` is the **double** of `L` along the strand `i`: some word of
crossings, maxima and minima draws `L`, and the word with two parallel strands for the strand `i`
draws `L'`.  The strands are numbered from the left. -/
def IsDoubled (i : Fin m) (L : FramedTangleB m 0) (L' : FramedTangleB (m + 1) 0) : Prop :=
  ∃ (W : List (Slab markedSig)) (h : IsPath (oneMarked i) W (oneMarked i)),
    (FramedHom.stacking.wordClass (W.map plainSlab) (isPath_plainSlab h)).IsClassOf L ∧
      (FramedHom.stacking.wordClass (W.flatMap doubleSlab) (isPath_doubleSlab h)).IsClassOf L'

/-- The strands `i` and `i + 1` of the double are the copies of the strand `i`. -/
theorem source_oneMarked (i : Fin m) (j : Fin (m + 1)) :
    source (oneMarked i) j = i.predAbove j := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    rw [oneMarked, List.ofFn_succ]
    induction i using Fin.cases with
    | zero =>
      have key : ∀ (n k : ℕ), source (List.ofFn fun _ : Fin n => (true, false)) k = k := by
        intro n
        induction n with
        | zero => exact fun k => rfl
        | succ n ih =>
          intro k
          rw [List.ofFn_succ]
          rcases k with _ | k
          · rfl
          · exact congrArg (· + 1) (ih k)
      rcases j with ⟨_ | _ | j, hj⟩
      · rfl
      · rfl
      · exact congrArg (· + 1) (key _ j)
    | succ i =>
      rcases j with ⟨_ | j, hj⟩
      · rfl
      · have h : (i.succ.predAbove ⟨j + 1, hj⟩ : ℕ) = i.predAbove ⟨j, by omega⟩ + 1 :=
          congrArg Fin.val (Fin.succ_predAbove_succ i ⟨j, by omega⟩)
        rw [h, ← ih i ⟨j, by omega⟩]
        simp [source, copies, oneMarked, Fin.ext_iff]

/-- The word with the brackets `b` for strands directed downwards, without marks. -/
def unmarkedBrackets (b : FreeMagma Unit) : FreeMagma (Bool × Bool) :=
  FreeMagma.map (fun _ => (false, false)) b

/-- The word with the brackets `b` for strands directed downwards, the strand `i` being marked. -/
def markedBrackets (b : FreeMagma Unit) (i : ℕ) : NonAssocWord (Bool × Bool) :=
  substAt (.of (false, true)) (unmarkedBrackets b) i

theorem length_unmarkedBrackets (b : FreeMagma Unit) : (unmarkedBrackets b).length = b.length := by
  induction b with
  | ih1 x => rfl
  | ih2 x y hx hy => exact congrArg₂ (· + ·) hx hy

theorem markedBrackets_mul (x y : FreeMagma Unit) (i : ℕ) :
    markedBrackets (x * y) i =
      if i < x.length then markedBrackets x i * (unmarkedBrackets y : NonAssocWord _)
      else (unmarkedBrackets x : NonAssocWord _) * markedBrackets y (i - x.length) := by
  rw [← length_unmarkedBrackets x]
  rfl

theorem markedSigns_unmarkedBrackets (b : FreeMagma Unit) :
    markedSigns (unmarkedBrackets b : NonAssocWord _) =
      List.replicate b.length (true, false) := by
  induction b with
  | ih1 x => rfl
  | ih2 x y hx hy =>
    have h : (unmarkedBrackets (x * y) : NonAssocWord (Bool × Bool)) =
      (unmarkedBrackets x : NonAssocWord (Bool × Bool)) * unmarkedBrackets y := rfl
    rw [h, markedSigns_mul, hx, hy, List.replicate_append_replicate]
    rfl

theorem oneMarked_eq (i : Fin m) : oneMarked i = List.replicate i (true, false) ++
    (true, true) :: List.replicate (m - 1 - i) (true, false) := by
  refine List.ext_getElem (by simp [oneMarked]; omega) fun k h1 h2 => ?_
  simp only [oneMarked, List.getElem_ofFn, Fin.ext_iff]
  rcases lt_trichotomy k i with h | h | h
  · rw [List.getElem_append_left (by simpa using h), List.getElem_replicate, decide_eq_false h.ne]
  · subst h
    simp
  · rw [List.getElem_append_right (by simpa using h.le), decide_eq_false h.ne',
      List.getElem_cons, dif_neg (by simp; omega), List.getElem_replicate]

theorem markedSigns_markedBrackets {b : FreeMagma Unit} (hb : b.length = m) (i : Fin m) :
    markedSigns (markedBrackets b i) = oneMarked i := by
  have key : ∀ k < b.length, markedSigns (markedBrackets b k) = List.replicate k (true, false) ++
      (true, true) :: List.replicate (b.length - 1 - k) (true, false) := by
    clear hb i
    induction b with
    | ih1 x =>
      intro k hk
      obtain rfl : k = 0 := Nat.lt_one_iff.1 hk
      rfl
    | ih2 x y hx hy =>
      intro k hk
      have hl : (x * y).length = x.length + y.length := rfl
      rw [markedBrackets_mul, hl]
      split_ifs with h
      · rw [markedSigns_mul, hx k h, markedSigns_unmarkedBrackets, List.append_assoc,
          List.cons_append, List.replicate_append_replicate,
          show x.length - 1 - k + y.length = x.length + y.length - 1 - k by omega]
      · rw [markedSigns_mul, hy _ (by omega), markedSigns_unmarkedBrackets, ← List.append_assoc,
          List.replicate_append_replicate, show x.length + (k - x.length) = k by omega,
          show y.length - 1 - (k - x.length) = x.length + y.length - 1 - k by omega]
  rw [oneMarked_eq, key i (hb ▸ i.2), hb]

theorem unsigned_unmarkedBrackets (b : FreeMagma Unit) :
    Level.unsigned (plainWord (unmarkedBrackets b : NonAssocWord _)) = b ∧
      Level.unsigned (doubleWord (unmarkedBrackets b : NonAssocWord _)) = b := by
  induction b with
  | ih1 x => exact ⟨rfl, rfl⟩
  | ih2 x y hx hy =>
    have h := map_mul plainWord (unmarkedBrackets x : NonAssocWord _) (unmarkedBrackets y)
    have h' := map_mul doubleWord (unmarkedBrackets x : NonAssocWord _) (unmarkedBrackets y)
    exact ⟨(congrArg _ h).trans ((Level.unsigned_mul _ _).trans (congrArg₂ (· * ·) hx.1 hy.1)),
      (congrArg _ h').trans ((Level.unsigned_mul _ _).trans (congrArg₂ (· * ·) hx.2 hy.2))⟩

theorem unsigned_markedBrackets (b : FreeMagma Unit) {i : ℕ} (hi : i < b.length) :
    Level.unsigned (plainWord (markedBrackets b i)) = b ∧
      Level.unsigned (doubleWord (markedBrackets b i)) = substAt Level.Shape.pair b i := by
  induction b generalizing i with
  | ih1 x =>
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    exact ⟨rfl, rfl⟩
  | ih2 x y hx hy =>
    rw [markedBrackets_mul]
    have hs : substAt Level.Shape.pair (x * y) i =
      if i < x.length then substAt Level.Shape.pair x i * (y : NonAssocWord _)
      else (x : NonAssocWord _) * substAt Level.Shape.pair y (i - x.length) := rfl
    have hl : (x * y).length = x.length + y.length := rfl
    rw [hs]
    split_ifs with h
    · rw [map_mul, map_mul, Level.unsigned_mul, Level.unsigned_mul, (hx h).1, (hx h).2,
        (unsigned_unmarkedBrackets y).1, (unsigned_unmarkedBrackets y).2]
      exact ⟨rfl, rfl⟩
    · have h' : i - x.length < y.length := by omega
      rw [map_mul, map_mul, Level.unsigned_mul, Level.unsigned_mul, (hy h').1, (hy h').2,
        (unsigned_unmarkedBrackets x).1, (unsigned_unmarkedBrackets x).2]
      exact ⟨rfl, rfl⟩

/-- The strands of a string link numbered from the left have their numbers as places. -/
theorem place_of_presents {p : Fin m → ℝ} (hp : StrictMono p) {L : FramedTangleB m 0}
    (hL : L.toTangleB.IsStringLink p) {D : QTangleDecomposition (Fin m)}
    (hD : D.Presents (Equiv.sumEmpty (Fin m) (Fin 0)).symm L) (i : Fin m) :
    D.entryPlace i = (true, (i : ℕ)) ∧ D.exitPlace i = (false, (i : ℕ)) := by
  have hc : {j | p j < p i}.ncard = i := by
    simp only [hp.lt_iff_lt]
    rw [show {j | j < i} = ((Finset.Iio i : Finset (Fin m)) : Set (Fin m)) by ext; simp,
      Set.ncard_coe_finset, Fin.card_Iio]
  obtain ⟨h1, h2⟩ := hD.entryPlace_eq (x := i) (i := i) rfl
  obtain ⟨h3, h4⟩ := hD.exitPlace_eq (x := i) (i := i) rfl
  obtain ⟨e1, e2⟩ := endRank_of_isStringLink hL i false
  obtain ⟨e3, e4⟩ := endRank_of_isStringLink hL i true
  exact ⟨Prod.ext (h1.2 (e1.2 rfl)) (h2.trans (e2.trans hc)),
    Prod.ext (Bool.eq_false_iff.2 fun h => by simpa using e3.1 (h3.1 h)) (h4.trans (e4.trans hc))⟩

/-- **The integral of a double**, if no strand turns back. -/
theorem diagramIntegral_of_isDouble {K : Type*} [CommRing K] [Algebra ℚ K] {n : ℕ}
    {Φ : CompletedChordAlgebra K (Fin 3)} {χ : (CompletedChordAlgebra K (Fin 2))ˣ}
    {t b : NonAssocWord (Bool × Bool)} {D : QTangleDecomposition (Fin m)}
    {D' : QTangleDecomposition (Fin n)} (h : D.IsDouble Φ χ t b D') {f : Fin n → Fin m}
    (hf : ∀ y, D.entryPlace (f y) = sourcePlace t b (D'.entryPlace y)) (h0 : D.halfTurns = 0) :
    diagramIntegral Φ D' = GradedCompletion.map (Strands.strandPull K fun y => some (f y))
      (StrandResolution.strandPull_mem_degreePart _) (diagramIntegral Φ D) := by
  obtain ⟨g, hg, -, hv⟩ := h.exists_over
  obtain rfl : g = f := funext fun y => D.eq_of_entryPlace_eq (h.arc _) (h.arc _)
    ((hg y).trans (hf y).symm)
  rw [h0, CompletedChordAlgebra.fibreTwist_zero, Units.val_one, one_mul] at hv
  refine GradedCompletion.ext fun d => ?_
  rw [component_diagramIntegral, hv, GradedCompletion.component_map, component_diagramIntegral]
  exact (congrArg _ (CompletedChordAlgebra.component_pull ..)).trans
    (StrandResolution.chordsToJacobi_pull_eq_strandPull _ _)

/-- **Crossings of a double**, if no strand turns back: the copies of a strand cross themselves as
often as the strand, and one another twice as often. -/
theorem writhe_of_isDouble {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ}
    {Φ : CompletedChordAlgebra K (Fin 3)} (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ)
    {χ : (CompletedChordAlgebra K (Fin 2))ˣ} {t b : NonAssocWord (Bool × Bool)}
    {D : QTangleDecomposition (Fin m)} {D' : QTangleDecomposition (Fin n)}
    (h : D.IsDouble Φ χ t b D') {f : Fin n → Fin m}
    (hf : ∀ y, D.entryPlace (f y) = sourcePlace t b (D'.entryPlace y)) (h0 : D.halfTurns = 0)
    {y z : Fin n} (hyz : f y = f z) :
    D'.writhe y z = (if y = z then 1 else 2) * D.writhe (f y) (f y) := by
  have h1 := chordCount_diagramIntegral hΦ hG h.arc' y z
  rw [diagramIntegral_of_isDouble h hf h0, GradedCompletion.component_map,
    Strands.chordCount_strandPull (f := fun y => some (f y)) rfl (congrArg some hyz.symm),
    chordCount_diagramIntegral hΦ hG h.arc] at h1
  have h2 : ((if y = z then 1 else 2 : ℚ) * ((D.writhe (f y) (f y) : ℚ) / 2)) =
      (D'.writhe y z : ℚ) / 2 := by
    refine (algebraMap ℚ K).injective (Eq.trans ?_ h1)
    rw [map_mul]
    split_ifs <;> simp
  have h3 : (D'.writhe y z : ℚ) = (if y = z then 1 else 2) * D.writhe (f y) (f y) := by linarith
  split_ifs at h3 ⊢ <;> exact_mod_cast h3

/-- The integral of a framed string link is that of any diagram that presents it. -/
theorem framedStringLinkIntegral_eq_of_presents {K : Type*} [Field K] [Algebra ℚ K]
    {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}
    (hφ : Associator.IsDrinfeldAssociator (1 : K) φ) {p : Fin m → ℝ} {L : FramedTangleB m 0}
    (hL : L.toTangleB.IsStringLink p) {b : NonAssocWord Unit} (hb : b.length = m) {w : Fin m → ℤ}
    (hw : ∀ i, L.framingNumber i = w i) {D : QTangleDecomposition (Fin m)}
    (hD : D.Presents (Equiv.sumEmpty (Fin m) (Fin 0)).symm L) (ht : Level.unsigned D.top = b)
    (hb' : Level.unsigned D.bottom = b) :
    framedStringLinkIntegral hφ hL hb w = diagramIntegral (associatorOfSeries K φ) D := by
  obtain ⟨E, hE⟩ := exists_isStringLinkDiagram hL hb w
  refine (bracketedIntegral_eq_diagramIntegral hφ hL hb hE).trans ?_
  exact (diagramIntegral_eq_of_presents (isAssociator_evalChords hφ)
    (isGroupLike_associatorOfSeries hφ.groupLike) hw hE hD ht hb').symm

/-- Diagrams of a string link and of the word with the marked strand doubled, with brackets `b` on
the string link. -/
theorem exists_isDouble_of_isClassOf {K : Type*} [CommRing K] [Algebra ℚ K]
    {Φ : CompletedChordAlgebra K (Fin 3)} (hΦ : IsAssociator K Φ) {i : Fin m}
    {W : List (Slab markedSig)} (hW : IsPath (oneMarked i) W (oneMarked i)) {L : FramedTangleB m 0}
    (hL : (FramedHom.stacking.wordClass (W.map plainSlab) (isPath_plainSlab hW)).IsClassOf L)
    {a c : ℕ} {T : FramedTangleB a c}
    (hT : (FramedHom.stacking.wordClass (W.flatMap doubleSlab) (isPath_doubleSlab hW)).IsClassOf T)
    {Y : Type} [Fintype Y] [DecidableEq Y] (e : Y ≃ Fin a ⊕ Fin c) {b : FreeMagma Unit}
    (hb : b.length = m) :
    ∃ (D : QTangleDecomposition (Fin m)) (D' : QTangleDecomposition Y),
      D.Presents (Equiv.sumEmpty (Fin m) (Fin 0)).symm L ∧ D'.Presents e T ∧
      D.IsDouble Φ (turnUnit hΦ) (markedBrackets b i) (markedBrackets b i) D' := by
  have hs := markedSigns_markedBrackets hb i
  have e₁ : boundarySigns (plainWord (markedBrackets b i)) = (oneMarked i).map Prod.fst := by
    rw [boundarySigns_plainWord, hs]
  have e₂ : boundarySigns (doubleWord (markedBrackets b i)) = (oneMarked i).flatMap copies := by
    rw [boundarySigns_doubleWord, hs]
  obtain ⟨_, D₀, hw, ht, hb⟩ := exists_slabWord_eq (t := plainWord (markedBrackets b i))
    (b := plainWord (markedBrackets b i)) (e₁.symm ▸ isPath_plainSlab hW)
  obtain ⟨_, D₀', hw', ht', hb'⟩ := exists_slabWord_eq (t := doubleWord (markedBrackets b i))
    (b := doubleWord (markedBrackets b i)) (e₂.symm ▸ isPath_doubleSlab hW)
  obtain ⟨D, hl, hDt, hDb, hD⟩ := QTangleDecomposition.exists_presents_of_isClassOf D₀
    (Equiv.sumEmpty (Fin m) (Fin 0)).symm hw (by rw [hb, e₁]) (by rw [ht, e₁]) hL
  obtain ⟨D', hl', hDt', hDb', hD'⟩ := QTangleDecomposition.exists_presents_of_isClassOf D₀' e hw'
    (by rw [hb', e₂]) (by rw [ht', e₂]) hT
  exact ⟨D, D', hD, hD', isDouble_of_slabWord hΦ (W := W) (by rw [hs]; exact hW)
    (congrFun (closed_of_presents_strands hD))
    (by rw [← hw, QTangleDecomposition.slabWord, hl]; rfl)
    (by rw [← hw', QTangleDecomposition.slabWord, hl']; rfl)
    (hDt.trans ht) (hDb.trans hb) (hDt'.trans ht') (hDb'.trans hb')⟩

/-- Diagrams of a string link and of its double, with brackets `b` on the string link. -/
theorem IsDoubled.exists_isDouble {K : Type*} [CommRing K] [Algebra ℚ K]
    {Φ : CompletedChordAlgebra K (Fin 3)} (hΦ : IsAssociator K Φ)
    {i : Fin m} {L : FramedTangleB m 0} {L' : FramedTangleB (m + 1) 0} (h : IsDoubled i L L')
    {b : FreeMagma Unit} (hb : b.length = m) :
    ∃ (D : QTangleDecomposition (Fin m)) (D' : QTangleDecomposition (Fin (m + 1))),
      D.Presents (Equiv.sumEmpty (Fin m) (Fin 0)).symm L ∧
      D'.Presents (Equiv.sumEmpty (Fin (m + 1)) (Fin 0)).symm L' ∧
      D.IsDouble Φ (turnUnit hΦ) (markedBrackets b i) (markedBrackets b i) D' := by
  obtain ⟨W, hW, hL, hL'⟩ := h
  exact exists_isDouble_of_isClassOf hΦ hW hL hL' _ hb

/-- There are brackets for any positive number of strands. -/
theorem exists_length_eq (i : Fin m) : ∃ b : FreeMagma Unit, b.length = m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt i.2)
  exact n.rec ⟨.of (), rfl⟩ fun k ⟨b, hb⟩ => ⟨b * .of (), congrArg (· + 1) hb⟩

section

variable {p : Fin m → ℝ} {p' : Fin (m + 1) → ℝ} (hp : StrictMono p) (hp' : StrictMono p')
  {L : FramedTangleB m 0} {L' : FramedTangleB (m + 1) 0} (hL : L.toTangleB.IsStringLink p)
  (hL' : L'.toTangleB.IsStringLink p') {i : Fin m} (h : IsDoubled i L L')
include hp hp' hL hL'

/-- The places of the strands of a double. -/
theorem places_of_presents {D : QTangleDecomposition (Fin m)}
    {D' : QTangleDecomposition (Fin (m + 1))}
    (hD : D.Presents (Equiv.sumEmpty (Fin m) (Fin 0)).symm L)
    (hD' : D'.Presents (Equiv.sumEmpty (Fin (m + 1)) (Fin 0)).symm L') {b : FreeMagma Unit}
    (hb : b.length = m) (i : Fin m) :
    (∀ j, D.entryPlace (i.predAbove j) =
      sourcePlace (markedBrackets b i) (markedBrackets b i) (D'.entryPlace j)) ∧
      D.halfTurns = 0 := by
  refine ⟨fun j => ?_, funext fun j => ?_⟩
  · rw [(place_of_presents hp hL hD _).1, (place_of_presents hp' hL' hD' j).1, sourcePlace,
      if_pos rfl, markedSigns_markedBrackets hb, source_oneMarked]
  · simp [QTangleDecomposition.halfTurns, place_of_presents hp hL hD j]

include h

/-- **The framing numbers of a double**: both copies of a strand have its framing number. -/
theorem IsDoubled.framingNumber_eq (j : Fin (m + 1)) :
    L'.framingNumber j = L.framingNumber (i.predAbove j) := by
  obtain ⟨Φ, hΦ, hG⟩ := exists_isAssociator_isGroupLike ℚ
  obtain ⟨b, hb⟩ := exists_length_eq i
  obtain ⟨D, D', hD, hD', hd⟩ := h.exists_isDouble hΦ hb
  obtain ⟨hf, h0⟩ := places_of_presents hp hp' hL hL' hD hD' hb i
  have hw := writhe_of_isDouble hΦ hG hd hf h0 (rfl : i.predAbove j = i.predAbove j)
  rw [if_pos rfl, one_mul] at hw
  rw [hD.framingNumber_eq_writhe, hD'.framingNumber_eq_writhe]
  exact congrArg _ hw

/-- **The doubling formula.** -/
theorem IsDoubled.framedStringLinkIntegral_eq {K : Type*} [Field K] [Algebra ℚ K]
    {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}
    (hφ : Associator.IsDrinfeldAssociator (1 : K) φ) {w : Fin m → ℤ}
    (hw : ∀ i, L.framingNumber i = w i) {b : FreeMagma Unit}
    (hb : NonAssocWord.length (b : NonAssocWord Unit) = m)
    (hb' : (substAt Level.Shape.pair b i).length = m + 1) :
    framedStringLinkIntegral hφ hL' hb' (fun j => w (i.predAbove j)) =
      GradedCompletion.map (Strands.strandPull K fun j => some (i.predAbove j))
        (StrandResolution.strandPull_mem_degreePart _) (framedStringLinkIntegral hφ hL hb w) := by
  obtain ⟨D, D', hD, hD', hd⟩ := h.exists_isDouble (isAssociator_evalChords hφ) hb
  obtain ⟨hf, h0⟩ := places_of_presents hp hp' hL hL' hD hD' hb i
  obtain ⟨h1, h2⟩ := unsigned_markedBrackets b (i.2.trans_eq hb.symm)
  rw [framedStringLinkIntegral_eq_of_presents hφ hL (b := (b : NonAssocWord Unit)) hb hw hD
      (by rw [hd.top, h1]) (by rw [hd.bottom, h1]),
    framedStringLinkIntegral_eq_of_presents hφ hL' hb'
      (fun j => (h.framingNumber_eq hp hp' hL hL' j).trans (hw _)) hD' (by rw [hd.top', h2])
      (by rw [hd.bottom', h2])]
  exact diagramIntegral_of_isDouble hd hf h0

end

end FurtherNotions.BracketedIntegral

end
