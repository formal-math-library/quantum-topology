/-
Maps between blocks of three stages whose words are a step apart.
-/
import Canon.Lemmas.FoamCategories.Kirby.BlockHoms
import Canon.Lemmas.FoamCategories.Kirby.BlockSteps

/-!
# Maps between blocks

The complex of three stages is that of their word, moved by the sums of their shifts.  If the
words of two blocks of junction, balanced layer and junction are a step apart and the quantum
shifts make up the degree of the step, the classes of maps between them are the multiples of one
class, in one way.  Words that are equal up to moves give isomorphic blocks.

## Main results

* `FoamCat.nonempty_blockIso`: three stages as one shifted word.
* `FoamCat.hasFreeHom_block`, `FoamCat.nonempty_iso_block`: maps between blocks.
* `FoamCat.HasFreeHom.exists_essential`: an essential map spans the classes.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n N : ℕ}

/-- The classes of maps are the multiples of one class, in one way. -/
def HasFreeHom (X Y : TangleKom k N) : Prop :=
  ∃ D : toHtpy.obj X.1 ⟶ toHtpy.obj Y.1, (∀ f, ∃ c : k, f = c • D) ∧ ∀ c : k, c • D = 0 → c = 0

/-- Maps between isomorphic objects. -/
theorem HasFreeHom.of_iso {X Y X' Y' : TangleKom k N} (h : HasFreeHom X Y)
    (e : toHtpy.obj X'.1 ≅ toHtpy.obj X.1) (e' : toHtpy.obj Y'.1 ≅ toHtpy.obj Y.1) :
    HasFreeHom X' Y' := by
  obtain ⟨D, hs, hf⟩ := h
  refine ⟨e.hom ≫ D ≫ e'.inv, fun f => ?_, fun c hc => hf c ?_⟩
  · obtain ⟨c, hc⟩ := hs (e.inv ≫ f ≫ e'.hom)
    refine ⟨c, ?_⟩
    rw [← Linear.comp_smul, ← Linear.smul_comp, ← hc]
    simp
  · rw [← cancel_epi e.hom, ← cancel_mono e'.inv]
    simpa using hc

/-- **An essential map spans the classes**, over a field. -/
theorem HasFreeHom.exists_essential {k : Type} [Field k] {X Y : TangleKom k N}
    (h : HasFreeHom X Y) : ∃ g : X.1 ⟶ Y.1, IsEmpty (Homotopy g 0) ∧
      ∀ f : X.1 ⟶ Y.1, (∃ c : k, toHtpy.map f = c • toHtpy.map g) ∧
        (IsEmpty (Homotopy f 0) → ∃ c : kˣ, toHtpy.map f = (c : k) • toHtpy.map g) := by
  obtain ⟨D, hs, hf⟩ := h
  obtain ⟨g, rfl⟩ := toHtpy.map_surjective D
  have hne : ∀ f : X.1 ⟶ Y.1, IsEmpty (Homotopy f 0) → toHtpy.map f ≠ 0 := fun f hf h0 =>
    hf.false (HomotopyCategory.homotopyOfEq _ _ (h0.trans (toHtpy.map_zero _ _).symm))
  refine ⟨g, ⟨fun H => one_ne_zero (α := k) (hf 1 ?_)⟩, fun f => ⟨hs _, fun hf' => ?_⟩⟩
  · rw [one_smul]
    exact (HomotopyCategory.eq_of_homotopy _ _ H).trans (toHtpy.map_zero _ _)
  · obtain ⟨c, hc⟩ := hs (toHtpy.map f)
    exact ⟨Units.mk0 c fun h0 => hne f hf' (by rw [hc, h0, zero_smul]), hc⟩

/-- A stage is its word, shifted. -/
theorem nonempty_toKom_iso (s : TowerStage) :
    Nonempty ((s.toKom k n).1 ≅ ((wordComplex k n s.word).shift s.hShift s.qShift).1) := by
  obtain ⟨h, q, _ | ⟨p, w⟩⟩ := s
  · exact ⟨(eqToIso (by rw [add_zero, add_zero]; rfl)) ≪≫
      (shiftSingleIso (k := k) (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) h q 0 0).symm⟩
  · exact ⟨Iso.refl _⟩

/-- **Equivalent complexes, shifted.** -/
theorem IsShiftEquiv.shifted {b b' c : ℕ} {d : ℤ} {X : TangleKom k (n + b)}
    {Y : TangleKom k (n + b')} (h : IsShiftEquiv k d X Y) (hX : b = c) (hY : b' = c) (H Q : ℤ) :
    Nonempty (HomotopyEquiv ((castTop hX X).shift H Q).1
      ((castTop hY Y).shift (H + d) (Q + d)).1) := by
  obtain ⟨rfl, ⟨e⟩⟩ := h
  subst hX
  obtain ⟨f⟩ := nonempty_homotopyEquiv_shiftedComplex (ShiftedDotted.shiftBy k (n + b') Q) H
    (Or.inl rfl) ⟨e⟩
  obtain ⟨g⟩ := nonempty_shift_shift Y H Q d d
  exact ⟨f.trans (HomotopyEquiv.ofIso g)⟩

/-- **Three stages are one shifted word.** -/
theorem nonempty_blockIso (x y z : TowerStage) {b : ℕ} (hb : towerAfter n [x, y, z] = b)
    (hw : wordAfter n (x.word ++ y.word ++ z.word) = b) :
    Nonempty (HomotopyEquiv (castTop hb (towerComplex k n [x, y, z])).1
      ((castTop hw (wordComplex k n (x.word ++ y.word ++ z.word))).shift
        (z.hShift + y.hShift + x.hShift) (z.qShift + y.qShift + x.qShift)).1) := by
  subst hb
  obtain ⟨ex⟩ := nonempty_toKom_iso (k := k) (n := n) x
  obtain ⟨ey⟩ := nonempty_toKom_iso (k := k) (n := wordAfter n x.word) y
  obtain ⟨ez⟩ := nonempty_toKom_iso (k := k) (n := wordAfter (wordAfter n x.word) y.word) z
  obtain ⟨s₁⟩ := nonempty_stack_shift (k := k)
    (wordComplex k (wordAfter (wordAfter n x.word) y.word) z.word)
    (wordComplex k (wordAfter n x.word) y.word) z.hShift z.qShift y.hShift y.qShift
  obtain ⟨s₂⟩ := nonempty_stack_shift (k := k)
    ((wordComplex k (wordAfter (wordAfter n x.word) y.word) z.word).stack
      (wordComplex k (wordAfter n x.word) y.word)) (wordComplex k n x.word) (z.hShift + y.hShift)
    (z.qShift + y.qShift) x.hShift x.qShift
  have h₁ := isShiftEquiv_wordComplex_append (k := k) (wordAfter n x.word) y.word z.word
  have h₂ := isShiftEquiv_wordComplex_append (k := k) n x.word (y.word ++ z.word)
  rw [← List.append_assoc] at h₂
  obtain ⟨F⟩ := (h₂.trans (IsShiftEquiv.stack (d' := 0) rfl h₁ (.of_iso (Iso.refl _)))).shifted
    hw rfl (z.hShift + y.hShift + x.hShift) (z.qShift + y.qShift + x.qShift)
  simp only [add_zero] at F
  exact ⟨(HomotopyEquiv.ofIso (stackMapIso (stackMapIso ez ey ≪≫ s₁) (Y := x.toKom k n) ex ≪≫
    s₂)).trans F.symm⟩

/-- A word moved to a planar word followed by crossings: its block is a shifted smoothing
below these crossings. -/
theorem nonempty_blockIso_smoothing {x y z : TowerStage} {c b : ℕ} {u v : List PlanarPiece}
    {D : TemperleyLiebB.Diagram n b} {l : ℕ} (hv : IsCrossingWord b v)
    (hm : WordMove n (x.word ++ y.word ++ z.word) (u ++ v)) (hu : HasSmoothing k n u D l)
    (hb : towerAfter n [x, y, z] = c) (hc : wordAfter n (x.word ++ y.word ++ z.word) = c) :
    ∃ (hbc : b = c) (O : Smoothing (n + b)) (d : ℤ), O.toDiagram = D ∧ O.loopCount = l ∧
      (wordCrossings (x.word ++ y.word ++ z.word) : ℤ) = wordCrossings v + 2 * d ∧
      Nonempty (toHtpy.obj (castTop hb (towerComplex k n [x, y, z])).1 ≅
        toHtpy.obj (castTop hbc ((crossingWordKom hv).stack
          (summandKom (z.hShift + y.hShift + x.hShift + d)
            (ShiftedDotted.of k O (z.qShift + y.qShift + x.qShift + d))))).1) := by
  obtain ⟨d, hd, e⟩ := hm.exists_isShiftEquiv (k := k)
  have hub := hu.wordAfter_eq
  obtain ⟨hu0, O, hO, hl, eu⟩ := hu
  replace hd : (wordCrossings (x.word ++ y.word ++ z.word) : ℤ) = wordCrossings v + 2 * d := by
    rw [hd, wordCrossings_append u v, hu0, Nat.zero_add]
  subst hub
  have hcast : ∀ {b b' : ℕ} (h : b = b') (X : TangleKom k (wordAfter n u + b)),
      IsShiftEquiv k 0 X (castTop h X) := by
    rintro b b' rfl X
    exact .of_iso (Iso.refl _)
  have h := e.trans ((isShiftEquiv_wordComplex_append (k := k) n u v).trans
    (IsShiftEquiv.stack (d' := 0) (X' := crossingWordKom hv) rfl (hcast hv.wordAfter_eq _) eu))
  simp only [add_zero] at h
  obtain ⟨hbc, -⟩ := id h
  obtain ⟨F⟩ := h.shifted hc (hbc.trans hc) (z.hShift + y.hShift + x.hShift)
    (z.qShift + y.qShift + x.qShift)
  obtain ⟨B⟩ := nonempty_blockIso (k := k) x y z hb hc
  refine ⟨hbc.trans hc, O, d, hO, hl, hd,
    ⟨HomotopyCategory.isoOfHomotopyEquiv (B.trans F) ≪≫ toHtpy.mapIso ?_⟩⟩
  refine Classical.choice ?_
  generalize hbc.trans hc = e'
  subst e'
  obtain ⟨s⟩ := nonempty_stack_shift (k := k) (crossingWordKom hv) (TangleKom.single O 0 0) 0 0
    (z.hShift + y.hShift + x.hShift + d) (z.qShift + y.qShift + x.qShift + d)
  obtain ⟨z₀⟩ := nonempty_shift_zero (crossingWordKom (k := k) hv)
  simp only [zero_add] at s
  exact ⟨s.symm ≪≫ stackMapIso z₀ (Y' := summandKom _ _)
    (shiftSingleIso (k := k) O _ _ 0 0 ≪≫ eqToIso (by simp only [add_zero]; rfl))⟩

/-- Renaming the top keeps free classes of maps. -/
theorem HasFreeHom.castTop {a b b' : ℕ} {X Y : TangleKom k (a + b)} (h : HasFreeHom X Y)
    (e : b = b') : HasFreeHom (FoamCat.castTop e X) (FoamCat.castTop e Y) := by
  subst e
  exact h

/-- A free class of maps between shifted smoothings stays free below invertible complexes. -/
theorem hasFreeHom_stack {a b c : ℕ} (C : TangleKom k (b + c)) (C' : TangleKom k (c + b))
    (e : HomotopyEquiv (C'.stack C).1 (straightKom k b).1)
    (e' : HomotopyEquiv (C.stack C').1 (straightKom k c).1) {P P' : ShiftedDotted k (a + b)}
    {G : P ⟶ P'} (r : ℤ) (hG : ∀ φ : P ⟶ P', ∃ s : k, φ = s • G)
    (hG' : ∀ s : k, s • G = 0 → s = 0) :
    HasFreeHom (C.stack (summandKom r P)) (C.stack (summandKom r P')) := by
  have hsmul : ∀ s : k, toHtpy.map (stackHom (Y := summandKom r P) (Y' := summandKom r P')
      (𝟙 C.1) (oneSummandHom r (s • G))) =
      s • toHtpy.map (stackHom (Y := summandKom r P) (Y' := summandKom r P') (𝟙 C.1)
        (oneSummandHom r G)) := fun s => by
    rw [← Functor.map_smul, ← stackHom_smul_right]
    exact congrArg (fun f => toHtpy.map (stackHom (Y := summandKom r P) (Y' := summandKom r P')
      (𝟙 C.1) f)) (HomologicalComplex.hom_ext _ _ fun _ => rfl)
  refine ⟨_, fun g => ?_, fun s hs =>
    eq_zero_of_map_stackAbove_smul C C' e r hG' ((hsmul s).trans hs)⟩
  obtain ⟨s, hs⟩ := exists_eq_map_stackAbove_smul C C' e r e' hG g
  exact ⟨s, hs.trans (hsmul s)⟩

/-- **Maps between blocks a step apart**: the classes are free on one. -/
theorem hasFreeHom_block {δ : ℤ} {x y z x' y' z' : TowerStage} {c : ℕ}
    (hw : IsStepWord k δ n (x.word ++ y.word ++ z.word) (x'.word ++ y'.word ++ z'.word))
    (hb : towerAfter n [x, y, z] = c) (hb' : towerAfter n [x', y', z'] = c)
    (hc : wordAfter n (x.word ++ y.word ++ z.word) = c)
    (hc' : wordAfter n (x'.word ++ y'.word ++ z'.word) = c)
    (hh : z.hShift + y.hShift + x.hShift + (wordCrossings (x.word ++ y.word ++ z.word) / 2 : ℕ) =
      z'.hShift + y'.hShift + x'.hShift + (wordCrossings (x'.word ++ y'.word ++ z'.word) / 2 : ℕ))
    (hq : (z.qShift + y.qShift + x.qShift + (wordCrossings (x.word ++ y.word ++ z.word) / 2 : ℕ)) -
      (z'.qShift + y'.qShift + x'.qShift +
        (wordCrossings (x'.word ++ y'.word ++ z'.word) / 2 : ℕ)) = δ) :
    HasFreeHom (castTop hb (towerComplex k n [x, y, z]))
      (castTop hb' (towerComplex k n [x', y', z'])) := by
  obtain ⟨b, u, u', v, D, D', l, l', hv, hm, hm', hu, hu', ha⟩ := hw
  obtain ⟨e, O, d, hO, hl, hd, ⟨E⟩⟩ := nonempty_blockIso_smoothing hv hm hu hb hc
  obtain ⟨_, O', d', hO', hl', hd', ⟨E'⟩⟩ := nonempty_blockIso_smoothing hv hm' hu' hb' hc'
  refine HasFreeHom.of_iso (HasFreeHom.castTop ?_ e) E E'
  rw [show z'.hShift + y'.hShift + x'.hShift + d' = z.hShift + y.hShift + x.hShift + d by omega]
  obtain ⟨G, hG, hG'⟩ := exists_free_generator
    (ShiftedDotted.of k O (z.qShift + y.qShift + x.qShift + d))
    (ShiftedDotted.of k O' (z'.qShift + y'.qShift + x'.qShift + d')) (by
      simp only [ShiftedDotted.shift_of, ShiftedDotted.smoothing_of, (ha O O' hO hl hO' hl').1]
      omega)
  obtain ⟨C', ⟨e₁⟩, ⟨e₂⟩⟩ := exists_inverse_crossingWord (k := k) hv
  exact hasFreeHom_stack (crossingWordKom hv) C' e₂ e₁ _ hG hG'

/-- **Blocks with equal words up to moves** are isomorphic. -/
theorem nonempty_iso_block {x y z x' y' z' : TowerStage} {c : ℕ}
    (hm : WordMove n (x.word ++ y.word ++ z.word) (x'.word ++ y'.word ++ z'.word))
    (hb : towerAfter n [x, y, z] = c) (hb' : towerAfter n [x', y', z'] = c)
    (hc : wordAfter n (x.word ++ y.word ++ z.word) = c)
    (hh : z.hShift + y.hShift + x.hShift + (wordCrossings (x.word ++ y.word ++ z.word) / 2 : ℕ) =
      z'.hShift + y'.hShift + x'.hShift + (wordCrossings (x'.word ++ y'.word ++ z'.word) / 2 : ℕ))
    (hq : z.qShift + y.qShift + x.qShift + (wordCrossings (x.word ++ y.word ++ z.word) / 2 : ℕ) =
      z'.qShift + y'.qShift + x'.qShift +
        (wordCrossings (x'.word ++ y'.word ++ z'.word) / 2 : ℕ)) :
    Nonempty (toHtpy.obj (castTop hb (towerComplex k n [x, y, z])).1 ≅
      toHtpy.obj (castTop hb' (towerComplex k n [x', y', z'])).1) := by
  obtain ⟨d, hd, e⟩ := hm.exists_isShiftEquiv (k := k)
  have hc' := hm.wordAfter_eq.trans hc
  obtain ⟨B⟩ := nonempty_blockIso (k := k) x y z hb hc
  obtain ⟨B'⟩ := nonempty_blockIso (k := k) x' y' z' hb' hc'
  obtain ⟨F⟩ := e.shifted hc hc' (z.hShift + y.hShift + x.hShift)
    (z.qShift + y.qShift + x.qShift)
  rw [show z.hShift + y.hShift + x.hShift + d = z'.hShift + y'.hShift + x'.hShift by omega,
    show z.qShift + y.qShift + x.qShift + d = z'.qShift + y'.qShift + x'.qShift by omega] at F
  exact ⟨HomotopyCategory.isoOfHomotopyEquiv (B.trans (F.trans B'.symm))⟩

end FoamCat

end
