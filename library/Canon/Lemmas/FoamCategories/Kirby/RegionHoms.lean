/-
Maps between blocks of any number of stages whose words are one step apart up to isotopy.
-/
import Canon.Lemmas.FoamCategories.Kirby.IsotopyWordMoves
import Canon.Lemmas.FoamCategories.Kirby.TowerBlocks

/-!
# Maps between regions of towers

The complex of a list of stages is that of the concatenated word, moved by the sums of the
shifts.  Two words form a free pair of degree `δ` when, for all shifts that fit their crossings
and differ by `δ` in the quantum degree, the classes of maps between their moved brackets are the
multiples of one class, in one way.  Free pairs pass along isotopy moves and stay free below and
above crossings, so regions of several layers are compared through simpler ones.

## Main definitions

* `FoamCat.stagesWord`: the word of a list of stages.
* `FoamCat.IsFreePair`: two words with free maps in one degree.

## Main results

* `FoamCat.nonempty_stagesIso`: stages as one shifted word.
* `FoamCat.IsStepWord.isFreePair`: words a step apart are free pairs.
* `FoamCat.IsFreePair.of_move`, `FoamCat.IsFreePair.append_crossings`: the rules.
* `FoamCat.hasFreeHom_stages`, `FoamCat.nonempty_iso_stages`: maps between regions.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n : ℕ}

/-- The word of a list of stages. -/
def stagesWord (S : List TowerStage) : List PlanarPiece := S.flatMap TowerStage.word

@[simp] theorem stagesWord_cons (s : TowerStage) (S : List TowerStage) :
    stagesWord (s :: S) = s.word ++ stagesWord S := rfl

/-- The sum of the homological shifts of some stages. -/
def stagesHShift (S : List TowerStage) : ℤ := (S.map TowerStage.hShift).sum

/-- The sum of the quantum shifts of some stages. -/
def stagesQShift (S : List TowerStage) : ℤ := (S.map TowerStage.qShift).sum

/-- A tower and its word end on as many strands. -/
theorem wordAfter_stagesWord : ∀ (n : ℕ) (S : List TowerStage),
    wordAfter n (stagesWord S) = towerAfter n S
  | _, [] => rfl
  | n, [s] => by simp [stagesWord, towerAfter]
  | n, s :: t :: S => by
    rw [stagesWord_cons, wordAfter_append, wordAfter_stagesWord _ (t :: S)]
    rfl

/-- **Stages are one shifted word.** -/
theorem nonempty_stagesIso : ∀ (n : ℕ) (S : List TowerStage) {b : ℕ}
    (hb : towerAfter n S = b) (hw : wordAfter n (stagesWord S) = b),
    Nonempty (HomotopyEquiv (castTop hb (towerComplex k n S)).1
      ((castTop hw (wordComplex k n (stagesWord S))).shift (stagesHShift S) (stagesQShift S)).1)
  | n, [], _, hb, _ => by
    subst hb
    obtain ⟨z⟩ := nonempty_shift_zero (towerComplex k n [])
    exact ⟨HomotopyEquiv.ofIso z.symm⟩
  | n, s :: S, b, hb, hw => by
    obtain ⟨es⟩ := nonempty_toKom_iso (k := k) (n := n) s
    cases S with
    | nil =>
      subst hb
      have e : stagesWord [s] = s.word := by simp [stagesWord]
      have key : ∀ (w : List PlanarPiece) (hw' : wordAfter n w = wordAfter n s.word) (H Q : ℤ),
          w = s.word → H = s.hShift → Q = s.qShift →
          Nonempty (HomotopyEquiv (s.toKom k n).1
            ((castTop hw' (wordComplex k n w)).shift H Q).1) := by
        rintro w hw' H Q rfl rfl rfl
        exact ⟨HomotopyEquiv.ofIso es⟩
      exact key _ hw _ _ e (by simp [stagesHShift]) (by simp [stagesQShift])
    | cons t S =>
      obtain ⟨ih⟩ := nonempty_stagesIso (wordAfter n s.word) (t :: S)
        (b := b) hb ((wordAfter_stagesWord _ _).trans hb)
      subst hb
      obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex (hc := Or.inl rfl)
        (towerComplex k (wordAfter n s.word) (t :: S)).2 (s.toKom k n).2
        ((castTop ((wordAfter_stagesWord _ (t :: S)).trans rfl)
          (wordComplex k (wordAfter n s.word) (stagesWord (t :: S)))).shift
            (stagesHShift (t :: S)) (stagesQShift (t :: S))).2
        ((wordComplex k n s.word).shift s.hShift s.qShift).2 ⟨ih⟩ ⟨HomotopyEquiv.ofIso es⟩
      obtain ⟨F⟩ := nonempty_stack_shift (k := k)
        (castTop ((wordAfter_stagesWord _ (t :: S)).trans rfl)
          (wordComplex k (wordAfter n s.word) (stagesWord (t :: S))))
        (wordComplex k n s.word) (stagesHShift (t :: S)) (stagesQShift (t :: S)) s.hShift s.qShift
      have cast : ∀ {b c d : ℕ} (h : c = d) (X : TangleKom k (b + c)) (Y : TangleKom k (n + b)),
          (castTop h X).stack Y = castTop h (X.stack Y) := by
        rintro b c d rfl X Y
        rfl
      obtain ⟨G⟩ := (isShiftEquiv_wordComplex_append (k := k) n s.word
        (stagesWord (t :: S))).shifted hw ((wordAfter_stagesWord _ (t :: S)).trans rfl)
        (stagesHShift (s :: t :: S)) (stagesQShift (s :: t :: S))
      rw [add_zero, add_zero] at G
      rw [cast] at F
      simp only [stagesHShift, stagesQShift, List.map_cons, List.sum_cons] at F G ⊢
      rw [add_comm _ s.hShift, add_comm _ s.qShift] at F
      exact ⟨(E.trans (HomotopyEquiv.ofIso F)).trans G.symm⟩

variable (k) in
/-- The classes of maps between the brackets, moved by any shifts that fit the crossings and
differ by the degree `δ`, are free on one. -/
def IsFreePair (δ : ℤ) (n : ℕ) (w w' : List PlanarPiece) : Prop :=
  ∀ (c : ℕ) (hc : wordAfter n w = c) (hc' : wordAfter n w' = c) (H H' Q Q' : ℤ),
    2 * H + wordCrossings w = 2 * H' + wordCrossings w' → Q - Q' - (H - H') = δ →
      HasFreeHom ((castTop hc (wordComplex k n w)).shift H Q)
        ((castTop hc' (wordComplex k n w')).shift H' Q')

variable {δ : ℤ} {w w' w₁ w₁' v : List PlanarPiece}

/-- Free pairs pass along isotopy moves. -/
theorem IsFreePair.of_move (h : IsFreePair k δ n w w') (e : IsotopyMove n w₁ w)
    (e' : IsotopyMove n w₁' w') : IsFreePair k δ n w₁ w₁' := by
  intro c hc hc' H H' Q Q' hH hQ
  obtain ⟨d, hd, f⟩ := e.exists_isShiftEquiv (k := k)
  obtain ⟨d', hd', f'⟩ := e'.exists_isShiftEquiv (k := k)
  have hcw := e.wordAfter_eq.trans hc
  have hcw' := e'.wordAfter_eq.trans hc'
  obtain ⟨F⟩ := f.shifted hc hcw H Q
  obtain ⟨F'⟩ := f'.shifted hc' hcw' H' Q'
  exact (h c hcw hcw' (H + d) (H' + d') (Q + d) (Q' + d') (by omega) (by omega)).of_iso
    (HomotopyCategory.isoOfHomotopyEquiv F) (HomotopyCategory.isoOfHomotopyEquiv F')

/-- A free class stays free below an invertible complex. -/
theorem HasFreeHom.stackAbove {a b c : ℕ} {P P' : TangleKom k (a + b)} (h : HasFreeHom P P')
    (C : TangleKom k (b + c)) (C' : TangleKom k (c + b))
    (e : HomotopyEquiv (C'.stack C).1 (straightKom k b).1)
    (e' : HomotopyEquiv (C.stack C').1 (straightKom k c).1) :
    HasFreeHom (C.stack P) (C.stack P') := by
  obtain ⟨D, hs, hf⟩ := h
  obtain ⟨D, rfl⟩ := toHtpy.map_surjective D
  have hsmul : ∀ s : k, toHtpy.map (stackHom (𝟙 C.1) (s • D)) =
      s • toHtpy.map (stackHom (𝟙 C.1) D) := fun s => by
    rw [stackHom_smul_right, Functor.map_smul]
  refine ⟨toHtpy.map (stackHom (𝟙 C.1) D), fun g => ?_, fun s hs' => hf s ?_⟩
  · obtain ⟨f, hf', -⟩ := stackAbove_bijective C C' e e' g
    obtain ⟨s, hs⟩ := hs (toHtpy.map f)
    refine ⟨s, hf'.symm.trans ((map_stackHom_congr rfl ?_).trans (hsmul s))⟩
    rw [hs, Functor.map_smul]
  · rw [← Functor.map_smul]
    refine (stackAbove_injective C C' e (f' := (0 : P.1 ⟶ P'.1)) ?_).trans
      (Functor.map_zero _ _ _)
    exact (hsmul s).trans (hs'.trans (map_stackHom_zero_right C).symm)

/-- A shifted word with crossings above is their bracket on the shifted word below. -/
theorem nonempty_append_crossings {b : ℕ} (hv : IsCrossingWord b v) (hw : wordAfter n w = b)
    (hwv : wordAfter n (w ++ v) = b) (H Q : ℤ) :
    Nonempty (toHtpy.obj ((castTop hwv (wordComplex k n (w ++ v))).shift H Q).1 ≅
      toHtpy.obj ((crossingWordKom hv).stack ((castTop hw (wordComplex k n w)).shift H Q)).1) := by
  subst hw
  obtain ⟨F⟩ := (isShiftEquiv_wordComplex_append (k := k) n w v).shifted hwv hv.wordAfter_eq H Q
  obtain ⟨s⟩ := nonempty_stack_shift (k := k) (crossingWordKom hv) (wordComplex k n w) 0 0 H Q
  obtain ⟨z⟩ := nonempty_shift_zero (crossingWordKom (k := k) hv)
  rw [add_zero, add_zero, castTop_stack] at F
  rw [zero_add, zero_add] at s
  exact ⟨HomotopyCategory.isoOfHomotopyEquiv (F.trans (HomotopyEquiv.ofIso
    (s.symm ≪≫ stackMapIso z (Iso.refl _))))⟩

/-- A shifted word with crossings below is the shifted word on their bracket. -/
theorem nonempty_prepend_crossings {c : ℕ} (hv : IsCrossingWord n v) (hw : wordAfter n w = c)
    (hvw : wordAfter n (v ++ w) = c) (H Q : ℤ) :
    Nonempty (toHtpy.obj ((castTop hvw (wordComplex k n (v ++ w))).shift H Q).1 ≅
      toHtpy.obj (((castTop hw (wordComplex k n w)).shift H Q).stack (crossingWordKom hv)).1) := by
  have hv' := hv.wordAfter_eq
  subst hw
  obtain ⟨F⟩ := (isShiftEquiv_wordComplex_append (k := k) n v w).shifted hvw
    (by rw [hv']) H Q
  obtain ⟨s⟩ := nonempty_stack_shift (k := k) (wordComplex k n w) (crossingWordKom hv) H Q 0 0
  obtain ⟨z⟩ := nonempty_shift_zero (crossingWordKom (k := k) hv)
  rw [add_zero, add_zero] at s F
  refine ⟨HomotopyCategory.isoOfHomotopyEquiv (F.trans (HomotopyEquiv.ofIso ?_))⟩
  refine eqToIso ?_ ≪≫ s.symm ≪≫ stackMapIso (Iso.refl _) z
  have key : ∀ (m : ℕ) (hm : m = n) (V : TangleKom k (n + m))
      (h₁ : wordAfter m w = wordAfter n w),
      castTop h₁ ((wordComplex k m w).stack V) = (wordComplex k n w).stack (castTop hm V) := by
    rintro m rfl V h₁
    rfl
  exact congrArg (fun X => (TangleKom.shift H Q X).1) (key _ hv' _ _)

/-- Free pairs stay free below crossings. -/
theorem IsFreePair.append_crossings (h : IsFreePair k δ n w w')
    (hv : IsCrossingWord (wordAfter n w) v) : IsFreePair k δ n (w ++ v) (w' ++ v) := by
  intro c hc hc' H H' Q Q' hH hQ
  obtain rfl : c = wordAfter n w := by rw [← hc, wordAfter_append, hv.wordAfter_eq]
  have hb : wordAfter n w' = wordAfter n w := by
    rwa [wordAfter_append, wordAfter_of_crossings _ v fun p hp => ?_] at hc'
    obtain ⟨i, o, -, e⟩ := hv p hp
    exact ⟨i, o, e⟩
  obtain ⟨F⟩ := nonempty_append_crossings (k := k) hv rfl hc H Q
  obtain ⟨F'⟩ := nonempty_append_crossings (k := k) hv hb hc' H' Q'
  obtain ⟨C', ⟨e₁⟩, ⟨e₂⟩⟩ := exists_inverse_crossingWord (k := k) hv
  exact ((h _ rfl hb H H' Q Q' (by simp only [wordCrossings_append] at hH; omega) hQ).stackAbove
    (crossingWordKom hv) C' e₂ e₁).of_iso F F'

/-- A planar word, shifted, is its shifted smoothing. -/
theorem HasSmoothing.nonempty_shifted {b : ℕ} {u : List PlanarPiece}
    {D : TemperleyLiebB.Diagram n b} {l : ℕ} (hu : HasSmoothing k n u D l)
    (hc : wordAfter n u = b) :
    ∃ O : Smoothing (n + b), O.toDiagram = D ∧ O.loopCount = l ∧ ∀ H Q : ℤ,
      Nonempty (toHtpy.obj ((castTop hc (wordComplex k n u)).shift H Q).1 ≅
        toHtpy.obj (summandKom H (ShiftedDotted.of k O Q)).1) := by
  obtain ⟨-, O, hO, hl, e⟩ := hu
  refine ⟨O, hO, hl, fun H Q => ?_⟩
  obtain ⟨F⟩ := e.shifted hc rfl H Q
  rw [add_zero, add_zero] at F
  exact ⟨HomotopyCategory.isoOfHomotopyEquiv (F.trans (HomotopyEquiv.ofIso
    (shiftSingleIso (k := k) O H Q 0 0 ≪≫ eqToIso (by simp only [add_zero]; rfl))))⟩

/-- **Words a step apart are free pairs.** -/
theorem IsStepWord.isFreePair (h : IsStepWord k δ n w w') : IsFreePair k δ n w w' := by
  obtain ⟨b, u, u', v, D, D', l, l', hv, hm, hm', hu, hu', ha⟩ := h
  have hub := hu.wordAfter_eq
  refine (IsFreePair.append_crossings ?_ (hub ▸ hv)).of_move (.of_wordMove hm) (.of_wordMove hm')
  intro c hc hc' H H' Q Q' hH hQ
  obtain rfl : b = c := hub.symm.trans hc
  rw [hu.1, hu'.1] at hH
  obtain rfl : H = H' := by omega
  obtain ⟨O, hO, hl, F⟩ := hu.nonempty_shifted hc
  obtain ⟨O', hO', hl', F'⟩ := hu'.nonempty_shifted hc'
  obtain ⟨G, hG, hG'⟩ := exists_free_generator (ShiftedDotted.of k O Q)
    (ShiftedDotted.of k O' Q') (by
      simp only [ShiftedDotted.shift_of, ShiftedDotted.smoothing_of, (ha O O' hO hl hO' hl').1]
      omega)
  refine HasFreeHom.of_iso ?_ (F H Q).some (F' H Q').some
  refine ⟨toHtpy.map (oneSummandHom H G), fun f => ?_, fun s hs => hG' s ?_⟩
  · obtain ⟨φ, rfl⟩ := (map_oneSummandHom_bijective H).2 f
    obtain ⟨s, rfl⟩ := hG φ
    refine ⟨s, ?_⟩
    rw [← Functor.map_smul]
    exact congrArg toHtpy.map (HomologicalComplex.hom_ext _ _ fun _ => rfl)
  · refine (map_oneSummandHom_bijective H).1 ?_
    rw [← Functor.map_smul] at hs
    refine ((congrArg toHtpy.map (HomologicalComplex.hom_ext _ _ fun _ => rfl)).trans hs).trans ?_
    exact (toHtpy.map_zero _ _).symm.trans
      (congrArg toHtpy.map (HomologicalComplex.hom_ext _ _ fun _ => rfl))

/-- **Maps between regions with a free pair of words**: the classes are free on one. -/
theorem hasFreeHom_stages {S S' : List TowerStage} {c : ℕ}
    (hw : IsFreePair k δ n (stagesWord S) (stagesWord S'))
    (hb : towerAfter n S = c) (hb' : towerAfter n S' = c)
    (hh : 2 * stagesHShift S + wordCrossings (stagesWord S) =
      2 * stagesHShift S' + wordCrossings (stagesWord S'))
    (hq : stagesQShift S - stagesQShift S' - (stagesHShift S - stagesHShift S') = δ) :
    HasFreeHom (castTop hb (towerComplex k n S)) (castTop hb' (towerComplex k n S')) := by
  obtain ⟨F⟩ := nonempty_stagesIso (k := k) n S hb ((wordAfter_stagesWord n S).trans hb)
  obtain ⟨F'⟩ := nonempty_stagesIso (k := k) n S' hb' ((wordAfter_stagesWord n S').trans hb')
  exact (hw c _ _ _ _ _ _ hh hq).of_iso (HomotopyCategory.isoOfHomotopyEquiv F)
    (HomotopyCategory.isoOfHomotopyEquiv F')

/-- **Regions with isotopic words are isomorphic.** -/
theorem nonempty_iso_stages {S S' : List TowerStage} {c : ℕ}
    (hw : IsotopyMove n (stagesWord S) (stagesWord S'))
    (hb : towerAfter n S = c) (hb' : towerAfter n S' = c)
    (hh : 2 * stagesHShift S + wordCrossings (stagesWord S) =
      2 * stagesHShift S' + wordCrossings (stagesWord S'))
    (hq : stagesQShift S - stagesQShift S' = stagesHShift S - stagesHShift S') :
    Nonempty (toHtpy.obj (castTop hb (towerComplex k n S)).1 ≅
      toHtpy.obj (castTop hb' (towerComplex k n S')).1) := by
  obtain ⟨F⟩ := nonempty_stagesIso (k := k) n S hb ((wordAfter_stagesWord n S).trans hb)
  obtain ⟨F'⟩ := nonempty_stagesIso (k := k) n S' hb' ((wordAfter_stagesWord n S').trans hb')
  obtain ⟨d, hd, e⟩ := hw.exists_isShiftEquiv (k := k)
  obtain ⟨G⟩ := e.shifted ((wordAfter_stagesWord n S).trans hb)
    ((wordAfter_stagesWord n S').trans hb') (stagesHShift S) (stagesQShift S)
  rw [show stagesHShift S + d = stagesHShift S' by omega,
    show stagesQShift S + d = stagesQShift S' by omega] at G
  exact ⟨HomotopyCategory.isoOfHomotopyEquiv (F.trans (G.trans F'.symm))⟩

end FoamCat

end
