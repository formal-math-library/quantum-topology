/-
The diagram and the circles of a planar word.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TraceKink
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.NonzeroSummands
import Canon.Lemmas.FoamCategories.Kirby.ExtremalHoms
import Canon.Lemmas.FoamCategories.Kirby.WhiskerBijective
import Canon.Lemmas.FoamCategories.Kirby.WordMoveSound
import Canon.Lemmas.TemperleyLieb.PairSum

/-!
# Planar words as smoothings

The bracket of a word without crossings is one smoothing.  Over a nonzero ring its diagram and
its number of circles are determined by the word, as they are seen by the ranks of closures.  A
small circle at the top or at the bottom adds a circle; a cap followed by a cup there either
closes a circle or changes the diagram at two arcs.

## Main definitions

* `FoamCat.HasSmoothing`: the smoothing of a planar word.
* `FoamCat.IsApart`: two diagrams with circles whose disks have a given degree.

## Main results

* `FoamCat.HasSmoothing.unique`: the diagram and the circles are determined by the word.
* `FoamCat.isApart_birth`, `FoamCat.HasSmoothing.isApart_saddle_above`,
  `FoamCat.HasSmoothing.isApart_saddle_below`: circles and saddles.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram skipTwo)

variable {k : Type} [CommRing k]

variable (k) in
/-- The bracket of the word without crossings is the smoothing with the diagram `D` and `l`
circles, without shifts. -/
def HasSmoothing (n : ℕ) (w : List PlanarPiece) {b : ℕ} (D : Diagram n b) (l : ℕ) : Prop :=
  wordCrossings w = 0 ∧ ∃ O : Smoothing (n + b), O.toDiagram = D ∧ O.loopCount = l ∧
    IsShiftEquiv k 0 (wordComplex k n w) (TangleKom.single O 0 0)

namespace HasSmoothing

variable {n b c : ℕ} {v w : List PlanarPiece} {D : Diagram n b} {l : ℕ}

theorem wordAfter_eq (h : HasSmoothing k n w D l) : wordAfter n w = b :=
  let ⟨_, _, _, _, hb, _⟩ := h
  hb.symm

/-- Straight strands. -/
theorem nil (n : ℕ) : HasSmoothing k n [] (Diagram.id n) 0 :=
  ⟨rfl, _, Smoothing.toDiagram_ofDiagram _, Smoothing.loopCount_ofDiagram _,
    .of_iso (Iso.refl _)⟩

/-- One cap. -/
theorem cap {i : ℕ} (h : i ≤ n) : HasSmoothing k (n + 2) [.cap i] (Diagram.capAt i h) 0 := by
  refine ⟨rfl, _, Smoothing.toDiagram_ofDiagram _, Smoothing.loopCount_ofDiagram _,
    IsShiftEquiv.of_iso ?_⟩
  exact stackUnitAboveIso (pieceComplex k (n + 2) (.cap i)) ≪≫
    eqToIso (congrArg Subtype.val (pieceComplex_cap h))

/-- One cup. -/
theorem cup {i : ℕ} (h : i ≤ n) : HasSmoothing k n [.cup i] (Diagram.cupAt i h) 0 := by
  refine ⟨rfl, _, Smoothing.toDiagram_ofDiagram _, Smoothing.loopCount_ofDiagram _,
    IsShiftEquiv.of_iso ?_⟩
  exact stackUnitAboveIso (pieceComplex k n (.cup i)) ≪≫
    eqToIso (congrArg Subtype.val (pieceComplex_cup h))

/-- One word on top of another. -/
theorem append (h : HasSmoothing k n v D l) {E : Diagram b c} {l' : ℕ}
    (h' : HasSmoothing k b w E l') :
    HasSmoothing k n (v ++ w) (D.comp E) (l + l' + D.loops E) := by
  obtain ⟨hv, O, hO, hl, hX⟩ := h
  obtain ⟨hw, O', hO', hl', hY⟩ := h'
  obtain ⟨e, -⟩ := id hX
  subst e
  obtain ⟨i⟩ := nonempty_stack_oneSummand (sh := ComplexShape.up ℤ) (Or.inl rfl) 0 0
    (ShiftedDotted.of k O' 0) (ShiftedDotted.of k O 0)
  set S := stackObj (ShiftedDotted.of k O' 0) (ShiftedDotted.of k O 0)
  have hS : S.smoothing.toDiagram = D.comp E := by
    rw [toDiagram_stackObj, ShiftedDotted.smoothing_of, ShiftedDotted.smoothing_of, hO, hO']
  have hSl : S.smoothing.loopCount = l + l' + D.loops E := by
    rw [loopCount_stackObj, ShiftedDotted.smoothing_of, ShiftedDotted.smoothing_of, hO, hO', hl,
      hl']
    omega
  have hs : S.shift = 0 := by simp [S, shift_stackObj, ShiftedDotted.shift_of]
  refine ⟨by rw [wordCrossings_append, hv, hw], S.smoothing, hS, hSl, ?_⟩
  have e' : ((TangleKom.single (k := k) O' 0 0).stack (TangleKom.single O 0 0)).1 ≅
      (TangleKom.single (k := k) S.smoothing 0 0).1 :=
    i ≪≫ eqToIso (by rw [add_zero]) ≪≫
      oneSummandMapIso _ (ShiftedDotted.isoOfDiagram S _ rfl rfl hs)
  simpa using (isShiftEquiv_wordComplex_append n v w).trans
    ((IsShiftEquiv.stack rfl hY hX).trans (IsShiftEquiv.of_iso e'))

/-- Moves keep the smoothing. -/
theorem of_wordMove (h : HasSmoothing k n w D l) {w' : List PlanarPiece} (hm : WordMove n w' w)
    (hc : wordCrossings w' = 0) : HasSmoothing k n w' D l := by
  obtain ⟨hw, O, hO, hl, hX⟩ := h
  obtain ⟨d, hd, e⟩ := hm.exists_isShiftEquiv (k := k)
  obtain rfl : d = 0 := by omega
  exact ⟨hc, O, hO, hl, by simpa using e.trans hX⟩

/-- A cap below a word closes no circle. -/
theorem cons_cap (h : HasSmoothing k n w D l) {i : ℕ} (hi : i ≤ n) :
    HasSmoothing k (n + 2) (.cap i :: w) ((Diagram.capAt i hi).comp D) l := by
  have e : (Diagram.capAt i hi).loops D = 0 :=
    (TemperleyLiebB.capAtPartner_stack_spec hi D.isPairing).2.2
  simpa [e] using (cap hi).append h

/-- A cup above a word closes no circle. -/
theorem snoc_cup (h : HasSmoothing k n w D l) {i : ℕ} (hi : i ≤ b) :
    HasSmoothing k n (w ++ [.cup i]) (D.comp (Diagram.cupAt i hi)) l := by
  have e : D.loops (Diagram.cupAt i hi) = 0 := by
    rw [← Diagram.loops_flip, Diagram.cupAt, Diagram.flip_flip]
    exact (TemperleyLiebB.capAtPartner_stack_spec hi D.flip.isPairing).2.2
  simpa [e] using h.append (cup hi)

/-- The smoothing that determines the ranks of a closure. -/
theorem closingCircles_eq [Nontrivial k] {O O' : Smoothing n}
    (i : toHtpy.obj (TangleKom.single (k := k) O 0 0).1 ≅
      toHtpy.obj (TangleKom.single (k := k) O' 0 0).1) (Q : Smoothing n) :
    Fintype.card O.Loop + Q.closingCircles O = Fintype.card O'.Loop + Q.closingCircles O' := by
  obtain ⟨φ, hφ⟩ := (map_oneSummandHom_bijective (P := ShiftedDotted.of k O 0)
    (P' := ShiftedDotted.of k O' 0) 0).2 i.hom
  obtain ⟨ψ, hψ⟩ := (map_oneSummandHom_bijective (P := ShiftedDotted.of k O' 0)
    (P' := ShiftedDotted.of k O 0) 0).2 i.inv
  have hcomp : ∀ {X Y Z : ShiftedDotted k n} (f : X ⟶ Y) (g : Y ⟶ Z),
      oneSummandHom (c := ComplexShape.up ℤ) 0 f ≫ oneSummandHom 0 g =
        oneSummandHom 0 (f ≫ g) := fun f g => HomologicalComplex.hom_ext _ _ fun p => by
    funext x z
    exact Fintype.sum_subsingleton (fun _ : PLift (p = 0) => f ≫ g) x
  have hid : ∀ X : ShiftedDotted k n,
      oneSummandHom (c := ComplexShape.up ℤ) 0 (𝟙 X) = 𝟙 _ := fun X =>
    HomologicalComplex.hom_ext _ _ fun p => by
      funext x z
      obtain rfl : x = z := Subsingleton.elim (α := PLift (p = 0)) _ _
      exact (Mat_.id_apply_self ((oneSummand (ComplexShape.up ℤ) 0 X).X p) x).symm
  have h₁ : φ ≫ ψ = 𝟙 _ := (map_oneSummandHom_bijective 0).1 (by
    simp only [← hcomp, hid, Functor.map_comp, CategoryTheory.Functor.map_id] at hφ hψ ⊢
    rw [hφ, hψ]
    exact i.hom_inv_id)
  have h₂ : ψ ≫ φ = 𝟙 _ := (map_oneSummandHom_bijective 0).1 (by
    simp only [← hcomp, hid, Functor.map_comp, CategoryTheory.Functor.map_id] at hφ hψ ⊢
    rw [hφ, hψ]
    exact i.inv_hom_id)
  have key : ∀ j : ℤ, _ := fun j => ShiftedDotted.closingTrace_comm k Q j φ ψ
  simp only [h₁, h₂, ShiftedDotted.closingTrace_id, sub_zero] at key
  have h0 : (1 : k) ≠ 0 := one_ne_zero
  rcases lt_trichotomy (Fintype.card O.Loop + Q.closingCircles O)
      (Fintype.card O'.Loop + Q.closingCircles O') with h | h | h
  · have := key ((Fintype.card Q.Loop + (Fintype.card O'.Loop + Q.closingCircles O') : ℕ) : ℤ)
    rw [(coeff_loop_pow_top _).1, (coeff_loop_pow_top _).2 _ (by omega)] at this
    exact absurd this.symm h0
  · exact h
  · have := key ((Fintype.card Q.Loop + (Fintype.card O.Loop + Q.closingCircles O) : ℕ) : ℤ)
    rw [(coeff_loop_pow_top _).1, (coeff_loop_pow_top _).2 _ (by omega)] at this
    exact absurd this h0

/-- **The diagram and the circles are determined by the word.** -/
theorem unique [Nontrivial k] (h : HasSmoothing k n w D l) {D' : Diagram n b} {l' : ℕ}
    (h' : HasSmoothing k n w D' l') : D = D' ∧ l = l' := by
  obtain ⟨-, O, hO, hl, hX⟩ := h
  obtain ⟨-, O', hO', hl', hX'⟩ := h'
  obtain ⟨_, ⟨e⟩⟩ := hX.symm.trans hX'
  rw [show -(0 : ℤ) + 0 = 0 by simp, castTop_rfl] at e
  obtain ⟨z⟩ := nonempty_shift_zero (TangleKom.single (k := k) O' 0 0)
  let i := HomotopyCategory.isoOfHomotopyEquiv (e.trans (HomotopyEquiv.ofIso z))
  have h₁ := closingCircles_eq i O
  have h₂ := closingCircles_eq i O'
  have a₁ := O.two_mul_closingCircles_of_pair_eq O rfl
  have a₂ := O'.two_mul_closingCircles_of_pair_eq O' rfl
  have b₁ := O.two_mul_closingCircles_le O'
  have b₂ := O'.two_mul_closingCircles_le O
  refine ⟨?_, ?_⟩
  · have hp : O'.pair = O.pair := by
      by_contra hne
      have := O.two_mul_closingCircles_lt O' hne
      omega
    rw [← hO, ← hO']
    apply Subtype.ext
    funext x
    show (boundaryEquiv n b).symm (O.pair (boundaryEquiv n b x)) =
      (boundaryEquiv n b).symm (O'.pair (boundaryEquiv n b x))
    rw [hp]
  · change Fintype.card O.Loop = l at hl
    change Fintype.card O'.Loop = l' at hl'
    omega

end HasSmoothing

/-! ### Circles and saddles -/

/-- Away from four points, the two arcs of `y` and of `y'`, the two diagrams agree. -/
def AgreesOffArcs {n b : ℕ} (D D' : Diagram n b) (y y' : Fin n ⊕ Fin b) : Prop :=
  ∀ x, x ≠ y → x ≠ D.1 y → x ≠ y' → x ≠ D.1 y' → D'.1 x = D.1 x

/-- Two diagrams with circles, in both orders, have disks of the degree `δ` between them. -/
def IsApart (δ : ℤ) {n b : ℕ} (D : Diagram n b) (l : ℕ) (D' : Diagram n b) (l' : ℕ) : Prop :=
  ∀ O O' : Smoothing (n + b), O.toDiagram = D → O.loopCount = l → O'.toDiagram = D' →
    O'.loopCount = l' → (bareDisks O O').deg = δ ∧ (bareDisks O' O).deg = δ

theorem IsApart.symm {δ : ℤ} {n b : ℕ} {D D' : Diagram n b} {l l' : ℕ} (h : IsApart δ D l D' l') :
    IsApart δ D' l' D l :=
  fun O O' hO hl hO' hl' => (h O' O hO' hl' hO hl).symm

/-- Equal diagrams are apart by their circles. -/
theorem isApart_birth {n b : ℕ} (D : Diagram n b) (l l' : ℕ) : IsApart (l + l') D l D l' := by
  intro O O' hO hl hO' hl'
  have hp : O.pair = O'.pair := funext fun i => Smoothing.pair_eq_of_toDiagram (hO.trans hO'.symm) i
  have h1 := two_mul_arcCircles_of_pair_eq hp
  have h1' := two_mul_arcCircles_of_pair_eq hp.symm
  have h2 := two_mul_card_even O
  rw [deg_bareDisks, deg_bareDisks]
  change Fintype.card O.Loop = l at hl
  change Fintype.card O'.Loop = l' at hl'
  omega

/-- Different diagrams without circles agreeing off two arcs are apart by a saddle. -/
theorem isApart_of_agreesOffArcs {n b : ℕ} {D D' : Diagram n b} {x x' y y' : Fin n ⊕ Fin b}
    (hne : D ≠ D') (h : AgreesOffArcs D D' x x') (h' : AgreesOffArcs D' D y y') :
    IsApart (-1) D 0 D' 0 := by
  intro O O' hO hl hO' hl'
  have hoff : ∀ {O O' : Smoothing (n + b)} {D D' : Diagram n b} {x x' : Fin n ⊕ Fin b},
      O.toDiagram = D → O'.toDiagram = D' → D ≠ D' → AgreesOffArcs D D' x x' →
      2 * arcCircles O O' + 2 = n + b := by
    intro O O' D D' x x' hO hO' hne h
    refine two_mul_arcCircles_of_two_arcs (a := boundaryEquiv n b x) (b := boundaryEquiv n b x')
      (fun e => hne ?_) fun q h₁ h₂ h₃ h₄ => ?_
    · rw [← hO, ← hO']
      apply Subtype.ext
      funext z
      show (boundaryEquiv n b).symm (O.pair (boundaryEquiv n b z)) =
        (boundaryEquiv n b).symm (O'.pair (boundaryEquiv n b z))
      rw [e]
    · obtain ⟨z, rfl⟩ := (boundaryEquiv n b).surjective q
      rw [Smoothing.pair_boundaryEquiv_of_toDiagram hO] at h₂ h₄
      rw [Smoothing.pair_boundaryEquiv_of_toDiagram hO,
        Smoothing.pair_boundaryEquiv_of_toDiagram hO',
        h z (fun e => h₁ (e ▸ rfl)) (fun e => h₂ (e ▸ rfl)) (fun e => h₃ (e ▸ rfl))
          fun e => h₄ (e ▸ rfl)]
  have h1 := hoff hO hO' hne h
  have h1' := hoff hO' hO hne.symm h'
  have h2 := two_mul_card_even O
  rw [deg_bareDisks, deg_bareDisks]
  change Fintype.card O.Loop = 0 at hl
  change Fintype.card O'.Loop = 0 at hl'
  omega

/-- A cup and the cap on it close one circle. -/
theorem cupAt_comp_capAt_self {m j : ℕ} (hj : j ≤ m) :
    (Diagram.cupAt j hj).comp (Diagram.capAt j hj) = Diagram.id m ∧
      (Diagram.cupAt j hj).loops (Diagram.capAt j hj) = 1 := by
  classical
  have fl : ∀ i, (Diagram.cupAt j hj).1 (Sum.inl i) = Sum.inr (skipTwo j i) := fun _ => rfl
  have fr : ∀ i, (Diagram.cupAt j hj).1 (Sum.inr (skipTwo j i)) = Sum.inl i := fun i =>
    congrArg Sum.swap (TemperleyLiebB.capAtPartner_inl_skipTwo hj i)
  have hJ : (Diagram.cupAt j hj).1 (Sum.inr ⟨j, by omega⟩) = Sum.inr ⟨j + 1, by omega⟩ :=
    congrArg Sum.swap (TemperleyLiebB.capAtPartner_inl_left hj)
  have hs₀ : ∀ i : Fin m, skipTwo j i ≠ (⟨j, by omega⟩ : Fin (m + 2)) := fun i e =>
    TemperleyLiebB.skipTwo_ne_left j i (congrArg Fin.val e)
  have hs₁ : ∀ i : Fin m, skipTwo j i ≠ (⟨j + 1, by omega⟩ : Fin (m + 2)) := fun i e =>
    TemperleyLiebB.skipTwo_ne_right j i (congrArg Fin.val e)
  have key := TemperleyLiebB.stack_capAtPartner_eq (m := m) hj (Diagram.cupAt j hj).isPairing
    (Diagram.id m).isPairing fun x => ?_
  · rw [if_pos hJ] at key
    exact ⟨Subtype.ext (congrArg Prod.fst key :), congrArg Prod.snd key⟩
  · rcases x with i | i
    · show Sum.inr (skipTwo j i) = _
      simp [TemperleyLiebB.splice, fl, hs₀, hs₁]
    · show Sum.inl i = _
      simp [TemperleyLiebB.splice, fr, hs₀, hs₁]

/-- A cap and a cup above a diagram, not on one arc, change it at two arcs only. -/
theorem hook_above {n m j : ℕ} (hj : j ≤ m) (D : Diagram n (m + 2))
    (h : D.1 (Sum.inr ⟨j, by omega⟩) ≠ Sum.inr ⟨j + 1, by omega⟩) :
    let D' := (D.comp (Diagram.capAt j hj)).comp (Diagram.cupAt j hj)
    D ≠ D' ∧ (∃ x x', AgreesOffArcs D D' x x') ∧ ∃ y y', AgreesOffArcs D' D y y' := by
  classical
  intro D'
  let J : Fin n ⊕ Fin (m + 2) := Sum.inr ⟨j, by omega⟩
  let J' : Fin n ⊕ Fin (m + 2) := Sum.inr ⟨j + 1, by omega⟩
  obtain ⟨g, hg, hstack⟩ := TemperleyLiebB.exists_stack_capAtPartner hj D.isPairing
  have hg' : (D.comp (Diagram.capAt j hj)).1 = g := congrArg Prod.fst hstack
  obtain ⟨hA, hB, -⟩ := TemperleyLiebB.capAtPartner_stack_spec hj
    (D.comp (Diagram.capAt j hj)).flip.isPairing
  have hD' : D' = ((Diagram.capAt j hj).comp (D.comp (Diagram.capAt j hj)).flip).flip := by
    rw [Diagram.flip_comp, Diagram.flip_flip]
    rfl
  have e₁ : D'.1 J = J' := by
    rw [hD']
    exact congrArg Sum.swap hA
  have e₂ : ∀ z, D'.1 (Sum.map id (skipTwo j) z) =
      TemperleyLiebB.splice D.1 J J' (Sum.map id (skipTwo j) z) := fun z => by
    rw [← hg z, hD', ← hg']
    have hsw : ∀ z : Fin n ⊕ Fin m,
        Sum.swap (Sum.map (skipTwo j) id z.swap) = Sum.map id (skipTwo j) z := fun z => by
      cases z <;> rfl
    rcases z with i | i
    · exact (congrArg Sum.swap (hB (Sum.inr i))).trans (hsw _)
    · exact (congrArg Sum.swap (hB (Sum.inl i))).trans (hsw _)
  have inv : ∀ x, D.1 (D.1 x) = x := D.isPairing.1
  have hpt : ∀ x, x ≠ J → x ≠ J' → D'.1 x = TemperleyLiebB.splice D.1 J J' x := fun x h₁ h₂ => by
    rcases TemperleyLiebB.sumMap_skipTwo_cases hj x with rfl | rfl | ⟨z, rfl⟩
    exacts [absurd rfl h₁, absurd rfl h₂, e₂ z]
  have hJJ : J ≠ J' := fun e => by simp [J, J', Fin.ext_iff] at e
  have hoff : AgreesOffArcs D D' J J' := fun x h₁ h₂ h₃ h₄ => by
    rw [hpt x h₁ h₃, TemperleyLiebB.splice, if_neg (by simp [h₁, h₃]),
      if_neg fun e => h₂ (by rw [← e, inv]), if_neg fun e => h₄ (by rw [← e, inv])]
  have hm : D'.1 (D.1 J) = D.1 J' := by
    have h₁ : D.1 J ≠ J := D.2.2.1 J
    rw [hpt _ h₁ h, TemperleyLiebB.splice, if_neg (fun e => e.elim h₁ h), if_pos (inv J)]
  refine ⟨fun e => h ?_, ⟨J, J', hoff⟩, ⟨J, D.1 J, fun x h₁ h₂ h₃ h₄ => ?_⟩⟩
  · rw [e]
    exact e₁
  · rw [e₁] at h₂
    rw [hm] at h₄
    exact (hoff x h₁ h₃ h₂ h₄).symm

namespace HasSmoothing

variable {n b m : ℕ} {v w : List PlanarPiece} {D : Diagram n b} {l : ℕ}

/-- A small circle inside a word. -/
theorem insert_circle {D₁ : Diagram n m} {l₁ : ℕ} (hv : HasSmoothing k n v D₁ l₁)
    {D₂ : Diagram m b} {l₂ : ℕ} (hw : HasSmoothing k m w D₂ l₂) {j : ℕ} (hj : j ≤ m) :
    HasSmoothing k n (v ++ [.cup j, .cap j] ++ w) (D₁.comp D₂)
      (l₁ + l₂ + D₁.loops D₂ + 1) := by
  obtain ⟨e, el⟩ := cupAt_comp_capAt_self hj
  have hc := (cup (k := k) hj).append (cap hj)
  rw [e, el] at hc
  have h := (hv.append hc).append hw
  rw [Diagram.comp_id, Diagram.loops_id_right] at h
  rw [show l₁ + l₂ + D₁.loops D₂ + 1 = l₁ + (0 + 0 + 1) + 0 + l₂ + D₁.loops D₂ by omega]
  exact h

/-- **A saddle at the top**: a word without circles, and the same with a cap and a cup on top,
also without circles. -/
theorem isApart_saddle_above [Nontrivial k] {j : ℕ} (hj : j ≤ m) {D : Diagram n (m + 2)}
    (h : HasSmoothing k n w D 0) {D' : Diagram n (m + 2)}
    (h' : HasSmoothing k n (w ++ [.cap j, .cup j]) D' 0) : IsApart (-1) D 0 D' 0 := by
  classical
  have hc := (h.append (cap hj)).snoc_cup hj
  rw [List.append_assoc] at hc
  obtain ⟨rfl, hl⟩ := h'.unique hc
  obtain ⟨g, -, hg⟩ := TemperleyLiebB.exists_stack_capAtPartner hj D.isPairing
  have hs : D.loops (Diagram.capAt j hj) =
      if D.1 (Sum.inr ⟨j, by omega⟩) = Sum.inr ⟨j + 1, by omega⟩ then 1 else 0 :=
    congrArg Prod.snd hg
  have hJ : D.1 (Sum.inr ⟨j, by omega⟩) ≠ Sum.inr ⟨j + 1, by omega⟩ := fun e => by
    rw [hs, if_pos e] at hl
    omega
  obtain ⟨hne, ⟨x, x', ho⟩, y, y', ho'⟩ := hook_above hj D hJ
  exact isApart_of_agreesOffArcs hne ho ho'

/-- Reflecting two diagrams keeps their distance. -/
theorem agreesOffArcs_flip {D D' : Diagram n b} {x x' : Fin n ⊕ Fin b}
    (h : AgreesOffArcs D D' x x') : AgreesOffArcs D.flip D'.flip x.swap x'.swap := by
  intro z h₁ h₂ h₃ h₄
  show Sum.swap (D'.1 z.swap) = Sum.swap (D.1 z.swap)
  refine congrArg Sum.swap (h _ ?_ ?_ ?_ ?_)
  all_goals intro e
  · exact h₁ (by rw [← e, Sum.swap_swap])
  · exact h₂ (by show z = Sum.swap (D.1 x.swap.swap); rw [Sum.swap_swap, ← e, Sum.swap_swap])
  · exact h₃ (by rw [← e, Sum.swap_swap])
  · exact h₄ (by show z = Sum.swap (D.1 x'.swap.swap); rw [Sum.swap_swap, ← e, Sum.swap_swap])

/-- **A saddle at the bottom.** -/
theorem isApart_saddle_below [Nontrivial k] {j : ℕ} (hj : j ≤ m) {D : Diagram (m + 2) b}
    (h : HasSmoothing k (m + 2) w D 0) {D' : Diagram (m + 2) b}
    (h' : HasSmoothing k (m + 2) ([.cap j, .cup j] ++ w) D' 0) : IsApart (-1) D 0 D' 0 := by
  classical
  have hc := ((cup (k := k) hj).append h).cons_cap hj
  obtain ⟨rfl, hl⟩ := h'.unique hc
  have hf : (Diagram.cupAt j hj).loops D = D.flip.loops (Diagram.capAt j hj) := by
    rw [← Diagram.loops_flip, Diagram.cupAt, Diagram.flip_flip]
  obtain ⟨g, -, hg⟩ := TemperleyLiebB.exists_stack_capAtPartner hj D.flip.isPairing
  have hs : D.flip.loops (Diagram.capAt j hj) =
      if D.flip.1 (Sum.inr ⟨j, by omega⟩) = Sum.inr ⟨j + 1, by omega⟩ then 1 else 0 :=
    congrArg Prod.snd hg
  have hJ : D.flip.1 (Sum.inr ⟨j, by omega⟩) ≠ Sum.inr ⟨j + 1, by omega⟩ := fun e => by
    rw [hf, hs, if_pos e] at hl
    omega
  obtain ⟨hne, ⟨x, x', ho⟩, y, y', ho'⟩ := hook_above hj D.flip hJ
  have e : ((D.flip.comp (Diagram.capAt j hj)).comp (Diagram.cupAt j hj)).flip =
      (Diagram.capAt j hj).comp ((Diagram.cupAt j hj).comp D) := by
    rw [Diagram.flip_comp, Diagram.flip_comp, Diagram.flip_flip, Diagram.cupAt, Diagram.flip_flip]
  have ho := agreesOffArcs_flip ho
  have ho' := agreesOffArcs_flip ho'
  rw [Diagram.flip_flip, e] at ho ho'
  refine isApart_of_agreesOffArcs (fun e' => hne ?_) ho ho'
  rw [← Diagram.flip_flip ((D.flip.comp (Diagram.capAt j hj)).comp (Diagram.cupAt j hj)), e, ← e']

end HasSmoothing

end FoamCat

end
