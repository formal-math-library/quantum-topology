/-
The complex of a tower is the complex of its word with a shift, crossing by crossing and point by
point.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.SpotEquiv
import Canon.Lemmas.FoamCategories.Kirby.RegionHoms

/-!
# Crossings and points of towers and words

The complex of a tower is isomorphic to the complex of the word of its stages, shifted by the sums
of their shifts.  The isomorphism keeps all crossings and all points of the stages.

## Main definitions

* `FoamCat.towerWordIso`: towers as words.

## Main results

* `FoamCat.keeps_towerWordIso`, `FoamCat.spotEquiv_tower`: crossings and points of the stages.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n a b c : ℕ}

theorem bottomDot_shift (X : TangleKom k (n + b)) (y : ℕ) (h q : ℤ) :
    (bottomDot X y).shift h q = bottomDot (X.shift h q) y := by
  unfold bottomDot
  split_ifs <;> rfl

/-- The spots of a word with `m` pieces. -/
abbrev WordPlace (m : ℕ) : Type := {x : WordSpot // x.IsIn m}

/-- Shifted factors stack. -/
theorem spotEquiv_splitShift {ι κ : Type} {X : TangleKom k (b + c)} {Y : TangleKom k (a + b)}
    (A : ι → Spot X) (B : κ → Spot Y) {h h' H q q' Q : ℤ} (eh : h + h' = H) (eq : q + q' = Q) :
    SpotEquiv True
      (Sum.elim (fun i => ((A i).shift h q).upper (Y.shift h' q')) fun j =>
        Spot.lower (X.shift h q) ((B j).shift h' q'))
      fun i => (Sum.elim (fun i => (A i).upper Y) (fun j => Spot.lower X (B j)) i).shift H Q :=
  .of_iso (splitShiftIso X Y eh eq) fun
    | .inl i => keeps_splitShiftIso_upper Y eh eq (A i)
    | .inr j => keeps_splitShiftIso_lower X eh eq (B j)

/-- A word is the stack of its two parts. -/
theorem spotEquiv_wordSplit {ι κ : Type} (n : ℕ) (v w : List PlanarPiece) (A : ι → WordSpot)
    {B : κ → WordSpot} (hB : ∀ j, (B j).IsIn v.length) :
    SpotEquiv True
      (Sum.elim (fun i => wordSpot k n (v ++ w) ((A i).up v.length)) fun j =>
        wordSpot k n (v ++ w) (B j))
      (Sum.elim (fun i => (wordSpot k (wordAfter n v) w (A i)).upper (wordComplex k n v)) fun j =>
        Spot.lower (wordComplex k (wordAfter n v) w) (wordSpot k n v (B j))) :=
  ⟨(wordAfter_append n v w).symm, (wordSplit k n v w _).hom, (wordSplit k n v w _).inv,
    .of_iso _ fun
      | .inl i => keeps_wordSplit_upper n v w _ (A i)
      | .inr j => keeps_wordSplit_lower n v w _ (hB j)⟩

/-- The number of pieces below the stage number `j`. -/
def stageOffset (S : List TowerStage) (j : ℕ) : ℕ := (stagesWord (S.take j)).length

/-- The spots of the stages of a tower. -/
abbrev StagePlace (S : List TowerStage) : Type :=
  {p : ℕ × WordSpot // ∃ s, S[p.1]? = some s ∧ p.2.IsIn s.word.length}

theorem WordSpot.up_zero (x : WordSpot) : x.up 0 = x := by
  rcases x with _ | ⟨_, _⟩ <;> rfl

theorem WordSpot.up_up (x : WordSpot) (l m : ℕ) : (x.up l).up m = x.up (m + l) := by
  rcases x with p | ⟨p, _⟩ <;> simp [WordSpot.up, Nat.add_assoc, Nat.add_comm l m]

/-- Straight strands with a shift have no differential. -/
theorem shift_single_d (O : Smoothing n) (h q i j : ℤ) (x : (((TangleKom.single (k := k) O
    0 0).shift h q).1.X i).ι) (y : (((TangleKom.single (k := k) O 0 0).shift h q).1.X j).ι) :
    ((TangleKom.single (k := k) O 0 0).shift h q).1.d i j x y = 0 :=
  (ShiftedDotted.shiftBy k n q).map_zero _ _

/-- A stage is its word with the shifts of the stage. -/
def stageWordIso (n : ℕ) : ∀ s : TowerStage,
    (s.toKom k n).1 ≅ ((wordComplex k n s.word).shift s.hShift s.qShift).1
  | (h, q, []) => HomologicalComplex.isoOfSummandEquiv
      (K := (TangleKom.single (k := k) (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) h q).1)
      (L := ((TangleKom.single (k := k) (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))
        0 0).shift h q).1)
      (fun _ =>
        { toFun := fun x => ⟨sub_eq_zero.2 x.down⟩
          invFun := fun x => ⟨sub_eq_zero.1 x.down⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })
      (fun _ _ => eqToIso (ShiftedDotted.eq_of_obj_eq rfl (zero_add q).symm))
      fun i j _ _ _ => Limits.zero_comp.trans
        ((congrArg (_ ≫ ·) (shift_single_d _ h q i j _ _)).trans Limits.comp_zero).symm
  | (_, _, _ :: _) => Iso.refl _

/-- Stacks of complexes with shifts, the number of points on top of the upper one renamed. -/
def stackShiftIso {b' : ℕ} (hc : c = b') {X : TangleKom k (b + c)} {Y W : TangleKom k (a + b)}
    {Z : TangleKom k (b + b')} {h h' H q q' Q : ℤ} (eh : h + h' = H) (eq : q + q' = Q)
    (e : (castTop hc X).1 ≅ (Z.shift h q).1) (σ : Y.1 ≅ (W.shift h' q').1) :
    (castTop hc (X.stack Y)).1 ≅ ((Z.stack W).shift H Q).1 := by
  subst hc
  exact stackMapIso e σ ≪≫ splitShiftIso Z W eh eq

/-- Renaming the points on top of the upper factor. -/
def castStackIso {b' : ℕ} (h : c = b') (X : TangleKom k (b + c)) (Y : TangleKom k (a + b)) :
    ((castTop h X).stack Y).1 ≅ (castTop h (X.stack Y)).1 := by
  subst h
  exact Iso.refl _

/-- A word cut in two. -/
def wordCutIso {W v w : List PlanarPiece} (e : W = v ++ w) (hb : wordAfter n W = b)
    (hb' : wordAfter (wordAfter n v) w = b) :
    ((castTop hb' (wordComplex k (wordAfter n v) w)).stack (wordComplex k n v)).1 ≅
      (castTop hb (wordComplex k n W)).1 := by
  subst e hb
  exact castStackIso hb' _ _ ≪≫ (wordSplit k n v w hb').symm

theorem eq_append_drop_of_stagesWord {s : TowerStage} {T : List TowerStage} {W : List PlanarPiece}
    (h : stagesWord (s :: T) = W) : W = s.word ++ W.drop s.word.length := by
  subst h
  exact congrArg (s.word ++ ·) (List.drop_left).symm

/-- **A tower is its word with a shift**, stage by stage. -/
def towerWordIso : ∀ {n b : ℕ} {T : List TowerStage} (_ : T ≠ []) (hT : towerAfter n T = b)
    {W : List PlanarPiece} (_ : stagesWord T = W) (hb : wordAfter n W = b) {H : ℤ}
    (_ : stagesHShift T = H) {Q : ℤ} (_ : stagesQShift T = Q),
    (castTop hT (towerComplex k n T)).1 ≅ ((castTop hb (wordComplex k n W)).shift H Q).1
  | n, b, [s], _, hT, W, hW, hb, H, hH, Q, hQ => by
    obtain rfl : s.word = W := (List.append_nil _).symm.trans hW
    obtain rfl : s.hShift = H := (add_zero _).symm.trans hH
    obtain rfl : s.qShift = Q := (add_zero _).symm.trans hQ
    subst hT
    exact stageWordIso n s
  | n, b, s :: t :: R, _, hT, W, hW, hb, H, hH, Q, hQ =>
    have e : W = s.word ++ W.drop s.word.length := eq_append_drop_of_stagesWord hW
    stackShiftIso hT (h := H - s.hShift) (sub_add_cancel _ _) (q := Q - s.qShift)
      (sub_add_cancel _ _) (towerWordIso (T := t :: R) (List.cons_ne_nil _ _) hT
        (W := W.drop s.word.length) (List.append_cancel_left (hW.trans e))
        (by rw [← wordAfter_append, ← e]; exact hb)
        (eq_sub_of_add_eq' hH) (eq_sub_of_add_eq' hQ)) (stageWordIso n s) ≪≫
      shiftMapIso (wordCutIso e hb _) H Q

theorem stackMapIso_hom {X X' : TangleKom k (b + c)} {Y Y' : TangleKom k (a + b)} (e : X.1 ≅ X'.1)
    (σ : Y.1 ≅ Y'.1) : (stackMapIso e σ).hom = stackHom e.hom σ.hom :=
  congrArg (boundedAboveMap isSlotAdditive_stackOp (Or.inl rfl) (boundedAbove_stackFamily X.2 Y.2)
    (boundedAbove_stackFamily X'.2 Y'.2)) (funext fun
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl)

section Stack

variable {b' : ℕ} {hc : c = b'} {X : TangleKom k (b + c)} {Y W : TangleKom k (a + b)}
  {Z : TangleKom k (b + b')} {h h' H q q' Q : ℤ}

theorem Keeps.stackShiftIso_upper {e : (castTop hc X).1 ≅ (Z.shift h q).1} {s : Spot X} {t : Spot Z}
    (he : Keeps e.hom (s.castTop hc) (t.shift h q)) (σ : Y.1 ≅ (W.shift h' q').1) (eh : h + h' = H)
    (eq : q + q' = Q) : Keeps (stackShiftIso hc eh eq e σ).hom ((s.upper Y).castTop hc)
      ((t.upper W).shift H Q) := by
  subst hc
  simp only [Spot.castTop_rfl] at *
  have h₁ := he.upper σ.hom
  rw [← stackMapIso_hom] at h₁
  exact h₁.comp (keeps_splitShiftIso_upper W eh eq t)

theorem Keeps.stackShiftIso_lower (e : (castTop hc X).1 ≅ (Z.shift h q).1) {s : Spot Y} {t : Spot W}
    {σ : Y.1 ≅ (W.shift h' q').1} (hσ : Keeps σ.hom s (t.shift h' q')) (eh : h + h' = H)
    (eq : q + q' = Q) : Keeps (stackShiftIso hc eh eq e σ).hom ((Spot.lower X s).castTop hc)
      ((Spot.lower Z t).shift H Q) := by
  subst hc
  simp only [Spot.castTop_rfl] at *
  have h₁ := hσ.lower e.hom
  rw [← stackMapIso_hom] at h₁
  exact h₁.comp (keeps_splitShiftIso_lower Z eh eq t)

end Stack

theorem keeps_castStackIso_upper {b' : ℕ} (h : c = b') {X : TangleKom k (b + c)}
    (Y : TangleKom k (a + b)) (s : Spot X) :
    Keeps (castStackIso h X Y).hom ((s.castTop h).upper Y) ((s.upper Y).castTop h) := by
  subst h
  simp only [Spot.castTop_rfl]
  exact Keeps.id _

theorem keeps_castStackIso_lower {b' : ℕ} (h : c = b') (X : TangleKom k (b + c))
    {Y : TangleKom k (a + b)} (s : Spot Y) :
    Keeps (castStackIso h X Y).hom (.lower (castTop h X) s) ((Spot.lower X s).castTop h) := by
  subst h
  simp only [Spot.castTop_rfl]
  exact Keeps.id _

section Cut

variable {W v w : List PlanarPiece} (e : W = v ++ w) (hb : wordAfter n W = b)
  (hb' : wordAfter (wordAfter n v) w = b)

theorem keeps_wordCutIso_upper (x : WordSpot) : Keeps (wordCutIso (k := k) e hb hb').hom
    (((wordSpot k (wordAfter n v) w x).castTop hb').upper (wordComplex k n v))
    ((wordSpot k n W (x.up v.length)).castTop hb) := by
  subst e hb
  rw [Spot.castTop_rfl]
  exact (keeps_castStackIso_upper hb' _ _).comp (keeps_wordSplit_upper n v w hb' x).inv

theorem keeps_wordCutIso_lower {x : WordSpot} (hx : x.IsIn v.length) :
    Keeps (wordCutIso (k := k) e hb hb').hom
      (.lower (castTop hb' (wordComplex k (wordAfter n v) w)) (wordSpot k n v x))
      ((wordSpot k n W x).castTop hb) := by
  subst e hb
  rw [Spot.castTop_rfl]
  exact (keeps_castStackIso_lower hb' _ _).comp (keeps_wordSplit_lower n v w hb' hx).inv

end Cut

theorem keeps_stageWordIso (n : ℕ) : ∀ (s : TowerStage) {x : WordSpot} (_ : x.IsIn s.word.length),
    Keeps (stageWordIso (k := k) n s).hom (stageSpot k n s x)
      ((wordSpot k n s.word x).shift s.hShift s.qShift)
  | (_, _, []), .inl _, hx => absurd hx (Nat.not_lt_zero _)
  | (_, _, []), .inr (_ + 1, _), hx => absurd hx (Nat.not_succ_le_zero _)
  | (h, q, []), .inr (0, y), _ => by
    have e : (wordSpot k n [] (.inr (0, y))).shift h q =
        .inr (bottomDot ((wordComplex k n []).shift h q) y) := by
      rw [wordSpot_bottom]
      exact congrArg Sum.inr (bottomDot_shift _ _ _ _)
    exact (congrArg (Keeps _ _) e).mpr (keeps_bottomDot rfl (stageWordIso n (h, q, [])).hom y)
  | (_, _, _ :: _), .inl _, _ => Keeps.id _
  | (_, _, _ :: _), .inr _, _ => Keeps.id _

theorem keeps_shiftMapIso {X Y : TangleKom k n} {e : X.1 ≅ Y.1} {s : Spot X} {t : Spot Y}
    (h : Keeps e.hom s t) (r q : ℤ) :
    Keeps (shiftMapIso e r q).hom (s.shift r q) (t.shift r q) :=
  h.shiftHom r q

/-- The isomorphism of a tower and its word keeps all spots of the stages. -/
theorem keeps_towerWordIso : ∀ {n b : ℕ} {T : List TowerStage} (h : T ≠ [])
    (hT : towerAfter n T = b) {W : List PlanarPiece} (hW : stagesWord T = W)
    (hb : wordAfter n W = b) {H : ℤ} (hH : stagesHShift T = H) {Q : ℤ} (hQ : stagesQShift T = Q)
    {j : ℕ} {s : TowerStage} (_ : T[j]? = some s) {x : WordSpot} (_ : x.IsIn s.word.length),
    Keeps (towerWordIso (k := k) h hT hW hb hH hQ).hom ((towerSpot k n T j x).castTop hT)
      (((wordSpot k n W (x.up (stageOffset T j))).castTop hb).shift H Q)
  | n, b, [s], _, hT, W, hW, hb, H, hH, Q, hQ, 0, t, ht, x, hx => by
    obtain rfl : s = t := Option.some_injective _ ht
    obtain rfl : s.word = W := (List.append_nil _).symm.trans hW
    obtain rfl : s.hShift = H := (add_zero _).symm.trans hH
    obtain rfl : s.qShift = Q := (add_zero _).symm.trans hQ
    subst hT
    have e : (towerSpot k n [s] 0 x).castTop rfl = stageSpot k n s x :=
      (Spot.castTop_rfl _).trans (towerSpot_singleton n s 0 x)
    have e' : (wordSpot k n s.word (x.up 0)).castTop hb = wordSpot k n s.word x :=
      (Spot.castTop_rfl _).trans (congrArg _ (WordSpot.up_zero x))
    exact (congrArg₂ (fun y z => Keeps (stageWordIso n s).hom y (Spot.shift z s.hShift s.qShift))
      e e').mpr (keeps_stageWordIso n s hx)
  | n, b, s :: t :: R, _, hT, W, hW, hb, H, hH, Q, hQ, 0, u, hu, x, hx => by
    obtain rfl : s = u := Option.some_injective _ hu
    have h₁ := Keeps.stackShiftIso_lower (hc := hT) (towerWordIso (T := t :: R)
      (List.cons_ne_nil _ _) hT (W := W.drop s.word.length)
      (List.append_cancel_left (hW.trans (eq_append_drop_of_stagesWord hW)))
      (by rw [← wordAfter_append, ← eq_append_drop_of_stagesWord hW]; exact hb)
      (eq_sub_of_add_eq' hH) (eq_sub_of_add_eq' hQ)) (keeps_stageWordIso (k := k) n s hx)
      (sub_add_cancel _ _) (sub_add_cancel _ _)
    rw [towerSpot_cons_zero, show stageOffset (s :: t :: R) 0 = 0 from rfl, WordSpot.up_zero]
    exact h₁.comp (keeps_shiftMapIso (keeps_wordCutIso_lower _ hb _ hx) H Q)
  | n, b, s :: t :: R, _, hT, W, hW, hb, H, hH, Q, hQ, j + 1, u, hu, x, hx => by
    have ih := keeps_towerWordIso (T := t :: R) (List.cons_ne_nil _ _) hT
      (W := W.drop s.word.length)
      (List.append_cancel_left (hW.trans (eq_append_drop_of_stagesWord hW)))
      (by rw [← wordAfter_append, ← eq_append_drop_of_stagesWord hW]; exact hb)
      (eq_sub_of_add_eq' hH) (eq_sub_of_add_eq' hQ) (j := j) hu hx
    have h₁ := ih.stackShiftIso_upper (stageWordIso n s) (sub_add_cancel _ _) (sub_add_cancel _ _)
    have e : x.up (stageOffset (s :: t :: R) (j + 1)) =
        (x.up (stageOffset (t :: R) j)).up s.word.length := by
      rw [WordSpot.up_up]
      exact congrArg (x.up ·) (List.length_append ..)
    rw [towerSpot_cons_succ, e]
    exact h₁.comp (keeps_shiftMapIso (keeps_wordCutIso_upper _ hb _ _) H Q)

/-- Renaming the points on top before or after a shift. -/
def castShiftIso {b' : ℕ} (h : b = b') (X : TangleKom k (a + b)) (H Q : ℤ) :
    ((castTop h X).shift H Q).1 ≅ (castTop h (X.shift H Q)).1 := by
  subst h
  exact Iso.refl _

theorem keeps_castShiftIso {b' : ℕ} (h : b = b') {X : TangleKom k (a + b)} (H Q : ℤ) (s : Spot X) :
    Keeps (castShiftIso h X H Q).hom ((s.castTop h).shift H Q) ((s.shift H Q).castTop h) := by
  subst h
  rw [Spot.castTop_rfl, Spot.castTop_rfl]
  exact Keeps.id _

variable (k) in
/-- **A tower is the word of its stages with a shift.** -/
theorem spotEquiv_tower {S : List TowerStage} (hS : S ≠ []) {W : List PlanarPiece}
    (hW : W = stagesWord S) : SpotEquiv True (fun p : StagePlace S => towerSpot k n S p.1.1 p.1.2)
      fun p : StagePlace S => (wordSpot k n W (p.1.2.up (stageOffset S p.1.1))).shift
        (stagesHShift S) (stagesQShift S) := by
  subst hW
  have hb := wordAfter_stagesWord n S
  refine ⟨hb, _, _, .of_iso (towerWordIso hS rfl rfl hb rfl rfl ≪≫ castShiftIso hb _ _ _)
    fun ⟨⟨j, x⟩, s, hs, hx⟩ => ?_⟩
  have h := keeps_towerWordIso (k := k) hS rfl rfl hb rfl rfl hs hx
  rw [Spot.castTop_rfl] at h
  exact h.comp (keeps_castShiftIso hb _ _ _)

end FoamCat

end
