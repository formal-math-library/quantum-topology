/-
Maps from a crossing web cut at its middle into the web in the other order.
-/
import Canon.Lemmas.FoamCategories.CrossingLine.ClosedTrace
import Canon.Lemmas.FoamCategories.CrossingLine.Middle
import Canon.Lemmas.FoamCategories.CrossingLine.SplitMaps

/-!
# The cut web against the web in the other order

The resolution with the lower rung `t` is cut at its middle, and the target has its rungs in the
other order, `c` first.  Glued along the four corners they leave the alphabets `l` and `m`, `m'`
of the middles, `r` and `w` on the lower side and `u` and `u''` on the upper one, with the rows
`e(u'' + u + m') - e(w + r + m)`.  Over the ring of `l`, `m`, `m'` and the unions `w + r`, `u'' + u`
these are free, so the maps from the cut web are copies of the quotient of that ring by the rows.

## Main definitions

* `FoamCat.GluedRing`: the ring of the seven alphabets modulo the rows.
* `FoamCat.cutGlued`, `FoamCat.otherGlued`: the maps of the two webs to it.

## Main results

* `FoamCat.exists_splitModules`: **the maps as copies**.
-/

open MvPolynomial
open scoped TensorProduct

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {q n p t c s s' : ℕ}

/-- Values of the closed ring at a map of the seven alphabets. -/
theorem alphabetPoly_closedHom {T : Type*} [CommRing T] (f : OpenRing k q n t c s s' →+* T)
    (hp : c + t ≤ p) (hp' : s' + s ≤ p) :
    alphabetPoly (fun j : Fin p => f (closedHom k q n p t c s s' (X ⟨3, j⟩))) =
        alphabetPoly (fun i : Fin c => f (X ⟨4, i⟩)) *
          alphabetPoly (fun i : Fin t => f (X ⟨3, i⟩)) ∧
      alphabetPoly (fun j : Fin p => f (closedHom k q n p t c s s' (X ⟨4, j⟩))) =
        alphabetPoly (fun i : Fin s' => f (X ⟨6, i⟩)) *
          alphabetPoly fun i : Fin s => f (X ⟨5, i⟩) := by
  constructor
  · rw [← alphabetPoly_unionAlphabet _ _ hp]
    exact congrArg alphabetPoly (Eq.trans (funext fun j => by simp [closedHom])
      (map_unionAlphabet f _ _))
  · rw [← alphabetPoly_unionAlphabet _ _ hp']
    exact congrArg alphabetPoly (Eq.trans (funext fun j => by simp [closedHom])
      (map_unionAlphabet f _ _))

/-- The image of the rows. -/
theorem map_closedRow {T : Type*} [CommRing T] (f : OpenRing k q n t c s s' →+* T)
    (j : Fin (p + n)) :
    f (closedHom k q n p t c s s' (closedRow k q n p j)) =
      unionAlphabet (p + n) (fun i => f (closedHom k q n p t c s s' (X ⟨4, i⟩)))
          (fun i : Fin n => f (X ⟨2, i⟩)) j -
        unionAlphabet (p + n) (fun i => f (closedHom k q n p t c s s' (X ⟨3, i⟩)))
          (fun i : Fin n => f (X ⟨1, i⟩)) j := by
  have e : ∀ (x : Fin p → ClosedRing k q n p) (y : Fin n → ClosedRing k q n p),
      f (closedHom k q n p t c s s' (unionAlphabet (p + n) x y j)) =
        unionAlphabet (p + n) (fun i => f (closedHom k q n p t c s s' (x i)))
          (fun i => f (closedHom k q n p t c s s' (y i))) j := fun x y =>
    congrFun (map_unionAlphabet (f.comp (closedHom k q n p t c s s').toRingHom) x y) j
  rw [closedRow, map_sub, map_sub, e, e]
  congr 2 <;> funext i <;> exact congrArg f (aeval_X _ _)

/-- Equal generating polynomials give equal unions. -/
theorem unionAlphabet_congr {A : Type*} [CommRing A] {α β γ δ m : ℕ} {u : Fin α → A}
    {w : Fin β → A} {u' : Fin γ → A} {w' : Fin δ → A}
    (h : alphabetPoly u * alphabetPoly w = alphabetPoly u' * alphabetPoly w') :
    unionAlphabet m u w = unionAlphabet m u' w' :=
  funext fun j => congrArg (fun P : Polynomial A => P.coeff ((j : ℕ) + 1)) h

/-- A union whose polynomial is that of an alphabet is that alphabet. -/
theorem unionAlphabet_eq_of_alphabetPoly {A : Type*} [CommRing A] {α β m : ℕ} {u : Fin α → A}
    {w : Fin β → A} {x : Fin m → A} (h : alphabetPoly x = alphabetPoly u * alphabetPoly w) :
    unionAlphabet m u w = x :=
  funext fun j => by
    rw [unionAlphabet, ← h, coeff_succ_alphabetPoly, dif_pos j.isLt]

/-- The inclusion fixes `l`. -/
theorem closedHom_X_zero (j : Fin q) :
    closedHom k q n p t c s s' (X ⟨0, j⟩) = X ⟨0, j⟩ := by simp [closedHom]

/-- The inclusion fixes `m`. -/
theorem closedHom_X_one (j : Fin n) :
    closedHom k q n p t c s s' (X ⟨1, j⟩) = X ⟨1, j⟩ := by simp [closedHom]

/-- The inclusion fixes `m'`. -/
theorem closedHom_X_two (j : Fin n) :
    closedHom k q n p t c s s' (X ⟨2, j⟩) = X ⟨2, j⟩ := by simp [closedHom]

variable (K : Type) [Field K] {a b : ℕ} (tt : CrossingState a b) (cc : CrossingState b a)

/-- The module of the web in the other order: its ring modulo its rows. -/
abbrev OtherModule : Type :=
  MvPolynomial (crossingWeb b a cc).Var K ⧸
    Ideal.span (Set.range ((crossingWeb b a cc).rowRight K))

/-- The ring of the seven alphabets modulo the rows. -/
abbrev GluedRing : Type :=
  OpenRing K (a - cc.1) (b - tt.1) tt.1 cc.1 (a + tt.1 - b) (b + cc.1 - a) ⧸
    Ideal.span (Set.range (⇑(closedHom K (a - cc.1) (b - tt.1) ((cc.1 : ℕ) + tt.1) tt.1 cc.1
      (a + tt.1 - b) (b + cc.1 - a)).toRingHom ∘
        closedRow K (a - cc.1) (b - tt.1) ((cc.1 : ℕ) + tt.1)))

/-- An alphabet in the glued ring. -/
def gluedPart (i : Fin 7)
    (j : Fin (openColour (a - cc.1) (b - tt.1) tt.1 cc.1 (a + tt.1 - b) (b + cc.1 - a) i)) :
    GluedRing K tt cc :=
  Ideal.Quotient.mk _ (X ⟨i, j⟩)

/-- The values of the segments of the cut web in the glued ring. -/
def cutValue : (cutWeb a b tt).Var → GluedRing K tt cc := fun x => match x with
  | ⟨Sum.inl 0, j⟩ => unionAlphabet a (gluedPart K tt cc 4) (gluedPart K tt cc 0) j
  | ⟨Sum.inl 1, j⟩ => gluedPart K tt cc 3 j
  | ⟨Sum.inl 2, j⟩ => gluedPart K tt cc 1 j
  | ⟨Sum.inl 3, j⟩ => unionAlphabet b (gluedPart K tt cc 6) (gluedPart K tt cc 0) j
  | ⟨Sum.inl 4, j⟩ => gluedPart K tt cc 5 j
  | ⟨Sum.inl 5, j⟩ => gluedPart K tt cc 2 j
  | ⟨Sum.inr i, _⟩ => (i : Fin 0).elim0

/-- The map of the cut web to the glued ring. -/
def cutGlued : MvPolynomial (cutWeb a b tt).Var K →ₐ[K] GluedRing K tt cc :=
  aeval (cutValue K tt cc)

/-- The values of the segments of the web in the other order in the glued ring. -/
def otherValue : (crossingWeb b a cc).Var → GluedRing K tt cc := fun x => match x with
  | ⟨Sum.inl 0, j⟩ => unionAlphabet b (gluedPart K tt cc 3) (gluedPart K tt cc 1) j
  | ⟨Sum.inl 1, j⟩ => unionAlphabet a (gluedPart K tt cc 4) (gluedPart K tt cc 0) j
  | ⟨Sum.inl 2, j⟩ => unionAlphabet a (gluedPart K tt cc 5) (gluedPart K tt cc 2) j
  | ⟨Sum.inl 3, j⟩ => unionAlphabet b (gluedPart K tt cc 6) (gluedPart K tt cc 0) j
  | ⟨Sum.inr (⟨0, _⟩ : Fin 4), j⟩ => gluedPart K tt cc 4 j
  | ⟨Sum.inr (⟨1, _⟩ : Fin 4), j⟩ => unionAlphabet (b + cc.1)
      (unionAlphabet b (gluedPart K tt cc 3) (gluedPart K tt cc 1)) (gluedPart K tt cc 4) j
  | ⟨Sum.inr (⟨2, _⟩ : Fin 4), j⟩ => gluedPart K tt cc 0 j
  | ⟨Sum.inr (⟨3, _⟩ : Fin 4), j⟩ => gluedPart K tt cc 6 j

/-- The rows identify the upper and the lower side. -/
theorem gluedPart_rows :
    alphabetPoly (gluedPart K tt cc 6) * alphabetPoly (gluedPart K tt cc 5) *
        alphabetPoly (gluedPart K tt cc 2) =
      alphabetPoly (gluedPart K tt cc 4) * alphabetPoly (gluedPart K tt cc 3) *
        alphabetPoly (gluedPart K tt cc 1) := by
  have hbt : (tt.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 tt.1.isLt
  have hab : b ≤ a + tt.1 := tt.2
  have hcb : a ≤ b + cc.1 := cc.2
  have hpp : (b + (cc.1 : ℕ) - a) + (a + tt.1 - b) ≤ cc.1 + tt.1 := by omega
  let π : _ →+* GluedRing K tt cc := Ideal.Quotient.mk _
  obtain ⟨h₁, h₂⟩ := alphabetPoly_closedHom π le_rfl hpp
  refine (congrArg₂ (· * ·) h₂.symm rfl).trans (Eq.trans ?_ (congrArg₂ (· * ·) h₁ rfl))
  refine (alphabetPoly_unionAlphabet _ _ (le_refl ((cc.1 : ℕ) + tt.1 + (b - tt.1)))).symm.trans
    (Eq.trans (congrArg alphabetPoly (funext fun j => sub_eq_zero.1 ?_))
      (alphabetPoly_unionAlphabet _ _ (le_refl ((cc.1 : ℕ) + tt.1 + (b - tt.1)))))
  exact (map_closedRow π j).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨j, rfl⟩))

/-- The rows of the web in the other order vanish in the glued ring. -/
theorem aeval_otherValue_rowRight (r : Fin (crossingWeb b a cc).numRows) :
    aeval (R := K) (otherValue K tt cc) ((crossingWeb b a cc).rowRight K r) = 0 := by
  have hbt : (tt.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 tt.1.isLt
  have hab : b ≤ a + tt.1 := tt.2
  have hca : (cc.1 : ℕ) ≤ a := Nat.lt_succ_iff.1 cc.1.isLt
  have hcb : a ≤ b + cc.1 := cc.2
  revert r
  refine ((crossingWeb b a cc).map_rowRight_eq_zero_iff K
    (aeval (R := K) (otherValue K tt cc)).toRingHom).2 ?_
  have one : ∀ x : Fin 4 ⊕ Fin 4,
      ((crossingWeb b a cc).unionPoly K [x]).map (aeval (R := K) (otherValue K tt cc)).toRingHom =
        alphabetPoly fun i => otherValue K tt cc ⟨x, i⟩ := fun x => by
    rw [(crossingWeb b a cc).unionPoly_singleton K x]
    exact (segmentPoly_map_eq _ x).trans (congrArg alphabetPoly (funext fun i => aeval_X _ _))
  have two : ∀ x y : Fin 4 ⊕ Fin 4,
      ((crossingWeb b a cc).unionPoly K [x, y]).map
          (aeval (R := K) (otherValue K tt cc)).toRingHom =
        alphabetPoly (fun i => otherValue K tt cc ⟨x, i⟩) *
          alphabetPoly fun i => otherValue K tt cc ⟨y, i⟩ := fun x y => by
    rw [(crossingWeb b a cc).unionPoly_pair K x y, Polynomial.map_mul]
    exact congrArg₂ _
      ((segmentPoly_map_eq _ x).trans (congrArg alphabetPoly (funext fun i => aeval_X _ _)))
      ((segmentPoly_map_eq _ y).trans (congrArg alphabetPoly (funext fun i => aeval_X _ _)))
  show ∀ v : Fin 4, _
  intro v
  fin_cases v
  · refine (one (Sum.inr 1)).trans (Eq.trans ?_ (two (Sum.inl 0) (Sum.inr 0)).symm)
    exact alphabetPoly_unionAlphabet _ _ le_rfl
  · refine (two (Sum.inr 0) (Sum.inr 2)).trans (Eq.trans ?_ (one (Sum.inl 1)).symm)
    exact (alphabetPoly_unionAlphabet _ _
      (show (cc.1 : ℕ) + (a - cc.1) ≤ a by omega)).symm
  · refine (two (Sum.inl 2) (Sum.inr 3)).trans (Eq.trans ?_ (one (Sum.inr 1)).symm)
    show alphabetPoly (unionAlphabet a (gluedPart K tt cc 5) (gluedPart K tt cc 2)) *
        alphabetPoly (gluedPart K tt cc 6) =
      alphabetPoly (unionAlphabet (b + cc.1)
        (unionAlphabet b (gluedPart K tt cc 3) (gluedPart K tt cc 1)) (gluedPart K tt cc 4))
    refine (congrArg₂ (· * ·) (alphabetPoly_unionAlphabet _ _
      (show a + tt.1 - b + (b - tt.1) ≤ a by omega)) rfl).trans (Eq.trans ?_
        ((alphabetPoly_unionAlphabet _ _ le_rfl).trans (congrArg₂ (· * ·)
          (alphabetPoly_unionAlphabet _ _ (show (tt.1 : ℕ) + (b - tt.1) ≤ b by omega)) rfl)).symm)
    exact (mul_rotate _ _ _).symm.trans ((gluedPart_rows K tt cc).trans (mul_rotate _ _ _))
  · refine (one (Sum.inl 3)).trans (Eq.trans ?_ (two (Sum.inr 3) (Sum.inr 2)).symm)
    exact alphabetPoly_unionAlphabet _ _
      (show b + (cc.1 : ℕ) - a + (a - cc.1) ≤ b by omega)

/-- The map of the web in the other order to the glued ring. -/
def otherGlued : OtherModule K cc →+* GluedRing K tt cc :=
  Ideal.Quotient.lift _ (aeval (R := K) (otherValue K tt cc)).toRingHom fun x hx =>
    (show Ideal.span _ ≤ RingHom.ker (aeval (R := K) (otherValue K tt cc)).toRingHom from
      Ideal.span_le.2 (by rintro _ ⟨r, rfl⟩; exact aeval_otherValue_rowRight K tt cc r)) hx

/-- The map of the web in the other order at a variable. -/
theorem otherGlued_X (x : (crossingWeb b a cc).Var) :
    otherGlued K tt cc (Ideal.Quotient.mk _ (X x)) = otherValue K tt cc x :=
  aeval_X _ _

/-- The map of the web in the other order at a constant. -/
theorem otherGlued_C (z : K) :
    otherGlued K tt cc (Ideal.Quotient.mk _ (C z)) = Ideal.Quotient.mk _ (C z) :=
  (aeval_C _ z).trans rfl

/-- The map of the cut web at a constant. -/
theorem cutGlued_C (z : K) : cutGlued K tt cc (C z) = Ideal.Quotient.mk _ (C z) :=
  (aeval_C _ z).trans rfl

/-- An endomorphism that fixes both images is the identity. -/
theorem eq_id_of_fixes (δ : GluedRing K tt cc →+* GluedRing K tt cc)
    (h₁ : ∀ q, δ (cutGlued K tt cc q) = cutGlued K tt cc q)
    (h₂ : ∀ w, δ (otherGlued K tt cc w) = otherGlued K tt cc w) :
    δ = RingHom.id (GluedRing K tt cc) := by
  refine Ideal.Quotient.ringHom_ext (ringHom_ext (fun z => ?_) fun x => ?_)
  · exact (congrArg δ (cutGlued_C K tt cc z).symm).trans ((h₁ _).trans (cutGlued_C K tt cc z))
  · have hL : ∀ y, δ (cutValue K tt cc y) = cutValue K tt cc y := fun y =>
      (congrArg δ (aeval_X (R := K) (cutValue K tt cc) y).symm).trans
        ((h₁ _).trans (aeval_X _ _))
    have hR : ∀ y, δ (otherValue K tt cc y) = otherValue K tt cc y := fun y =>
      (congrArg δ (otherGlued_X K tt cc y).symm).trans ((h₂ _).trans (otherGlued_X K tt cc y))
    obtain ⟨i, j⟩ := x
    show δ (gluedPart K tt cc i j) = gluedPart K tt cc i j
    fin_cases i
    · exact hR ⟨Sum.inr (2 : Fin 4), j⟩
    · exact hL ⟨Sum.inl 2, j⟩
    · exact hL ⟨Sum.inl 5, j⟩
    · exact hL ⟨Sum.inl 1, j⟩
    · exact hR ⟨Sum.inr (0 : Fin 4), j⟩
    · exact hL ⟨Sum.inl 4, j⟩
    · exact hR ⟨Sum.inr (3 : Fin 4), j⟩

/-- The middles on the two sides. -/
theorem cutGlued_middleHom (x : MiddleRing K (a + tt.1) (b - tt.1)) :
    cutGlued K tt cc (middleHom (unionAlphabet (a + tt.1) (cutPart tt K 0) (cutPart tt K 1))
      (unionAlphabet (a + tt.1) (cutPart tt K 3) (cutPart tt K 4))
      (cutPart tt K 2) (cutPart tt K 5) x) =
    Ideal.Quotient.mk _ (closedHom K (a - cc.1) (b - tt.1) ((cc.1 : ℕ) + tt.1) tt.1 cc.1
      (a + tt.1 - b) (b + cc.1 - a) (middleHom
        (unionAlphabet (a + tt.1) (fun i : Fin (a - cc.1) => X ⟨0, i⟩)
          fun i : Fin ((cc.1 : ℕ) + tt.1) => X ⟨3, i⟩)
        (unionAlphabet (a + tt.1) (fun i : Fin (a - cc.1) => X ⟨0, i⟩)
          fun i : Fin ((cc.1 : ℕ) + tt.1) => X ⟨4, i⟩)
        (fun i : Fin (b - tt.1) => X ⟨1, i⟩) (fun i : Fin (b - tt.1) => X ⟨2, i⟩) x)) := by
  have hbt : (tt.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 tt.1.isLt
  have hab : b ≤ a + tt.1 := tt.2
  have hca : (cc.1 : ℕ) ≤ a := Nat.lt_succ_iff.1 cc.1.isLt
  have hcb : a ≤ b + cc.1 := cc.2
  have hpp : (b + (cc.1 : ℕ) - a) + (a + tt.1 - b) ≤ cc.1 + tt.1 := by omega
  let φ := closedHom K (a - cc.1) (b - tt.1) ((cc.1 : ℕ) + tt.1) tt.1 cc.1 (a + tt.1 - b)
    (b + cc.1 - a)
  let π : _ →+* GluedRing K tt cc := Ideal.Quotient.mk _
  obtain ⟨hP₁, hP₂⟩ := alphabetPoly_closedHom π le_rfl hpp
  have hl : alphabetPoly (⇑(π.comp φ.toRingHom) ∘ fun i : Fin (a - cc.1) => X ⟨0, i⟩) =
      alphabetPoly (gluedPart K tt cc 0) :=
    congrArg alphabetPoly (funext fun j => congrArg π (closedHom_X_zero (k := K) j))
  have hα : ∀ (s : Fin 6) j,
      cutGlued K tt cc (cutPart tt K s j) = cutValue K tt cc ⟨Sum.inl s, j⟩ :=
    fun s j => aeval_X _ _
  have key : (cutGlued K tt cc).comp
      (middleHom (unionAlphabet (a + tt.1) (cutPart tt K 0) (cutPart tt K 1))
        (unionAlphabet (a + tt.1) (cutPart tt K 3) (cutPart tt K 4))
        (cutPart tt K 2) (cutPart tt K 5)) =
      (Ideal.Quotient.mkₐ K (Ideal.span (Set.range (⇑φ.toRingHom ∘
        closedRow K (a - cc.1) (b - tt.1) ((cc.1 : ℕ) + tt.1))))).comp (φ.comp (middleHom
        (unionAlphabet (a + tt.1) (fun i : Fin (a - cc.1) => X ⟨0, i⟩)
          fun i : Fin ((cc.1 : ℕ) + tt.1) => X ⟨3, i⟩)
        (unionAlphabet (a + tt.1) (fun i : Fin (a - cc.1) => X ⟨0, i⟩)
          fun i : Fin ((cc.1 : ℕ) + tt.1) => X ⟨4, i⟩)
        (fun i : Fin (b - tt.1) => X ⟨1, i⟩) (fun i : Fin (b - tt.1) => X ⟨2, i⟩))) := by
    refine algHom_ext fun y => ?_
    obtain ⟨i, j⟩ := y
    refine (congrArg (cutGlued K tt cc) (aeval_X _ _)).trans
      (Eq.trans ?_ (congrArg (fun q => π (φ q)) (aeval_X _ _)).symm)
    fin_cases i
    · refine (congrFun (map_unionAlphabet (cutGlued K tt cc).toRingHom _ _) j).trans (Eq.trans
        (congrFun (unionAlphabet_congr ?_) j)
          (congrFun (map_unionAlphabet (π.comp φ.toRingHom) _ _) j).symm)
      refine (congrArg₂ (· * ·)
        ((congrArg alphabetPoly (funext (hα 0))).trans
          (alphabetPoly_unionAlphabet _ _ (show (cc.1 : ℕ) + (a - cc.1) ≤ a by omega)))
        (congrArg alphabetPoly (funext (hα 1)))).trans (Eq.trans ?_
          (congrArg₂ (· * ·) hl.symm hP₁.symm))
      exact mul_right_comm _ _ _ |>.trans (mul_comm _ _)
    · refine (congrFun (map_unionAlphabet (cutGlued K tt cc).toRingHom _ _) j).trans (Eq.trans
        (congrFun (unionAlphabet_congr ?_) j)
          (congrFun (map_unionAlphabet (π.comp φ.toRingHom) _ _) j).symm)
      refine (congrArg₂ (· * ·)
        ((congrArg alphabetPoly (funext (hα 3))).trans
          (alphabetPoly_unionAlphabet _ _
            (show b + (cc.1 : ℕ) - a + (a - cc.1) ≤ b by omega)))
        (congrArg alphabetPoly (funext (hα 4)))).trans (Eq.trans ?_
          (congrArg₂ (· * ·) hl.symm hP₂.symm))
      exact mul_right_comm _ _ _ |>.trans (mul_comm _ _)
    · exact (hα 2 j).trans (congrArg π (closedHom_X_one (k := K) (t := tt.1) (c := cc.1)
        (s := a + tt.1 - b) (s' := b + cc.1 - a) j)).symm
    · exact (hα 5 j).trans (congrArg π (closedHom_X_two (k := K) (t := tt.1) (c := cc.1)
        (s := a + tt.1 - b) (s' := b + cc.1 - a) j)).symm
  exact AlgHom.congr_fun key x

variable
    [Algebra (MvPolynomial (Σ i, Fin (cornerColour a b i)) K)
      (MvPolynomial (cutWeb a b tt).Var K)]
    (hQ : ∀ r, algebraMap (MvPolynomial (Σ i, Fin (cornerColour a b i)) K)
      (MvPolynomial (cutWeb a b tt).Var K) r = cutInclusion tt K r)
    [Algebra (MvPolynomial (Σ i, Fin (cornerColour a b i)) K)
      (OtherModule K cc)]
    (hWC : ∀ z : K, algebraMap (MvPolynomial (Σ i, Fin (cornerColour a b i)) K)
        (OtherModule K cc) (C z) =
      Ideal.Quotient.mk _ (C z))
    (hW₀ : ∀ j : Fin a, algebraMap (MvPolynomial (Σ i, Fin (cornerColour a b i)) K)
        (OtherModule K cc) (X ⟨0, j⟩) =
      Ideal.Quotient.mk _ (X ⟨Sum.inl 1, j⟩))
    (hW₁ : ∀ j : Fin b, algebraMap (MvPolynomial (Σ i, Fin (cornerColour a b i)) K)
        (OtherModule K cc) (X ⟨1, j⟩) =
      Ideal.Quotient.mk _ (X ⟨Sum.inl 0, j⟩))
    (hW₂ : ∀ j : Fin b, algebraMap (MvPolynomial (Σ i, Fin (cornerColour a b i)) K)
        (OtherModule K cc) (X ⟨2, j⟩) =
      Ideal.Quotient.mk _ (X ⟨Sum.inl 3, j⟩))
    (hW₃ : ∀ j : Fin a, algebraMap (MvPolynomial (Σ i, Fin (cornerColour a b i)) K)
        (OtherModule K cc) (X ⟨3, j⟩) =
      Ideal.Quotient.mk _ (X ⟨Sum.inl 2, j⟩))

include hQ hWC hW₀ hW₁ hW₂ hW₃

/-- The two maps agree on the corners. -/
theorem cutGlued_algebraMap (r : MvPolynomial (Σ i, Fin (cornerColour a b i)) K) :
    cutGlued K tt cc (algebraMap _ (MvPolynomial (cutWeb a b tt).Var K) r) =
      otherGlued K tt cc (algebraMap _ (OtherModule K cc) r) := by
  refine RingHom.congr_fun (f := (cutGlued K tt cc).toRingHom.comp (algebraMap _ _))
    (g := (otherGlued K tt cc).comp (algebraMap _ _)) (ringHom_ext (fun z => ?_) fun x => ?_) r
  · exact ((congrArg (cutGlued K tt cc) ((hQ _).trans (aeval_C _ z))).trans
      (cutGlued_C K tt cc z)).trans
        ((congrArg (otherGlued K tt cc) (hWC z)).trans (otherGlued_C K tt cc z)).symm
  · obtain ⟨i, j⟩ := x
    refine (congrArg (cutGlued K tt cc) ((hQ _).trans (cutInclusion_X tt i j))).trans ?_
    fin_cases i
    · exact (aeval_X _ _).trans
        ((congrArg (otherGlued K tt cc) (hW₀ j)).trans (otherGlued_X K tt cc _)).symm
    · refine Eq.trans ?_
        ((congrArg (otherGlued K tt cc) (hW₁ j)).trans (otherGlued_X K tt cc _)).symm
      exact (congrFun (map_unionAlphabet (cutGlued K tt cc).toRingHom _ _) j).trans
        (congrFun (congrArg₂ (unionAlphabet b) (funext fun i => aeval_X _ _)
          (funext fun i => aeval_X _ _)) j)
    · exact (aeval_X _ _).trans
        ((congrArg (otherGlued K tt cc) (hW₂ j)).trans (otherGlued_X K tt cc _)).symm
    · refine Eq.trans ?_
        ((congrArg (otherGlued K tt cc) (hW₃ j)).trans (otherGlued_X K tt cc _)).symm
      exact (congrFun (map_unionAlphabet (cutGlued K tt cc).toRingHom _ _) j).trans
        (congrFun (congrArg₂ (unionAlphabet a) (funext fun i => aeval_X _ _)
          (funext fun i => aeval_X _ _)) j)

/-- **The inverse**: a map of the glued ring to the tensor product. -/
theorem exists_gluedInverse :
    ∃ γ : GluedRing K tt cc →+*
        MvPolynomial (cutWeb a b tt).Var K ⊗[MvPolynomial (Σ i, Fin (cornerColour a b i)) K]
          OtherModule K cc,
      (∀ q, γ (cutGlued K tt cc q) = q ⊗ₜ 1) ∧ ∀ w, γ (otherGlued K tt cc w) = 1 ⊗ₜ w := by
  classical
  have hbt : (tt.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 tt.1.isLt
  have hab : b ≤ a + tt.1 := tt.2
  have hca : (cc.1 : ℕ) ≤ a := Nat.lt_succ_iff.1 cc.1.isLt
  have hcb : a ≤ b + cc.1 := cc.2
  have hpp : (b + (cc.1 : ℕ) - a) + (a + tt.1 - b) = cc.1 + tt.1 := by omega
  let φ := closedHom K (a - cc.1) (b - tt.1) ((cc.1 : ℕ) + tt.1) tt.1 cc.1 (a + tt.1 - b)
    (b + cc.1 - a)
  let π : _ →+* GluedRing K tt cc := Ideal.Quotient.mk _
  let α := cutGlued K tt cc
  let β := otherGlued K tt cc
  have hβX' := otherGlued_X K tt cc
  have hβC := otherGlued_C K tt cc
  -- the inverse
  let _ : CommRing (MvPolynomial (cutWeb a b tt).Var K
      ⊗[MvPolynomial (Σ i, Fin (cornerColour a b i)) K]
        (OtherModule K cc)) :=
    Algebra.TensorProduct.instCommRing
  let iL : @RingHom (MvPolynomial (cutWeb a b tt).Var K)
      (MvPolynomial (cutWeb a b tt).Var K ⊗[MvPolynomial (Σ i, Fin (cornerColour a b i)) K]
        (OtherModule K cc))
      Semiring.toNonAssocSemiring Semiring.toNonAssocSemiring :=
    Algebra.TensorProduct.includeLeftRingHom
  let iR : @RingHom (MvPolynomial (crossingWeb b a cc).Var K ⧸
        Ideal.span (Set.range ((crossingWeb b a cc).rowRight K)))
      (MvPolynomial (cutWeb a b tt).Var K ⊗[MvPolynomial (Σ i, Fin (cornerColour a b i)) K]
        (OtherModule K cc))
      Semiring.toNonAssocSemiring Semiring.toNonAssocSemiring :=
    Algebra.TensorProduct.includeRight.toRingHom
  let ν : (crossingWeb b a cc).Var → _ := fun x => iR (Ideal.Quotient.mk _ (X x))
  have hLR : ∀ r : MvPolynomial (Σ i, Fin (cornerColour a b i)) K,
      iL (algebraMap _ _ r) = iR (algebraMap _ _ r) := fun r => by
    simp only [iL, iR, Algebra.TensorProduct.includeLeftRingHom_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul r
  let iW := iR.comp
    (Ideal.Quotient.mk (Ideal.span (Set.range ((crossingWeb b a cc).rowRight K))))
  -- the vertices of the web in the other order
  have hν : ∀ v : Fin (crossingWeb b a cc).numVertices,
      Polynomial.map iW ((crossingWeb b a cc).unionPoly K ((crossingWeb b a cc).outs v)) =
        Polynomial.map iW ((crossingWeb b a cc).unionPoly K ((crossingWeb b a cc).ins v)) :=
    ((crossingWeb b a cc).map_rowRight_eq_zero_iff K iW).1 fun r =>
      (congrArg iR (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨r, rfl⟩))).trans
        (map_zero _)
  have one : ∀ x : Fin 4 ⊕ Fin 4,
      ((crossingWeb b a cc).unionPoly K [x]).map iW =
        alphabetPoly fun i => ν ⟨x, i⟩ := fun x => by
    rw [(crossingWeb b a cc).unionPoly_singleton K x]
    exact segmentPoly_map_eq _ x
  have two : ∀ x y : Fin 4 ⊕ Fin 4,
      ((crossingWeb b a cc).unionPoly K [x, y]).map iW =
        alphabetPoly (fun i => ν ⟨x, i⟩) * alphabetPoly fun i => ν ⟨y, i⟩ := fun x y => by
    rw [(crossingWeb b a cc).unionPoly_pair K x y, Polynomial.map_mul]
    exact congrArg₂ _ (segmentPoly_map_eq _ x) (segmentPoly_map_eq _ y)
  have v0 := (one (Sum.inr 1)).symm.trans
    ((hν (0 : Fin 4)).trans (two (Sum.inl 0) (Sum.inr 0)))
  have v1 := (two (Sum.inr 0) (Sum.inr 2)).symm.trans
    ((hν (1 : Fin 4)).trans (one (Sum.inl 1)))
  have v2 := (two (Sum.inl 2) (Sum.inr 3)).symm.trans
    ((hν (2 : Fin 4)).trans (one (Sum.inr 1)))
  have v3 := (one (Sum.inl 3)).symm.trans
    ((hν (3 : Fin 4)).trans (two (Sum.inr 3) (Sum.inr 2)))
  -- the corners on the side of the cut web
  have hc1 : ∀ j, ν ⟨Sum.inl 0, j⟩ =
      unionAlphabet b (iL ∘ cutPart tt K 1) (iL ∘ cutPart tt K 2) j := fun j => by
    refine Eq.trans ?_ (congrFun (map_unionAlphabet iL _ _) j)
    exact (congrArg iR (hW₁ j).symm).trans ((hLR _).symm.trans
      (congrArg iL ((hQ _).trans (cutInclusion_X tt 1 j))))
  have hc3 : ∀ j, ν ⟨Sum.inl 2, j⟩ =
      unionAlphabet a (iL ∘ cutPart tt K 4) (iL ∘ cutPart tt K 5) j := fun j => by
    refine Eq.trans ?_ (congrFun (map_unionAlphabet iL _ _) j)
    exact (congrArg iR (hW₃ j).symm).trans ((hLR _).symm.trans
      (congrArg iL ((hQ _).trans (cutInclusion_X tt 3 j))))
  have hc0 : ∀ j, ν ⟨Sum.inl 1, j⟩ = iL (cutPart tt K 0 j) := fun j =>
    (congrArg iR (hW₀ j).symm).trans ((hLR _).symm.trans
      (congrArg iL ((hQ _).trans (cutInclusion_X tt 0 j))))
  have hc2 : ∀ j, ν ⟨Sum.inl 3, j⟩ = iL (cutPart tt K 3 j) := fun j =>
    (congrArg iR (hW₂ j).symm).trans ((hLR _).symm.trans
      (congrArg iL ((hQ _).trans (cutInclusion_X tt 2 j))))
  let valT : (Σ i, Fin (openColour (a - cc.1) (b - tt.1) tt.1 cc.1 (a + tt.1 - b)
      (b + cc.1 - a) i)) → _ := fun x => match x with
    | ⟨0, j⟩ => ν ⟨Sum.inr (2 : Fin 4), j⟩
    | ⟨1, j⟩ => iL (cutPart tt K 2 j)
    | ⟨2, j⟩ => iL (cutPart tt K 5 j)
    | ⟨3, j⟩ => iL (cutPart tt K 1 j)
    | ⟨4, j⟩ => ν ⟨Sum.inr (0 : Fin 4), j⟩
    | ⟨5, j⟩ => iL (cutPart tt K 4 j)
    | ⟨6, j⟩ => ν ⟨Sum.inr (3 : Fin 4), j⟩
  let γ₀ := eval₂Hom (iL.comp C) valT
  have hγ₀ : ∀ x, γ₀ (X x) = valT x := fun x => eval₂Hom_X' _ _ _
  have hrow : Ideal.span (Set.range (⇑φ.toRingHom ∘
      closedRow K (a - cc.1) (b - tt.1) ((cc.1 : ℕ) + tt.1))) ≤ RingHom.ker γ₀ :=
    Ideal.span_le.2 (by
    rintro _ ⟨j, rfl⟩
    obtain ⟨h₁, h₂⟩ := alphabetPoly_closedHom γ₀ le_rfl hpp.le
    show γ₀ (φ (closedRow K _ _ _ j)) = 0
    refine (map_closedRow γ₀ j).trans (sub_eq_zero.2 (congrFun (unionAlphabet_congr ?_) j))
    refine (congrArg₂ (· * ·) h₂ rfl).trans (Eq.trans ?_ (congrArg₂ (· * ·) h₁.symm rfl))
    simp only [hγ₀]
    show alphabetPoly (fun i => ν ⟨Sum.inr (3 : Fin 4), i⟩) * alphabetPoly (iL ∘ cutPart tt K 4) *
        alphabetPoly (iL ∘ cutPart tt K 5) =
      alphabetPoly (fun i => ν ⟨Sum.inr (0 : Fin 4), i⟩) * alphabetPoly (iL ∘ cutPart tt K 1) *
        alphabetPoly (iL ∘ cutPart tt K 2)
    have v0' := v0.trans (congrArg (· * _) ((congrArg alphabetPoly (funext hc1)).trans
      (alphabetPoly_unionAlphabet _ _ (show (tt.1 : ℕ) + (b - tt.1) ≤ b by omega))))
    have v2' := (congrArg (· * _) ((congrArg alphabetPoly (funext hc3)).trans
      (alphabetPoly_unionAlphabet _ _
        (show a + tt.1 - b + (b - tt.1) ≤ a by omega)))).symm.trans v2
    exact (mul_rotate _ _ _).trans ((v2'.trans v0').trans (mul_rotate _ _ _).symm))
  let γ : GluedRing K tt cc →+* _ := Ideal.Quotient.lift _ γ₀ fun x hx => hrow hx
  have hγC : ∀ z : K, γ (π (C z)) = iL (C z) := fun z => eval₂Hom_C _ _ _
  have hγX : ∀ x, γ (π (X x)) = valT x := hγ₀
  have hγu : ∀ {α' β' m : ℕ} (x : Fin α' → _) (y : Fin β' → _) (j : Fin m),
      γ (unionAlphabet m x y j) = unionAlphabet m (γ ∘ x) (γ ∘ y) j := fun x y j =>
    congrFun (map_unionAlphabet γ x y) j
  have hγBR : ∀ j, γ (unionAlphabet a (gluedPart K tt cc 4)
      (gluedPart K tt cc 0) j) = ν ⟨Sum.inl 1, j⟩ := fun j =>
    (hγu _ _ j).trans (congrFun (unionAlphabet_eq_of_alphabetPoly
      (v1.symm.trans (congrArg₂ (· * ·)
        (congrArg alphabetPoly (funext fun i => (hγX ⟨4, i⟩).symm))
        (congrArg alphabetPoly (funext fun i => (hγX ⟨0, i⟩).symm))))) j)
  have hγTL : ∀ j, γ (unionAlphabet b (gluedPart K tt cc 6)
      (gluedPart K tt cc 0) j) = ν ⟨Sum.inl 3, j⟩ := fun j =>
    (hγu _ _ j).trans (congrFun (unionAlphabet_eq_of_alphabetPoly
      (v3.trans (congrArg₂ (· * ·) (congrArg alphabetPoly (funext fun i => (hγX ⟨6, i⟩).symm))
        (congrArg alphabetPoly (funext fun i => (hγX ⟨0, i⟩).symm))))) j)
  have hγmid : ∀ j : Fin (b + cc.1), γ (unionAlphabet (b + cc.1)
      (unionAlphabet b (gluedPart K tt cc 3)
        (gluedPart K tt cc 1))
      (gluedPart K tt cc 4) j) = ν ⟨Sum.inr (1 : Fin 4), j⟩ := fun j => by
    refine (hγu _ _ j).trans (congrFun (unionAlphabet_eq_of_alphabetPoly
      (v0.trans (congrArg₂ (· * ·) (congrArg alphabetPoly (funext fun i => ?_))
        (congrArg alphabetPoly (funext fun i => (hγX ⟨4, i⟩).symm))))) j)
    exact (hc1 i).trans ((hγu _ _ i).trans (congrFun (congrArg₂ (unionAlphabet b)
      (funext fun i => hγX ⟨3, i⟩) (funext fun i => hγX ⟨1, i⟩)) i)).symm
  refine ⟨γ, fun q => RingHom.congr_fun (f := γ.comp α.toRingHom) (g := iL)
    (ringHom_ext (fun z => (congrArg γ (cutGlued_C K tt cc z)).trans (hγC z)) fun x => ?_) q,
    fun w => RingHom.congr_fun (f := γ.comp β) (g := iR)
      (Ideal.Quotient.ringHom_ext (ringHom_ext (fun z => ?_) fun x => ?_)) w⟩
  · rcases x with ⟨i | i, j⟩
    · show γ (α (X ⟨Sum.inl i, j⟩)) = iL (X ⟨Sum.inl i, j⟩)
      fin_cases i
      · exact (congrArg γ ((aeval_X (cutValue K tt cc) _))).trans ((hγBR j).trans (hc0 j))
      · exact (congrArg γ ((aeval_X (cutValue K tt cc) _))).trans (hγX _)
      · exact (congrArg γ ((aeval_X (cutValue K tt cc) _))).trans (hγX _)
      · exact (congrArg γ ((aeval_X (cutValue K tt cc) _))).trans ((hγTL j).trans (hc2 j))
      · exact (congrArg γ ((aeval_X (cutValue K tt cc) _))).trans (hγX _)
      · exact (congrArg γ ((aeval_X (cutValue K tt cc) _))).trans (hγX _)
    · exact (i : Fin 0).elim0
  · exact (congrArg γ (hβC z)).trans ((hγC z).trans ((congrArg iL ((hQ (C z)).trans
      (aeval_C _ z))).symm.trans ((hLR _).trans (congrArg iR (hWC z)))))
  · obtain ⟨i | i, j⟩ := x
    · show γ (β (Ideal.Quotient.mk _ (X ⟨Sum.inl i, j⟩))) = ν ⟨Sum.inl i, j⟩
      rw [hβX']
      fin_cases i
      · exact ((hγu _ _ j).trans (congrFun (congrArg₂ (unionAlphabet b)
          (funext fun i => hγX _) (funext fun i => hγX _)) j)).trans (hc1 j).symm
      · exact hγBR j
      · exact ((hγu _ _ j).trans (congrFun (congrArg₂ (unionAlphabet a)
          (funext fun i => hγX _) (funext fun i => hγX _)) j)).trans (hc3 j).symm
      · exact hγTL j
    · show γ (β (Ideal.Quotient.mk _ (X ⟨Sum.inr i, j⟩))) = ν ⟨Sum.inr i, j⟩
      rw [hβX']
      revert j
      revert i
      show ∀ i : Fin 4, _
      intro i
      fin_cases i <;> intro j
      · exact hγX _
      · exact hγmid j
      · exact hγX _
      · exact hγX _

/-- **The maps as copies.**  The target is the web in the other order modulo its rows, over the
corners with left and right exchanged; the multiplications by polynomials in the two middles
become multiplications. -/
theorem exists_splitModules [CharZero K] :
    ∃ (κ : Type) (_ : Fintype κ)
      (e : ((MvPolynomial (cutWeb a b tt).Var K) →ₗ[MvPolynomial (Σ i, Fin (cornerColour a b i)) K]
        OtherModule K cc) ≃+
        (κ → ClosedRing K (a - cc.1) (b - tt.1) ((cc.1 : ℕ) + tt.1) ⧸
          Ideal.span (Set.range (closedRow K (a - cc.1) (b - tt.1) ((cc.1 : ℕ) + tt.1))))),
      ∀ (x : MiddleRing K (a + tt.1) (b - tt.1)) ψ,
        e (ψ ∘ₗ LinearMap.mulLeft (MvPolynomial (Σ i, Fin (cornerColour a b i)) K)
          (middleHom (unionAlphabet (a + tt.1) (cutPart tt K 0) (cutPart tt K 1))
            (unionAlphabet (a + tt.1) (cutPart tt K 3) (cutPart tt K 4))
            (cutPart tt K 2) (cutPart tt K 5) x)) =
          fun i => Ideal.Quotient.mk _ (middleHom
            (unionAlphabet (a + tt.1) (fun i : Fin (a - cc.1) => X ⟨0, i⟩)
              fun i : Fin ((cc.1 : ℕ) + tt.1) => X ⟨3, i⟩)
            (unionAlphabet (a + tt.1) (fun i : Fin (a - cc.1) => X ⟨0, i⟩)
              fun i : Fin ((cc.1 : ℕ) + tt.1) => X ⟨4, i⟩)
            (fun i : Fin (b - tt.1) => X ⟨1, i⟩) (fun i : Fin (b - tt.1) => X ⟨2, i⟩) x) *
              e ψ i := by
  classical
  have hbt : (tt.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 tt.1.isLt
  have hab : b ≤ a + tt.1 := tt.2
  have hcb : a ≤ b + cc.1 := cc.2
  have hpp : (b + (cc.1 : ℕ) - a) + (a + tt.1 - b) = cc.1 + tt.1 := by omega
  obtain ⟨ι, _, _, ε₀, u, v, hlin, hrec, hdual⟩ := hasDualBases_cutInclusion (K := K) tt
  obtain ⟨ι', _, _, ε', u', v', hlin', hrec', hdual'⟩ :=
    hasDualBases_closedHom K (q := a - cc.1) (n := b - tt.1) (t := tt.1) (c := cc.1)
      (s := a + tt.1 - b) (s' := b + cc.1 - a) rfl hpp
  obtain ⟨γ, hγ₁, hγ₂⟩ := exists_gluedInverse K tt cc hQ hWC hW₀ hW₁ hW₂ hW₃
  let εl : MvPolynomial (cutWeb a b tt).Var K →ₗ[MvPolynomial (Σ i, Fin (cornerColour a b i)) K]
      MvPolynomial (Σ i, Fin (cornerColour a b i)) K :=
    { toFun := ε₀
      map_add' := ε₀.map_add
      map_smul' := fun r f => by
        rw [Algebra.smul_def, hQ]
        exact hlin r f }
  obtain ⟨e, he⟩ := exists_homEquiv_pi εl u v
    (fun f => by
      simp only [Algebra.smul_def, hQ]
      exact hrec f) hdual
    (closedHom K (a - cc.1) (b - tt.1) ((cc.1 : ℕ) + tt.1) tt.1 cc.1 (a + tt.1 - b)
      (b + cc.1 - a)).toRingHom ε' u' v' hlin' hrec' hdual'
    (closedRow K (a - cc.1) (b - tt.1) ((cc.1 : ℕ) + tt.1)) (cutGlued K tt cc).toRingHom
    (otherGlued K tt cc) (cutGlued_algebraMap K tt cc hQ hWC hW₀ hW₁ hW₂ hW₃) γ hγ₁ hγ₂
    (eq_id_of_fixes K tt cc)
  exact ⟨ι', inferInstance, e, fun x ψ => he _ _ (cutGlued_middleHom K tt cc x) ψ⟩

end FoamCat
