/-
The complex of a planar word as a cube of smoothings.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.KhovanovBridge
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.NonzeroSummands
import Canon.Lemmas.BarNatan.JonesWenzl.SignedCrossing
import Canon.Lemmas.BarNatan.JonesWenzl.StraightStrands
import Canon.Lemmas.FoamCategories.Kirby.DottedRigidity
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.SpotCalculus
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.WordCurves
import Canon.Lemmas.FoamCategories.Kirby.SurfaceDegree

/-!
# The complex of a planar word as a cube

The summands of the complex of a planar word are the choices of smoothings of its crossings.  An
entry of the differential that is not zero changes one crossing; it commutes with the dots at all
places, and followed by the saddle back it is the sum of the dots at two corners of the crossing.

## Main definitions

* `FoamCat.Splits`: morphisms that followed by another one are sums of two dotted cobordisms.

## Main results

* `FoamCat.wordState_injective`, `FoamCat.exists_wordState_eq`: summands and smoothings.
* `FoamCat.degree_wordState`, `FoamCat.shift_word_summand`: degrees and shifts.
* `FoamCat.exists_edge_of_d_ne_zero`, `FoamCat.passes_wordDot`, `FoamCat.splits_word`: the
  differential.
-/

open CategoryTheory BarNatan
open TemperleyLiebB (Diagram)

noncomputable section

namespace FoamCat

/-- The saddle of a crossing and back. -/
def saddleBack (o : Bool) : Cobordism (crossingSmoothing o false) (crossingSmoothing o false) :=
  (crossingCob o false true).comp (crossingCob o true false)

/-- **A saddle followed by the saddle back is the sum of the dots** on its two strands. -/
theorem saddle_comp_saddle (k : Type) [CommRing k] (o : Bool) :
    Cob3Dotl.homMk k (DottedCobordism.ofCobordism (crossingCob o false true)) ≫
        Cob3Dotl.homMk k (DottedCobordism.ofCobordism (crossingCob o true false)) =
      Cob3Dotl.homMk k (dotAt (crossingSmoothing o false) (.inl (0 : Fin 4))) +
        Cob3Dotl.homMk k (dotAt (crossingSmoothing o false) (.inl (2 : Fin 4))) := by
  rw [Cob3Dotl.homMk_comp, show (DottedCobordism.ofCobordism (crossingCob o false true)).comp
    (DottedCobordism.ofCobordism (crossingCob o true false)) =
      DottedCobordism.ofCobordism (saddleBack o) by revert o; decide +kernel,
    homMk_eq_add_of_degree_eq (saddleBack o) (x := .inl (0 : Fin 4)) (y := .inl (2 : Fin 4)) k
      (by revert o; decide +kernel) (by revert o; decide +kernel) (by revert o; decide +kernel)
      (by revert o; decide +kernel)]
  congr 2 <;> (revert o; decide +kernel)

variable {k : Type} [CommRing k] {n : ℕ}

/-- The morphism, followed by some other one back, is the sum of two dotted cobordisms. -/
def Splits {A B : ShiftedDotted k n} (f : A ⟶ B)
    (C C' : DottedCobordism A.smoothing A.smoothing) : Prop :=
  ∃ g : (ShiftedDotted.forget k n).obj B ⟶ (ShiftedDotted.forget k n).obj A,
    (ShiftedDotted.forget k n).map f ≫ g = dotClass C + dotClass C'

namespace Splits

variable {A B D : ShiftedDotted k n} {C C' : DottedCobordism A.smoothing A.smoothing} {f : A ⟶ B}

theorem congr {E E' : DottedCobordism A.smoothing A.smoothing} (h : Splits f C C') (e : C = E)
    (e' : C' = E') : Splits f E E' :=
  e ▸ e' ▸ h

theorem of_comp {g : B ⟶ D} (h : Splits (f ≫ g) C C') : Splits f C C' := by
  obtain ⟨u, hu⟩ := h
  exact ⟨(ShiftedDotted.forget k n).map g ≫ u, by rw [← Category.assoc, ← Functor.map_comp, hu]⟩

theorem comp_iso (h : Splits f C C') (e : B ≅ D) : Splits (f ≫ e.hom) C C' := by
  obtain ⟨u, hu⟩ := h
  refine ⟨(ShiftedDotted.forget k n).map e.inv ≫ u, ?_⟩
  rw [← Category.assoc, ← Functor.map_comp, Category.assoc, e.hom_inv_id, Category.comp_id, hu]

theorem negOnePow_smul (h : Splits f C C') (m : ℤ) : Splits ((m.negOnePow : ℤ) • f) C C' := by
  obtain ⟨u, hu⟩ := h
  refine ⟨(m.negOnePow : ℤ) • u, ?_⟩
  rw [Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, one_smul, hu]

theorem iso_comp {e : D ≅ A} {E E' : DottedCobordism D.smoothing D.smoothing} (h : Splits f C C')
    (hE : Passes E C e.hom) (hE' : Passes E' C' e.hom) : Splits (e.hom ≫ f) E E' := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u ≫ (ShiftedDotted.forget k n).map e.inv, ?_⟩
  rw [Functor.map_comp, Category.assoc, ← Category.assoc _ u, hu, Preadditive.add_comp,
    Preadditive.comp_add, ← Category.assoc, ← Category.assoc, ← hE, ← hE', Category.assoc,
    Category.assoc, ← Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.comp_id, Category.comp_id]

/-- Morphisms placed into the holes of a diagram, all but one of them invertible. -/
theorem map {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} (E : ArcDiagram ι ks n)
    (hE : E.IsDrawable) {P Q : ∀ i, ShiftedDotted k (ks i)} (φ : P ⟶ Q) (i₀ : ι)
    {C C' : DottedCobordism (P i₀).smoothing (P i₀).smoothing} (h : Splits (φ i₀) C C')
    (hi : ∀ i ≠ i₀, IsIso (φ i)) :
    Splits (A := (E.shiftedDotOp hE).obj P) ((E.shiftedDotOp hE).map φ)
      (E.dotMap (Function.update (fun i => DottedCobordism.id (P i).smoothing) i₀ C))
      (E.dotMap (Function.update (fun i => DottedCobordism.id (P i).smoothing) i₀ C')) := by
  have key : ∀ i, ∃ u : (ShiftedDotted.forget k (ks i)).obj (Q i) ⟶
      (ShiftedDotted.forget k (ks i)).obj (P i), (ShiftedDotted.forget k (ks i)).map (φ i) ≫ u =
        Function.update (fun i => 𝟙 ((ShiftedDotted.forget k (ks i)).obj (P i))) i₀
          (dotClass C + dotClass C') i := fun i => by
    by_cases e : i = i₀
    · subst e
      rw [Function.update_self]
      exact h
    · have := hi i e
      rw [Function.update_of_ne e]
      exact ⟨inv _, IsIso.hom_inv_id _⟩
  choose u hu using key
  refine ⟨E.dotlMap k hE u, ?_⟩
  have hC : ∀ C : DottedCobordism (P i₀).smoothing (P i₀).smoothing,
      E.dotlMap k hE (Function.update (fun i => 𝟙 ((ShiftedDotted.forget k (ks i)).obj (P i))) i₀
        (dotClass C)) = Cob3Dotl.homMk k (E.dotMap
          (Function.update (fun i => DottedCobordism.id (P i).smoothing) i₀ C)) := fun C => by
    rw [← E.dotlMap_homMk k hE]
    refine congrArg (E.dotlMap k hE) (funext fun i => ?_)
    by_cases e : i = i₀
    · subst e
      rw [Function.update_self, Function.update_self]
      rfl
    · rw [Function.update_of_ne e, Function.update_of_ne e]
      exact (Cob3Dotl.homMk_id k _).symm
  refine (E.dotlMap_comp k hE (fun i => (ShiftedDotted.forget k (ks i)).map (φ i)) u).symm.trans ?_
  rw [funext hu, E.dotlMap_update_add k hE, hC, hC]
  rfl

end Splits

/-- **The saddle of a crossing, followed by the saddle back, is the sum of the dots** at its lower
left and its upper right corner. -/
theorem splits_crossingEdge (i : ℕ) (h : i + 1 < n) (o : Bool) (s : ℤ) :
    Splits (crossingEdge k i h o s)
      (dotAt _ (.inl (boundaryEquiv n n (.inl ⟨i, by omega⟩))))
      (dotAt _ (.inl (boundaryEquiv n n (.inr ⟨i + 1, h⟩)))) := by
  let O : Fin 1 → Smoothing 4 := fun _ => crossingSmoothing o false
  have hdot : ∀ p : Fin 4, (crossingArcs i h).dotMap
      (Function.update (fun j => DottedCobordism.id (O j)) 0 (dotAt (O 0) (.inl p))) =
        dotAt _ (.inl (boundaryEquiv n n (crossPos i h p))) := fun p =>
    dotMap_dotInHole (crossingArcs i h) (isDrawable_crossingArcs i h) O (i := (0 : Fin 1))
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨_, rfl,
        (congrArg ((crossingArcs i h).endVertex O O) (crossingArcs_pair_pos i h p)).symm⟩)))
  have key := Splits.map (crossingArcs i h) (isDrawable_crossingArcs i h) (holeEdge k o s) 0
    ⟨Cob3Dotl.homMk k (DottedCobordism.ofCobordism (crossingCob o true false)),
      saddle_comp_saddle k o⟩ fun j hj => absurd (Subsingleton.elim j 0) hj
  exact (hdot 0) ▸ (hdot 2) ▸ key

/-- The differential of the complex of a crossing is a saddle. -/
theorem splits_piece {i : ℕ} {o : Bool} (h : i + 1 < n)
    {y y' : ComplexSummand (pieceComplex k n (.cross i o)).1} (hy : (y.1 : ℤ) = 0)
    (hy' : (y'.1 : ℤ) = 1) : Splits (summandD _ y y')
      (dotAt _ (.inl (boundaryEquiv n n (.inl ⟨i, by omega⟩))))
      (dotAt _ (.inl (boundaryEquiv n n (.inr ⟨i + 1, h⟩)))) := by
  have key : ∀ K : TangleKom k (n + n), K = pieceComplex k n (.cross i o) →
      ∀ (x : (K.1.X 0).ι) (x' : (K.1.X 1).ι), Splits (K.1.d 0 1 x x')
        (dotAt _ (.inl (boundaryEquiv n n (.inl ⟨i, by omega⟩))))
        (dotAt _ (.inl (boundaryEquiv n n (.inr ⟨i + 1, h⟩)))) := by
    rintro _ rfl
    rw [pieceComplex, dif_pos h]
    intro x x'
    have hpq : (ComplexShape.up ℤ).Rel 0 1 := by simp
    have h0 : (signedCrossing k i h (!o) 0 hpq).X 0 =
        (Mat_.embedding _).obj (crossingObj k i h (!o) false 0) := dif_pos rfl
    have h1 : (signedCrossing k i h (!o) 0 hpq).X 1 =
        (Mat_.embedding _).obj (crossingObj k i h (!o) true (0 + 1)) :=
      (dif_neg one_ne_zero).trans (dif_pos rfl)
    obtain ⟨j, j', hj, hj', hu, hu', he⟩ := exists_entry_of_eq h0 h1 (crossingEdge k i h (!o) 0)
    obtain rfl := hu x
    obtain rfl := hu' x'
    have hd : (signedCrossing k i h (!o) 0 hpq).d 0 1 x x' =
        eqToHom hj ≫ crossingEdge k i h (!o) 0 ≫ eqToHom hj'.symm :=
      (congrFun (congrFun (HomologicalComplex.double_d _ hpq zero_ne_one) x) x').trans he
    refine hd ▸ ?_
    exact ((splits_crossingEdge i h (!o) 0).comp_iso (eqToIso hj'.symm)).iso_comp (e := eqToIso hj)
      (homMk_dotAt_comp k _ _) (homMk_dotAt_comp k _ _)
  obtain ⟨⟨d, hd⟩, x⟩ := y
  obtain ⟨⟨d', hd'⟩, x'⟩ := y'
  obtain rfl : d = 0 := hy
  obtain rfl : d' = 1 := hy'
  exact key _ rfl x x'

section Stack

variable {a b c : ℕ}

/-- A morphism of the upper factor of a stack. -/
theorem Splits.stackLeft {X X' : ShiftedDotted k (b + c)} {f : X ⟶ X'}
    {C C' : DottedCobordism X.smoothing X.smoothing} (h : Splits f C C')
    (Y : ShiftedDotted k (a + b)) :
    Splits (stackMap f (𝟙 Y)) (stackDot C (DottedCobordism.id Y.smoothing))
      (stackDot C' (DottedCobordism.id Y.smoothing)) := by
  have key := Splits.map (stackArcs a b c) (isDrawable_stackArcs a b c) (P := stackSlots X Y)
    (Q := stackSlots X' Y) (stackSlotsHom f (𝟙 Y)) (0 : Fin 2) h fun
      | ⟨0, _⟩, h => absurd rfl h
      | ⟨1, _⟩, _ => inferInstanceAs (IsIso (𝟙 Y))
  have hC : ∀ C : DottedCobordism X.smoothing X.smoothing,
      Function.update (fun i => DottedCobordism.id (stackSlots X Y i).smoothing) (0 : Fin 2) C =
        slotsCob C (DottedCobordism.id Y.smoothing) := fun C => funext fun
      | ⟨0, _⟩ => Function.update_self _ _ _
      | ⟨1, _⟩ => Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide) _ _
  exact key.congr (congrArg (stackArcs a b c).dotMap (hC C))
    (congrArg (stackArcs a b c).dotMap (hC C'))

/-- A morphism of the lower factor of a stack. -/
theorem Splits.stackRight (X : ShiftedDotted k (b + c)) {Y Y' : ShiftedDotted k (a + b)}
    {f : Y ⟶ Y'} {C C' : DottedCobordism Y.smoothing Y.smoothing} (h : Splits f C C') :
    Splits (stackMap (𝟙 X) f) (stackDot (DottedCobordism.id X.smoothing) C)
      (stackDot (DottedCobordism.id X.smoothing) C') := by
  have key := Splits.map (stackArcs a b c) (isDrawable_stackArcs a b c) (P := stackSlots X Y)
    (Q := stackSlots X Y') (stackSlotsHom (𝟙 X) f) (1 : Fin 2) h fun
      | ⟨0, _⟩, _ => inferInstanceAs (IsIso (𝟙 X))
      | ⟨1, _⟩, h => absurd rfl h
  have hC : ∀ C : DottedCobordism Y.smoothing Y.smoothing,
      Function.update (fun i => DottedCobordism.id (stackSlots X Y i).smoothing) (1 : Fin 2) C =
        slotsCob (DottedCobordism.id X.smoothing) C := fun C => funext fun
      | ⟨0, _⟩ => Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide) _ _
      | ⟨1, _⟩ => Function.update_self _ _ _
  exact key.congr (congrArg (stackArcs a b c).dotMap (hC C))
    (congrArg (stackArcs a b c).dotMap (hC C'))

end Stack

/-- A summand is determined by its degree and its number there. -/
theorem complexSummand_ext {K : CochainComplex (Mat_ (ShiftedDotted k n)) ℤ}
    {a b : ComplexSummand K} (h : (⟨a.1.1, a.2⟩ : Σ i, (K.X i).ι) = ⟨b.1.1, b.2⟩) : a = b := by
  obtain ⟨⟨i, hi⟩, x⟩ := a
  obtain ⟨⟨j, hj⟩, y⟩ := b
  cases h
  rfl

/-- The degrees of the complex of a piece: one summand in degree `0`, and one in degree `1` for a
crossing. -/
theorem card_piece_summands [Nontrivial k] {q : PlanarPiece} (hq : q.place + q.ins ≤ n) :
    (∀ i, Subsingleton ((pieceComplex k n q).1.X i).ι) ∧
      Nonempty ((pieceComplex k n q).1.X 0).ι ∧
      ∀ i o, q = .cross i o → Nonempty ((pieceComplex k n q).1.X 1).ι := by
  have single : ∀ {m : ℕ} (O : Smoothing m) (K : TangleKom k m), K = .single O 0 0 →
      (∀ i, Subsingleton (K.1.X i).ι) ∧ Nonempty (K.1.X 0).ι := by
    rintro m O _ rfl
    exact ⟨fun i => inferInstanceAs (Subsingleton (PLift (i = 0))), ⟨⟨rfl⟩⟩⟩
  rcases q with i | i | ⟨i, o⟩
  · obtain ⟨h, h'⟩ := single _ (pieceComplex k n (.cup i)) (dif_pos (show i ≤ n from hq))
    exact ⟨h, h', fun i o h => by simp at h⟩
  · obtain ⟨h, h'⟩ := single _ (pieceComplex k n (.cap i)) (dif_pos (show i + 1 < n from hq))
    exact ⟨h, h', fun i o h => by simp at h⟩
  · have crossing : ∀ K : TangleKom k (n + n), K = pieceComplex k n (.cross i o) →
        (∀ i, Subsingleton (K.1.X i).ι) ∧ Nonempty (K.1.X 0).ι ∧ Nonempty (K.1.X 1).ι := by
      rintro _ rfl
      rw [pieceComplex, dif_pos (show i + 1 < n from hq)]
      have hpq : (ComplexShape.up ℤ).Rel 0 1 := by simp
      have h0 : (signedCrossing k i hq (!o) 0 hpq).X 0 =
          (Mat_.embedding _).obj (crossingObj k i hq (!o) false 0) := dif_pos rfl
      have h1 : (signedCrossing k i hq (!o) 0 hpq).X 1 =
          (Mat_.embedding _).obj (crossingObj k i hq (!o) true (0 + 1)) :=
        (dif_neg one_ne_zero).trans (dif_pos rfl)
      have sub : ∀ {M : Mat_ (ShiftedDotted k (n + n))} {X}, M = (Mat_.embedding _).obj X →
          Subsingleton M.ι := by
        rintro _ X rfl
        exact inferInstanceAs (Subsingleton PUnit)
      refine ⟨fun p => ?_, (embedding_summand _ _ h0).2, (embedding_summand _ _ h1).2⟩
      by_cases e0 : p = 0
      · subst e0
        exact sub h0
      by_cases e1 : p = 1
      · subst e1
        exact sub h1
      · have := isEmpty_of_isZero (HomologicalComplex.isZero_double_X
          (crossingEdge k i hq (!o) 0 |> (Mat_.embedding _).map) hpq p e0 e1)
        exact @IsEmpty.instSubsingleton _ this
    obtain ⟨h, h', h''⟩ := crossing _ rfl
    exact ⟨h, h', fun _ _ _ => h''⟩

/-- The complex of a piece has at most one summand in every degree. -/
theorem piece_summand_ext [Nontrivial k] {q : PlanarPiece} (hq : q.place + q.ins ≤ n)
    {y y' : ComplexSummand (pieceComplex k n q).1} (h : (y.1 : ℤ) = y'.1) : y = y' := by
  obtain ⟨⟨i, hi⟩, x⟩ := y
  obtain ⟨⟨j, hj⟩, x'⟩ := y'
  obtain rfl : i = j := h
  have := (card_piece_summands (k := k) hq).1 i
  rw [Subsingleton.elim x x']

section States

/-- **The smoothings of its crossings determine a summand** of the complex of a word. -/
theorem wordState_injective [Nontrivial k] : ∀ {n : ℕ} {w : List PlanarPiece}, Fits n w →
    ∀ {x y : Σ i, ((wordComplex k n w).1.X i).ι},
      (∀ l, wordState k n w l x.1 x.2 = wordState k n w l y.1 y.2) → x = y
  | n, [], _, ⟨i, x⟩, ⟨j, y⟩, _ => by
    obtain rfl : i = 0 := x.down
    obtain rfl : j = 0 := y.down
    exact congrArg (Sigma.mk 0) (Subsingleton.elim (α := PLift ((0 : ℤ) = 0)) x y)
  | n, q :: w, h, ⟨i, x⟩, ⟨j, y⟩, hl => by
    have h1 : upperSummand x.1 = upperSummand y.1 :=
      complexSummand_ext (wordState_injective h.2 fun l => hl (l + 1))
    have h2 : lowerSummand x.1 = lowerSummand y.1 := by
      refine piece_summand_ext h.1 ?_
      have h0 : decide (((lowerSummand x.1).1 : ℤ) = 1) = decide (((lowerSummand y.1).1 : ℤ) = 1) :=
        hl 0
      have hx := (piece_summand h.1 (lowerSummand x.1)).1
      have hy := (piece_summand h.1 (lowerSummand y.1)).1
      rw [decide_eq_decide] at h0
      rcases hx with hx | ⟨hx, -⟩ <;> rcases hy with hy | ⟨hy, -⟩ <;> simp [hx, hy] at h0 ⊢
    have h3 : x.1 = y.1 := summands_ext h1 h2
    obtain rfl : i = j := (upperSummand_add_lowerSummand x).symm.trans
      ((congrArg₂ (fun a b => (a : ℤ) + b) (congrArg (fun z => (z.1 : ℤ)) h1)
        (congrArg (fun z => (z.1 : ℤ)) h2)).trans (upperSummand_add_lowerSummand y))
    obtain rfl : x = y := Subtype.ext h3
    rfl

/-- Only crossings have a second smoothing. -/
theorem exists_cross_of_wordState : ∀ {n : ℕ} {w : List PlanarPiece}, Fits n w →
    ∀ {l i} {x : ((wordComplex k n w).1.X i).ι}, wordState k n w l i x = true →
      ∃ p o, w[l]? = some (.cross p o)
  | n, [], _, l, i, x, hl => by simp [wordState] at hl
  | n, q :: w, h, 0, i, x, hl => by
    rcases (piece_summand h.1 (lowerSummand x.1)).1 with h0 | ⟨-, p, o, rfl⟩
    · have h1 : ((lowerSummand x.1).1 : ℤ) = 1 := of_decide_eq_true hl
      omega
    · exact ⟨p, o, rfl⟩
  | n, q :: w, h, l + 1, i, x, hl =>
    exists_cross_of_wordState h.2 (x := (upperSummand x.1).2) hl

/-- **Every choice of smoothings of the crossings is a summand** of the complex of a word. -/
theorem exists_wordState_eq [Nontrivial k] : ∀ {n : ℕ} {w : List PlanarPiece}, Fits n w →
    ∀ σ : ℕ → Bool, (∀ l, σ l = true → ∃ p o, w[l]? = some (.cross p o)) →
      ∃ x : Σ i, ((wordComplex k n w).1.X i).ι, ∀ l, wordState k n w l x.1 x.2 = σ l
  | n, [], _, σ, hσ => by
    refine ⟨⟨0, ⟨rfl⟩⟩, fun l => ?_⟩
    have h1 : σ l = false := Bool.eq_false_iff.2 fun h => by simpa using hσ l h
    rw [h1]
    simp [wordState]
  | n, q :: w, h, σ, hσ => by
    obtain ⟨x, hx⟩ := exists_wordState_eq h.2 (fun l => σ (l + 1)) fun l hl => hσ (l + 1) hl
    obtain ⟨y, hy⟩ : ∃ y : ComplexSummand (pieceComplex k n q).1,
        decide ((y.1 : ℤ) = 1) = σ 0 := by
      obtain ⟨-, ⟨y₀⟩, h1⟩ := card_piece_summands (k := k) h.1
      rcases hs : σ 0 with - | -
      · exact ⟨⟨⟨0, not_isZero_of_summand y₀⟩, y₀⟩, rfl⟩
      · obtain ⟨p, o, hq⟩ := hσ 0 hs
        obtain ⟨y₁⟩ := h1 p o (Option.some_injective _ hq)
        exact ⟨⟨⟨1, not_isZero_of_summand y₁⟩, y₁⟩, rfl⟩
    let z : ∀ i, ComplexSummand (stackFamily (wordComplex k (q.after n) w).1
        (pieceComplex k n q).1 i) :=
      pairSummand ⟨⟨x.1, not_isZero_of_summand x.2⟩, x.2⟩ y
    refine ⟨⟨x.1 + y.1, ⟨z, Fin.sum_univ_two fun i => ((z i).1 : ℤ)⟩⟩, fun l => ?_⟩
    rcases l with _ | l
    · exact hy
    · exact hx l

/-- **The degree of a summand** of the complex of a word is the number of its second smoothings. -/
theorem degree_wordState : ∀ {n : ℕ} {w : List PlanarPiece}, Fits n w →
    ∀ i (x : ((wordComplex k n w).1.X i).ι),
      i = ∑ l ∈ Finset.range w.length, if wordState k n w l i x = true then 1 else 0
  | n, [], _, i, x => x.down
  | n, q :: w, h, i, x => by
    have h1 := degree_wordState h.2 _ (upperSummand x.1).2
    have h2 : ((lowerSummand x.1).1 : ℤ) =
        if wordState k n (q :: w) 0 i x = true then 1 else 0 := by
      have key : ∀ d : ℤ, d = 0 ∨ d = 1 → d = if decide (d = 1) = true then 1 else 0 := by
        rintro d (rfl | rfl) <;> rfl
      exact key _ ((piece_summand h.1 (lowerSummand x.1)).1.imp id And.left)
    rw [List.length_cons, Finset.sum_range_succ', ← h2]
    exact (upperSummand_add_lowerSummand x).symm.trans (congrArg (· + _) h1)

/-- The shift of a summand of the complex of a word is its degree. -/
theorem shift_word_summand : ∀ {n : ℕ} {w : List PlanarPiece}, Fits n w →
    ∀ i (x : ((wordComplex k n w).1.X i).ι), (((wordComplex k n w).1.X i).X x).shift = i
  | n, [], _, i, x => x.down.symm
  | n, q :: w, h, i, x => by
    have h1 := shift_word_summand h.2 _ (upperSummand x.1).2
    have h2 := (piece_summand h.1 (lowerSummand x.1)).2.1
    refine Eq.trans ?_ (upperSummand_add_lowerSummand x)
    exact (Fin.sum_univ_two fun j => (((stackFamily (wordComplex k (q.after n) w).1
      (pieceComplex k n q).1 j).X (x.1 j).1).X (x.1 j).2).shift).trans (congrArg₂ (· + ·) h1 h2)

/-- The differential of a stack on its summands. -/
theorem stack_d_apply {a b c : ℕ} {X : TangleKom k (b + c)} {Y : TangleKom k (a + b)} {i j : ℤ}
    (x : ((X.stack Y).1.X i).ι) (y : ((X.stack Y).1.X j).ι) :
    (X.stack Y).1.d i j x y ≫ (stackSummandIso y.1).hom = (stackSummandIso x.1).hom ≫
      stackEntry (upperSummand x.1) (upperSummand y.1) (lowerSummand x.1) (lowerSummand y.1) :=
  stackComplex_d_apply (hc := Or.inl rfl) (hX := X.2) (hY := Y.2) x y

/-- **A nonzero entry of the differential smooths one crossing otherwise.** -/
theorem exists_edge_of_d_ne_zero : ∀ {n : ℕ} {w : List PlanarPiece}, Fits n w →
    ∀ {i j} {x : ((wordComplex k n w).1.X i).ι} {y : ((wordComplex k n w).1.X j).ι},
      (wordComplex k n w).1.d i j x y ≠ 0 →
        ∃ l, wordState k n w l i x = false ∧ ∀ l', wordState k n w l' j y =
          Function.update (fun l => wordState k n w l i x) l true l'
  | n, [], _, i, j, x, y, hd => absurd rfl hd
  | n, q :: w, h, i, j, x, y, hd => by
    have hE : stackEntry (upperSummand x.1) (upperSummand y.1) (lowerSummand x.1)
        (lowerSummand y.1) ≠ 0 := fun h0 => hd ((cancel_mono (stackSummandIso y.1).hom).1
      ((stack_d_apply x y).trans ((congrArg (_ ≫ ·) h0).trans
        (Limits.comp_zero.trans Limits.zero_comp.symm))))
    have hid : ∀ {m : ℕ} {K : CochainComplex (Mat_ (ShiftedDotted k m)) ℤ} {a b : ComplexSummand K},
        summandId K a b ≠ 0 → a = b := fun h0 => by
      by_contra hne
      exact h0 (dif_neg hne)
    by_cases h1 : stackMap (summandD _ (upperSummand x.1) (upperSummand y.1))
        (summandId _ (lowerSummand x.1) (lowerSummand y.1)) = 0
    · have h2 : stackMap (summandId _ (upperSummand x.1) (upperSummand y.1))
          (summandD _ (lowerSummand x.1) (lowerSummand y.1)) ≠ 0 := fun h2 => hE (by
        rw [stackEntry, h1, h2, smul_zero, add_zero])
      have hu := hid fun h0 => h2 (by rw [h0, stackMap_zero_left])
      have hl : summandD _ (lowerSummand x.1) (lowerSummand y.1) ≠ 0 := fun h0 =>
        h2 (by rw [h0, stackMap_zero_right])
      have hrel : ((lowerSummand x.1).1 : ℤ) + 1 = (lowerSummand y.1).1 := by
        by_contra hne
        exact hl (congrFun (congrFun ((pieceComplex k n q).1.shape _ _ hne) _) _)
      have hx := (piece_summand h.1 (lowerSummand x.1)).1
      have hy := (piece_summand h.1 (lowerSummand y.1)).1
      refine ⟨0, decide_eq_false (by omega), fun l' => ?_⟩
      rcases l' with _ | l'
      · rw [Function.update_self]
        exact decide_eq_true (by omega)
      · rw [Function.update_of_ne (Nat.succ_ne_zero l')]
        exact congrArg (fun z : ComplexSummand _ => wordState k (q.after n) w l' z.1 z.2) hu.symm
    · have hl := hid fun h0 => h1 (by rw [h0, stackMap_zero_right])
      obtain ⟨l, hl0, hl1⟩ := exists_edge_of_d_ne_zero h.2 (x := (upperSummand x.1).2)
        (y := (upperSummand y.1).2) fun h0 => h1 (by
          rw [show summandD _ (upperSummand x.1) (upperSummand y.1) = 0 from h0,
            stackMap_zero_left])
      refine ⟨l + 1, hl0, fun l' => ?_⟩
      rcases l' with _ | l'
      · rw [Function.update_of_ne (Nat.succ_ne_zero l).symm]
        exact congrArg (fun z : ComplexSummand _ => decide ((z.1 : ℤ) = 1)) hl.symm
      · refine (hl1 l').trans ?_
        by_cases e : l' = l
        · subst e
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne e, Function.update_of_ne fun h => e (Nat.succ_injective h)]
          rfl

end States

section Dots

theorem Passes.add {A B : ShiftedDotted k n} {C : DottedCobordism A.smoothing A.smoothing}
    {C' : DottedCobordism B.smoothing B.smoothing} {f g : A ⟶ B} (hf : Passes C C' f)
    (hg : Passes C C' g) : Passes C C' (f + g) := by
  simp only [Passes, Functor.map_add, Preadditive.comp_add, Preadditive.add_comp] at *
  rw [hf, hg]

theorem Passes.zsmul {A B : ShiftedDotted k n} {C : DottedCobordism A.smoothing A.smoothing}
    {C' : DottedCobordism B.smoothing B.smoothing} {f : A ⟶ B} (hf : Passes C C' f) (m : ℤ) :
    Passes C C' (m • f) := by
  simp only [Passes, Functor.map_zsmul, Preadditive.comp_zsmul, Preadditive.zsmul_comp] at *
  rw [hf]

theorem passes_id {A B : ShiftedDotted k n} (f : A ⟶ B) :
    Passes (DottedCobordism.id A.smoothing) (DottedCobordism.id B.smoothing) f :=
  (congrArg (· ≫ f.hom) (Cob3Dotl.homMk_id k _)).trans ((Category.id_comp _).trans
    ((Category.comp_id _).symm.trans (congrArg (f.hom ≫ ·) (Cob3Dotl.homMk_id k _).symm)))

theorem passes_summandId {X : TangleKom k n} (A : SpotDot X) (x y : ComplexSummand X.1) :
    Passes (A x.1 x.2) (A y.1 y.2) (summandId X.1 x y) := by
  by_cases h : x = y
  · subst h
    rw [summandId, dif_pos rfl]
    exact Passes.id _
  · rw [summandId, dif_neg h]
    exact Passes.zero

/-- **The dots at the places of a word pass the entries of the differential.** -/
theorem passes_wordDot : ∀ {n : ℕ} {w : List PlanarPiece} (l p : ℕ) {i j}
    (x : ((wordComplex k n w).1.X i).ι) (y : ((wordComplex k n w).1.X j).ι),
      Passes (wordDot k n w l p i x) (wordDot k n w l p j y) ((wordComplex k n w).1.d i j x y)
  | n, w, 0, p, i, j, x, y => by
    by_cases h : p < n
    · rw [show wordDot k n w 0 p = rimDot _ (Fin.castAdd _ ⟨p, h⟩) from wordDot_zero n w ⟨p, h⟩]
      exact homMk_dotAt_comp k _ _
    · rw [show wordDot k n w 0 p = noDot _ by cases w <;> exact dif_neg h]
      exact passes_id _
  | n, [], l + 1, p, i, j, x, y => Passes.zero
  | n, q :: w, l + 1, p, i, j, x, y => by
    let A := wordDot k (q.after n) w l p
    change Passes (A.stack (noDot (pieceComplex k n q)) i x)
      (A.stack (noDot (pieceComplex k n q)) j y) _
    refine Passes.of_comp_iso (e := stackSummandIso y.1) ?_ (passes_stackSummandIso A _ y)
    have h1 : Passes (A _ (upperSummand x.1).2) (A _ (upperSummand y.1).2)
        (summandD _ (upperSummand x.1) (upperSummand y.1)) := passes_wordDot l p _ _
    have h2 := (h1.stackMap (passes_id (summandId _ (lowerSummand x.1) (lowerSummand y.1)))).add
      (((passes_summandId A (upperSummand x.1) (upperSummand y.1)).stackMap
        (passes_id (summandD _ (lowerSummand x.1) (lowerSummand y.1)))).zsmul
          ((upperSummand x.1).1 : ℤ).negOnePow)
    have h3 := (passes_stackSummandIso A (noDot (pieceComplex k n q)) x).comp h2
    exact (stack_d_apply x y).symm ▸ h3

end Dots

section Split

variable {a b c : ℕ} {X : TangleKom k (b + c)} {Y : TangleKom k (a + b)}

/-- An entry of a stack along the lower factor. -/
theorem splits_stackEntry_lower {x x' : ComplexSummand X.1} {y y' : ComplexSummand Y.1} (h : x = x')
    {C C' : DottedCobordism ((Y.1.X y.1).X y.2).smoothing ((Y.1.X y.1).X y.2).smoothing}
    (hy : Splits (summandD Y.1 y y') C C') :
    Splits (stackEntry x x' y y') (stackDot (DottedCobordism.id _) C)
      (stackDot (DottedCobordism.id _) C') := by
  subst h
  have h0 : summandD X.1 x x = 0 := congrFun (congrFun (X.1.shape _ _ (by simp)) _) _
  rw [stackEntry, h0, stackMap_zero_left, zero_add, summandId, dif_pos rfl, eqToHom_refl]
  exact (hy.stackRight _).negOnePow_smul _

/-- An entry of a stack along the upper factor. -/
theorem splits_stackEntry_upper {x x' : ComplexSummand X.1} {y y' : ComplexSummand Y.1} (h : y = y')
    {C C' : DottedCobordism ((X.1.X x.1).X x.2).smoothing ((X.1.X x.1).X x.2).smoothing}
    (hx : Splits (summandD X.1 x x') C C') :
    Splits (stackEntry x x' y y') (stackDot C (DottedCobordism.id _))
      (stackDot C' (DottedCobordism.id _)) := by
  subst h
  have h0 : summandD Y.1 y y = 0 := congrFun (congrFun (Y.1.shape _ _ (by simp)) _) _
  rw [stackEntry, h0, stackMap_zero_right, smul_zero, add_zero, summandId, dif_pos rfl,
    eqToHom_refl]
  exact hx.stackLeft _

end Split

/-- A dot on the lower one of two stacked summands, seen on the stack. -/
theorem passes_lowerDot {a b c : ℕ} {X : TangleKom k (b + c)} {Y : TangleKom k (a + b)} {i : ℤ}
    (z : ((X.stack Y).1.X i).ι) (p : Port (summandHoles z 1) (summandHoles z 1)) :
    Passes (A := ((X.stack Y).1.X i).X z)
      ((stackArcs a b c).dotMap (dotInHole (summandHoles z) 1 p))
      (stackDot (DottedCobordism.id ((X.1.X (upperSummand z.1).1).X (upperSummand z.1).2).smoothing)
        (dotAt ((Y.1.X (lowerSummand z.1).1).X (lowerSummand z.1).2).smoothing p))
      (stackSummandIso z.1).hom := by
  refine Passes.map (stackArcs a b c) (isDrawable_stackArcs a b c)
    (φ := (summandSlotsIso z.1).hom) fun
    | ⟨0, _⟩ => ?_
    | ⟨1, _⟩ => ?_
  · exact (dotInHole_of_ne (summandHoles z) (show (0 : Fin 2) ≠ 1 by decide) p) ▸ Passes.id _
  · exact (dotInHole_self (summandHoles z) 1 p) ▸ Passes.id _

/-- **Along an edge the differential of a word, followed by some morphism back, is the sum of the
dots** at the lower left and the upper right corner of the crossing that changes. -/
theorem splits_word [Nontrivial k] : ∀ {n : ℕ} {w : List PlanarPiece}, Fits n w → ∀ {l p o},
    w[l]? = some (.cross p o) → ∀ {i j} {x : ((wordComplex k n w).1.X i).ι}
      {y : ((wordComplex k n w).1.X j).ι}, wordState k n w l i x = false →
      (∀ l', wordState k n w l' j y = Function.update (fun l => wordState k n w l i x) l true l') →
        Splits ((wordComplex k n w).1.d i j x y) (wordDot k n w l p i x)
          (wordDot k n w (l + 1) (p + 1) i x)
  | n, [], _, l, p, o, hw, i, j, x, y, hx, hy => by simp at hw
  | n, q :: w, h, 0, p, o, hw, i, j, x, y, hx, hy => by
    obtain rfl : q = .cross p o := Option.some_injective _ hw
    have hu : upperSummand x.1 = upperSummand y.1 :=
      complexSummand_ext (wordState_injective h.2 fun l => ((hy (l + 1)).trans
        (Function.update_of_ne (Nat.succ_ne_zero l) _ _)).symm)
    have hx0 : ((lowerSummand x.1).1 : ℤ) = 0 := by
      rcases (piece_summand h.1 (lowerSummand x.1)).1 with h0 | ⟨h0, -⟩
      · exact h0
      · exact absurd (decide_eq_true h0) (Bool.eq_false_iff.1 hx)
    have hy1 : ((lowerSummand y.1).1 : ℤ) = 1 :=
      of_decide_eq_true ((hy 0).trans (Function.update_self _ _ _))
    have key := splits_stackEntry_lower hu (splits_piece h.1 hx0 hy1)
    refine Splits.of_comp (g := (stackSummandIso y.1).hom) ?_
    refine (stack_d_apply x y).symm ▸ key.iso_comp ?_ ?_
    · exact (wordDot_outEnd x (.inl ⟨p, _⟩)) ▸ passes_lowerDot x _
    · exact (wordDot_outEnd x (.inr ⟨p + 1, _⟩)) ▸ passes_lowerDot x _
  | n, q :: w, h, l + 1, p, o, hw, i, j, x, y, hx, hy => by
    have hl : lowerSummand x.1 = lowerSummand y.1 := by
      refine piece_summand_ext h.1 ?_
      have h0 : decide (((lowerSummand y.1).1 : ℤ) = 1) = decide (((lowerSummand x.1).1 : ℤ) = 1) :=
        (hy 0).trans (Function.update_of_ne (Nat.succ_ne_zero l).symm _ _)
      have hx := (piece_summand h.1 (lowerSummand x.1)).1
      have hy := (piece_summand h.1 (lowerSummand y.1)).1
      rw [decide_eq_decide] at h0
      rcases hx with hx | ⟨hx, -⟩ <;> rcases hy with hy | ⟨hy, -⟩ <;> simp [hx, hy] at h0 ⊢
    have hup : Splits (summandD _ (upperSummand x.1) (upperSummand y.1))
        (wordDot k (q.after n) w l p _ (upperSummand x.1).2)
        (wordDot k (q.after n) w (l + 1) (p + 1) _ (upperSummand x.1).2) :=
      splits_word h.2 hw hx fun l' => (hy (l' + 1)).trans (by
        by_cases e : l' = l
        · subst e
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne e, Function.update_of_ne fun h => e (Nat.succ_injective h)]
          rfl)
    have key := splits_stackEntry_upper hl hup
    refine Splits.of_comp (g := (stackSummandIso y.1).hom) ?_
    refine (stack_d_apply x y).symm ▸ key.iso_comp (passes_stackSummandIso _ (noDot _) x)
      (passes_stackSummandIso _ (noDot _) x)

end FoamCat

end
