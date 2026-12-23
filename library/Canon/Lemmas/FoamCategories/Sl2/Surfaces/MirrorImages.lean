/-
Foams between sl2 ladders as combinations of elementary foams, over the mirror image.
-/
import Canon.Lemmas.FoamCategories.Sl2.DualFoams.Duality
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.ClosedUprights
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.FoamEntries
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.LadderFamilies

/-!
# Foams over the mirror image of a ladder

Below a ladder is its mirror image, and both together are closed up by circles. A foam that changes
only the ladder is then a combination of elementary foams, as far as evaluation sees it. The
coefficients are values of closed foams, so they are symmetric polynomials in the two variables.

* `FoamCat.Sl2.isPath_append_reverse`: coloured ladders over mirror images.
* `FoamCat.Sl2.mirrorOp`: the operator of the foam on the coloured ladder.
* `FoamCat.Sl2.exists_closed_value`: the closed values.
* `FoamCat.Sl2.exists_coefficients`: the combination of elementary foams.
-/

open PresentedBicategory GlFoam GlFoam.Brick FoamBetween
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ} {ℓ ℓ' : Labels m} {u v : List (Rung m)} {p q w : Rows m} {G₀ G O : ℤ × ℤ →₀ ℤ}

/-! ### Mirror images -/

/-- The opposite rung exchanges the colourings above and below it. -/
theorem rungMove_rev {r : Rung m} {L R : Colouring m} (h : Colouring.rungMove r L R) :
    Colouring.rungMove r.rev R L := by
  cases r with
  | single a =>
    obtain ⟨p, hp, rfl⟩ := h
    exact ⟨p, Colouring.canMove_reverse_move, (Colouring.move_reverse_move hp).symm⟩
  | double a =>
    obtain ⟨p, hp, hp', rfl⟩ := h
    have h₁ : Colouring.CanMove a (!p) (Colouring.move a p R) := by
      simpa [Colouring.CanMove, Colouring.move_of_ne] using hp'
    refine ⟨!p, Colouring.canMove_reverse_move, ?_, ?_⟩
    · simp [Colouring.CanMove, Step.source_reverse, Step.target_reverse, Colouring.move_of_ne]
    · rw [Bool.not_not, Colouring.move_reverse_move h₁, Colouring.move_reverse_move hp]

/-- The mirror image of a coloured ladder. -/
theorem isChain_reverse {s : List (Colouring m)} (h : IsChain Colouring.rungMove u s) :
    IsChain Colouring.rungMove (revWord u) s.reverse := by
  induction u generalizing s with
  | nil =>
    obtain ⟨c, rfl⟩ := h
    exact ⟨c, rfl⟩
  | cons r u ih =>
    obtain ⟨c, d, s, rfl, hr, h⟩ := h
    have e : revWord (r :: u) = revWord u ++ [r.rev] := by simp [revWord]
    rw [e]
    exact isChain_append_iff.2 ⟨s.reverse, d, [c], by simp, by simpa using ih h,
      d, c, [], rfl, rungMove_rev hr, c, rfl⟩

/-- A coloured ladder over the mirror image of another one with the same ends. -/
theorem isPath_append_reverse {s t : List (Colouring m)}
    (hu : wordAct Rung.act u (some ℓ) = some ℓ')
    (hs : IsPath Colouring.fits Colouring.rungMove (some ℓ) u s)
    (ht : IsChain Colouring.rungMove v t) (h : t.getLast? = s.getLast?) :
    IsPath Colouring.fits Colouring.rungMove (some ℓ') (v ++ revWord u) (t ++ s.reverse.tail) := by
  obtain ⟨A, c, rfl⟩ := ht.exists_concat
  have hr := isChain_reverse hs.1
  obtain ⟨d, B, hB⟩ := hr.exists_cons
  obtain ⟨e, s', rfl⟩ := hs.1.exists_cons
  obtain ⟨x, hx, hx'⟩ := hs.2
  have hd : (e :: s').getLast? = some d := by
    rw [← List.reverse_reverse (e :: s'), hB, List.getLast?_reverse]; rfl
  rw [List.getLast?_concat, hd, Option.some_inj] at h
  subst h
  have hl : (c :: B).getLast? = some e := by rw [← hB, List.getLast?_reverse]; rfl
  rw [hB, List.tail_cons, List.append_assoc, List.singleton_append]
  refine ⟨isChain_append_iff.2 ⟨A, c, B, rfl, ht, hB ▸ hr⟩, e, ?_, ?_⟩
  · rw [List.getLast?_append_of_ne_nil _ (by simp), hl]
  · rw [← hu]
    exact hs.1.ok_head Colouring.fits_step hx hx'

/-- The second half of a palindrome. -/
theorem eq_tail_reverse {α : Type*} {s t : List α} (h : (s ++ t).reverse = s ++ t)
    (hl : s.length = t.length + 1) : t = s.reverse.tail := by
  rw [List.reverse_append] at h
  have h' := congrArg (List.drop s.length) h
  rw [List.drop_left, List.drop_append, List.drop_eq_nil_of_le (by simp; omega),
    List.length_reverse, hl, Nat.add_sub_cancel_left, List.nil_append, List.drop_one] at h'
  exact h'.symm

/-! ### The operator -/

variable {K : Type} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K}
  {g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H 2 → RatFunInt 2}

/-- The families of uprights closed up are known from their colourings. -/
theorem IsClosedUp.eq_of_levelColouring_eq (hO : IsClosedUp ℓ' O) {o o' : HeightFamily O 2}
    (h : levelColouring m o.1 0 = levelColouring m o'.1 0) : o = o' :=
  familyColouring_injective (funext fun e => Finset.ext fun x => by
    obtain ⟨j, hj⟩ := hO.exists_mem_iff e
    rw [hj, hj, h])

open Classical in
/-- The operator of a foam on the coloured ladders over their mirror images. -/
def mirrorOp (φ : MvPolynomial (Fin 2) ℤ →+* K)
    (g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H 2 → RatFunInt 2) (V : FoamBetween (web G₀) (web G))
    (p q w : Rows m) (O : ℤ × ℤ →₀ ℤ) (s : List (Colouring m)) : List (Colouring m) →₀ K :=
  ∑ b₀ : HeightFamily G₀ 2 with (∃ o : HeightFamily O 2, IsOutside m (p ++ w).length o.1 b₀.1) ∧
      rowPath b₀.1 (p ++ w) 0 = s ++ s.reverse.tail,
    ∑ b : HeightFamily G 2 with IsOutside m p.length b₀.1 b.1,
      single (rowPath b.1 q 0) (foamEntry φ V b₀ b * ladderGauge φ g q b / ladderGauge φ g p b₀)

section Mirror

variable (hG₀ : Shows ℓ' (p ++ w) G₀) (hw : w.reduceOption.length = p.reduceOption.length)
include hG₀ hw

/-- The path of a ladder over its mirror image. -/
theorem rowPath_eq_of_reverse {b₀ : HeightFamily G₀ 2}
    (hr : (rowPath b₀.1 (p ++ w) 0).reverse = rowPath b₀.1 (p ++ w) 0) :
    rowPath b₀.1 (p ++ w) 0 = rowPath b₀.1 p 0 ++ (rowPath b₀.1 p 0).reverse.tail := by
  rw [rowPath_append_tail hG₀] at hr ⊢
  congr 1
  exact eq_tail_reverse hr (by simp [length_rowPath, hw])

variable (hO : IsClosedUp ℓ' O)
include hO

open Classical in
/-- The operator on the coloured ladder of a family. -/
theorem mirrorOp_rowPath (V : FoamBetween (web G₀) (web G)) {o : HeightFamily O 2}
    {b₀ : HeightFamily G₀ 2} (hb : IsOutside m (p ++ w).length o.1 b₀.1)
    (hr : (rowPath b₀.1 (p ++ w) 0).reverse = rowPath b₀.1 (p ++ w) 0) :
    mirrorOp φ g V p q w O (rowPath b₀.1 p 0) =
      ∑ b : HeightFamily G 2 with IsOutside m p.length b₀.1 b.1, single (rowPath b.1 q 0)
        (foamEntry φ V b₀ b * ladderGauge φ g q b / ladderGauge φ g p b₀) := by
  have e := rowPath_eq_of_reverse hG₀ hw hr
  have h : (Finset.univ.filter fun a : HeightFamily G₀ 2 =>
      (∃ o : HeightFamily O 2, IsOutside m (p ++ w).length o.1 a.1) ∧
        rowPath a.1 (p ++ w) 0 = rowPath b₀.1 p 0 ++ (rowPath b₀.1 p 0).reverse.tail) = {b₀} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨⟨o', ha⟩, h⟩ => ?_, by rintro rfl; exact ⟨⟨o, hb⟩, e⟩⟩
    rw [← e] at h
    obtain rfl : o' = o := hO.eq_of_levelColouring_eq (by
      rw [← ha.levelColouring_zero, ← hb.levelColouring_zero]
      exact Option.some_injective _ ((ends_rowPath hG₀ a).1.symm.trans
        ((congrArg List.head? h).trans (ends_rowPath hG₀ b₀).1)))
    exact eq_of_rowPath_eq hG₀ (hb.trans_symm ha) h
  rw [mirrorOp, h, Finset.sum_singleton]

/-- The operator of a foam on a coloured ladder over its mirror image changes only the ladder. -/
theorem entryMap_eq_labelOp (hφ : φ (X 0) ≠ φ (X 1)) (hG : Shows ℓ' (q ++ w) G)
    (hpq : p.length = q.length) {V : FoamBetween (web G₀) (web G)}
    (hV : ∀ b₀ b, foamEntry φ V b₀ b ≠ 0 → IsOutside m p.length b₀.1 b.1) {o : HeightFamily O 2}
    {b₀ : HeightFamily G₀ 2} (hb : IsOutside m (p ++ w).length o.1 b₀.1)
    (hr : (rowPath b₀.1 (p ++ w) 0).reverse = rowPath b₀.1 (p ++ w) 0) :
    entryMap φ g V (p ++ w) (q ++ w) o.1 (single (rowPath b₀.1 (p ++ w) 0) 1) =
      labelOp (fun _ : Unit => mirrorOp φ g V p q w O) 0 p.reduceOption.length ()
        (single (rowPath b₀.1 (p ++ w) 0) 1) := by
  classical
  have e := rowPath_append_tail hG₀ b₀
  have e' := labelOp_single_context (fun _ : Unit => mirrorOp φ g V p q w O)
    (p := 0) (q := p.reduceOption.length) () (pre := []) (t := rowPath b₀.1 p 0)
    (post := (rowPath b₀.1 w p.length).tail) rfl (by simp [length_rowPath, hw])
  rw [List.nil_append, ← e] at e'
  rw [entryMap_single hG₀ V hb, e', mirrorOp_rowPath hG₀ hw hO V hb hr, map_sum, Finset.sum_filter,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h0 : foamEntry φ V b₀ b = 0
  · simp [h0]
  have hb' := hV b₀ b h0
  have hout : IsOutside m (q ++ w).length o.1 b.1 := fun x i j hij =>
    (hb' x i j fun h => hij ⟨h.1, h.2.1, h.2.2.1, by simp; omega⟩).trans
      (hb x i j fun h => hij ⟨h.1, h.2.1, h.2.2.1, by simpa [hpq] using h.2.2.2⟩)
  obtain ⟨h₁, h₂⟩ := row_congr (φ (X 0) - φ (X 1)) (w := w) (j := p.length) (a := b.1) (b := b₀.1)
    fun x i k hk _ => hb' x i k (by omega)
  rw [if_pos hout, if_pos hb', embed_single, List.nil_append, rowPath_append_tail hG, ← hpq, h₁]
  congr 1
  have hne := rowGauge_ne_zero (sub_ne_zero.2 hφ) b₀.1 w p.length
  simp only [ladderGauge, rowGauge_append, zero_add, ← hpq, h₂]
  rw [← mul_assoc (specialValue φ _), ← mul_assoc (specialValue φ _), ← mul_assoc,
    mul_div_mul_right _ _ hne]

end Mirror

/-- The operator keeps the ends of coloured ladders. -/
theorem mirrorOp_mem_supported (hG₀ : Shows ℓ' (p ++ w) G₀) (hp : Shows ℓ p G₀) (hq : Shows ℓ q G)
    (hpq : p.length = q.length) (V : FoamBetween (web G₀) (web G)) {s : List (Colouring m)}
    (hs : IsPath Colouring.fits Colouring.rungMove (some ℓ) p.reduceOption s) :
    mirrorOp φ g V p q w O s ∈ Finsupp.supported K K
      {t | IsPath Colouring.fits Colouring.rungMove (some ℓ) q.reduceOption t ∧
        t.head? = s.head? ∧ t.getLast? = s.getLast?} := by
  classical
  refine Submodule.sum_mem _ fun b₀ hb₀ => Submodule.sum_mem _ fun b hb =>
    Finsupp.single_mem_supported K _ ?_
  have hb := (Finset.mem_filter.1 hb).2
  have h := (Finset.mem_filter.1 hb₀).2.2
  rw [rowPath_append_tail hG₀] at h
  obtain rfl := (List.append_inj h (by rw [length_rowPath, hs.1.length_eq])).1
  refine ⟨isPath_rowPath hq b, ?_, ?_⟩
  · rw [(ends_rowPath hp b₀).1, (ends_rowPath hq b).1, hb.levelColouring_zero]
  · rw [(ends_rowPath hp b₀).2, (ends_rowPath hq b).2, ← hpq,
      levelColouring_congr fun x i => hb x i p.length (by omega)]

/-- The combination of colourings of a foam into uprights that are closed up. -/
theorem foamVector_of_reduceOption_eq_nil (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g)
    (hO : IsClosedUp ℓ' O) {r : Rows m} (hr : r.reduceOption = []) (hH : Shows ℓ' r O)
    (A : FoamBetween PlaneWeb.empty (web O)) (o : HeightFamily O 2) : foamVector φ g A r o.1 =
      (specialValue φ (colourVector 2 A (familyColouring O o.1)) * ladderGauge φ g r o) •
        single [levelColouring m o.1 0] 1 := by
  classical
  refine (foamVector_eq_sum hφ hg A r o.1).trans ((Finset.sum_eq_single o (fun b _ hb =>
    if_neg fun h => hb (hO.eq_of_levelColouring_eq h.levelColouring_zero))
    fun h => absurd (Finset.mem_univ o) h).trans ((if_pos fun _ _ _ _ => rfl).trans ?_))
  rw [rowPath_of_reduceOption_eq_nil hr hH, Finsupp.smul_single_one]

/-- **The closed values** of a foam between two surfaces of elementary foams, through the colourings
of the uprights. -/
theorem exists_closed_value {θ : Polynomial ℤ →+* K}
    (hθ : ∀ s : SymPoly 2 ℤ, φ s.1 = θ (oppositeValue s)) (hφ : φ (X 0) ≠ φ (X 1))
    (h0 : φ (X 0) + φ (X 1) = 0) (hg : IsGauge g) (hO : IsClosedUp ℓ' O) {r P Q : Rows m}
    (hr : r.reduceOption = []) (hPQ : P.length = Q.length) (hO' : Shows ℓ' r O)
    (hP : Shows ℓ' P G₀) {h c : Cell m} {ψ χ} (hh : (h, ψ) ∈ surfaceValues ℓ' r P O G₀)
    (hc : (c, χ) ∈ surfaceValues ℓ' Q r G O) {V : FoamBetween (web G₀) (web G)}
    (hV : ∀ b₀ b, foamEntry φ V b₀ b ≠ 0 → IsOutside m P.length b₀.1 b.1)
    (A : FoamBetween PlaneWeb.empty (web O)) (B : FoamBetween (web O) PlaneWeb.empty) :
    ∃ s : SymPoly 2 ℤ, φ s.1 = ∑ o : HeightFamily O 2, specialValue φ
      (colourVector 2 A (familyColouring O o.1) * colourCovector 2 B (familyColouring O o.1)) *
        Colouring.evaluation (dotVar φ) c (entryMap φ g V P Q o.1
          (Colouring.evaluation (dotVar φ) h (single [levelColouring m o.1 0] 1)))
            [levelColouring m o.1 0] := by
  have hφ' := injective_of_ne hφ
  induction hh using surfaceValues_induction with
  | drawn d n T hT =>
    obtain ⟨s, hs⟩ := exists_oppositeValue_eq hc ((T _ A).stack V) B
    refine ⟨n * s, ?_⟩
    have e := map_surfaceValue hθ hφ h0 hg hc ((T _ A).stack V) B
    rw [← hs, ← hθ] at e
    refine (map_mul φ n.1 s.1).trans ?_
    rw [e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    have e₁ := hT.foamVector_eq hφ h0 hg A o.1
    have e₂ := congrArg (fun v => Colouring.evaluation (dotVar φ) c (entryMap φ g V P Q o.1 v)
      [levelColouring m o.1 0]) e₁
    simp only [foamVector_of_reduceOption_eq_nil hφ hg hO hr hO', map_smul, Finsupp.smul_apply,
      smul_eq_mul, entryMap_foamVector hφ hg hP hPQ hV] at e₂
    rw [rowPath_of_reduceOption_eq_nil hr hO', ← mul_assoc, e₂]
    have hu := hg.isSpecialUnit hφ' o
    have hB := colourCovector_mem_specialisable hφ' B (familyColouring O o.1)
    have h₁ : specialValue φ (colourVector 2 A (familyColouring O o.1) *
        colourCovector 2 B (familyColouring O o.1)) =
          specialValue φ (colourVector 2 A (familyColouring O o.1)) *
            specialValue φ (colourCovector 2 B (familyColouring O o.1)) :=
      specialValue_mul (colourVector_mem_specialisable hφ' A _) hB
    have h₂ : specialValue φ (colourCovector 2 B (familyColouring O o.1) / g O o) =
        specialValue φ (colourCovector 2 B (familyColouring O o.1)) * (specialValue φ (g O o))⁻¹ :=
      (congrArg (specialValue φ) (div_eq_mul_inv _ _)).trans
        ((specialValue_mul hB hu.inv.1).trans (congrArg _ hu.specialValue_inv))
    have key : ∀ {a b u t e ab bu : K}, u ≠ 0 → t ≠ 0 → ab = a * b → bu = b * u⁻¹ →
        a * (u * t) * e * (t⁻¹ * bu) = ab * e := by
      rintro a b u t e _ _ hu ht rfl rfl
      field_simp
    exact key hu.2 (rowGauge_ne_zero (sub_ne_zero.2 hφ) o.1 r 0) h₁ h₂
  | zero => exact ⟨0, by simp [Colouring.evaluation]⟩
  | add h ψ h' ψ' _ _ ih ih' =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨s', hs'⟩ := ih'
    refine ⟨s + s', (map_add φ s.1 s'.1).trans ?_⟩
    rw [hs, hs', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp only [Colouring.evaluation, map_add, LinearMap.add_apply, Finsupp.add_apply, mul_add]
  | smul r h ψ _ ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨r • s, (map_zsmul φ r s.1).trans ?_⟩
    rw [hs, Finset.smul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp only [Colouring.evaluation, map_zsmul, LinearMap.smul_apply, Finsupp.smul_apply,
      mul_smul_comm]

/-- **The coefficients of a foam** are closed values. -/
theorem exists_coefficients {θ : Polynomial ℤ →+* K}
    (hθ : ∀ s : SymPoly 2 ℤ, φ s.1 = θ (oppositeValue s)) (h0 : φ (X 0) + φ (X 1) = 0)
    (hX : Transcendental ℤ (φ (X 0))) (hg : IsGauge g) (hO : IsClosedUp ℓ' O) {r : Rows m}
    (hr : r.reduceOption = []) (hO' : Shows ℓ' r O) (hpq : p.length = q.length)
    (hp : Shows ℓ p G₀) (hq : Shows ℓ q G) (hG₀ : Shows ℓ' (p ++ w) G₀) (hG : Shows ℓ' (q ++ w) G)
    (hw : w.reduceOption.length = p.reduceOption.length)
    (hfam : ∀ (o : HeightFamily O 2) (t : List (Colouring m)),
      IsPath Colouring.fits Colouring.rungMove (some ℓ') (p ++ w).reduceOption t →
        t.head? = some (levelColouring m o.1 0) → t.getLast? = some (levelColouring m o.1 0) →
          ∃ b : HeightFamily G₀ 2, IsOutside m (p ++ w).length o.1 b.1 ∧ rowPath b.1 (p ++ w) 0 = t)
    {n : ℕ} {e c : Fin n → Cell m} {h : Cell m} {ψ}
    {χ : Fin n → FoamBetween PlaneWeb.empty (web G) → FoamBetween (web O) PlaneWeb.empty →
      Polynomial ℤ} (hh : (h, ψ) ∈ surfaceValues ℓ' r (p ++ w) O G₀) (hrev : IsMirrored ℓ' h)
    (hc : ∀ i, (c i, χ i) ∈ surfaceValues ℓ' (q ++ w) r G O)
    (hdual : ∀ f : List (Colouring m) → (List (Colouring m) →₀ K),
      (∀ s, IsPath Colouring.fits Colouring.rungMove (some ℓ) p.reduceOption s →
        f s ∈ Finsupp.supported K K
          {t | IsPath Colouring.fits Colouring.rungMove (some ℓ) q.reduceOption t ∧
            t.head? = s.head? ∧ t.getLast? = s.getLast?}) →
      ∀ s, IsPath Colouring.fits Colouring.rungMove (some ℓ) p.reduceOption s → f s =
        ∑ i, closing (dotVar φ) ℓ' f p.reduceOption (c i) h •
          Colouring.evaluation (dotVar φ) (e i) (single s 1))
    {V : FoamBetween (web G₀) (web G)}
    (hV : ∀ b₀ b, foamEntry φ V b₀ b ≠ 0 → IsOutside m p.length b₀.1 b.1) :
    ∃ σ : Fin n → SymPoly 2 ℤ, ∀ (o : HeightFamily O 2) (b₀ : HeightFamily G₀ 2)
      (b : HeightFamily G 2), IsOutside m (p ++ w).length o.1 b₀.1 → IsOutside m p.length b₀.1 b.1 →
        (rowPath b₀.1 (p ++ w) 0).reverse = rowPath b₀.1 (p ++ w) 0 →
          foamEntry φ V b₀ b = ∑ i, φ (σ i).1 * cellEntry φ g (e i) p q b₀ b := by
  classical
  have hφ : φ (X 0) ≠ φ (X 1) := fun h => zero_ne_one (injective_of_transcendental h0 hX h)
  have hx : dotVar φ false ≠ dotVar φ true := fun e => hφ (neg_injective e)
  have hPQ : (p ++ w).length = (q ++ w).length := by simp [hpq]
  have hV' : ∀ b₀ b, foamEntry φ V b₀ b ≠ 0 → IsOutside m (p ++ w).length b₀.1 b.1 :=
    fun b₀ b hne x i j hij => hV b₀ b hne x i j fun h => hij ⟨h.1, h.2.1, h.2.2.1, by simp; omega⟩
  -- the traces are symmetric
  have key : ∀ i, ∃ s : SymPoly 2 ℤ, φ s.1 =
      closing (dotVar φ) ℓ' (mirrorOp φ g V p q w O) p.reduceOption (c i) h := fun i =>
    hO.exists_trace h0 hX fun A B => by
      obtain ⟨s, hs⟩ := exists_closed_value hθ hφ h0 hg hO hr hPQ hO' hG₀ hh (hc i) hV' A B
      refine ⟨s, hs.trans (Finset.sum_congr rfl fun o _ => congrArg (_ * ·) ?_)⟩
      have ho : IsPath Colouring.fits Colouring.rungMove (some ℓ') r.reduceOption
          [levelColouring m o.1 0] :=
        hr ▸ ⟨⟨_, rfl⟩, _, rfl, congrArg some (hO.labels_eq o).symm⟩
      have hmem := Submodule.mem_inf.2
        ⟨evaluation_mem hx (mem_foamCells_of_mem_surfaceValues hh) ho, hrev hx _ (hO.labels_eq o)⟩
      rw [← Finsupp.supported_inter] at hmem
      refine congrArg (fun v => Colouring.evaluation (dotVar φ) (c i) v [levelColouring m o.1 0])
        (map_eq_of_forall_single _ _ (fun t ht => ?_) hmem)
      obtain ⟨⟨h₁, h₂, h₃⟩, h₄⟩ := ht
      obtain ⟨b₀, hb, rfl⟩ := hfam o t h₁ h₂ h₃
      exact entryMap_eq_labelOp hG₀ hw hO hφ hG hpq hV hb h₄
  choose σ hσ using key
  refine ⟨σ, fun o b₀ b ho hb hr' => ?_⟩
  have e₁ := hdual (mirrorOp φ g V p q w O)
    (fun s hs => mirrorOp_mem_supported hG₀ hp hq hpq V hs) _ (isPath_rowPath hp b₀)
  rw [mirrorOp_rowPath hG₀ hw hO V ho hr'] at e₁
  have e₂ := congrArg (· (rowPath b.1 q 0)) e₁
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, ← hσ] at e₂
  rw [Finset.sum_eq_single b, Finsupp.single_eq_same, div_eq_iff (ladderGauge_ne_zero hφ hg p b₀),
    ← eq_div_iff (ladderGauge_ne_zero hφ hg q b)] at e₂
  · simp only [e₂, cellEntry, if_pos hb, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro a ha hab
    refine Finsupp.single_eq_of_ne fun h => hab (eq_of_rowPath_eq hq ?_ h.symm)
    exact fun x i j hij => (((Finset.mem_filter.1 ha).2).trans_symm hb x i j (hpq ▸ hij)).symm
  · exact fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩) h

end FoamCat.Sl2
