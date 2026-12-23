/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.SlotKernel
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.SlotWeight

/-!
# Colourings of the annuli of a slot by cells

A colouring of an annulus is a cell with the sides left of it and at its slit.  With a colouring of
one annulus on the inner end of the collar of a slot, those of the other are the cells with the same
outer sides.

## Main definitions

* `FurtherTheorems.GraphHQFT.ringCell`: the cell of an annulus.

## Main results

* `FurtherTheorems.GraphHQFT.sum_slotColouring`: a sum over colourings as one over cells.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT
open FieldTheoryResults.DeltaSurface FieldTheoryResults.CouponRows FurtherProofs.HQFTComparison
open scoped Classical

universe w w' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- **The cell of an annulus** with labels on its sides and states on its triangles. -/
def ringCell {J I₀ : Type*} (label : Fin 4 → Fin 3 → J) (state : Fin 4 → I₀) : Cell J I₀ :=
  ⟨label 0 0, label 0 2, label 3 0, label 3 2, label 3 1, state⟩

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ}

/-- The middle label of a triangle with a state has the degree of the product. -/
theorem deg_eq_of_lt_rank {a b c : R.Label} {i : ℕ} (h : i < R.rank a b c) : b.1 = a.1 * c.1 := by
  by_contra hne
  simp [R.rank_eq_zero hne] at h

variable {ρ : PathDegree slotPattern.Space G} {Y : Type} [TopologicalSpace Y]
  {tri : Fin 4 → C(stdSimplex ℝ (Fin 3), Y)} (h : IsRing tri) {d : Fin 4 → Fin 3 → G}
  (c₀ : Colouring tri d R) (e : Bool) (hd : ∀ m l, slotDegree ρ (e, m) l = d m l) {hi lo : R.Label}

/-- Equal sides have equal degrees. -/
theorem slotDegree_eq {e e' : Bool} {m m' : Fin 4} {l l' : Fin 3}
    (h : ringSide m l = ringSide m' l') (h' : e = e' ∨ ringSide m l = 1 ∨ ringSide m l = 7) :
    slotDegree ρ (e, m) l = slotDegree ρ (e', m') l' :=
  congrArg (colourDeg ρ _) (slotSide_eq_iff.2 ⟨h, h'⟩)

include h hd in
/-- **The colouring with a given cell** of the second annulus. -/
theorem exists_slotColouring {y : Cell R.Label ℕ} (hside : y.side = c₀.label 3 1)
    (hhi : hi.1 = slotDegree ρ (!e, 1) 2) (hcut : y.cut.1 = slotDegree ρ (!e, 3) 2)
    (h₀ : y.state 0 < R.rank y.upLeft (c₀.label 0 1) y.downLeft)
    (h₁ : y.state 1 < R.rank y.upRight y.upLeft hi) (h₂ : y.state 2 < R.rank lo y.cut y.downLeft)
    (h₃ : y.state 3 < R.rank y.upRight y.side y.cut) :
    ∃ c : Colouring slotTri (slotDegree ρ) R,
      ((∀ m l, c.label (e, m) l = c₀.label m l) ∧ ∀ m, c.state (e, m) = c₀.state m) ∧
      (c.label (!e, 1) 2 = hi ∧ c.label (!e, 2) 0 = lo) ∧
      ringCell (fun m => c.label (!e, m)) (fun m => c.state (!e, m)) = y := by
  let L : Fin 8 → R.Label :=
    ![y.upLeft, c₀.label 0 1, y.downLeft, y.upRight, hi, lo, y.cut, c₀.label 3 1]
  have hdeg : ∀ m l, (L (ringSide m l)).1 = slotDegree ρ (!e, m) l := by
    have hD := fun m => colourDeg_slotFace_one ρ false (!e) m
    have hc : ∀ m l, (c₀.label m l).1 = d m l := fun m l =>
      R.mem_labelsOfDegree.1 (c₀.label_mem m l)
    have e₁ : (c₀.label 0 1).1 = slotDegree ρ (!e, 0) 1 :=
      (hc 0 1).trans ((hd 0 1).symm.trans (slotDegree_eq rfl (.inr (.inl rfl))))
    have e₇ : (c₀.label 3 1).1 = slotDegree ρ (!e, 3) 1 :=
      (hc 3 1).trans ((hd 3 1).symm.trans (slotDegree_eq rfl (.inr (.inr rfl))))
    have e₃ : y.upRight.1 = slotDegree ρ (!e, 3) 0 := by
      have := deg_eq_of_lt_rank h₃
      rw [hside, e₇, hcut] at this
      exact (mul_right_cancel (this.symm.trans (hD 3)))
    have e₀ : y.upLeft.1 = slotDegree ρ (!e, 0) 0 := by
      rw [deg_eq_of_lt_rank h₁, e₃, hhi]
      exact ((congrArg (· * _) (slotDegree_eq (by rfl) (.inl rfl))).trans (hD 1).symm).trans
        (slotDegree_eq (by rfl) (.inl rfl))
    have e₂ : y.downLeft.1 = slotDegree ρ (!e, 0) 2 := by
      have := deg_eq_of_lt_rank h₀
      rw [e₁, e₀] at this
      exact (mul_left_cancel (this.symm.trans (hD 0)))
    have e₅ : lo.1 = slotDegree ρ (!e, 2) 0 := by
      have := deg_eq_of_lt_rank h₂
      rw [hcut, e₂] at this
      refine mul_right_cancel (this.symm.trans ((slotDegree_eq (by rfl) (.inl rfl)).trans
        ((hD 2).trans (congrArg (_ * ·) (slotDegree_eq (by rfl) (.inl rfl))))))
    have key : ∀ i, (L i).1 = slotDegree ρ (!e, (ringSideAt i).1) (ringSideAt i).2 := fun
      | 0 => e₀
      | 1 => e₁
      | 2 => e₂
      | 3 => e₃
      | 4 => hhi
      | 5 => e₅
      | 6 => hcut
      | 7 => e₇
    exact fun m l => (key _).trans (slotDegree_eq (ringSide_ringSideAt _) (.inl rfl))
  have hc₀ : ∀ {m m' l l'}, ringSide m l = ringSide m' l' → c₀.label m l = c₀.label m' l' :=
    fun e => c₀.label_eq _ _ _ _ ((h _ _ _ _).2 (ring_sideMiddlePoint_eq_iff.2 e))
  have hL : ∀ {m l}, ringSide m l = 1 ∨ ringSide m l = 7 → c₀.label m l = L (ringSide m l) := by
    rintro m l (e | e)
    · exact (hc₀ (m' := 0) (l' := 1) e).trans (congrArg L e).symm
    · exact (hc₀ (m' := 3) (l' := 1) e).trans (congrArg L e).symm
  let c : Colouring slotTri (slotDegree ρ) R :=
    { label := fun p l => if p.1 = e then c₀.label p.2 l else L (ringSide p.2 l)
      state := fun p => if p.1 = e then c₀.state p.2 else y.state p.2
      label_mem := fun p l => by
        obtain ⟨e', m⟩ := p
        dsimp only
        split_ifs with he
        · subst he
          rw [hd]
          exact c₀.label_mem m l
        · obtain rfl := Bool.eq_not_of_ne he
          exact R.mem_labelsOfDegree.2 (hdeg m l)
      label_eq := fun p l p' l' he => by
        obtain ⟨h₁, h₂⟩ := slotSide_eq_iff.1 he
        split_ifs with hp hp' hp'
        · exact hc₀ h₁
        · rw [← h₁]
          exact hL (h₂.resolve_left fun h => hp' (h.symm.trans hp))
        · rw [h₁]
          exact (hL (h₁ ▸ h₂.resolve_left fun h => hp (h.trans hp'))).symm
        · rw [h₁]
      state_lt := fun p => by
        obtain ⟨e', m⟩ := p
        dsimp only
        split_ifs with he
        · exact c₀.state_lt m
        · match m with
          | 0 => exact h₀
          | 1 => exact h₁
          | 2 => exact h₂
          | 3 => exact show y.state 3 < R.rank y.upRight (c₀.label 3 1) y.cut from hside ▸ h₃ }
  have hne : (!e) ≠ e := Bool.not_ne_self e
  refine ⟨c, ⟨fun m l => if_pos rfl, fun m => if_pos rfl⟩, ⟨if_neg hne, if_neg hne⟩, ?_⟩
  simp only [ringCell, c, if_neg hne]
  cases y
  congr
  exact hside.symm

variable {E : Finset G} {N : ℕ}

theorem SlotCell.among_injective (b : R.FinLabel E) :
    Injective (SlotCell.among (N := N) b) := fun z z' e => by
  have hl : ∀ f : Cell R.Label ℕ → R.Label, f (z.among b) = f (z'.among b) := fun f => congrArg f e
  have hs : ∀ t, (z.among b).state t = (z'.among b).state t := fun t => by rw [e]
  have hi := R.incl_injective E
  exact Prod.ext (hi (hl (·.cut))) (Prod.ext (Prod.ext (hi (hl (·.upRight))) (Fin.ext (hs 3)))
    (Prod.ext (Prod.ext (hi (hl (·.downLeft))) (Fin.ext (hs 2)))
      (Prod.ext (Prod.ext (hi (hl (·.upLeft))) (Fin.ext (hs 1))) (Fin.ext (hs 0)))))

include h hd in
/-- **A sum over the colourings of the second annulus** with given labels at its slit is one over
cells. -/
theorem sum_slotColouring (b : R.FinLabel E) (hb : R.incl E b = c₀.label 3 1)
    (hE : ∀ m l, slotDegree ρ (!e, m) l ∈ E)
    (hN : ∀ a b c : R.FinLabel E, R.rank (R.incl E a) (R.incl E b) (R.incl E c) ≤ N)
    (hhi : hi.1 = slotDegree ρ (!e, 1) 2) {M : Type*} [AddCommMonoid M] (X : Cell R.Label ℕ → M)
    (hX : ∀ z : SlotCell (R.FinLabel E) (Fin N), X (z.among b) ≠ 0 →
      (z.among b).cut.1 = slotDegree ρ (!e, 3) 2 ∧
      (z.among b).state 0 < R.rank (z.among b).upLeft (c₀.label 0 1) (z.among b).downLeft ∧
      (z.among b).state 1 < R.rank (z.among b).upRight (z.among b).upLeft hi ∧
      (z.among b).state 2 < R.rank lo (z.among b).cut (z.among b).downLeft ∧
      (z.among b).state 3 < R.rank (z.among b).upRight (z.among b).side (z.among b).cut) :
    (∑ c : Colouring slotTri (slotDegree ρ) R,
      if ((∀ m l, c.label (e, m) l = c₀.label m l) ∧ ∀ m, c.state (e, m) = c₀.state m) ∧
        c.label (!e, 1) 2 = hi ∧ c.label (!e, 2) 0 = lo
      then X (ringCell (fun m => c.label (!e, m)) fun m => c.state (!e, m)) else 0) =
      ∑ z : SlotCell (R.FinLabel E) (Fin N), X (z.among b) := by
  let S : Finset (Colouring slotTri (slotDegree ρ) R) := Finset.univ.filter fun c =>
    ((∀ m l, c.label (e, m) l = c₀.label m l) ∧ ∀ m, c.state (e, m) = c₀.state m) ∧
      c.label (!e, 1) 2 = hi ∧ c.label (!e, 2) 0 = lo
  have hz : ∀ c ∈ S, ∃ z : SlotCell (R.FinLabel E) (Fin N), z.among b =
      ringCell (fun m => c.label (!e, m)) fun m => c.state (!e, m) := fun c hc => by
    have hl : ∀ m l, (c.label (!e, m) l).1 ∈ E := fun m l => by
      rw [R.mem_labelsOfDegree.1 (c.label_mem (!e, m) l)]
      exact hE m l
    have hs : ∀ m, c.state (!e, m) < N := fun m => (c.state_lt _).trans_le
      (hN (labelIn _ (hl m 0)) (labelIn _ (hl m 1)) (labelIn _ (hl m 2)))
    refine ⟨(labelIn _ (hl 3 2), (labelIn _ (hl 3 0), ⟨_, hs 3⟩), (labelIn _ (hl 0 2), ⟨_, hs 2⟩),
      (labelIn _ (hl 0 0), ⟨_, hs 1⟩), ⟨_, hs 0⟩), ?_⟩
    have hside : R.incl E b = c.label (!e, 3) 1 :=
      hb.trans (((Finset.mem_filter.1 hc).2.1.1 3 1).symm.trans
        (c.label_eq _ _ _ _ (slotSide_eq_iff.2 ⟨rfl, .inr (.inr rfl)⟩)))
    refine (Cell.mk.injEq ..).mpr ⟨rfl, rfl, rfl, rfl, hside, funext fun t => ?_⟩
    fin_cases t <;> rfl
  rw [← Finset.sum_filter]
  refine Finset.sum_bij_ne_zero (s := S) (fun c hc _ => (hz c hc).choose)
    (fun _ _ _ => Finset.mem_univ _) (fun c hc _ c' hc' _ hcc => ?_) (fun z _ hz₀ => ?_)
    fun c hc _ => ?_
  · have hy := (hz c hc).choose_spec.symm.trans ((congrArg (SlotCell.among b) hcc).trans
      (hz c' hc').choose_spec)
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := (Finset.mem_filter.1 hc).2
    obtain ⟨⟨h₁', h₂'⟩, h₃', h₄'⟩ := (Finset.mem_filter.1 hc').2
    have hshared : ∀ (c : Colouring slotTri (slotDegree ρ) R) (m : Fin 4), (m = 0 ∨ m = 3) →
        c.label (!e, m) 1 = c.label (e, m) 1 := fun c m hm =>
      c.label_eq _ _ _ _ (slotSide_eq_iff.2 ⟨rfl, .inr (by
        rcases hm with rfl | rfl <;> simp [ringSide])⟩)
    have key : ∀ i, c.label (!e, (ringSideAt i).1) (ringSideAt i).2 =
        c'.label (!e, (ringSideAt i).1) (ringSideAt i).2 := fun
      | 0 => congrArg Cell.upLeft hy
      | 1 => (hshared c 0 (.inl rfl)).trans ((h₁ 0 1).trans ((h₁' 0 1).symm.trans
          (hshared c' 0 (.inl rfl)).symm))
      | 2 => congrArg Cell.downLeft hy
      | 3 => congrArg Cell.upRight hy
      | 4 => h₃.trans h₃'.symm
      | 5 => h₄.trans h₄'.symm
      | 6 => congrArg Cell.cut hy
      | 7 => congrArg Cell.side hy
    have hat : ∀ (c : Colouring slotTri (slotDegree ρ) R) m l,
        c.label (!e, m) l = c.label (!e, (ringSideAt (ringSide m l)).1)
          (ringSideAt (ringSide m l)).2 := fun c m l =>
      c.label_eq _ _ _ _ (slotSide_eq_iff.2 ⟨(ringSide_ringSideAt _).symm, .inl rfl⟩)
    refine Colouring.ext (funext₂ fun p l => ?_) (funext fun p => ?_)
    · obtain ⟨e', m⟩ := p
      by_cases he : e' = e
      · subst he
        exact (h₁ m l).trans (h₁' m l).symm
      · obtain rfl := Bool.eq_not_of_ne he
        rw [hat, hat c', key]
    · obtain ⟨e', m⟩ := p
      by_cases he : e' = e
      · subst he
        exact (h₂ m).trans (h₂' m).symm
      · obtain rfl := Bool.eq_not_of_ne he
        exact congrFun (congrArg Cell.state hy) m
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hX z hz₀
    obtain ⟨c, hc, hc', hy⟩ := exists_slotColouring h c₀ e hd (hi := hi) (lo := lo)
      (y := z.among b) hb hhi h₁ h₂ h₃ h₄ h₅
    have hmem : c ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ c, hc, hc'⟩
    exact ⟨c, hmem, hy ▸ hz₀, SlotCell.among_injective b ((hz c hmem).choose_spec.trans hy)⟩
  · rw [(hz c hc).choose_spec]

end FurtherTheorems.GraphHQFT

end
