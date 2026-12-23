/-
The parity of the circles of one and of two colours of a coloured web.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.LevelParity
import Canon.Lemmas.LinkPoly.FoamEvaluation.SuccessorParity
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamDegree

/-!
# Circles of one and of two colours

The circles of two colours of a coloured web arise from those of either colour by deleting the
segments with both.  If no two of these meet, the numbers of circles of the first colour, of the
second and of both, and the number of segments with both add up to an even number.

* `GlFoam.PlaneWeb.IsColouring.bichromeTarget_inj`, `bichromeSource_inj`: the curves of two
  colours do not branch.
* `GlFoam.PlaneWeb.IsColouring.even_circlesOf_add`: the parity.
-/

namespace GlFoam.PlaneWeb.IsColouring

open Equiv

variable {Γ : PlaneWeb} {N : ℕ} {γ : Fin Γ.numEdges → Finset (Fin N)}

/-- The curves of two colours leave two segments at two points. -/
theorem bichromeTarget_inj (h : Γ.IsColouring γ) {i j : Fin N} {e e' : Fin Γ.numEdges}
    (he : Γ.IsBichrome γ i j e) (he' : Γ.IsBichrome γ i j e')
    (ht : Γ.bichromeTarget γ i e = Γ.bichromeTarget γ i e') : e = e' := by
  obtain ⟨x, ⟨hx, hb, hs⟩, -⟩ := h.exists_next he
  by_cases hxe : e' = x
  · subst hxe
    rw [ht] at hs
    unfold bichromeTarget bichromeSource at hs
    split_ifs at hs <;> first
      | exact absurd hs (Γ.tail_ne_head e').symm
      | exact absurd hs (Γ.tail_ne_head e')
  obtain ⟨y, -, hy⟩ := h.exists_previous hb
  exact (hy e ⟨hx, he, hs⟩).trans (hy e' ⟨hxe, he', ht.symm.trans hs⟩).symm

/-- The curves of two colours enter two segments at two points. -/
theorem bichromeSource_inj (h : Γ.IsColouring γ) {i j : Fin N} {e e' : Fin Γ.numEdges}
    (he : Γ.IsBichrome γ i j e) (he' : Γ.IsBichrome γ i j e')
    (ht : Γ.bichromeSource γ i e = Γ.bichromeSource γ i e') : e = e' := by
  obtain ⟨x, ⟨hx, hb, hs⟩, -⟩ := h.exists_previous he
  by_cases hxe : x = e'
  · subst hxe
    rw [ht] at hs
    unfold bichromeTarget bichromeSource at hs
    split_ifs at hs <;> first
      | exact absurd hs (Γ.tail_ne_head x).symm
      | exact absurd hs (Γ.tail_ne_head x)
  obtain ⟨y, -, hy⟩ := h.exists_next hb
  exact (hy e ⟨hx, he, hs⟩).trans (hy e' ⟨hxe, he', hs.trans ht⟩).symm

/-- **Circles of two colours.**  If no two segments with both colours meet, the circles of either
colour, the circles of both and these segments are together of even number. -/
theorem even_circlesOf_add (h : Γ.IsColouring γ) (i j : Fin N)
    (hd : ∀ d d', i ∈ γ d → j ∈ γ d → i ∈ γ d' → j ∈ γ d' → Γ.head d ≠ Γ.tail d') :
    Even (Γ.circlesOf (Finset.univ.filter fun e => i ∈ γ e) +
      Γ.circlesOf (Finset.univ.filter fun e => j ∈ γ e) +
      Γ.circlesOf (Finset.univ.filter fun e => ¬ (i ∈ γ e ↔ j ∈ γ e)) +
      (Finset.univ.filter fun e => i ∈ γ e ∧ j ∈ γ e).card) := by
  set A := Finset.univ.filter fun e => i ∈ γ e with hA
  set B := Finset.univ.filter fun e => j ∈ γ e with hB
  set C := Finset.univ.filter fun e => ¬ (i ∈ γ e ↔ j ∈ γ e) with hC
  set D := Finset.univ.filter fun e => i ∈ γ e ∧ j ∈ γ e with hD
  have mA : ∀ e : A, i ∈ γ e.1 := fun e => (Finset.mem_filter.1 e.2).2
  have mB : ∀ e : B, j ∈ γ e.1 := fun e => (Finset.mem_filter.1 e.2).2
  have mC : ∀ e : C, Γ.IsBichrome γ i j e.1 := fun e => (Finset.mem_filter.1 e.2).2
  have mD : ∀ e : D, i ∈ γ e.1 ∧ j ∈ γ e.1 := fun e => (Finset.mem_filter.1 e.2).2
  -- one colour: out and in injective, and every end is a start
  have inT : ∀ (k : Fin N) (e e' : Fin Γ.numEdges), k ∈ γ e → k ∈ γ e' → Γ.tail e = Γ.tail e' →
      e = e' := fun k e e' he he' ht => by
    by_contra hne
    exact Finset.disjoint_left.1 (h.2.2.1 e e' hne ht) he he'
  have inH : ∀ (k : Fin N) (e e' : Fin Γ.numEdges), k ∈ γ e → k ∈ γ e' → Γ.head e = Γ.head e' →
      e = e' := fun k e e' he he' ht => by
    by_contra hne
    exact Finset.disjoint_left.1 (h.2.1 e e' hne ht) he he'
  let tA : A → ℝ × ℝ := fun e => Γ.tail e.1
  let hA' : A → ℝ × ℝ := fun e => Γ.head e.1
  let tB : B → ℝ × ℝ := fun e => Γ.head e.1
  let hB' : B → ℝ × ℝ := fun e => Γ.tail e.1
  let tC : C → ℝ × ℝ := fun e => Γ.bichromeSource γ i e.1
  let hC' : C → ℝ × ℝ := fun e => Γ.bichromeTarget γ i e.1
  let tD : D ⊕ D → ℝ × ℝ := Sum.elim (fun e => Γ.tail e.1) fun e => Γ.head e.1
  let hD' : D ⊕ D → ℝ × ℝ := Sum.elim (fun e => Γ.head e.1) fun e => Γ.tail e.1
  have jA : Function.Injective tA ∧ Function.Injective hA' :=
    ⟨fun e e' he => Subtype.ext (inT i _ _ (mA e) (mA e') he),
      fun e e' he => Subtype.ext (inH i _ _ (mA e) (mA e') he)⟩
  have jB : Function.Injective tB ∧ Function.Injective hB' :=
    ⟨fun e e' he => Subtype.ext (inH j _ _ (mB e) (mB e') he),
      fun e e' he => Subtype.ext (inT j _ _ (mB e) (mB e') he)⟩
  have jC : Function.Injective tC ∧ Function.Injective hC' :=
    ⟨fun e e' he => Subtype.ext (h.bichromeSource_inj (mC e) (mC e') he),
      fun e e' he => Subtype.ext (h.bichromeTarget_inj (mC e) (mC e') he)⟩
  have jD : Function.Injective tD ∧ Function.Injective hD' := by
    constructor <;> rintro (e | e) (e' | e') he <;>
      simp only [tD, hD', Sum.elim_inl, Sum.elim_inr] at he
    · exact congrArg Sum.inl (Subtype.ext (inT i _ _ (mD e).1 (mD e').1 he))
    · exact absurd he.symm (hd _ _ (mD e').1 (mD e').2 (mD e).1 (mD e).2)
    · exact absurd he (hd _ _ (mD e).1 (mD e).2 (mD e').1 (mD e').2)
    · exact congrArg Sum.inr (Subtype.ext (inH i _ _ (mD e).1 (mD e').1 he))
    · exact congrArg Sum.inl (Subtype.ext (inH i _ _ (mD e).1 (mD e').1 he))
    · exact absurd he (hd _ _ (mD e).1 (mD e).2 (mD e').1 (mD e').2)
    · exact absurd he.symm (hd _ _ (mD e').1 (mD e').2 (mD e).1 (mD e).2)
    · exact congrArg Sum.inr (Subtype.ext (inT i _ _ (mD e).1 (mD e').1 he))
  obtain ⟨σA, eA⟩ := exists_successor_perm (s := tA) jA.2 fun e => by
    obtain ⟨e', he', hi⟩ := (h.2.2.2 (Γ.head e.1) i).1 ⟨e.1, rfl, mA e⟩
    exact ⟨⟨e', Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, he'⟩
  obtain ⟨σB, eB⟩ := exists_successor_perm (s := tB) jB.2 fun e => by
    obtain ⟨e', he', hj⟩ := (h.2.2.2 (Γ.tail e.1) j).2 ⟨e.1, rfl, mB e⟩
    exact ⟨⟨e', Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩, he'⟩
  obtain ⟨σC, eC⟩ := exists_successor_perm (s := tC) jC.2 fun e => by
    obtain ⟨e', ⟨-, hb, he'⟩, -⟩ := h.exists_next (mC e)
    exact ⟨⟨e', Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩⟩, he'.symm⟩
  let σD : Perm (D ⊕ D) := Equiv.sumComm D D
  have eD : ∀ e, tD (σD e) = hD' e := by rintro (e | e) <;> rfl
  have cA : Γ.circlesOf A = Nat.card (Quotient (Perm.SameCycle.setoid σA)) :=
    card_quot_meet_eq_card_cycles jA.1 jA.2 σA eA _ (fun _ _ hp => hp)
      fun e => ⟨Γ.head e.1, Or.inr rfl, Or.inl (eA e)⟩
  have cB : Γ.circlesOf B = Nat.card (Quotient (Perm.SameCycle.setoid σB)) :=
    card_quot_meet_eq_card_cycles jB.1 jB.2 σB eB _
      (fun _ _ ⟨p, hp, hp'⟩ => ⟨p, hp.symm, hp'.symm⟩)
      fun e => ⟨Γ.tail e.1, Or.inl rfl, Or.inr (eB e)⟩
  have hboth : ∀ (e : Fin Γ.numEdges) (p : ℝ × ℝ),
      (Γ.bichromeSource γ i e = p ∨ Γ.bichromeTarget γ i e = p) ↔
        (Γ.tail e = p ∨ Γ.head e = p) := fun e p => by
    unfold bichromeSource bichromeTarget
    split_ifs <;> simp [or_comm]
  have cC : Γ.circlesOf C = Nat.card (Quotient (Perm.SameCycle.setoid σC)) :=
    card_quot_meet_eq_card_cycles jC.1 jC.2 σC eC _
      (fun e e' ⟨p, hp, hp'⟩ => ⟨p, (hboth e.1 p).2 hp, (hboth e'.1 p).2 hp'⟩)
      fun e => ⟨hC' e, (hboth _ _).1 (Or.inr rfl), (hboth _ _).1 (Or.inl (eC e))⟩
  have cD : D.card = Nat.card (Quotient (Perm.SameCycle.setoid σD)) := by
    rw [← card_quot_meet_eq_card_cycles jD.1 jD.2 σD eD
      (fun x y => Sum.elim id id x = Sum.elim id id y)
      (fun x y hxy => ⟨Γ.tail (Sum.elim id id x).1,
        by rcases x with a | a <;> simp [tD, hD'],
        by rcases y with b | b <;> simp [tD, hD', hxy]⟩)
      (by rintro (e | e) <;> rfl), ← Nat.card_eq_finsetCard]
    exact Nat.card_congr
      { toFun := fun e => Quot.mk _ (Sum.inl e)
        invFun := Quot.lift (Sum.elim id id) fun _ _ hxy => hxy
        left_inv := fun _ => rfl
        right_inv := fun q => Quot.inductionOn q fun x => Quot.sound (by cases x <;> rfl) }
  have bi : ∀ {e}, i ∈ γ e → j ∉ γ e → e ∈ C := fun hi hj =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hh => hj (hh.1 hi)⟩
  have bj : ∀ {e}, j ∈ γ e → i ∉ γ e → e ∈ C := fun hj hi =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hh => hi (hh.2 hj)⟩
  have md : ∀ {e}, i ∈ γ e → j ∈ γ e → e ∈ D := fun hi hj =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hj⟩
  let ψ : A ⊕ B → C ⊕ (D ⊕ D) := Sum.elim
    (fun e => if hj : j ∈ γ e.1 then Sum.inr (Sum.inl ⟨e.1, md (mA e) hj⟩)
      else Sum.inl ⟨e.1, bi (mA e) hj⟩)
    (fun e => if hi : i ∈ γ e.1 then Sum.inr (Sum.inr ⟨e.1, md hi (mB e)⟩)
      else Sum.inl ⟨e.1, bj (mB e) hi⟩)
  have hψ : Function.Bijective ψ := by
    constructor
    · have sep : ∀ (a : A) (b : B), ψ (Sum.inl a) ≠ ψ (Sum.inr b) := fun a b he => by
        simp only [ψ, Sum.elim_inl, Sum.elim_inr] at he
        by_cases hi : i ∈ γ b.1
        · rw [dif_pos hi] at he
          split_ifs at he; simp at he
        · rw [dif_neg hi] at he
          split_ifs at he
          simp only [Sum.inl.injEq, Subtype.mk.injEq] at he
          exact hi (he ▸ mA a)
      rintro (a | b) (a' | b') he
      · simp only [ψ, Sum.elim_inl] at he
        split_ifs at he <;>
          simp only [Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq] at he <;>
          exact congrArg Sum.inl (Subtype.ext he)
      · exact absurd he (sep a b')
      · exact absurd he.symm (sep a' b)
      · simp only [ψ, Sum.elim_inr] at he
        split_ifs at he <;>
          simp only [Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq] at he <;>
          exact congrArg Sum.inr (Subtype.ext he)
    · rintro (c | d | d)
      · by_cases hi : i ∈ γ c.1
        · have hj : j ∉ γ c.1 := fun hj => mC c ⟨fun _ => hj, fun _ => hi⟩
          exact ⟨Sum.inl ⟨c.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, dif_neg hj⟩
        · have hj : j ∈ γ c.1 := by
            by_contra hj
            exact mC c ⟨fun h' => absurd h' hi, fun h' => absurd h' hj⟩
          exact ⟨Sum.inr ⟨c.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩, dif_neg hi⟩
      · exact ⟨Sum.inl ⟨d.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (mD d).1⟩⟩,
          dif_pos (mD d).2⟩
      · exact ⟨Sum.inr ⟨d.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (mD d).2⟩⟩,
          dif_pos (mD d).1⟩
  have ht : ∀ x, Sum.elim hC' hD' (ψ x) = Sum.elim hA' hB' x ∧
      Sum.elim tC tD (ψ x) = Sum.elim tA tB x := by
    rintro (a | b) <;> simp only [ψ, Sum.elim_inl, Sum.elim_inr] <;> split_ifs with hh <;>
      simp [tA, tB, tC, tD, hA', hB', hC', hD', bichromeSource, bichromeTarget]
    · simp [mA a]
    · simp [hh]
  rw [cA, cB, cC, cD]
  exact even_card_cycles_of_sum_equiv σA σB σC σD hA' tA hB' tB hC' tC hD' tD jA.2 jB.2 jC.2 jD.2
    eA eB eC eD (Equiv.ofBijective ψ hψ) (fun x => (ht x).1) fun x => (ht x).2

end GlFoam.PlaneWeb.IsColouring
