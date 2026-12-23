import Canon.Lemmas.FusionTheory.WalkerWang.VisitSlots

/-!
# The adjoint of a string operator

If at every visit the conjugate of the matrix of a string, read backwards, is the matrix of the
dual string in bent junctions, and bending at the two ends of each edge is inverse to each other,
then the adjoint of `B_p^s` is the operator of the dual string.

## Main results

* `FusionTheory.star_walkerWangLoopOp_of_bend`
-/

-- the sums over local configurations need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FusionTheory

open CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} {L : Γ.PlaquetteSystem P}

variable (Γ) in
/-- Bending at the slots of a string with label `s'` along the edges `S`: `G` where there are
junctions, one where there are none. -/
def bendSlot (S : Finset E) (s' : M) (G : D → (Σ a b c, T.V a b c) → (Σ a b c, T.V a b c) → ℂ)
    (d : D) : Option (Σ a b c, T.V a b c) → Option (Σ a b c, T.V a b c) → ℂ
  | none, none => 1
  | some l, some j => if Γ.edge d ∈ S ∧ l.1 = s' then G d l j else 0
  | _, _ => 0

omit [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] in
/-- The diagonal of the contraction of two bendings. -/
theorem sum_bendSlot_mul {S : Finset E} {s' : M}
    {G : D → (Σ a b c, T.V a b c) → (Σ a b c, T.V a b c) → ℂ} {e : E} {d d' : D}
    (hd : Γ.edge d = e) (hd' : Γ.edge d' = e)
    (hG : e ∈ S → ∀ l l', l.1 = s' → l'.1 = s' →
      ∑ j, G d l j * G d' l' j = if l = l' then 1 else 0)
    (y y' : Option (Σ a b c, T.V a b c)) :
    ∑ x, bendSlot Γ S s' G d y x * bendSlot Γ S s' G d' y' x =
      if y = y' then Option.elim y (1 : ℂ) (fun l => if e ∈ S ∧ l.1 = s' then 1 else 0) else 0 := by
  rw [Fintype.sum_option]
  rcases y with _ | l <;> rcases y' with _ | l'
  · simp [bendSlot]
  · simp [bendSlot]
  · simp [bendSlot]
  · simp only [bendSlot, hd, hd', mul_zero, zero_add, Option.some.injEq, Option.elim]
    by_cases h : e ∈ S ∧ l.1 = s'
    · by_cases h' : e ∈ S ∧ l'.1 = s'
      · simp only [if_pos h, if_pos h', hG h.1 l l' h.2 h'.2]
      · rw [if_neg (c := l = l') fun e' => h' (e' ▸ h)]
        simp [if_neg h']
    · simp [if_neg h]

variable (hΓ : Γ.IsTrivalent)
include hΓ

/-- **The adjoint of `B_p^s`.** -/
theorem star_walkerWangLoopOp_of_bend {B : T.Braiding} (p : P) (s : M)
    (G : D → (Σ a b c, T.V a b c) → (Σ a b c, T.V a b c) → ℂ)
    (hG : ∀ x ∈ L.loop p, x.2.1 = false → ∀ l l', l.1 = T.dual s → l'.1 = T.dual s →
      ∑ j, G x.1 l j * G (Γ.flip x.1) l' j = if l = l' then 1 else 0)
    (hbend : ∀ x ∈ L.loop p, x.2.1 = false → ∀ y' y j' j : Σ a b c, T.V a b c,
      star (T.visitMatrix B Γ b L s x (y, j') (y', j)) = ∑ l', ∑ l,
        G (L.exitPoint x).1 l' j' * G x.1 l j *
          T.visitMatrix B Γ b L (T.dual s) x (y', l') (y, l)) :
    star (T.walkerWangLoopOp B Γ b L p s) = T.walkerWangLoopOp B Γ b L p (T.dual s) := by
  rw [walkerWangLoopOp_eq_tensorNetwork hΓ, walkerWangLoopOp_eq_tensorNetwork hΓ,
    star_tensorNetwork]
  refine tensorNetwork_eq_of_gauge (fun d => bendSlot Γ (loopEdges Γ L p) (T.dual s) G d)
    (fun e y => Option.elim y 1 fun l => if e ∈ loopEdges Γ L p ∧ l.1 = T.dual s then 1 else 0)
    ?_ ?_ ?_
  · intro e y y'
    refine sum_bendSlot_mul (b.2.1 e) ((Γ.edge_flip_apply _).trans (b.2.1 e)) (fun he => ?_) y y'
    obtain ⟨x, hx, hx0, hxe⟩ := exists_of_mem_loopEdges he
    rcases (Γ.edge_eq_iff x.1 (b.1 e)).1 (hxe.trans (b.2.1 e).symm) with h | h
    · rw [h]
      exact hG x hx hx0
    · intro l l' hl hl'
      rw [h, Γ.flip_flip]
      simpa [mul_comm, eq_comm (a := l)] using hG x hx hx0 l' l hl' hl
  · intro c' c g hg e
    cases hge : g e with
    | none => rfl
    | some l =>
      have h := Finset.prod_ne_zero_iff.1 hg (Γ.vert (b.1 e)) (Finset.mem_univ _)
      have := edge_mem_of_loopTensor_ne_zero hΓ h (d := ⟨b.1 e, rfl⟩) (j := l)
        (by simpa [b.2.1 e] using hge)
      simp only [b.2.1 e] at this
      exact if_pos this
  · intro v ℓ' ℓ X
    by_cases hv : v ∈ plaquetteVertices Γ L p
    · obtain ⟨i, ⟨hi, rfl⟩, -⟩ := existsUnique_visit hΓ hv
      have hx := L.entryPoint_mem_loop p i
      have hx0 := L.entryPoint_side p i
      generalize L.entryPoint p i = x at hx hx0 X ℓ' ℓ
      obtain ⟨w, hwv, hwa, hwz, hw⟩ := exists_third_dart hΓ hx hx0
      simp only [loopTensor_eq_visitTensor hΓ hx hx0]
      rw [visitTensor_eq_slotEntry hx hx0 hwv hwa hwz hw, sum_visitTensor_mul, star_sum,
        Finset.sum_congr rfl fun y' _ => star_sum _ _, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun y _ => ?_
      rw [apply_ite star, star_zero, if_congr and_comm rfl rfl]
      refine if_congr Iff.rfl ?_ rfl
      have hza : (L.exitPoint x).1 ≠ x.1 := (L.dart_ne_exitPoint_dart hx hx hx0 hx0).symm
      have hprod : ∀ j' j, (∏ d : {d // Γ.vert d = Γ.vert x.1},
          bendSlot Γ (loopEdges Γ L p) (T.dual s) G d.1 (T.visitBond Γ L x j' j d.1) (X d)) =
          bendSlot Γ (loopEdges Γ L p) (T.dual s) G x.1 (some j) (X ⟨x.1, rfl⟩) *
            bendSlot Γ (loopEdges Γ L p) (T.dual s) G (L.exitPoint x).1 (some j')
              (X ⟨_, L.vert_exitPoint hx0⟩) *
            bendSlot Γ (loopEdges Γ L p) (T.dual s) G w none (X ⟨w, hwv⟩) := by
        intro j' j
        rw [prod_darts_eq_mul_three (a := ⟨x.1, rfl⟩) (z := ⟨_, L.vert_exitPoint hx0⟩)
          (w := ⟨w, hwv⟩) (fun ⟨d, hd⟩ => by simpa using hw d hd)
          (fun e => hza (congrArg Subtype.val e).symm) (fun e => hwa (congrArg Subtype.val e).symm)
          (fun e => hwz (congrArg Subtype.val e).symm)]
        simp [visitBond, hza, hwa, hwz]
      simp only [hprod]
      rcases X ⟨x.1, rfl⟩ with _ | j <;> rcases X ⟨_, L.vert_exitPoint hx0⟩ with _ | j' <;>
        rcases X ⟨w, hwv⟩ with _ | j'' <;> simp [slotEntry, bendSlot]
      simp only [← L.edge_nextEntry hx0, edge_mem_loopEdges hx hx0,
        edge_mem_loopEdges (L.nextEntry_mem_loop hx) (L.visitLength_spec hx0).2, true_and]
      refine (hbend x hx hx0 y' y j' j).trans (Finset.sum_congr rfl fun l' _ => ?_)
      split_ifs with hl'
      · refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs with hl
        · ring
        · rw [show T.visitMatrix B Γ b L (T.dual s) x (y', l') (y, l) = 0 from by_contra fun hK =>
            hl (stateLabel_of_visitMatrix_ne_zero L hΓ hx hx0 hK).1.1, mul_zero]
      · refine Finset.sum_eq_zero fun l _ => ?_
        rw [show T.visitMatrix B Γ b L (T.dual s) x (y', l') (y, l) = 0 from by_contra fun hK =>
          hl' (stateLabel_of_visitMatrix_ne_zero L hΓ hx hx0 hK).2.1.1, mul_zero]
    · simp only [loopTensor, if_neg hv, ite_mul, zero_mul, one_mul, apply_ite star, star_one,
        star_zero]
      rw [Finset.sum_eq_single fun _ => none]
      · by_cases hX : ℓ = ℓ' ∧ ∀ d, X d = none
        · rw [if_pos hX, if_pos ⟨hX.1.symm, fun _ => rfl⟩]
          exact (Finset.prod_eq_one fun d _ => by simp [bendSlot, hX.2 d]).symm
        · rw [if_neg hX]
          by_cases he : ℓ' = ℓ
          · rw [if_pos ⟨he, fun _ => rfl⟩]
            obtain ⟨d, hd⟩ : ∃ d, X d ≠ none := by
              by_contra hh
              push Not at hh
              exact hX ⟨he.symm, hh⟩
            refine (Finset.prod_eq_zero (Finset.mem_univ d) ?_).symm
            rcases hXd : X d with _ | j
            · exact absurd hXd hd
            · rfl
          · rw [if_neg fun h => he h.1]
      · intro Y _ hY
        exact if_neg fun h => hY (funext h.2)
      · simp

end FusionTheory
