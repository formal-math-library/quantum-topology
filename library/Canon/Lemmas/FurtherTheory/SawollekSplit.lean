/-
Split sums of oriented virtual link diagrams and Sawollek's polynomial.
-/
import Canon.Lemmas.FurtherTheory.SplitCode
import Canon.Lemmas.Virtual.DiagramExamples
import Canon.Virtual.GeneralizedAlexander

/-!
# Split sums of diagrams

The disjoint sum of two oriented virtual link diagrams has the crossings of both and no arc
between them.  Its matrix `M - P` is block diagonal, and Sawollek's polynomial is multiplicative.

## Main definitions

* `FurtherTheory.Sawollek.splitUnion`: the disjoint sum of two oriented diagrams.

## Main results

* `FurtherTheory.Sawollek.sawollekPolynomial_splitUnion`: multiplicativity.
* `FurtherTheory.Sawollek.addsCurl_splitUnion`: a split circle takes a curl.
-/

open Matrix Diagram Virtual Virtual.Witnesses

namespace FurtherTheory.Sawollek

section Code

variable {D₁ D₂ : PD}

/-- Cutting a pair out of a pairing with two invariant parts cuts it out of its part alone. -/
theorem detach_of_parts {α β γ : Type*} [DecidableEq α] [DecidableEq β] {i : α → γ} {j : β → γ}
    [DecidableEq γ] (hi : Function.Injective i) (hij : ∀ x y, i x ≠ j y) {F : γ → γ} {f : α → α}
    {g : β → β} (hf : ∀ x, F (i x) = i (f x)) (hg : ∀ y, F (j y) = j (g y)) (a b : α) :
    (∀ x, detach F (i a) (i b) (i x) = i (detach f a b x)) ∧
      ∀ y, detach F (i a) (i b) (j y) = j (g y) := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · simp only [detach, hf, hi.swap_apply]
  · simp only [detach, hf]
    rw [Equiv.swap_apply_of_ne_of_ne (hij _ _).symm (hij _ _).symm, hg,
      Equiv.swap_apply_of_ne_of_ne (hij _ _).symm (hij _ _).symm]

/-- Pulling straight in a split sum is done in each summand. -/
theorem straightened_splitCode (l₁ : List D₁.Crossing) (l₂ : List D₂.Crossing) :
    (∀ d, (splitCode D₁ D₂).straightened (l₁.map inlCrossing ++ l₂.map inrCrossing)
        (inlDart d) = inlDart (D₁.straightened l₁ d)) ∧
      (∀ d, (splitCode D₁ D₂).straightened (l₁.map inlCrossing ++ l₂.map inrCrossing)
        (inrDart d) = inrDart (D₂.straightened l₂ d)) ∧
      (splitCode D₁ D₂).closedStrands (l₁.map inlCrossing ++ l₂.map inrCrossing) =
        D₁.closedStrands l₁ + D₂.closedStrands l₂ := by
  induction l₁ with
  | nil =>
    induction l₂ with
    | nil => exact ⟨edge_inlDart, edge_inrDart, rfl⟩
    | cons c l ih =>
      simp only [List.map_nil, List.nil_append, List.map_cons] at ih ⊢
      obtain ⟨h₁, h₂, hc⟩ := ih
      have hne : ∀ (x : D₂.Dart) (y : D₁.Dart), inrDart x ≠ inlDart (D₂ := D₂) y :=
        fun x y => (inlDart_ne_inrDart y x).symm
      have s := detach_of_parts inrDart_injective hne h₂ h₁ (c, 0) (c, 2)
      have t := detach_of_parts inrDart_injective hne s.1 s.2 (c, 1) (c, 3)
      refine ⟨t.2, t.1, ?_⟩
      have i₀ : ∀ k : ZMod 4, (inrCrossing c, k) = inrDart (D₁ := D₁) (c, k) := fun _ => rfl
      simp only [PD.closedStrands, i₀, hc, h₂, s.1, inrDart_injective.eq_iff]
      omega
  | cons c l ih =>
    simp only [List.map_cons, List.cons_append]
    obtain ⟨h₁, h₂, hc⟩ := ih
    have s := detach_of_parts inlDart_injective inlDart_ne_inrDart h₁ h₂ (c, 0) (c, 2)
    have t := detach_of_parts inlDart_injective inlDart_ne_inrDart s.1 s.2 (c, 1) (c, 3)
    refine ⟨t.1, t.2, ?_⟩
    have i₀ : ∀ k : ZMod 4, (inlCrossing c, k) = inlDart (D₂ := D₂) (c, k) := fun _ => rfl
    simp only [PD.closedStrands, i₀, hc, h₁, s.1, inlDart_injective.eq_iff]
    omega

end Code

variable (X Y : OrientedDiagram)

/-- The disjoint sum of two oriented diagrams. -/
abbrev splitUnion : OrientedDiagram where
  code := splitCode X.code Y.code
  isVirtual := Fin.addCases X.isVirtual Y.isVirtual
  oddOver_of_isVirtual c := by
    revert c
    refine Fin.addCases (fun c h => ?_) fun c h => ?_
    · rw [Fin.addCases_left] at h
      exact (isOver_inlDart (D₂ := Y.code) (c, 1)).trans (X.oddOver_of_isVirtual c h)
    · rw [Fin.addCases_right] at h
      exact (isOver_inrDart (D₁ := X.code) (c, 1)).trans (Y.oddOver_of_isVirtual c h)
  orientation :=
    { out := fun d => Sum.elim X.orientation.out Y.orientation.out
        ((PD.sumDart X.code Y.code).symm d)
      out_edge := fun d => by
        obtain ⟨e, rfl⟩ | ⟨e, rfl⟩ := exists_inlDart_or_inrDart d
        · rw [edge_inlDart]
          simp only [elim_inlDart, PD.Orientation.out_edge]
        · rw [edge_inrDart]
          simp only [elim_inrDart, PD.Orientation.out_edge]
      out_opp := fun d => by
        obtain ⟨e, rfl⟩ | ⟨e, rfl⟩ := exists_inlDart_or_inrDart d
        · rw [show (splitCode X.code Y.code).opp (inlDart e) = inlDart (X.code.opp e) from rfl]
          simp only [elim_inlDart, PD.Orientation.out_opp]
        · rw [show (splitCode X.code Y.code).opp (inrDart e) = inrDart (Y.code.opp e) from rfl]
          simp only [elim_inrDart, PD.Orientation.out_opp]
      loopDir := Fin.addCases X.orientation.loopDir Y.orientation.loopDir }

/-- The kinds in the first summand. -/
theorem isVirtual_inlCrossing (c : X.code.Crossing) :
    (splitUnion X Y).isVirtual (inlCrossing c) = X.isVirtual c := by
  simp [inlCrossing]

/-- The kinds in the second summand. -/
theorem isVirtual_inrCrossing (c : Y.code.Crossing) :
    (splitUnion X Y).isVirtual (inrCrossing c) = Y.isVirtual c := by
  simp [inrCrossing]

/-- Directions in the first summand. -/
theorem out_inlDart (d : X.code.Dart) :
    (splitUnion X Y).orientation.out (inlDart d) = X.orientation.out d :=
  congrArg (Sum.elim X.orientation.out Y.orientation.out) (PD.sumDart_symm_castAdd _ _ d.1 d.2)

/-- Directions in the second summand. -/
theorem out_inrDart (d : Y.code.Dart) :
    (splitUnion X Y).orientation.out (inrDart d) = Y.orientation.out d :=
  congrArg (Sum.elim X.orientation.out Y.orientation.out) (PD.sumDart_symm_natAdd _ _ d.1 d.2)

/-- Signs in the first summand. -/
theorem sign_inlCrossing (c : X.code.Crossing) :
    (splitUnion X Y).code.sign (splitUnion X Y).orientation (inlCrossing c) =
      X.code.sign X.orientation c := by
  show (if ((splitUnion X Y).orientation.out (inlDart (c, 0)) ==
      (splitUnion X Y).orientation.out (inlDart (c, 1))) !=
    (splitCode X.code Y.code).isOver (inlDart (c, 1)) then (1 : ℤ) else -1) = _
  rw [out_inlDart, out_inlDart, isOver_inlDart]
  rfl

/-- Signs in the second summand. -/
theorem sign_inrCrossing (c : Y.code.Crossing) :
    (splitUnion X Y).code.sign (splitUnion X Y).orientation (inrCrossing c) =
      Y.code.sign Y.orientation c := by
  show (if ((splitUnion X Y).orientation.out (inrDart (c, 0)) ==
      (splitUnion X Y).orientation.out (inrDart (c, 1))) !=
    (splitCode X.code Y.code).isOver (inrDart (c, 1)) then (1 : ℤ) else -1) = _
  rw [out_inrDart, out_inrDart, isOver_inrDart]
  rfl

/-- The virtual crossings are those of the summands. -/
theorem virtualCrossings_splitUnion :
    (splitUnion X Y).virtualCrossings =
      X.virtualCrossings.map inlCrossing ++ Y.virtualCrossings.map inrCrossing := by
  refine (show _ = (List.finRange (X.code.numCrossings + Y.code.numCrossings)).filter
    (fun c => Fin.addCases X.isVirtual Y.isVirtual c) from rfl).trans ?_
  rw [List.finRange, List.ofFn_add, List.filter_append, ← Function.comp_id (Fin.castLE _)]
  congr 1
  · show List.filter _ (List.ofFn (Fin.castAdd _ ∘ id)) = _
    rw [← List.map_ofFn, List.filter_map]
    exact congrArg (List.map inlCrossing) (List.filter_congr fun c _ => isVirtual_inlCrossing X Y c)
  · show List.filter _ (List.ofFn (Fin.natAdd _ ∘ id)) = _
    rw [← List.map_ofFn, List.filter_map]
    exact congrArg (List.map inrCrossing) (List.filter_congr fun c _ => isVirtual_inrCrossing X Y c)

/-- Components without classical crossings add up. -/
theorem numCrossingFreeComponents_splitUnion :
    (splitUnion X Y).numCrossingFreeComponents =
      X.numCrossingFreeComponents + Y.numCrossingFreeComponents := by
  unfold OrientedDiagram.numCrossingFreeComponents
  rw [virtualCrossings_splitUnion]
  show X.code.loops + Y.code.loops + (splitCode X.code Y.code).closedStrands _ = _
  rw [(straightened_splitCode _ _).2.2]
  omega

/-- The classical crossings of a split sum. -/
def classicalEquiv : X.ClassicalCrossing ⊕ Y.ClassicalCrossing ≃
    (splitUnion X Y).ClassicalCrossing :=
  ((Equiv.sumCongr
      (Equiv.subtypeEquivRight (q := fun c => (splitUnion X Y).isVirtual (inlCrossing c) = false)
        fun c => Eq.congr_left (isVirtual_inlCrossing X Y c).symm)
      (Equiv.subtypeEquivRight (q := fun c => (splitUnion X Y).isVirtual (inrCrossing c) = false)
        fun c => Eq.congr_left (isVirtual_inrCrossing X Y c).symm)).trans
    (Equiv.subtypeSum (p := fun s =>
      (splitUnion X Y).isVirtual (finSumFinEquiv s) = false)).symm).trans
    (finSumFinEquiv.subtypeEquiv fun _ => Iff.rfl)

/-- The writhes add up. -/
theorem writhe_splitUnion : (splitUnion X Y).writhe = X.writhe + Y.writhe := by
  unfold OrientedDiagram.writhe
  rw [← Equiv.sum_comp (classicalEquiv X Y), Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => sign_inlCrossing X Y c.1)
    (Finset.sum_congr rfl fun c _ => sign_inrCrossing X Y c.1)

/-- The numbers of classical crossings add up. -/
theorem numClassical_splitUnion :
    (splitUnion X Y).numClassical = X.numClassical + Y.numClassical := by
  have h : ∀ Z : OrientedDiagram, Z.numClassical = Fintype.card Z.ClassicalCrossing :=
    fun Z => (Fintype.card_subtype _).symm
  rw [h, h, h, ← Fintype.card_sum, Fintype.card_congr (classicalEquiv X Y)]

/-- The half-edges of the first summand. -/
theorem halfEdge_inlCrossing (c : X.code.Crossing) (out left : Bool) :
    (splitUnion X Y).halfEdge (inlCrossing c) out left = inlDart (X.halfEdge c out left) := by
  have h : ∀ k : ZMod 4, (inlCrossing c, k) = inlDart (D₂ := Y.code) (c, k) := fun _ => rfl
  simp only [OrientedDiagram.halfEdge, apply_ite (inlDart (D₂ := Y.code))]
  simp only [← out_inlDart X Y, ← h]

/-- The half-edges of the second summand. -/
theorem halfEdge_inrCrossing (c : Y.code.Crossing) (out left : Bool) :
    (splitUnion X Y).halfEdge (inrCrossing c) out left = inrDart (Y.halfEdge c out left) := by
  have h : ∀ k : ZMod 4, (inrCrossing c, k) = inrDart (D₁ := X.code) (c, k) := fun _ => rfl
  simp only [OrientedDiagram.halfEdge, apply_ite (inrDart (D₁ := X.code))]
  simp only [← out_inrDart X Y, ← h]

/-- The passages of a split sum. -/
def passageEquiv : X.Passage ⊕ Y.Passage ≃ (splitUnion X Y).Passage :=
  (Equiv.sumProdDistrib _ _ _).symm.trans ((classicalEquiv X Y).prodCongr (Equiv.refl Bool))

variable {R : Type*} [CommRing R]

/-- The matrix `M - P` of a split sum is block diagonal. -/
theorem det_splitUnion (x y : Rˣ) :
    ((splitUnion X Y).blockMatrix x y - (splitUnion X Y).joinMatrix (R := R)).det =
      (X.blockMatrix x y - X.joinMatrix (R := R)).det *
        (Y.blockMatrix x y - Y.joinMatrix (R := R)).det := by
  rw [← det_submatrix_equiv_self (passageEquiv X Y),
    ← det_fromBlocks_zero₁₂ (X.blockMatrix x y - X.joinMatrix (R := R)) 0
      (Y.blockMatrix x y - Y.joinMatrix (R := R))]
  congr 1
  obtain ⟨hl, hr, -⟩ := straightened_splitCode X.virtualCrossings Y.virtualCrossings
  rw [← virtualCrossings_splitUnion] at hl hr
  have hl' : ∀ (c : X.code.Crossing) (o l : Bool), (splitUnion X Y).code.straightened
      (splitUnion X Y).virtualCrossings ((splitUnion X Y).halfEdge (inlCrossing c) o l) =
      inlDart (X.code.straightened X.virtualCrossings (X.halfEdge c o l)) := fun c o l => by
    rw [halfEdge_inlCrossing]; exact hl _
  have hr' : ∀ (c : Y.code.Crossing) (o l : Bool), (splitUnion X Y).code.straightened
      (splitUnion X Y).virtualCrossings ((splitUnion X Y).halfEdge (inrCrossing c) o l) =
      inrDart (Y.code.straightened Y.virtualCrossings (Y.halfEdge c o l)) := fun c o l => by
    rw [halfEdge_inrCrossing]; exact hr _
  ext p q
  rcases p with ⟨c, a⟩ | ⟨c, a⟩ <;> rcases q with ⟨d, b⟩ | ⟨d, b⟩ <;>
    simp only [submatrix_apply, Matrix.sub_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, OrientedDiagram.blockMatrix,
      OrientedDiagram.joinMatrix]
  · refine congrArg₂ (· - ·) (if_congr ((classicalEquiv X Y).injective.eq_iff.trans
      Sum.inl.inj_iff) (if_congr (Eq.congr_left (sign_inlCrossing X Y c.1)) rfl rfl) rfl)
      (if_congr (Iff.trans ?_ (inlDart_injective (D₁ := X.code) (D₂ := Y.code)).eq_iff) rfl rfl)
    exact iff_of_eq (congrArg₂ Eq (hl' d.1 true b) (halfEdge_inlCrossing X Y c.1 false a))
  · refine (congrArg₂ (· - ·) (if_neg fun h => Sum.inl_ne_inr ((classicalEquiv X Y).injective h))
      (if_neg fun h => ?_)).trans (sub_self 0)
    exact inlDart_ne_inrDart _ _ (((hr' d.1 true b).symm.trans h).trans
      (halfEdge_inlCrossing X Y c.1 false a)).symm
  · refine (congrArg₂ (· - ·) (if_neg fun h => Sum.inr_ne_inl ((classicalEquiv X Y).injective h))
      (if_neg fun h => ?_)).trans (sub_self 0)
    exact inlDart_ne_inrDart _ _ (((hl' d.1 true b).symm.trans h).trans
      (halfEdge_inrCrossing X Y c.1 false a))
  · refine congrArg₂ (· - ·) (if_congr ((classicalEquiv X Y).injective.eq_iff.trans
      Sum.inr.inj_iff) (if_congr (Eq.congr_left (sign_inrCrossing X Y c.1)) rfl rfl) rfl)
      (if_congr (Iff.trans ?_ (inrDart_injective (D₁ := X.code) (D₂ := Y.code)).eq_iff) rfl rfl)
    exact iff_of_eq (congrArg₂ Eq (hr' d.1 true b) (halfEdge_inrCrossing X Y c.1 false a))

/-- Sawollek's polynomial of a split sum of diagrams with components is the product. -/
theorem sawollekPolynomial_splitUnion (x y : Rˣ)
    (hX : 0 < X.numCrossingFreeComponents + X.numClassical)
    (hY : 0 < Y.numCrossingFreeComponents + Y.numClassical) :
    (splitUnion X Y).sawollekPolynomial x y =
      X.sawollekPolynomial x y * Y.sawollekPolynomial x y := by
  unfold OrientedDiagram.sawollekPolynomial
  rw [numCrossingFreeComponents_splitUnion, numClassical_splitUnion, writhe_splitUnion,
    det_splitUnion]
  by_cases hx : X.numCrossingFreeComponents = 0
  · by_cases hy : Y.numCrossingFreeComponents = 0
    · rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨hx, by omega⟩, if_pos ⟨hy, by omega⟩, zpow_add,
        Units.val_mul]
      ring
    · rw [if_neg fun h => hy (by omega), if_neg fun h : _ ∧ _ => hy h.1, mul_zero]
  · rw [if_neg fun h => hx (by omega), if_neg fun h : _ ∧ _ => hx h.1, zero_mul]

/-- A split circle takes a curl: the sum with a circle and the sum with a curled circle differ by
a first move. -/
theorem addsCurl_splitUnion :
    OrientedDiagram.AddsCurl false (splitUnion X (circles 1)) (splitUnion X kinkPositive) := by
  set k : kinkPositive.code.Crossing := ⟨0, by decide⟩
  obtain ⟨hl, -, hc⟩ := straightened_splitCode (D₁ := X.code) (D₂ := kinkPositive.code) [] [k]
  refine ⟨inrDart (k, 3), ?_, isVirtual_inrCrossing X kinkPositive k, ?_,
    fun c => inlCrossing (D₁ := X.code) c, fun _ => 0, fun _ _ h => Fin.castAdd_injective _ _ h,
    fun b => ?_, fun c i => ?_, fun c => ?_, fun c i _ => ?_, fun c i => ?_⟩
  · rw [edge_inrDart]
    show _ = inrDart (k, 3 + 1)
    rw [show kinkPositive.code.edge (k, 3) = (k, 3 + 1) by decide]
  · show X.code.loops + 1 = X.code.loops + 0 + (splitUnion X kinkPositive).code.closedStrands _
    rw [show (splitUnion X kinkPositive).code.closedStrands [(inrDart (k, 3)).1] = 0 + 1 from
      hc.trans (by rw [show kinkPositive.code.closedStrands [k] = 1 by decide]; rfl)]
  · rw [List.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro rfl z hz
      exact inlDart_ne_inrDart (D₁ := X.code) (z, 0) (k, 0) (Prod.ext hz rfl)
    · revert b
      refine Fin.addCases (fun z h => absurd rfl (h z)) fun z _ => ?_
      exact congrArg (inrCrossing (D₁ := X.code)) (Subsingleton.elim (α := Fin 1) _ _)
  all_goals obtain ⟨z, rfl⟩ : ∃ z : X.code.Crossing, c = inlCrossing z := ⟨c, rfl⟩
  · simp only [add_zero]
    exact (hl (z, i)).trans
      (congrArg (fun e => inlDart (D₂ := kinkPositive.code) (D₁ := X.code) (e.1, e.2))
        (congrArg (fun e => ((e.1 : X.code.Crossing), e.2))
          (edge_inlDart (D₂ := (circles 1).code) (z, i)).symm))
  · exact (isVirtual_inlCrossing X kinkPositive z).trans
      (isVirtual_inlCrossing X (circles 1) z).symm
  · simp only [add_zero]
    exact (isOver_inlDart (z, i)).trans (isOver_inlDart (D₂ := (circles 1).code) (z, i)).symm
  · simp only [add_zero]
    exact (out_inlDart X kinkPositive (z, i)).trans (out_inlDart X (circles 1) (z, i)).symm

end FurtherTheory.Sawollek
