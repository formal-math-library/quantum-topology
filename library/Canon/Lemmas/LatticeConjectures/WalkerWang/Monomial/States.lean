import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Walk
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Swing

/-!
# States along a walk

The states of a family of vertices with lifted labels, together with the junction of the moving
end, form the index on which the steps of a string act. A slide changes the state of one vertex,
so its monomial column at that vertex gives the column on the whole index.

## Main results

* `LatticeConjectures.PointedLift.isColumn_slide`: a slide, on the whole index.
* `LatticeConjectures.PointedLift.isColumn_swing`: a swing, on the whole index.
* `LatticeConjectures.PointedLift.walkIndex_middle`: the middle of an edge changes nothing.
-/

-- the index pairs states with two junctions, whose type needs a larger search for instances
set_option synthInstance.maxSize 1024

namespace LatticeConjectures.PointedLift

open FusionTheory CombinatorialMapB

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {A : Type*} [AddCommGroup A] (K : PointedLift B A)
  {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*}
  (Γ : CombinatorialMapB D V E F) (dir : E → D) (s : A)

omit [AddCommGroup A] in
/-- The first leg of a root is at its vertex. -/
theorem vert_firstLeg (r : D) : Γ.vert (Γ.firstLeg dir r) = Γ.vert r := by
  unfold firstLeg
  split_ifs <;> simp [Γ.vert_rot_apply]

omit [AddCommGroup A] in
/-- The second leg of a root is at its vertex. -/
theorem vert_secondLeg (r : D) : Γ.vert (Γ.secondLeg dir r) = Γ.vert r := by
  unfold secondLeg
  split_ifs <;> simp [Γ.vert_rot_apply]

/-- A slide changes the labels at the vertex of its dart alone. -/
theorem slideLabels_of_vert_ne {d d' : D} (h : Γ.vert d' ≠ Γ.vert d) (ℓ : D → A) :
    slideLabels Γ dir s d ℓ d' = ℓ d' := by
  have h1 : d' ≠ d := fun e => h (e ▸ rfl)
  have h2 : d' ≠ Γ.rot d := fun e => h (by rw [e, Γ.vert_rot_apply])
  simp [slideLabels, h1, h2]

variable {ι : Type*} (root : ι → D) (e₀ : E)

/-- The index of labels and a position, for an end that started on the edge `e₀`: the states of
the vertices with the given roots, the junction of the end and the waiting junction. -/
noncomputable def walkIndex (ℓ : D → A) (q : D × Bool) :
    (ι → Σ a b c, T.V a b c) × ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :=
  (fun i => K.vertexState Γ dir ℓ (root i),
    (K.junctionState Γ dir q.1 q.2 s (ℓ q.1), K.state s (waitingArm dir s e₀ ℓ q)))

/-- The weight of labels and a position: the weights of the vertices and of the junction of the
end, over that of the waiting junction, which stands for an adjoint. -/
noncomputable def walkWeight [Fintype ι] (ℓ : D → A) (q : D × Bool) : Circle :=
  (∏ i, K.vertexWeight Γ dir ℓ (root i)) *
    (K.junctionWeight Γ dir q.1 q.2 s (ℓ q.1) / K.μ s (waitingArm dir s e₀ ℓ q))

variable [Fintype ι] [DecidableEq ι] {root} {e₀}

/-- A slide that is monomial at its vertex is monomial on the whole index, with the ratio of the
total weights as its coefficient. -/
theorem isColumn_slide (hroot : Function.Injective fun i => Γ.vert (root i)) (i : ι)
    {d : D} (hd : Γ.vert d = Γ.vert (root i)) (he₀ : Γ.edge (dir e₀) = e₀) (ℓ : D → A)
    {Z : Matrix ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
      ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ}
    (h : IsColumn Z (K.vertexState Γ dir ℓ (root i), K.junctionState Γ dir d true s (ℓ d))
      (K.vertexState Γ dir (slideLabels Γ dir s d ℓ) (root i),
        K.junctionState Γ dir (Γ.rot d) false s (slideLabels Γ dir s d ℓ (Γ.rot d)))
      ((K.vertexWeight Γ dir (slideLabels Γ dir s d ℓ) (root i) *
          K.junctionWeight Γ dir (Γ.rot d) false s (slideLabels Γ dir s d ℓ (Γ.rot d)) /
        (K.vertexWeight Γ dir ℓ (root i) * K.junctionWeight Γ dir d true s (ℓ d)) : Circle) : ℂ)) :
    IsColumn (Matrix.of fun X' X :
          (ι → Σ a b c, T.V a b c) × ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) =>
        if (∀ j, j ≠ i → X'.1 j = X.1 j) ∧ X'.2.2 = X.2.2 then
          Z (X'.1 i, X'.2.1) (X.1 i, X.2.1) else 0)
      (K.walkIndex Γ dir s root e₀ ℓ (d, true))
      (K.walkIndex Γ dir s root e₀ (slideLabels Γ dir s d ℓ) (Γ.rot d, false))
      ((K.walkWeight Γ dir s root e₀ (slideLabels Γ dir s d ℓ) (Γ.rot d, false) /
        K.walkWeight Γ dir s root e₀ ℓ (d, true) : Circle) : ℂ) := by
  set ℓ' := slideLabels Γ dir s d ℓ
  have hne : ∀ j, j ≠ i → ∀ d', Γ.vert d' = Γ.vert (root j) → ℓ' d' = ℓ d' := fun j hj d' hd' =>
    slideLabels_of_vert_ne Γ dir s (fun e => hj (hroot (hd'.symm.trans (e.trans hd)))) ℓ
  have hs : ∀ j, j ≠ i → K.vertexState Γ dir ℓ' (root j) = K.vertexState Γ dir ℓ (root j) ∧
      K.vertexWeight Γ dir ℓ' (root j) = K.vertexWeight Γ dir ℓ (root j) := fun j hj => by
    simp only [vertexState, vertexWeight, hne j hj _ (vert_firstLeg Γ dir _),
      hne j hj _ (vert_secondLeg Γ dir _), and_self]
  have hwait : waitingArm dir s e₀ ℓ' (Γ.rot d, false) = waitingArm dir s e₀ ℓ (d, true) :=
    waitingArm_slideLabels Γ dir s he₀
  have hw : ∏ j ∈ Finset.univ.erase i, K.vertexWeight Γ dir ℓ' (root j) =
      ∏ j ∈ Finset.univ.erase i, K.vertexWeight Γ dir ℓ (root j) :=
    Finset.prod_congr rfl fun j hj => (hs j (Finset.ne_of_mem_erase hj)).2
  rintro ⟨Y, y, y'⟩
  simp only [Matrix.of_apply, walkIndex, Prod.mk.injEq, walkWeight, hwait,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hw, mul_right_comm _ (∏ j ∈ _, _) (_ / _),
    mul_div_mul_right_eq_div, ← mul_div_assoc, div_div_div_cancel_right, h (Y i, y)]
  by_cases hY : ∀ j, j ≠ i → Y j = K.vertexState Γ dir ℓ (root j)
  · by_cases hy : y' = K.state s (waitingArm dir s e₀ ℓ (d, true))
    · rw [if_pos ⟨hY, hy⟩]
      refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨funext fun j => ?_, h2, hy⟩,
        fun ⟨h1, h2, _⟩ => ⟨congrFun h1 i, h2⟩⟩ rfl rfl
      rcases eq_or_ne j i with rfl | hj
      exacts [h1, (hY j hj).trans (hs j hj).1.symm]
    · rw [if_neg fun e => hy e.2, if_neg fun e => hy e.2.2]
  · rw [if_neg fun e => hY e.1,
      if_neg fun e => hY fun j hj => (congrFun e.1 j).trans (hs j hj).1]

omit [DecidableEq ι] in
/-- A swing that is monomial on the junction of the end is monomial on the whole index, with its
phase times the ratio of the total weights as its coefficient. -/
theorem isColumn_swing {d : D} (ℓ : D → A) (φ : Circle)
    {Z : Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ}
    (h : IsColumn Z (K.junctionState Γ dir d false s (ℓ d))
      (K.junctionState Γ dir d true s (ℓ d))
      ((φ * (K.junctionWeight Γ dir d true s (ℓ d) /
        K.junctionWeight Γ dir d false s (ℓ d)) : Circle) : ℂ)) :
    IsColumn (Matrix.of fun X' X :
          (ι → Σ a b c, T.V a b c) × ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) =>
        if X'.1 = X.1 ∧ X'.2.2 = X.2.2 then Z X'.2.1 X.2.1 else 0)
      (K.walkIndex Γ dir s root e₀ ℓ (d, false)) (K.walkIndex Γ dir s root e₀ ℓ (d, true))
      ((φ * (K.walkWeight Γ dir s root e₀ ℓ (d, true) /
        K.walkWeight Γ dir s root e₀ ℓ (d, false)) : Circle) : ℂ) := by
  rintro ⟨Y, y, y'⟩
  simp only [Matrix.of_apply, walkWeight, waitingArm, walkIndex, Prod.mk.injEq,
    mul_div_mul_left_eq_div, div_div_div_cancel_right, h y]
  split_ifs <;> simp_all

/-- The label on the far side of the middle of an edge that carries the flow of the end alone. -/
theorem eq_sub_flow_of_edgeDefect {d : D} {ℓ : D → A} (hb : Γ.IsBranching dir)
    (h : edgeDefect Γ dir ℓ d = s) : ℓ (Γ.flip d) = ℓ d - flow Γ dir d s := by
  have hf := Γ.flip_ne d
  unfold edgeDefect at h
  rw [← h]
  by_cases hd : dir (Γ.edge d) = d
  · simp [flow, Γ.edge_flip_apply, hd, hf.symm]
  · simp [flow, Γ.edge_flip_apply, IsBranching.dir_edge_eq_flip hb hd, hf]

omit [DecidableEq ι] in
/-- Passing the middle of an edge other than the first keeps the index and the weight. -/
theorem walkIndex_middle [DecidableEq E] {d : D} {ℓ : D → A} (hb : Γ.IsBranching dir)
    (he : Γ.edge d ≠ e₀)
    (h : FitsAt Γ dir s e₀ ℓ (d, leftSide Γ dir d)) :
    K.walkIndex Γ dir s root e₀ ℓ (d, leftSide Γ dir d) =
        K.walkIndex Γ dir s root e₀ ℓ (Γ.flip d, leftSide Γ dir (Γ.flip d)) ∧
      K.walkWeight Γ dir s root e₀ ℓ (d, leftSide Γ dir d) =
        K.walkWeight Γ dir s root e₀ ℓ (Γ.flip d, leftSide Γ dir (Γ.flip d)) := by
  have h1 : d ≠ dir e₀ := fun e => he (by rw [e]; exact hb.1 e₀)
  have h2 : Γ.flip d ≠ dir e₀ := fun e => he (by rw [← Γ.edge_flip_apply d, e]; exact hb.1 e₀)
  have hflow : edgeDefect Γ dir ℓ d = s := by
    have := h d
    simpa [he] using this
  obtain ⟨hJ, hw⟩ := K.junctionState_flip Γ hb d s (eq_sub_flow_of_edgeDefect Γ dir s hb hflow)
  simp only [walkIndex, walkWeight, waitingArm, h1, h2, if_false, hJ, hw, and_self]

end LatticeConjectures.PointedLift
