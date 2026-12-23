/-
The maps of the steps round an antiparallel bigon.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepEntries
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepStack
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiWebs
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceSteps
import Canon.Lemmas.LinkPoly.FoamEvaluation.StepNaturality

/-!
# The maps round an antiparallel bigon

With both crossings smoothed a step of thickness one leads round the circle from the web without
it, and with both thick a step of thickness two from the diagram pulled straight.  The second has
degree zero in both directions, and the maps of both and of their reverses commute with the steps
at the other crossings.

* `GlFoam.sum_two_sides`: sums over the legs of a cycle with two sides that differ.
* `GlFoam.DrawnDiagram.isCycleStep_squareCycle_of_steps`: the squares in the webs without the
  circle.
* `GlFoam.DrawnDiagram.foamMap_stepFoam_slab`, `GlFoam.DrawnDiagram.foamMap_stepFoam_slab_symm`:
  naturality of a step into a resolution and out of one.
* `GlFoam.DrawnDiagram.IsAntiBigon.hasWeightDegree_straight`: the degree.
* `GlFoam.DrawnDiagram.IsAntiBigon.foamMap_stepFoam_circle`,
  `GlFoam.DrawnDiagram.BigonStraightening.foamMap_stepFoam_straight`: the naturality, each with
  its converse.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

variable {n : ℕ} [NeZero n]

/-- If a function on the sides of a cycle is `x` at two sides that are apart and `y` at the
others, just four corners join different values. -/
theorem sum_two_sides (hn : 3 ≤ n) {u v : Fin n} (huv : u ≠ v) (hu : u + 1 ≠ v) (hv : v + 1 ≠ u)
    {F : Fin n → ℤ} {x y w : ℤ} (hF : ∀ k, F k = if k = u ∨ k = v then x else y) {f : ℤ → ℤ → ℤ}
    (hyy : f y y = 0) (hxy : f x y = w) (hyx : f y x = w) :
    ∑ k, f (F (k - 1)) (F k) = 4 * w := by
  classical
  have hne : ∀ k : Fin n, k + 1 ≠ k := fun k => (fin_succ_ne hn k).1
  have key : ∀ k, f (F (k - 1)) (F k) =
      if k ∈ ({u, v, u + 1, v + 1} : Finset (Fin n)) then w else 0 := by
    intro k
    rw [hF, hF]
    by_cases h₁ : k = u ∨ k = v
    · have h₂ : ¬ (k - 1 = u ∨ k - 1 = v) := by
        simp only [sub_eq_iff_eq_add]
        rcases h₁ with rfl | rfl
        · exact not_or.2 ⟨(hne k).symm, hv.symm⟩
        · exact not_or.2 ⟨hu.symm, (hne k).symm⟩
      rw [if_pos h₁, if_neg h₂, hyx, if_pos]
      rcases h₁ with rfl | rfl <;> simp
    · by_cases h₂ : k - 1 = u ∨ k - 1 = v
      · rw [if_neg h₁, if_pos h₂, hxy, if_pos]
        simp only [sub_eq_iff_eq_add] at h₂
        rcases h₂ with rfl | rfl <;> simp
      · rw [if_neg h₁, if_neg h₂, hyy, if_neg]
        simp only [sub_eq_iff_eq_add] at h₂
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
  simp only [key, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const]
  rw [Finset.card_insert_of_notMem (by simp [huv, (hne u).symm, hv.symm]),
    Finset.card_insert_of_notMem (by simp [hu.symm, (hne v).symm]),
    Finset.card_pair fun e => huv (add_right_cancel e)]
  simp

namespace DrawnDiagram

variable {D : DrawnDiagram} {N m : ℕ} {c : Fin D.numCrossings} {r r' : D.State}
  {P : Fin n → ℝ × ℝ} {a a' b : Bool}

/-- The webs below two steps round one cycle differ as their resolutions do, so by a step round
the square of the crossing. -/
theorem isCycleStep_squareCycle_of_steps (u : D.IsStepAt c r r') {g g' : D.Piece → ℕ}
    (hg : D.IsThinning r g) (hg' : D.IsThinning r' g')
    (k : IsCycleStep (D.pieceWeb hg) (D.resolution r) m P a)
    (k' : IsCycleStep (D.pieceWeb hg') (D.resolution r') m P a') :
    ∃ left, IsCycleStep (D.pieceWeb hg) (D.pieceWeb hg') 1 (D.squareCycle c) left := by
  refine isCycleStep_squareCycle u hg hg' fun x => ?_
  by_cases hx : D.IsValidPiece x
  · have flow : ∀ {s : D.State} {f : D.Piece → ℕ} (hf : D.IsThinning s f),
        (D.pieceWeb hf).netFlow (D.pieceTail x) (D.pieceHead x) = f x := fun {s f} hf => by
      rw [netFlow_pieceWeb]
      exact D.sum_pieceSign (f := fun y => (f y : ℤ))
        (fun y hy => by simp [hf.of_not_valid hy]) hx
    have e := k.netFlow_eq (D.pieceTail x) (D.pieceHead x)
    have e' := k'.netFlow_eq (D.pieceTail x) (D.pieceHead x)
    rw [← D.pieceWeb_pieceThickness, flow, flow] at e e'
    linarith
  · simp [hg.of_not_valid hx, hg'.of_not_valid hx,
      (D.isThinning_pieceThickness r).of_not_valid hx,
      (D.isThinning_pieceThickness r').of_not_valid hx]

variable {Γ Γ' : PlaneWeb} (u : D.IsStepAt c r r')
  (k₀ : IsCycleStep Γ Γ' 1 (D.squareCycle c) b)
  (E : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)
  (hΓ : IsDualWeb N Γ) (hΓ' : IsDualWeb N Γ')
  (hr : IsDualWeb N (D.resolution r)) (hr' : IsDualWeb N (D.resolution r'))

/-- **A step into a resolution commutes with the steps elsewhere**, those below it being round
the same squares. -/
theorem foamMap_stepFoam_slab (k : IsCycleStep Γ (D.resolution r) m P a)
    (k' : IsCycleStep Γ' (D.resolution r') m P a') (hP : ∀ i (j : Fin 8), 4 ≤ j → P i ≠ D.node c j)
    (eP : HasExits Γ (D.resolution r) P) (x : StateSpace N ℤ Γ) :
    StateSpace.foamMap N ℤ (D.stepFoam u) ((k.slab E).map hΓ hr x) =
      (k'.slab E).map hΓ' hr' ((k₀.slab 1).map hΓ hΓ' x) := by
  obtain ⟨hsq, -⟩ := D.exists_isSquareStep_stepFoam u
  obtain ⟨_, k₁⟩ := hsq.exists_isCycleStep
  have e := k.map_comm k' k₀ k₁ E 1 (ne_squareCycle hP) eP
    (hasExits_squareCycle c (D.isThinning_pieceThickness r) (D.isThinning_pieceThickness r'))
    hΓ hΓ' hr hr'
  rw [map_squareCycle u k₁] at e
  exact LinearMap.congr_fun e x

/-- **So does a step out of a resolution**, if the square has exits in the webs above it. -/
theorem foamMap_stepFoam_slab_symm (k : IsCycleStep (D.resolution r) Γ m P a)
    (k' : IsCycleStep (D.resolution r') Γ' m P a') (hP : ∀ i (j : Fin 8), 4 ≤ j → P i ≠ D.node c j)
    (eP : HasExits (D.resolution r) Γ P) (eQ : HasExits Γ Γ' (D.squareCycle c))
    (x : StateSpace N ℤ (D.resolution r)) :
    (k₀.slab 1).map hΓ hΓ' ((k.slab E).map hr hΓ x) =
      (k'.slab E).map hr' hΓ' (StateSpace.foamMap N ℤ (D.stepFoam u) x) := by
  obtain ⟨hsq, -⟩ := D.exists_isSquareStep_stepFoam u
  obtain ⟨_, k₁⟩ := hsq.exists_isCycleStep
  have e := k.map_comm k' k₁ k₀ E 1 (ne_squareCycle hP) eP eQ hr hr' hΓ hΓ'
  rw [map_squareCycle u k₁] at e
  exact LinearMap.congr_fun e x



namespace IsAntiBigon

variable {A B : Fin D.numCrossings} {l thick left : Bool}

/-- The cycle passes no inner point of another crossing. -/
theorem bigonLoop_ne_node (hA : c ≠ A) (hB : c ≠ B)
    (i : Fin (D.bigonPieces l thick A B).length) {k : Fin 8} (hk : 4 ≤ k) :
    D.bigonLoop l thick A B i ≠ D.node c k := by
  show D.pieceTail ((D.bigonPieces l thick A B).get i) ≠ _
  have hx := List.get_mem (D.bigonPieces l thick A B) i
  generalize (D.bigonPieces l thick A B).get i = x at hx ⊢
  intro h
  rcases mem_pieces hx with ⟨e, rfl, -⟩ | ⟨c', i', rfl, hc', -⟩
  · exact (D.inner_ne_end c hk e).1 h.symm
  · obtain ⟨rfl, -⟩ := D.inner_inj hk h.symm
    rcases hc' with rfl | rfl
    exacts [hA rfl, hB rfl]

variable (h : D.IsAntiBigon A B l) (hD : ∀ e, D.colour e = 1)
include h hD

section Circle

variable (hA : (r A : ℕ) = 0) (hB : (r B : ℕ) = 0)
  (hs : IsCycleStep Γ (D.resolution r) 1 (D.bigonLoop l false A B) left)
include hA hB hs

/-- The web without the circle rests along it. -/
theorem netFlow_without_circle (k : Fin (D.bigonPieces l false A B).length) :
    Γ.netFlow (D.bigonLoop l false A B k) (D.bigonLoop l false A B (k + 1)) = 0 := by
  have e := hs.netFlow_side k
  rw [h.netFlow_circle hD (rung_smoothed hD hA hB).1 (rung_smoothed hD hA hB).2,
    Nat.cast_one] at e
  linarith

/-- No circle closes up along the circle, in either direction of the step. -/
theorem hasExits_circle : HasExits Γ (D.resolution r) (D.bigonLoop l false A B) ∧
    HasExits (D.resolution r) Γ (D.bigonLoop l false A B ∘ Fin.rev) := by
  have h0 := h.netFlow_without_circle hD hA hB hs
  have e := hs.hasExits_of_bottom ⟨0, (h0 0).le⟩ ⟨0, (h0 0).ge⟩
  exact ⟨e, e.rev⟩

end Circle

omit h in
/-- The rungs at a thick bigon. -/
theorem rung_thick (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1) :
    D.rung r A = 1 ∧ D.rung r B = 1 := by
  simp [rung, leftColour, rightColour, hD, hA, hB]

section Straight

variable (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1)
  (hs : IsCycleStep Γ (D.resolution r) 2 (D.bigonLoop l true A B) left)
include hA hB hs

/-- No circle closes up along the bigon, in either direction of the step. -/
theorem hasExits_straight : HasExits Γ (D.resolution r) (D.bigonLoop l true A B) ∧
    HasExits (D.resolution r) Γ (D.bigonLoop l true A B ∘ Fin.rev) := by
  obtain ⟨u, v, -, -, -, -, -, hflow⟩ :=
    h.exists_corners hD (rung_thick hD hA hB).1 (rung_thick hD hA hB).2
  have e := hs.netFlow_side u
  rw [hflow, if_pos (.inl rfl)] at e
  have h0 : Γ.netFlow (D.bigonLoop l true A B u) (D.bigonLoop l true A B (u + 1)) = 0 := by
    push_cast at e; linarith
  have ex := hs.hasExits_of_bottom ⟨u, h0.le⟩ ⟨u, h0.ge⟩
  exact ⟨ex, ex.rev⟩

/-- **The steps between the diagram pulled straight and the thick bigon have degree zero.** -/
theorem hasWeightDegree_straight :
    SlabFoam.HasWeightDegree N (hs.slab 1) 0 ∧ SlabFoam.HasWeightDegree N (hs.symm.slab 1) 0 := by
  obtain ⟨u, v, -, -, huv, hu, hv, hflow⟩ :=
    h.exists_corners hD (rung_thick hD hA hB).1 (rung_thick hD hA hB).2
  have hF : ∀ k, Γ.netFlow (D.bigonLoop l true A B k) (D.bigonLoop l true A B (k + 1)) =
      if k = u ∨ k = v then 0 else -1 := fun k => by
    have e := hs.netFlow_side k
    rw [hflow] at e
    split_ifs at e ⊢ <;> push_cast at e <;> linarith
  have e := sum_two_sides hs.three_le huv hu hv hF
    (f := legWeight N 2) (w := (N : ℤ) - 2) (by simp [legWeight]) (by simp [legWeight])
    (by simp [legWeight])
  simp only [sub_add_cancel] at e
  have hd : 2 * (0 : ℤ) = 4 * ((0 : ℕ) : ℤ) - 2 * (((2 : ℕ) : ℤ) * ((N : ℤ) - (2 : ℕ))) +
      ∑ k, legWeight N 2 (Γ.netFlow (D.bigonLoop l true A B (k - 1)) (D.bigonLoop l true A B k))
        (Γ.netFlow (D.bigonLoop l true A B k) (D.bigonLoop l true A B (k + 1))) := by
    rw [e]
    push_cast
    ring
  exact ⟨hs.hasWeightDegree _ (MvPolynomial.isHomogeneous_one _ _) hd,
    hs.hasWeightDegree_symm (MvPolynomial.isHomogeneous_one _ _) hd⟩

end Straight

variable {g g' : D.Piece → ℕ} {hg : D.IsThinning r g} {hg' : D.IsThinning r' g'}
  (hA : (r A : ℕ) = 0) (hB : (r B : ℕ) = 0) (hcA : c ≠ A) (hcB : c ≠ B)
  (hs : IsCycleStep (D.pieceWeb hg) (D.resolution r) 1 (D.bigonLoop l false A B) left)
  (hs' : IsCycleStep (D.pieceWeb hg') (D.resolution r') 1 (D.bigonLoop l false A B) left)
  (F : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ) (hW : IsDualWeb N (D.pieceWeb hg))
  (hW' : IsDualWeb N (D.pieceWeb hg')) (hr : IsDualWeb N (D.resolution r))
  (hr' : IsDualWeb N (D.resolution r'))
include hA hB hcA hcB

/-- **Putting the circle in commutes with the steps at the other crossings.** -/
theorem foamMap_stepFoam_circle (u : D.IsStepAt c r r')
    (k₀ : IsCycleStep (D.pieceWeb hg) (D.pieceWeb hg') 1 (D.squareCycle c) b)
    (x : StateSpace N ℤ (D.pieceWeb hg)) :
    StateSpace.foamMap N ℤ (D.stepFoam u) ((hs.slab F).map hW hr x) =
      (hs'.slab F).map hW' hr' ((k₀.slab 1).map hW hW' x) :=
  foamMap_stepFoam_slab u k₀ F hW hW' hr hr' hs hs'
    (fun i _ hk => bigonLoop_ne_node hcA hcB i hk) (h.hasExits_circle hD hA hB hs).1 x

/-- **Taking it out commutes with the steps at the other crossings.** -/
theorem foamMap_stepFoam_circle_symm (u : D.IsStepAt c r r')
    (k₀ : IsCycleStep (D.pieceWeb hg) (D.pieceWeb hg') 1 (D.squareCycle c) b)
    (x : StateSpace N ℤ (D.resolution r)) :
    (k₀.slab 1).map hW hW' ((hs.symm.slab F).map hr hW x) =
      (hs'.symm.slab F).map hr' hW' (StateSpace.foamMap N ℤ (D.stepFoam u) x) :=
  foamMap_stepFoam_slab_symm u k₀ F hW hW' hr hr' hs.symm hs'.symm
    (fun i _ hk => bigonLoop_ne_node hcA hcB i.rev hk) (h.hasExits_circle hD hA hB hs).2
    (hasExits_squareCycle c hg hg') x

end IsAntiBigon

namespace BigonStraightening

variable {E D' : DrawnDiagram} {A B : Fin D'.numCrossings} {l left : Bool}
  (S : BigonStraightening E D' A B l) (hD' : ∀ e, D'.colour e = 1) {s s' : E.State}
  {R R' : D'.State} {d : Fin E.numCrossings}

/-- The square of a crossing is the same in both diagrams. -/
theorem squareCycle_crossing (d : Fin E.numCrossings) :
    D'.squareCycle (S.crossing d).1 = E.squareCycle d := by
  unfold DrawnDiagram.squareCycle
  simp only [S.node_eq]
  classical
  exact if_congr (S.positive_iff d) rfl rfl

/-- The step of the straightened diagram, read round the square of the given one. -/
theorem exists_map_squareCycle {s s' : E.State} {d : Fin E.numCrossings} (u : E.IsStepAt d s s')
    (he : IsDualWeb N (E.resolution s)) (he' : IsDualWeb N (E.resolution s')) :
    ∃ (b : Bool) (k : IsCycleStep (E.resolution s) (E.resolution s') 1
        (D'.squareCycle (S.crossing d).1) b),
      (k.slab 1).map he he' = StateSpace.foamMap N ℤ (E.stepFoam u) := by
  rw [S.squareCycle_crossing d]
  obtain ⟨hsq, -⟩ := E.exists_isSquareStep_stepFoam u
  obtain ⟨b, k⟩ := hsq.exists_isCycleStep
  exact ⟨b, k, map_squareCycle u k he he'⟩

variable (hA : (R A : ℕ) = 1) (hB : (R B : ℕ) = 1)
  (hs : IsCycleStep (E.resolution s) (D'.resolution R) 2 (D'.bigonLoop l true A B) left)
  (hs' : IsCycleStep (E.resolution s') (D'.resolution R') 2 (D'.bigonLoop l true A B) left)
  (u : E.IsStepAt d s s') (u' : D'.IsStepAt (S.crossing d).1 R R')
  (F : MvPolynomial.symmetricSubalgebra (Fin 2) ℤ) (he : IsDualWeb N (E.resolution s))
  (he' : IsDualWeb N (E.resolution s')) (hR : IsDualWeb N (D'.resolution R))
  (hR' : IsDualWeb N (D'.resolution R'))
include S hD' hA hB

/-- **Going to the thick bigon commutes with the steps at the other crossings.** -/
theorem foamMap_stepFoam_straight (x : StateSpace N ℤ (E.resolution s)) :
    StateSpace.foamMap N ℤ (D'.stepFoam u') ((hs.slab F).map he hR x) =
      (hs'.slab F).map he' hR' (StateSpace.foamMap N ℤ (E.stepFoam u) x) := by
  obtain ⟨b, k, e⟩ := S.exists_map_squareCycle u he he'
  have hne := (S.crossing d).2
  simp only [Set.mem_ofPred_eq, not_or] at hne
  rw [← e]
  exact foamMap_stepFoam_slab u' k F he he' hR hR' hs hs'
    (fun i _ hk => IsAntiBigon.bigonLoop_ne_node hne.1 hne.2 i hk)
    (S.bigon.hasExits_straight hD' hA hB hs).1 x

/-- **Coming back commutes with the steps at the other crossings.** -/
theorem foamMap_stepFoam_straight_symm (x : StateSpace N ℤ (D'.resolution R)) :
    StateSpace.foamMap N ℤ (E.stepFoam u) ((hs.symm.slab F).map hR he x) =
      (hs'.symm.slab F).map hR' he' (StateSpace.foamMap N ℤ (D'.stepFoam u') x) := by
  obtain ⟨b, k, e⟩ := S.exists_map_squareCycle u he he'
  have hne := (S.crossing d).2
  simp only [Set.mem_ofPred_eq, not_or] at hne
  have eQ : HasExits (E.resolution s) (E.resolution s') (D'.squareCycle (S.crossing d).1) := by
    rw [S.squareCycle_crossing d]
    exact hasExits_squareCycle d (E.isThinning_pieceThickness s) (E.isThinning_pieceThickness s')
  rw [← e]
  exact foamMap_stepFoam_slab_symm u' k F he he' hR hR' hs.symm hs'.symm
    (fun i _ hk => IsAntiBigon.bigonLoop_ne_node hne.1 hne.2 i.rev hk)
    (S.bigon.hasExits_straight hD' hA hB hs).2 eQ x

end BigonStraightening

end DrawnDiagram

end GlFoam
