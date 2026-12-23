import Canon.Bridge.Proofs.Hennings.SweepRuns
import Canon.Bridge.Proofs.Hopf.Ribbon
import Canon.Lemmas.Links3.Hopf.BeadDecoration

/-!
# The beads of a link diagram and of a picture of closed curves

The components of a sliced link diagram form a picture of closed curves in the sense of
`Canon.BeadCalculus.Sweep`: the events of a curve are the pieces that the component enters. For a
ribbon Hopf algebra, the elements which `Published3.Links.BeadDecoration.componentProducts`
multiplies along the components are the beads of the events of this picture.

## Main results

* `Published3.Links.SweepBeads.turnValue_eq`: the beads at maxima and minima.
* `Published3.Links.SweepBeads.piTensorForm_componentProducts`: a linear form in every factor of
  `Published3.Links.BeadDecoration.componentProducts`, as a sum of products of values of curves.
-/

noncomputable section

open TensorProduct Diagram Diagram.Sliced Hopf

namespace Published3.Links.SweepBeads

open Canon.BeadCalculus (crossingLegs)
open Canon.BeadCalculus.Sweep BeadProduct BeadDecoration

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- **Beads at extrema agree.** The turn of an extremum is `1` at a minimum and `-1` at a maximum
run from left to right, and `0` otherwise. -/
theorem turnValue_eq (hv : Hopf.IsRibbonElement k R v) (isMin leftToRight : Bool) :
    turnValue hv.toOther (if leftToRight then (if isMin then 1 else -1) else 0) =
      extremumBead k R v isMin leftToRight := by
  have h := hv.ringInverse_balancingElement
  cases isMin <;> cases leftToRight <;>
    simp [turnValue, extremumBead, h, ← balancingElement_eq_balancedElement hv]

variable {n : ℕ}

/-- A run of events as the product of a list. -/
theorem runProd_eq {N : Fin n → ℕ} (G : Ev N → A) (a : Ev N) (m : ℕ) :
    runProd G a m = ((List.range m).map fun j => G (succEv^[j + 1] a)).reverse.prod := by
  induction m with
  | zero => simp [runProd]
  | succ m ih => simp [runProd, ih, List.range_succ]

/-- The value of a curve comes from the product of the beads of its events, the last one first. -/
theorem curveValue_eq {N : Fin n → ℕ} (μ : A →ₗ[k] k) (G : Ev N → A) (i : Fin n) :
    curveValue μ G i = μ (List.ofFn fun j => G ⟨i, j⟩).reverse.prod := by
  by_cases h : 0 < N i
  · rw [curveValue, dif_pos h, runProd_eq]
    congr 3
    refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
    have hj : j < N i := by simpa using h₁
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, iterate_succEv]
    congr 3
    rw [show N i - 1 + (j + 1) = j + N i by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · rw [curveValue, dif_neg h, (List.length_eq_zero_iff.1 (by simpa using h) :
      (List.ofFn fun j => G ⟨i, j⟩) = [])]
    simp

/-- The places of the crossings of a word. -/
def crossings (w : List (List Elementary)) : Finset (ℕ × ℕ) :=
  (Finset.range w.length ×ˢ Finset.range (w.map List.length).sum).filter fun c =>
    ((layer w c.1).getD c.2 .id).isCross = true

/-- A piece stands at the place of a crossing exactly if it is a crossing. -/
theorem mem_crossings_iff {w : List (List Elementary)} {i : ℕ} {s₁ s₂ : List Elementary}
    {e : Elementary} (hrow : w[i]? = some (s₁ ++ e :: s₂)) :
    (i, s₁.length) ∈ crossings w ↔ e.isCross = true := by
  obtain ⟨hi, hrow'⟩ := List.getElem?_eq_some_iff.1 hrow
  have hlen : s₁.length < (w.map List.length).sum :=
    lt_of_lt_of_le (by rw [hrow']; simp)
      (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (List.getElem_mem hi)))
  simp [crossings, hi, hlen, layer_eq_of_getElem? hrow]

/-- At the place of a crossing stands a crossing. -/
theorem exists_row_of_mem_crossings {w : List (List Elementary)} {c : ℕ × ℕ}
    (hc : c ∈ crossings w) : ∃ s₁ s₂ e, w[c.1]? = some (s₁ ++ e :: s₂) ∧ e.isCross = true ∧
      c = (c.1, s₁.length) := by
  obtain ⟨⟨hi, -⟩, he⟩ : (c.1 < w.length ∧ _) ∧ _ := by simpa [crossings] using hc
  have hl : layer w c.1 = w[c.1] := layer_eq_of_getElem? (List.getElem?_eq_getElem hi)
  by_cases hlt : c.2 < w[c.1].length
  · refine ⟨w[c.1].take c.2, w[c.1].drop (c.2 + 1), w[c.1][c.2], ?_, ?_, ?_⟩
    · simp [List.getElem?_eq_getElem hi]
    · simpa [hl, hlt] using he
    · simp [Nat.min_eq_left hlt.le]
  · simp [hl, List.getElem?_eq_none (not_lt.1 hlt), Elementary.isCross] at he

/-- The components of a link diagram, followed from the ends `g i`, as a picture of closed curves
whose events are the pieces that they enter. -/
def picture (w : List (List Elementary)) (g : Fin n → ℕ × Bool × ℕ) :
    Picture (fun i => (orbit w (g i)).length) {c // c ∈ crossings w} where
  up e := (Sliced.exit w (orbit w (g e.1))[e.2]).2.1
  kind e := (pieceAt w (orbit w (g e.1))[e.2]).bind fun p =>
    if h : ((orbit w (g e.1))[e.2].1, p.1) ∈ crossings w then
      some (⟨_, h⟩, p.2.1.over ((orbit w (g e.1))[e.2].2.1, p.2.2)) else none
  leftOver c := decide ((layer w c.1.1).getD c.1.2 .id = .crossPos)
  turn e := Sliced.turn w (orbit w (g e.1))[e.2]

/-- A choice of legs at the crossings of a word, extended by `0` to all places. -/
def extend {M : Type*} [Zero M] {w : List (List Elementary)} (f : {c // c ∈ crossings w} → M)
    (c : ℕ × ℕ) : M :=
  if h : c ∈ crossings w then f ⟨c, h⟩ else 0

/-- The bead of an event of the picture is the element put on the strand where it enters the
piece. -/
theorem value_eq (hv : Hopf.IsRibbonElement k R v) {w : List (List Elementary)}
    {g : Fin n → ℕ × Bool × ℕ} (f : {c // c ∈ crossings w} → A × A)
    (e : Ev fun i => (orbit w (g i)).length) (he : IsEnd w (orbit w (g e.1))[e.2]) :
    (picture w g).value hv.toOther f e =
      ((tangleBeadAt w (orbit w (g e.1))[e.2]).reverse.map
        (value k (balancingElement k R v) (Ring.inverse (balancingElement k R v))
          (extend f))).prod := by
  have hinv := hv.ringInverse_balancingElement
  have hbal := balancingElement_eq_balancedElement hv
  simp only [Picture.value, picture]
  generalize (orbit w (g e.1))[e.2] = x at *
  obtain ⟨s₁, s₂, p, loc, hrow, hxeq, hloc⟩ := he.exists_row
  obtain ⟨i, side, a⟩ := x
  simp only at hrow hxeq hloc
  subst hxeq
  have hpiece := pieceAt_eq w i s₁ s₂ p hrow side loc hloc
  have hexit := exit_eq w i s₁ s₂ p hrow side loc hloc
  have hcross := mem_crossings_iff hrow
  simp only [tangleBeadAt, hpiece, hexit, Sliced.turn]
  cases p
  case id => simp [hcross, Elementary.isCross, turnValue]
  case crossPos =>
    have hc : (i, s₁.length) ∈ crossings w := hcross.2 rfl
    cases side <;> simp [hc, Elementary.through, value, rawValue, extend]
  case crossNeg =>
    have hc : (i, s₁.length) ∈ crossings w := hcross.2 rfl
    cases side <;> simp [hc, Elementary.through, value, rawValue, extend]
  case max =>
    rcases loc with _ | loc <;>
      simp [hcross, Elementary.isCross, turnValue, value, rawValue, hinv, ← hbal]
  case min =>
    rcases loc with _ | loc <;>
      simp [hcross, Elementary.isCross, turnValue, value, rawValue, ← hbal]

/-- The sum over the choices of legs at the crossings gives the tensor of the elements on the
components. -/
theorem beadProduct_eq_sum (g₀ : A) {w : List (List Elementary)} {g : Fin n → ℕ × Bool × ℕ}
    (hg : Hennings.closureBracket.IsBasePoints w (List.ofFn g))
    {S : {c // c ∈ crossings w} → Finset (A × A)}
    (hS : ∀ c, ∑ e ∈ S c, e.1 ⊗ₜ[k] e.2 = if isNeg w c.1 then Ring.inverse R else R) :
    beadProduct k R g₀ n (List.ofFn fun i => code w (orbit w (g i))) =
      ∑ f ∈ Fintype.piFinset S, PiTensorProduct.tprod k fun i =>
        ((code w (orbit w (g i))).map (value k g₀ (Ring.inverse g₀) (extend f))).prod := by
  have hend : ∀ i, ∀ x ∈ orbit w (g i), IsEnd w x := fun i x hx =>
    ((hg.isEnd (List.mem_ofFn.2 ⟨i, rfl⟩)).orbit_closed hg.1).2.1 x hx
  have hone : ∀ y, IsEnd w y → (List.ofFn fun i => orbit w (g i)).flatten.countP
      (fun x => decide (x = y ∨ x = Sliced.exit w y)) = 1 := fun y hy => by
    have h := hg.countP_orbit hy
    rwa [List.flatMap_def, List.map_ofFn] at h
  set slots := beadSlots (List.ofFn fun i => code w (orbit w (g i))) with hslots
  have hcount : ∀ c ∈ crossings w, ∀ s, slots.countP (isLeg c s) = 1 := fun c hc s => by
    obtain ⟨s₁, s₂, e, hrow, he, hc'⟩ := exists_row_of_mem_crossings hc
    rw [hc']
    exact countP_isLeg_eq_one hend hone hrow he s
  have hleg : ∀ i c s inv anti, (i, Sum.inl (c, s, inv, anti)) ∈ slots →
      c ∈ crossings w ∧ inv = isNeg w c := fun i c s inv anti hb => by
    obtain ⟨i', s₁, s₂, e, hrow, he, rfl, hinv⟩ := exists_row_of_mem_beadSlots hend hb
    exact ⟨(mem_crossings_iff hrow).2 he, hinv⟩
  have hext : ∀ (Y : {c // c ∈ crossings w} → A ⊗[k] A) (c) (z : A ⊗[k] A),
      extend (Function.update Y c z) = Function.update (extend Y) c.1 z := fun Y c z => by
    funext c'
    by_cases h : c' = c.1
    · subst h
      simp [extend]
    · rw [Function.update_of_ne h]
      by_cases h' : c' ∈ crossings w
      · simp [extend, h', Function.update_of_ne (fun e : (⟨c', h'⟩ : {c // c ∈ crossings w}) = c =>
          h (congrArg Subtype.val e))]
      · simp [extend, h']
  -- the tensor as a multilinear function of the two-tensors at the crossings
  obtain ⟨T, hT⟩ : ∃ T : MultilinearMap k (fun _ : {c // c ∈ crossings w} => A ⊗[k] A)
      (PiTensorProduct k fun _ : Fin n => A),
      ∀ Y, T Y = total n (extend Y) g₀ (Ring.inverse g₀) slots := by
    refine ⟨MultilinearMap.mk' (fun Y => total n (extend Y) g₀ (Ring.inverse g₀) slots)
      (fun Y c x y => ?_) (fun Y c r x => ?_), fun _ => rfl⟩
    all_goals
      obtain ⟨L, hL⟩ := exists_total_update_eq n (extend Y) g₀ (Ring.inverse g₀) (hcount c c.2)
      simp only [hext, hL, map_add, map_smul]
  rw [beadProduct_eq_total R g₀ n _ (extend fun c => if isNeg w c.1 then Ring.inverse R else R)
    fun i c s inv anti hb => ?_, ← hslots, ← hT, ← funext hS, MultilinearMap.map_sum_finset]
  · refine Finset.sum_congr rfl fun f _ => ?_
    rw [hT, ← total_tmul g₀ (Ring.inverse g₀) (extend f) _ fun i c s inv anti hb =>
      hcount c (hleg i c s inv anti hb).1]
    congr 1
    funext c
    by_cases h : c ∈ crossings w <;> simp [extend, h]
  · obtain ⟨hc, rfl⟩ := hleg i c s inv anti hb
    simp [extend, hc]

/-- **Values of curves and tensors of beads.** For a link diagram with one starting point on each
component and any linear form `μ`, the form `μ ⊗ ⋯ ⊗ μ` on the tensor
`Published3.Links.BeadDecoration.componentProducts` is the sum, over the choices of legs at the
crossings, of the products of the values of the curves. -/
theorem piTensorForm_componentProducts (hv : Hopf.IsRibbonElement k R v)
    {w : List (List Elementary)} {g : Fin n → ℕ × Bool × ℕ}
    (hg : Hennings.closureBracket.IsBasePoints w (List.ofFn g)) (μ : A →ₗ[k] k) :
    piTensorForm k (fun _ => μ) (BeadDecoration.componentProducts k R v w g) =
      ∑ f ∈ Fintype.piFinset fun c => crossingLegs hv.toOther ((picture w g).leftOver c),
        ∏ i, curveValue μ ((picture w g).value hv.toOther f) i := by
  have hend : ∀ i, ∀ x ∈ orbit w (g i), IsEnd w x := fun i x hx =>
    ((hg.isEnd (List.mem_ofFn.2 ⟨i, rfl⟩)).orbit_closed hg.1).2.1 x hx
  have hS : ∀ c : {c // c ∈ crossings w},
      ∑ e ∈ crossingLegs hv.toOther ((picture w g).leftOver c), e.1 ⊗ₜ[k] e.2 =
        if isNeg w c.1 then Ring.inverse R else R := fun c => by
    obtain ⟨s₁, s₂, e, hrow, he, hc⟩ := exists_row_of_mem_crossings c.2
    rw [← Canon.BeadCalculus.crossingElement_eq_sum, Canon.BeadCalculus.crossingElement, hc,
      ← Ring.inverse_of_isUnit hv.toOther.isUniversalRMatrix.isUnit]
    simp only [picture, isNeg]
    rw [hc]
    cases e <;> simp [Elementary.isCross, layer_eq_of_getElem? hrow, hrow] at he ⊢
  rw [BeadDecoration.componentProducts]
  refine (congrArg _ (beadProduct_eq_sum _ hg hS)).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [piTensorForm_tprod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [curveValue_eq, code, List.reverse_flatMap, List.map_flatMap, List.flatMap_def,
    List.prod_flatten, List.map_map, List.map_reverse]
  refine congrArg (fun l : List A => μ l.reverse.prod)
    (List.ext_getElem (by simp) fun j h₁ h₂ => ?_)
  have hj : j < (orbit w (g i)).length := by simpa using h₁
  simp only [List.getElem_map, List.getElem_ofFn]
  exact (value_eq hv f ⟨i, j, hj⟩ (hend i _ (List.getElem_mem hj))).symm

end Published3.Links.SweepBeads
