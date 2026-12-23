/-
Lines with equal feet: the holonomy is the cabling of the holonomy of the lines merged.
-/
import Canon.Lemmas.Jacobi.Strands.Collision.Expansion
import Canon.Lemmas.Jacobi.Strands.Collision.StrandPull
import Canon.Lemmas.Jacobi.Strands.Symmetry.Lines
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Merged lines

Let lines indexed by `Fin n'` lie over lines indexed by `Fin n` along `f : Fin n' → Option (Fin n)`,
equal lines having equal feet.  The configurations of a piece on the upper lines fall, outside a
null set, into one configuration of a piece on the lower lines for each order of the heights of
its legs.  So cabling along `f` carries the holonomy of the lower lines to that of the upper
lines without the pieces that touch a line over none.  Merging, deleting and permuting lines are
cases.

## Main definitions

* `Jacobi.Strands.Piece.moved`: a piece with its legs moved to other lines.
* `Jacobi.Strands.Piece.Shuffle`, `Jacobi.Strands.Piece.split`: the pieces below a piece.
* `Jacobi.Strands.liftDensity`: the weights of the pieces over the lower lines.

## Main results

* `Jacobi.Strands.strandPull_holonomyTerm_option`: the general statement.
* `Jacobi.Strands.strandPull_holonomyTerm_comp`: merged lines.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Function
open scoped Classical

noncomputable section

namespace Jacobi.Strands

open TangleSpace (of of_iso)
open TangleDiagram
open SlopeSystem (SlopeMap Generic)

variable {n n' : ℕ}

/-- Renaming the legs back. -/
theorem relabelLegs_relabelLegs_symm {t s : ℕ} (D : Diagram (Fin t) (Fin s))
    (π : Equiv.Perm (Fin s)) : (D.relabelLegs π).relabelLegs π.symm = D := by
  rw [Diagram.relabelLegs, Diagram.relabelLegs, Diagram.map_map]
  conv_rhs => rw [← Diagram.map_refl D]
  congr 1
  exact Equiv.ext fun x => by rcases x with x | l <;> simp [Diagram.legEquiv]

/-- A stable sort orders the entries with equal values. -/
theorem sort_lt_sort {s : ℕ} {α : Type*} [LinearOrder α] (g : Fin s → α) {i j : Fin s} (h : i < j)
    (hc : g (Tuple.sort g i) = g (Tuple.sort g j)) : Tuple.sort g i < Tuple.sort g j :=
  (Tuple.eq_sort_iff.1 (rfl : Tuple.sort g = Tuple.sort g)).2 i j h hc

namespace Piece

/-- The piece with the legs moved to the lines `g`, numbered anew line by line. -/
def moved (P : Piece n) (g : Fin (P.s + 1) → Fin n') : Piece n' where
  t := P.t
  s := P.s
  col := g ∘ Tuple.sort g
  graph := P.graph.relabelLegs (Tuple.sort g).symm
  monotone := Tuple.monotone_sort g
  loopFree := isLoopFree_relabelLegs P.loopFree _
  connected := connected_relabelLegs P.connected _

/-- Moving the legs keeps the degree. -/
theorem degree_moved (P : Piece n) (g : Fin (P.s + 1) → Fin n') :
    (P.moved g).degree = P.degree := rfl

variable (f : Fin n' → Option (Fin n))

/-- The assignments over the lines of the legs. -/
theorem isLift_diagram (P : Piece n) (g : Fin (P.s + 1) → Fin n') :
    IsLift f P.diagram g ↔ ∀ l, f (g l) = some (P.col l) := by
  constructor
  · intro h l
    refine h (P.col l) l ?_
    change l ∈ (List.finRange (P.s + 1)).filter fun m => decide (P.col m = P.col l)
    exact List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true rfl⟩
  · intro h i l hl
    change l ∈ (List.finRange (P.s + 1)).filter fun m => decide (P.col m = i) at hl
    exact of_decide_eq_true (List.mem_filter.1 hl).2 ▸ h l

/-- The class of a lift of a piece. -/
theorem smul_liftTerm (P : Piece n) {g : Fin (P.s + 1) → Fin n'}
    (hg : ∀ l, f (g l) = some (P.col l)) :
    (P.namingCount : ℝ)⁻¹ • liftTerm ℝ f P.diagram g = (P.moved g).value := by
  rw [liftTerm_of ((isLift_diagram f P g).2 hg), Piece.value]
  refine congrArg ((P.namingCount : ℝ)⁻¹ • ·) (of_iso (TangleDiagram.Iso.of_pair
    (D := liftStrands f P.diagram g ((isLift_diagram f P g).2 hg)) (E := (P.moved g).diagram)
    (Equiv.refl (Fin P.t)) (Tuple.sort g).symm
    (fun h => pair_relabelLegs P.graph (Tuple.sort g).symm h) fun j => ?_)).symm
  suffices h : ((List.finRange (P.s + 1)).filter fun l => decide (g (Tuple.sort g l) = j)) =
      (((f j).elim [] P.diagram.legs).filter fun l => decide (g l = j)).map (Tuple.sort g).symm by
    change (List.finRange (P.s + 1)).filter _ = (((f j).elim [] P.diagram.legs).filter _).map _
    convert h using 1
    · exact List.filter_congr fun l _ => decide_eq_decide.2 Iff.rfl
    · exact congrArg (List.map _) (List.filter_congr fun l _ => by simp)
  have e : ((f j).elim [] P.diagram.legs).filter (fun l => decide (g l = j)) =
      (List.finRange (P.s + 1)).filter fun l => decide (g l = j) := by
    cases hfj : f j with
    | none =>
      refine (List.filter_eq_nil_iff.2 fun l _ => ?_).symm
      simp only [decide_eq_true_eq]
      intro h
      simpa [h, hfj] using hg l
    | some i =>
      simp only [Option.elim_some, Piece.diagram, List.filter_filter]
      refine List.filter_congr fun l _ => ?_
      by_cases h : g l = j
      · have := hg l
        rw [h, hfj, Option.some_inj] at this
        simp [h, this]
      · simp [h]
  rw [e]
  have hsort := List.pairwise_lt_finRange (P.s + 1)
  refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
    (((List.nodup_finRange _).filter _).map (Equiv.injective _))).2 (fun l => ?_)
    |>.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ h h' => absurd h h'.asymm)
      (hsort.filter _) ?_
  · simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map,
      Equiv.symm_apply_eq]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, hal⟩ => hal ▸ ha⟩
  · refine List.pairwise_map.2 ((hsort.filter _).imp_of_mem fun {a b} ha hb hab => ?_)
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha hb
    by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with h | h
    · exact (sort_lt_sort g h (by simp [ha, hb])).asymm (by simpa using hab)
    · exact hab.ne ((Tuple.sort g).symm.injective h.symm)

/-- The number of lifts of `P` that give `Q`. -/
def liftCount (P : Piece n) (Q : Piece n') : ℝ :=
  ((Finset.univ.filter fun g : Fin (P.s + 1) → Fin n' =>
    (∀ l, f (g l) = some (P.col l)) ∧ P.moved g = Q).card : ℝ)

/-- Lifts keep the degree. -/
theorem degree_of_liftCount_ne_zero {P : Piece n} {Q : Piece n'} (h : P.liftCount f Q ≠ 0) :
    Q.degree = P.degree := by
  rw [liftCount, Nat.cast_ne_zero, Finset.card_ne_zero] at h
  obtain ⟨g, hg⟩ := h
  rw [Finset.mem_filter] at hg
  rw [← hg.2.2, degree_moved]

/-- **Cabling on the class of a piece.** -/
theorem strandPull_value (P : Piece n) : strandPull ℝ f P.value =
    ∑ Q ∈ (finite_piece_degree (n := n') P.degree).toFinset, P.liftCount f Q • Q.value := by
  rw [value, map_smul, strandPull_of, Finset.smul_sum]
  have h1 : ∀ g : Fin (P.s + 1) → Fin n', (P.namingCount : ℝ)⁻¹ • liftTerm ℝ f P.diagram g =
      if ∀ l, f (g l) = some (P.col l) then (P.moved g).value else 0 := by
    intro g
    split_ifs with hg
    · exact smul_liftTerm f P hg
    · rw [liftTerm_of_not (fun h => hg ((isLift_diagram f P g).1 h)), smul_zero]
  refine (Finset.sum_congr rfl fun g _ => h1 g).trans ?_
  change (∑ g : Fin (P.s + 1) → Fin n', _) = _
  refine (Finset.sum_filter _ _).symm.trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := P.moved)
    (t := (finite_piece_degree (n := n') P.degree).toFinset) (fun g _ => by
      simp [degree_moved])]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [Finset.filter_filter, liftCount, Finset.sum_congr rfl fun g hg => by
    rw [(Finset.mem_filter.1 hg).2.2], Finset.sum_const, Nat.cast_smul_eq_nsmul]

/-! ### The pieces below a piece -/

variable (Q : Piece n') (χ : Fin (Q.s + 1) → Fin n)

/-- The orders of the legs of `Q` that are monotone below and keep the order on each line. -/
def Shuffle (σ : Equiv.Perm (Fin (Q.s + 1))) : Prop :=
  Monotone (χ ∘ σ) ∧ ∀ i j, i < j → Q.col (σ i) = Q.col (σ j) → σ i < σ j

/-- The piece below `Q` with the legs in the order `σ`. -/
def split (σ : {σ // Q.Shuffle χ σ}) : Piece n where
  t := Q.t
  s := Q.s
  col := χ ∘ σ.1
  graph := Q.graph.relabelLegs σ.1.symm
  monotone := σ.2.1
  loopFree := isLoopFree_relabelLegs Q.loopFree _
  connected := connected_relabelLegs Q.connected _

variable {Q χ}

/-- A shuffle is undone by sorting. -/
theorem Shuffle.sort_eq {σ : Equiv.Perm (Fin (Q.s + 1))} (h : Q.Shuffle χ σ) :
    Tuple.sort (Q.col ∘ σ) = σ.symm := by
  refine (Tuple.eq_sort_iff.2 ⟨?_, fun i j hij he => ?_⟩).symm
  · simpa [comp_def] using Q.monotone
  · simp only [comp_apply, Equiv.apply_symm_apply] at he
    by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with h' | h'
    · exact (h.2 _ _ h' (by simpa using he.symm)).asymm (by simpa using hij)
    · exact hij.ne (σ.symm.injective h'.symm)

/-- Moving the piece below back gives the piece. -/
theorem moved_split (σ : {σ // Q.Shuffle χ σ}) :
    (Q.split χ σ).moved (Q.col ∘ σ.1) = Q := by
  obtain ⟨σ, hσ⟩ := σ
  have e := hσ.sort_eq
  obtain ⟨t, s, col, G, hm, hl, hc⟩ := Q
  simp only [moved, split, Piece.mk.injEq, heq_eq_eq, true_and]
  refine ⟨?_, by rw [e]; exact relabelLegs_relabelLegs_symm G _⟩
  rw [e]
  funext l
  exact congrArg col (σ.apply_symm_apply l)

/-- **The pieces below a piece are its shuffles.** -/
theorem sum_liftCount {f : Fin n' → Option (Fin n)} (hχ : ∀ l, f (Q.col l) = some (χ l))
    (w : Piece n → ℝ) :
    ∑ P ∈ (finite_piece_degree (n := n) Q.degree).toFinset, P.liftCount f Q * w P =
      ∑ σ : {σ // Q.Shuffle χ σ}, w (Q.split χ σ) := by
  simp only [liftCount, ← nsmul_eq_mul, ← Finset.sum_const]
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij
    (fun σ _ => ((⟨Q.split χ σ, Q.col ∘ σ.1⟩ : (P : Piece n) × (Fin (P.s + 1) → Fin n'))))
    ?_ ?_ ?_ fun σ _ => rfl
  · intro σ _
    simp only [Finset.mem_sigma, Set.Finite.mem_toFinset, mem_ofPred_eq, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨le_of_eq ?_, fun l => hχ (σ.1 l), moved_split σ⟩
    conv_rhs => rw [← moved_split σ]
    rfl
  · intro σ _ σ' _ h
    simp only [Sigma.mk.injEq] at h
    refine Subtype.ext (Equiv.symm_bijective.injective ?_)
    rw [← σ.2.sort_eq, ← σ'.2.sort_eq]
    exact congrArg Tuple.sort (eq_of_heq h.2)
  · rintro ⟨P, g⟩ h
    simp only [Finset.mem_sigma, Set.Finite.mem_toFinset, mem_ofPred_eq, Finset.mem_filter,
      Finset.mem_univ, true_and] at h
    obtain ⟨-, hg, rfl⟩ := h
    have hcol : χ ∘ (Tuple.sort g).symm = P.col := funext fun l => by
      have := hχ ((Tuple.sort g).symm l)
      simp only [moved, comp_apply, Equiv.apply_symm_apply, hg, Option.some_inj] at this
      exact this.symm
    refine ⟨⟨(Tuple.sort g).symm, hcol ▸ P.monotone, fun i j hij he => ?_⟩, Finset.mem_univ _, ?_⟩
    · have he' : g i = g j := ((congrArg g ((Tuple.sort g).apply_symm_apply i)).symm.trans he).trans
        (congrArg g ((Tuple.sort g).apply_symm_apply j))
      by_contra hle
      rcases (not_lt.1 hle).lt_or_eq with h' | h'
      · have := sort_lt_sort g h' ((congrArg g ((Tuple.sort g).apply_symm_apply j)).trans
          (he'.symm.trans (congrArg g ((Tuple.sort g).apply_symm_apply i)).symm))
        exact ((((Tuple.sort g).apply_symm_apply j).symm.trans_lt this).trans_eq
          ((Tuple.sort g).apply_symm_apply i)).asymm hij
      · exact hij.ne ((Tuple.sort g).symm.injective h'.symm)
    · obtain ⟨t, s, col, G, hm, hl, hc⟩ := P
      simp only [split, moved, Sigma.mk.injEq, Piece.mk.injEq, heq_eq_eq, true_and]
      refine ⟨⟨hcol, ?_⟩, ?_⟩
      · rw [Equiv.symm_symm]
        exact relabelLegs_relabelLegs_symm G (Tuple.sort g).symm
      · funext l
        exact congrArg g ((Tuple.sort g).apply_symm_apply l)

end Piece

/-! ### The weights -/

/-- Forgetting the lines of the legs forgets their order. -/
theorem indicator_weightDensity_eq_free {t s : ℕ} (p v : Feet n) (col : Fin s → Fin n)
    (root : Fin s) (D : Diagram (Fin t) (Fin s)) (u : Coord t s) :
    (admissibleSlopes p v col root D univ).indicator (weightDensity p v col root D) u =
      if Ordered col root ((system p v col root D).solve u) then
        (admissibleSlopes (p ∘ col) (v ∘ col) id root D univ).indicator
          (weightDensity (p ∘ col) (v ∘ col) id root D) u
      else 0 := by
  have hiff : u ∈ admissibleSlopes p v col root D univ ↔
      Ordered col root ((system p v col root D).solve u) ∧
        u ∈ admissibleSlopes (p ∘ col) (v ∘ col) id root D univ := by
    rw [mem_admissibleSlopes_univ, mem_admissibleSlopes_univ]
    exact ⟨fun h => ⟨h.2, h.1, fun l l' e hl => absurd e hl.ne⟩, fun h => ⟨h.2.1, h.1⟩⟩
  by_cases h : u ∈ admissibleSlopes p v col root D univ
  · rw [indicator_of_mem h, if_pos (hiff.1 h).1, indicator_of_mem (hiff.1 h).2]
    rfl
  · rw [indicator_of_notMem h]
    split_ifs with ho
    · rw [indicator_of_notMem fun h' => h (hiff.2 ⟨ho, h'⟩)]
    · rfl

variable {f : Fin n' → Option (Fin n)} {p v : Feet n} {p' v' : Feet n'}
  (hp : ∀ x i, f x = some i → p' x = p i) (hv : ∀ x i, f x = some i → v' x = v i)
  {Q : Piece n'} {χ : Fin (Q.s + 1) → Fin n}

/-- The heights at the configuration respect the order `σ` below. -/
def SplitOrdered (Q : Piece n') (χ : Fin (Q.s + 1) → Fin n) (σ : {σ // Q.Shuffle χ σ})
    (x : Coord Q.t (Q.s + 1)) : Prop :=
  ∀ k k', χ (σ.1 k) = χ (σ.1 k') → k < k' →
    height 0 (σ.1 k) x < height 0 (σ.1 k') x

/-- The change of slopes to the piece below. -/
def splitEquiv (p v : Feet n) (Q : Piece n') (χ : Fin (Q.s + 1) → Fin n)
    (σ : {σ // Q.Shuffle χ σ}) :
    Coord Q.t (Q.s + 1) ≃ᵐ Coord (Q.split χ σ).t ((Q.split χ σ).s + 1) :=
  slopeEquiv (renameSlopeMap (root := σ.1 0) Q.graph σ.1.symm
    (p := p ∘ χ) (v := v ∘ χ) (col := id) (p' := p ∘ χ ∘ σ.1) (v' := v ∘ χ ∘ σ.1)
    (col' := id) (fun l => by simp) fun l => by simp)

/-- The change of slopes keeps the volume. -/
theorem measurePreserving_splitEquiv (σ : {σ // Q.Shuffle χ σ}) :
    MeasurePreserving (splitEquiv p v Q χ σ) volume volume :=
  SlopeMap.measurePreserving _ (abs_detSlope_renameSlopeMap Q.graph _ _ _)

include hp hv

/-- **The weight and the parameter of the piece below.**  The weight is that of the piece where
the order is kept, and there the parameters agree. -/
theorem pieceDensity_split (hχ : ∀ l, f (Q.col l) = some (χ l)) (σ : {σ // Q.Shuffle χ σ})
    (u : Coord Q.t (Q.s + 1)) :
    pieceDensity p v (Q.split χ σ) (splitEquiv p v Q χ σ u) =
        (if SplitOrdered Q χ σ ((system p' v' Q.col 0 Q.graph).solve u)
          then pieceDensity p' v' Q u else 0) ∧
      (pieceDensity p' v' Q u ≠ 0 → pieceParameter p v (Q.split χ σ) (splitEquiv p v Q χ σ u) =
        pieceParameter p' v' Q u) := by
  set r := σ.1 0 with hr
  set e := σ.1.symm with he
  have hpc : p' ∘ Q.col = p ∘ χ := funext fun l => hp _ _ (hχ l)
  have hvc : v' ∘ Q.col = v ∘ χ := funext fun l => hv _ _ (hχ l)
  have hsys : system p' v' Q.col 0 Q.graph = system (p ∘ χ) (v ∘ χ) id 0 Q.graph := by
    change system (p' ∘ Q.col) (v' ∘ Q.col) id 0 Q.graph = _
    rw [hpc, hvc]
  set x := (system (p ∘ χ) (v ∘ χ) id 0 Q.graph).solve u with hx
  set F := (admissibleSlopes (p ∘ χ) (v ∘ χ) id 0 Q.graph univ).indicator
    (weightDensity (p ∘ χ) (v ∘ χ) id 0 Q.graph) u with hF
  have hord : SplitOrdered Q χ σ x → Ordered Q.col 0 x := fun h l l' hll hlt => by
    have hcl : χ l = χ l' := Option.some.inj ((hχ l).symm.trans ((congrArg f hll).trans (hχ l')))
    have hk : σ.1.symm l < σ.1.symm l' := by
      by_contra hle
      rcases (not_lt.1 hle).lt_or_eq with h' | h'
      · have := σ.2.2 _ _ h' (by simpa using hll.symm)
        simp only [Equiv.apply_symm_apply] at this
        exact this.asymm hlt
      · exact hlt.ne (σ.1.symm.injective h'.symm)
    simpa using h _ _ (by simpa using hcl) hk
  have hQ : pieceDensity p' v' Q u = if Ordered Q.col 0 x then F else 0 := by
    rw [pieceDensity, indicator_weightDensity_eq_free, hsys, hpc, hvc]
  have hFr : (admissibleSlopes (p ∘ χ) (v ∘ χ) id r Q.graph univ).indicator
      (weightDensity (p ∘ χ) (v ∘ χ) id r Q.graph) u = F :=
    indicator_weightDensity_root _ _ _ _ u
  have hFP : (admissibleSlopes (p ∘ χ ∘ σ.1) (v ∘ χ ∘ σ.1) id 0
      (Q.graph.relabelLegs e) univ).indicator
      (weightDensity (p ∘ χ ∘ σ.1) (v ∘ χ ∘ σ.1) id 0 (Q.graph.relabelLegs e))
      (renameSlope Q.graph e u) = F := by
    have key := indicator_weightDensity_rename (root := r) Q.graph e (p := p ∘ χ) (v := v ∘ χ)
      (col := id) (p' := p ∘ χ ∘ σ.1) (v' := v ∘ χ ∘ σ.1) (col' := id)
      (fun l => by simp [he]) (fun l => by simp [he])
      (fun l l' => ⟨fun h => absurd h.1 h.2.ne, fun h => absurd h.1 h.2.ne⟩) u
    rw [hr, he, Equiv.symm_apply_apply] at key
    exact key.trans hFr
  have hP : pieceDensity p v (Q.split χ σ) (splitEquiv p v Q χ σ u) =
      if Ordered (χ ∘ σ.1) 0 ((system (p ∘ χ ∘ σ.1) (v ∘ χ ∘ σ.1) id 0
        (Q.graph.relabelLegs e)).solve (renameSlope Q.graph e u)) then F else 0 := by
    rw [← hFP]
    exact indicator_weightDensity_eq_free p v (χ ∘ σ.1) 0 (Q.graph.relabelLegs e) _
  rcases eq_or_ne F 0 with h0 | h0
  · rw [hP, hQ, h0]
    simp
  have hg : (system (p ∘ χ) (v ∘ χ) id 0 Q.graph).Generic u :=
    (mem_admissibleSlopes_univ.1 (mem_of_indicator_ne_zero h0)).1
  have hgr : (system (p ∘ χ) (v ∘ χ) id r Q.graph).Generic u :=
    (mem_admissibleSlopes_univ.1 (mem_of_indicator_ne_zero
      (f := weightDensity (p ∘ χ) (v ∘ χ) id r Q.graph) (hFr.trans_ne h0))).1
  have hsol := (renameSlopeMap (root := r) Q.graph e (p := p ∘ χ) (v := v ∘ χ) (col := id)
    (p' := p ∘ χ ∘ σ.1) (v' := v ∘ χ ∘ σ.1) (col' := id) (fun l => by simp [he])
    fun l => by simp [he]).solve_eq hgr
  simp only [renameSlopeMap, LinearEquiv.coe_toAffineEquiv] at hsol
  set xr := (system (p ∘ χ) (v ∘ χ) id r Q.graph).solve u with hxr
  have hht : ∀ k, height r k xr = height 0 k x - height 0 r x := by
    intro k
    rcases eq_or_ne r 0 with h | h
    · rw [hxr, h]
      simp [height, hx]
    · have e' := (rootSlopeMap (p ∘ χ) (v ∘ χ) id Q.graph (root := 0) (r₀ := r) h).solve_eq hg
      simp only [rootSlopeMap, LinearEquiv.refl_apply, LinearEquiv.coe_toAffineEquiv] at e'
      rw [hxr, e', height_rootCoord]
  have hheight : ∀ k, height 0 k ((system (p ∘ χ ∘ σ.1) (v ∘ χ ∘ σ.1) id 0
      (Q.graph.relabelLegs e)).solve (renameSlope Q.graph e u)) =
      height 0 (σ.1 k) x - height 0 r x := by
    intro k
    have h1 := height_renameCoord (root := r) e xr (σ.1 k)
    rw [hr, he, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1
    rw [hr, he, Equiv.symm_apply_apply] at hsol
    rw [hsol, ← hht, ← h1]
  have hiff : Ordered (χ ∘ σ.1) 0 ((system (p ∘ χ ∘ σ.1) (v ∘ χ ∘ σ.1) id 0
      (Q.graph.relabelLegs e)).solve (renameSlope Q.graph e u)) ↔ SplitOrdered Q χ σ x := by
    simp only [Ordered, SplitOrdered, hheight, sub_lt_sub_iff_right, comp_apply]
  refine ⟨?_, fun _ => ?_⟩
  · rw [hP, hQ, hsys]
    by_cases h : SplitOrdered Q χ σ x
    · rw [if_pos (hiff.2 h), if_pos h, if_pos (hord h)]
    · rw [if_neg fun h' => h (hiff.1 h'), if_neg h]
  · have h1 := parameter_rename (root := r) Q.graph e (p := p ∘ χ) (v := v ∘ χ) (col := id)
      (p' := p ∘ χ ∘ σ.1) (v' := v ∘ χ ∘ σ.1) (col' := id) (fun l => by simp [he])
      (fun l => by simp [he]) hgr
    rw [hr, he, Equiv.symm_apply_apply, parameter_root (root := 0) _ _ _ _ hg] at h1
    unfold pieceParameter
    rw [hsys]
    exact h1

omit hp hv

variable (f) in
/-- The weights of the pieces all of whose legs lie on lines over lower lines. -/
def liftDensity (p' v' : Feet n') (Q : Piece n') : Coord Q.t (Q.s + 1) → ℝ :=
  if ∀ l, (f (Q.col l)).isSome then pieceDensity p' v' Q else 0

variable (f p' v') in
/-- These weights form a family of densities. -/
theorem isDensityFamily_liftDensity :
    IsDensityFamily (liftDensity f p' v') (pieceParameter p' v') where
  integrable Q := by
    unfold liftDensity
    split_ifs
    exacts [(isDensityFamily_piece p' v').integrable Q, integrable_zero _ _ _]
  measurable := (isDensityFamily_piece p' v').measurable
  level Q c := by
    filter_upwards [(isDensityFamily_piece p' v').level Q c] with x hx h
    unfold liftDensity
    split_ifs
    exacts [hx h, rfl]

/-- For almost all slopes two legs do not have one height. -/
theorem ae_height_ne {t s : ℕ} (p v : Feet n) (col : Fin s → Fin n) (root : Fin s)
    (D : Diagram (Fin t) (Fin s)) :
    ∀ᵐ u : Coord t s, ∀ l l', l ≠ l' → (system p v col root D).Generic u →
      height root l ((system p v col root D).solve u) ≠
        height root l' ((system p v col root D).solve u) := by
  refine ae_all_iff.2 fun l => ae_all_iff.2 fun l' => ?_
  rcases eq_or_ne l l' with rfl | hne
  · exact ae_of_all _ fun u h => absurd rfl h
  have hf : (height (t := t) root l - height root l').linear ≠ 0 := by
    intro h0
    rcases eq_or_ne l root with rfl | hl
    · have := congrArg (fun g : Coord t s →ₗ[ℝ] ℝ => g (Pi.single (Sum.inr l') 1)) h0
      simp [height, coordinate, hne.symm] at this
    · have := congrArg (fun g : Coord t s →ₗ[ℝ] ℝ => g (Pi.single (Sum.inr l) 1)) h0
      rcases eq_or_ne l' root with rfl | hl' <;> simp [height, coordinate, *] at this
  refine measure_mono_null (fun u hu => ?_)
    ((system p v col root D).volume_constrained _ hf 0)
  simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp, not_not] at hu
  obtain ⟨-, hg, he⟩ := hu
  exact ⟨_, ⟨hg.2, by simp [AffineMap.coe_sub, he]⟩, (system p v col root D).slope_solve hg.1 hg.2⟩

/-- Exactly one order keeps given heights without ties. -/
theorem existsUnique_splitOrdered (hχ : ∀ l, f (Q.col l) = some (χ l))
    {x : Coord Q.t (Q.s + 1)} (hne : ∀ l l', l ≠ l' → height 0 l x ≠ height 0 l' x)
    (hord : Ordered Q.col 0 x) : ∃! σ : {σ // Q.Shuffle χ σ}, SplitOrdered Q χ σ x := by
  set key : Fin (Q.s + 1) → Fin n ×ₗ ℝ := fun l => toLex (χ l, height 0 l x) with hkey
  have hinj : Injective key := fun l l' h => by_contra fun hll =>
    hne l l' hll (congrArg (fun a => (ofLex a).2) h)
  have hmono : StrictMono (key ∘ Tuple.sort key) := 
    (Tuple.monotone_sort key).strictMono_of_injective
    (hinj.comp (Equiv.injective _))
  have h1 : Q.Shuffle χ (Tuple.sort key) := by
    refine ⟨fun i j hij => ?_, fun i j hij he => ?_⟩
    · rcases hij.lt_or_eq with h | rfl
      · rcases (Prod.Lex.toLex_lt_toLex.1 (hmono h)) with h' | h'
        exacts [h'.le, h'.1.le]
      · exact le_rfl
    · have hcl : χ (Tuple.sort key i) = χ (Tuple.sort key j) :=
        Option.some.inj ((hχ _).symm.trans ((congrArg f he).trans (hχ _)))
      by_contra hle
      rcases (not_lt.1 hle).lt_or_eq with h' | h'
      · have := hord _ _ he.symm h'
        rcases (Prod.Lex.toLex_lt_toLex.1 (hmono hij)) with e | e
        exacts [e.ne hcl, this.asymm e.2]
      · exact hij.ne ((Tuple.sort key).injective h'.symm)
  refine ⟨⟨Tuple.sort key, h1⟩, fun k k' hc hk => ?_, fun τ hτ => Subtype.ext ?_⟩
  · rcases (Prod.Lex.toLex_lt_toLex.1 (hmono hk)) with e | e
    exacts [absurd hc e.ne, e.2]
  · have hm : Monotone (key ∘ τ.1) := fun i j hij => by
      rcases hij.lt_or_eq with h | rfl
      · rcases (τ.2.1 hij).lt_or_eq with e | e
        · exact (Prod.Lex.toLex_lt_toLex.2 (Or.inl e)).le
        · exact (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨e, hτ i j e h⟩)).le
      · exact le_rfl
    exact Equiv.ext fun i => hinj (congrFun
      (Tuple.unique_monotone hm (Tuple.monotone_sort key)) i)

include hp hv

/-- **The weights of a piece are those of the pieces below it**, read on the parameters. -/
theorem integral_liftDensity (Q : Piece n') {F : ℝ → ℝ} (hFm : Measurable F)
    (hFb : ∃ C, ∀ t, |F t| ≤ C) :
    ∫ x, liftDensity f p' v' Q x * F (pieceParameter p' v' Q x) =
      ∑ P ∈ (finite_piece_degree (n := n) Q.degree).toFinset,
        P.liftCount f Q * ∫ x, pieceDensity p v P x * F (pieceParameter p v P x) := by
  by_cases hall : ∀ l, (f (Q.col l)).isSome
  swap
  · rw [liftDensity, if_neg hall, Finset.sum_eq_zero fun P _ => ?_]
    · simp
    · suffices h : P.liftCount f Q = 0 by rw [h, zero_mul]
      rw [Piece.liftCount, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro g - ⟨hg, rfl⟩
      exact hall fun l => Option.isSome_iff_exists.2 ⟨_, hg (Tuple.sort g l)⟩
  rw [liftDensity, if_pos hall]
  simp only [Option.isSome_iff_exists] at hall
  choose χ hχ using hall
  rw [Piece.sum_liftCount hχ]
  obtain ⟨C, hC⟩ := hFb
  have hint : ∀ P : Piece n,
      Integrable fun x => pieceDensity p v P x * F (pieceParameter p v P x) := fun P =>
    ((isDensityFamily_piece p v).integrable P).mul_bdd (c := C)
      (hFm.comp ((isDensityFamily_piece p v).measurable P)).aestronglyMeasurable
      (ae_of_all _ fun x => hC _)
  simp only [← (measurePreserving_splitEquiv (p := p) (v := v) (Q := Q) (χ := χ) _).integral_comp'
    fun x => pieceDensity p v _ x * F (pieceParameter p v _ x)]
  refine Eq.trans ?_ (integral_finsetSum _ fun σ _ =>
    ((measurePreserving_splitEquiv (p := p) (v := v) σ).integrable_comp_emb
      (splitEquiv p v Q χ σ).measurableEmbedding).2 (hint _))
  refine integral_congr_ae ?_
  filter_upwards [ae_height_ne p' v' Q.col 0 Q.graph] with u hu
  have key : ∀ σ : {σ // Q.Shuffle χ σ},
      pieceDensity p v (Q.split χ σ) (splitEquiv p v Q χ σ u) *
          F (pieceParameter p v (Q.split χ σ) (splitEquiv p v Q χ σ u)) =
        if SplitOrdered Q χ σ ((system p' v' Q.col 0 Q.graph).solve u)
          then pieceDensity p' v' Q u * F (pieceParameter p' v' Q u) else 0 := by
    intro σ
    obtain ⟨h1, h2⟩ := pieceDensity_split hp hv hχ σ u
    rw [h1]
    split_ifs
    · by_cases h0 : pieceDensity p' v' Q u = 0
      · rw [h0, zero_mul, zero_mul]
      · rw [h2 h0]
    · rw [zero_mul]
  rw [Finset.sum_congr rfl fun σ _ => key σ]
  by_cases h0 : pieceDensity p' v' Q u = 0
  · simp [h0]
  obtain ⟨hg, ho⟩ := mem_admissibleSlopes_univ.1
    (mem_of_indicator_ne_zero (f := weightDensity p' v' Q.col 0 Q.graph) h0)
  obtain ⟨σ, hσ, huniq⟩ := existsUnique_splitOrdered hχ (fun l l' h => hu l l' h hg) ho
  rw [Finset.sum_eq_single σ (fun τ _ hτ => if_neg fun h => hτ (huniq τ h)) (by simp), if_pos hσ]

/-- **Cabling carries the holonomy of the lower lines to the holonomy of the upper lines without
the pieces that touch a line over none.** -/
theorem strandPull_holonomyTerm_option (d : ℕ) (a b : ℝ) :
    strandPull ℝ f (holonomyTerm p v d a b) =
      familyTerm (liftDensity f p' v') (pieceParameter p' v') d a b :=
  map_familyTerm (isDensityFamily_piece p v) (isDensityFamily_liftDensity f p' v') _
    (fun P Q => P.liftCount f Q) (fun _ _ => Piece.degree_of_liftCount_ne_zero f)
    (fun P => P.strandPull_value f) (fun Q _ hm hb => integral_liftDensity hp hv Q hm hb) d a b

omit hp hv in
/-- **Merged lines**: the holonomy of lines with the feet of `F` is the cabling along `F` of the
holonomy of the lines. -/
theorem strandPull_holonomyTerm_comp (F : Fin n' → Fin n) (p v : Feet n) (d : ℕ) (a b : ℝ) :
    strandPull ℝ (fun x => some (F x)) (holonomyTerm p v d a b) =
      holonomyTerm (p ∘ F) (v ∘ F) d a b := by
  rw [strandPull_holonomyTerm_option (p' := p ∘ F) (v' := v ∘ F)
    (fun x i h => congrArg p (Option.some.inj h)) fun x i h => congrArg v (Option.some.inj h)]
  have : liftDensity (fun x => some (F x)) (p ∘ F) (v ∘ F) = pieceDensity (p ∘ F) (v ∘ F) :=
    funext fun Q => if_pos fun _ => rfl
  rw [this]
  rfl

end Jacobi.Strands

end
