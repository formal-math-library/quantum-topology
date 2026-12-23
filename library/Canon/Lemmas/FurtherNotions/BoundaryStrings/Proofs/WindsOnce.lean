/-
Closed paths that wind once round a solid torus.
-/
import Canon.Lemmas.FurtherNotions.BoundaryStrings.CircleMap
import Canon.Lemmas.FurtherNotions.BoundaryStrings.Proofs.EdgeTurn
import Canon.Lemmas.Topology.CirclePieces
import Canon.Lemmas.Topology.SolidTorusCore

/-!
# Closed paths that wind once round a solid torus

A closed path just above the surface of a lattice runs along edges of the lattice. In a lattice that
fills a solid torus the path winds once exactly when the loop along these edges is homotopic to the
core circle of the solid torus, run in one of the two directions.

## Main definitions

* `FurtherNotions.BoundaryStrings.RunsAlong`: the loops that run along given edges.

## Main results

* `FurtherNotions.BoundaryStrings.SurfacePath.windsOnce_iff_homotopic`: the paths that wind once.
-/

open CombinatorialMapB LatticeConjectures SimplexGluing unitInterval

namespace FurtherNotions.BoundaryStrings

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] {Γ : CombinatorialMapB D V E F}

/-! ### The darts of a curve -/

section Darts

variable {mid : E → Bool → ℕ} {corner : D → ℕ}

/-- The value of a function of the directed edges on a curve is a sum over the edges along which the
curve comes to vertices. -/
theorem sum_edgeStep_eq (w : D → ℤ) (l : List (Γ.SidePoint mid corner)) :
    (l.map (edgeStep w)).sum =
      (((l.filter fun x => x.2.1 = false).map (·.1)).map fun d => w d - w (Γ.flip d)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons, edgeStep]
    cases x.2.1 <;> simp

end Darts

/-- Round a closed string of darts the changes of a function of the vertices cancel. -/
theorem sum_sub_flip_eq_zero {a : D → ℝ} (ha : ∀ d d', Γ.vert d = Γ.vert d' → a d = a d') {d₀ : D}
    {l : List D} (h : (d₀ :: l).IsChain fun d d' => Γ.vert d = Γ.vert (Γ.flip d'))
    (h' : Γ.vert (l.getLastD d₀) = Γ.vert (Γ.flip d₀)) :
    ((d₀ :: l).map fun d => a d - a (Γ.flip d)).sum = 0 := by
  have key : ∀ (l : List D) (d : D), (d :: l).IsChain (fun d d' => Γ.vert d = Γ.vert (Γ.flip d')) →
      ((d :: l).map fun d => a d - a (Γ.flip d)).sum = a (l.getLastD d) - a (Γ.flip d) := by
    intro l
    induction l with
    | nil => exact fun d _ => add_zero _
    | cons b l ih =>
      intro d hd
      rw [List.map_cons, List.sum_cons, ih b hd.tail, List.getLastD_cons,
        ha d _ (List.isChain_cons_cons.1 hd).1]
      ring
  rw [key l d₀ h, ha _ _ h', sub_self]

variable [DecidableEq D]

/-- A curve leaves each vertex at which it comes, along the next edge. -/
theorem isChain_darts {Q : Type*} (K : PlaquetteCurves Γ Q) (m : ℕ)
    (x : Γ.SidePoint K.mid K.corner) (d : D) (hd : Γ.vert d = Γ.vert x.1) :
    (d :: ((List.iterate K.next (K.next x) m).filter fun x => x.2.1 = false).map (·.1)).IsChain
      (fun d d' => Γ.vert d = Γ.vert (Γ.flip d')) ∧
    Γ.vert ((((List.iterate K.next (K.next x) m).filter fun x => x.2.1 = false).map
      (·.1)).getLastD d) = Γ.vert (K.next^[m] x).1 := by
  induction m generalizing x d with
  | zero => exact ⟨List.isChain_singleton d, hd⟩
  | succ m ih =>
    have hx := K.chord_vert x
    have hnext : K.next x = joinPoint (K.chord x) := rfl
    rw [List.iterate, Function.iterate_succ_apply, List.filter_cons]
    generalize K.chord x = z at hx hnext
    obtain ⟨d', _ | _, top, i⟩ := z
    · have h1 : (K.next x).1 = Γ.flip d' := congrArg (·.1) hnext
      have h2 : (K.next x).2.1 = false := congrArg (·.2.1) hnext
      obtain ⟨h3, h4⟩ := ih (K.next x) (K.next x).1 rfl
      rw [if_pos (decide_eq_true h2), List.map_cons]
      refine ⟨h3.cons_cons ?_, ?_⟩
      · rw [h1, Γ.flip_flip]
        exact hd.trans hx.symm
      · rw [List.getLastD_cons, h4]
    · have h1 : (K.next x).1 = d' := congrArg (·.1) hnext
      have h2 : (K.next x).2.1 = true := congrArg (·.2.1) hnext
      rw [if_neg (by simp [h2])]
      exact ih (K.next x) d (hd.trans (hx.symm.trans (congrArg _ h1.symm)))

/-! ### Loops along edges -/

variable {P : Type*} {L : PlaquetteCurves Γ P}

/-- The loop `γ` runs along the edges of the darts `l`, one after the other: along each edge from
the vertex of the reversed dart over the middle of the edge to the vertex of the dart. -/
def RunsAlong (L : PlaquetteCurves Γ P) (l : List D) (γ : Circle → L.cellulatedSpace) : Prop :=
  ∀ (j : Fin l.length) (f : L.Flag) (t : stdSimplex ℝ (Fin 4)), t.1 2 = 0 → t.1 3 = 0 →
    (f.1.1.1 = Γ.flip l[j] →
      γ (.exp (Real.pi * (2 * j + t.1 1) / l.length)) = L.toCellulatedSpace f t) ∧
    (f.1.1.1 = l[j] →
      γ (.exp (Real.pi * (2 * j + 1 + t.1 0) / l.length)) = L.toCellulatedSpace f t)

variable {X : Type*} [TopologicalSpace X] (S : LatticeIn L X)

/-- In terms of half edges. -/
theorem runsAlong_iff {l : List D} {γ : Circle → region L S.outside} :
    RunsAlong L l (fun z => γ z) ↔ ∀ (j : Fin l.length) (s : I),
      γ (.exp (Real.pi * (2 * j + s) / l.length)) = S.halfEdge (Γ.flip l[j]) (σ s) ∧
      γ (.exp (Real.pi * (2 * j + 1 + s) / l.length)) = S.halfEdge l[j] s := by
  constructor
  · intro h j s
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · refine Eq.trans ?_ ((h j _ (edgeSimplex (σ s)) rfl rfl).1 (S.flagAt_dart _))
      rw [show (edgeSimplex (σ s)).1 1 = s from sub_sub_cancel _ _]
    · exact (h j _ (edgeSimplex s) rfl rfl).2 (S.flagAt_dart _)
  · intro h j f t h2 h3
    have hsum := t.2.2
    rw [Fin.sum_univ_four] at hsum
    change t.1 0 + t.1 1 + t.1 2 + t.1 3 = 1 at hsum
    have h1 : 1 - t.1 0 = t.1 1 := by linarith
    obtain ⟨s, rfl⟩ : ∃ s, edgeSimplex s = t := by
      refine ⟨⟨t.1 0, t.2.1 0, by linarith [t.2.1 1]⟩, Subtype.ext (funext fun i => ?_)⟩
      fin_cases i
      exacts [rfl, h1, h2.symm, h3.symm]
    refine ⟨fun hf => ?_, fun hf => ?_⟩
    · have h4 := congrArg Subtype.val (h j (σ s)).1
      rw [symm_symm, ← hf, S.halfEdge_apply] at h4
      exact h4
    · have h4 := congrArg Subtype.val (h j s).2
      rw [← hf, S.halfEdge_apply] at h4
      exact h4

/-- A closed string of darts, each of which starts where the one before ends, is run along by a
loop. -/
theorem exists_runsAlong {d₀ : D} {l : List D}
    (h : (d₀ :: l).IsChain fun d d' => Γ.vert d = Γ.vert (Γ.flip d'))
    (h' : Γ.vert (l.getLastD d₀) = Γ.vert (Γ.flip d₀)) :
    ∃ γ : C(Circle, region L S.outside), RunsAlong L (d₀ :: l) fun z => γ z := by
  set l' := d₀ :: l with hl'
  let p : ℕ → C(I, region L S.outside) := fun k =>
    if k % 2 = 0 then (S.halfEdge (Γ.flip (l'.getD (k / 2) d₀))).comp ⟨σ, continuous_symm⟩
    else S.halfEdge (l'.getD (k / 2) d₀)
  have heven : ∀ j s, p (2 * j) s = S.halfEdge (Γ.flip (l'.getD j d₀)) (σ s) := fun j s => by
    simp only [p, Nat.mul_mod_right, if_true, Nat.mul_div_cancel_left j two_pos]
    rfl
  have hodd : ∀ j s, p (2 * j + 1) s = S.halfEdge (l'.getD j d₀) s := fun j s => by
    have e1 : (2 * j + 1) % 2 ≠ 0 := by omega
    have e2 : (2 * j + 1) / 2 = j := by omega
    simp only [p, if_neg e1, e2]
  have hp : ∀ k, k + 1 < 2 * l'.length → p k 1 = p (k + 1) 0 := fun k hk => by
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [heven, hodd, symm_one, S.halfEdge_flip]
    · rw [hodd, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, heven, symm_zero]
      have hj : j + 1 < l'.length := by omega
      rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega)]
      exact S.halfEdge_one (List.isChain_iff_getElem.1 h j hj)
  have hp' : p (2 * l'.length - 1) 1 = p 0 0 := by
    have hlast : ∀ (l : List D) (a d : D), (a :: l).getD l.length d = l.getLastD a := fun l => by
      induction l with
      | nil => exact fun _ _ => rfl
      | cons b l ih =>
        intro a d
        rw [List.length_cons, List.getD_cons_succ, ih b d, List.getLastD_cons]
    rw [show 2 * l'.length - 1 = 2 * l.length + 1 by simp [hl']; omega, hodd]
    refine Eq.trans ?_ (heven 0 0).symm
    rw [symm_zero]
    exact S.halfEdge_one (Eq.trans (congrArg _ (hlast l d₀ d₀)) h')
  obtain ⟨γ, hγ⟩ := Circle.exists_loop_of_pieces (N := 2 * l'.length) (by simp [hl']) p hp hp'
  refine ⟨γ, (runsAlong_iff S).2 fun j s => ?_⟩
  have hjl : (j : ℕ) < l'.length := j.2
  have hj : l'[j] = l'.getD j d₀ := (List.getD_eq_getElem _ _ hjl).symm
  constructor
  · rw [hj, ← heven, ← hγ _ (by omega)]
    congr 2
    push_cast
    field_simp
  · rw [hj, ← hodd, ← hγ _ (by omega)]
    congr 2
    push_cast
    field_simp

/-- **The degree of a map to the circle along such a loop** is the sum of its turns along the
edges. -/
theorem degree_eq_sum_turn (g : C(region L S.outside, Circle)) {d₀ : D} {l : List D}
    (h : (d₀ :: l).IsChain fun d d' => Γ.vert d = Γ.vert (Γ.flip d'))
    (h' : Γ.vert (l.getLastD d₀) = Γ.vert (Γ.flip d₀)) {γ : C(Circle, region L S.outside)}
    (hγ : RunsAlong L (d₀ :: l) fun z => γ z) :
    Circle.degree (g.comp γ) =
      ((d₀ :: l).map fun d => S.turn g d - S.turn g (Γ.flip d)).sum := by
  set l' := d₀ :: l with hl'
  rw [runsAlong_iff] at hγ
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  choose T hT using fun d => Bruschlinsky.isNull_of_contractibleSpace (g.comp (S.halfEdge d))
  let F : ℕ → C(I, ℝ) := fun k =>
    if k % 2 = 0 then (T (Γ.flip (l'.getD (k / 2) d₀))).comp ⟨σ, continuous_symm⟩
    else T (l'.getD (k / 2) d₀)
  have heven : ∀ j s, F (2 * j) s = T (Γ.flip (l'.getD j d₀)) (σ s) := fun j s => by
    simp only [F, Nat.mul_mod_right, if_true, Nat.mul_div_cancel_left j two_pos]
    rfl
  have hodd : ∀ j s, F (2 * j + 1) s = T (l'.getD j d₀) s := fun j s => by
    have e1 : (2 * j + 1) % 2 ≠ 0 := by omega
    have e2 : (2 * j + 1) / 2 = j := by omega
    simp only [F, if_neg e1, e2]
  have hdeg := Circle.two_pi_mul_degree_eq_sum (g.comp γ) (N := 2 * l'.length) (by simp [hl']) F
    fun k hk s => by
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
      · have hj : j < l'.length := by omega
        rw [heven, ← hT, List.getD_eq_getElem _ _ hj]
        refine congrArg g (Eq.trans ?_ (hγ ⟨j, hj⟩ s).1)
        congr 2
        push_cast
        field_simp
      · have hj : j < l'.length := by omega
        rw [hodd, ← hT, List.getD_eq_getElem _ _ hj]
        refine congrArg g (Eq.trans ?_ (hγ ⟨j, hj⟩ s).2)
        congr 2
        push_cast
        field_simp
  have hsum : ∀ n, ∑ k ∈ Finset.range (2 * n), (F k 1 - F k 0) =
      ∑ j ∈ Finset.range n, (F (2 * j) 1 - F (2 * j) 0 + (F (2 * j + 1) 1 - F (2 * j + 1) 0)) :=
    fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        add_assoc]
  let a : D → ℝ := fun d => FirstHomology.Winding.ang (g (S.halfEdge d 1))
  have hstep : ∀ j : Fin l'.length,
      F (2 * j) 1 - F (2 * j) 0 + (F (2 * j + 1) 1 - F (2 * j + 1) 0) =
        2 * Real.pi * ((S.turn g l'[j] - S.turn g (Γ.flip l'[j]) : ℤ) : ℝ) +
          (a l'[j] - a (Γ.flip l'[j])) := fun j => by
    have hj : l'.getD j d₀ = l'[j] := List.getD_eq_getElem _ _ j.2
    have h1 := fun d => S.sub_eq_turn g d (T d).continuous fun s => (hT d s).symm
    have h2 := h1 l'[j]
    have h3 := h1 (Γ.flip l'[j])
    rw [S.halfEdge_flip] at h3
    rw [heven, heven, hodd, hodd, hj, symm_one, symm_zero]
    simp only [a]
    push_cast
    linarith
  rw [hsum, Finset.sum_range, Finset.sum_congr rfl fun j _ => hstep j, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hdeg
  have h0 : ∑ j : Fin l'.length, (a l'[j] - a (Γ.flip l'[j])) = 0 :=
    (Fin.sum_univ_fun_getElem l' fun d => a d - a (Γ.flip d)).trans
      (sum_sub_flip_eq_zero (fun d d' hd => by simp only [a, S.halfEdge_one hd]) h h')
  rw [h0, add_zero, ← Int.cast_sum] at hdeg
  have h1 := mul_left_cancel₀ Real.two_pi_pos.ne' hdeg
  rw [← Fin.sum_univ_fun_getElem]
  exact_mod_cast h1

/-! ### Closed paths -/

variable [DecidableEq V] {Q : Type*} {K : PlaquetteCurves Γ Q} {i : P → Q} {q : Q} {S}

/-- The darts of a closed path form a closed string. -/
theorem SurfacePath.isChain_darts (C : SurfacePath S K i q) (hC : C.stop = C.start) :
    (C.start.1 :: (C.inner.filter fun x => x.2.1 = false).map (·.1)).IsChain
      (fun d d' => Γ.vert d = Γ.vert (Γ.flip d')) ∧
    Γ.vert (((C.inner.filter fun x => x.2.1 = false).map (·.1)).getLastD C.start.1) =
      Γ.vert (Γ.flip C.start.1) := by
  have hf := (List.cons.inj C.follows).2
  change _ = List.iterate K.next (K.next C.start) (C.inner.length + 1) at hf
  rw [List.iterate_add] at hf
  obtain ⟨hin, hst⟩ := List.append_inj hf (by simp)
  have hn : K.next (K.next^[C.inner.length] C.start) = C.start :=
    (Function.iterate_succ_apply' K.next _ _).symm.trans ((List.cons.inj hst).1.symm.trans hC)
  obtain ⟨h1, h2⟩ := BoundaryStrings.isChain_darts K C.inner.length C.start C.start.1 rfl
  rw [← hin] at h1 h2
  refine ⟨h1, h2.trans ?_⟩
  have hmid : C.start.2.1 = false := C.ends_mid.1
  have hv := K.chord_vert (K.next^[C.inner.length] C.start)
  rw [PlaquetteCurves.next] at hn
  generalize K.chord (K.next^[C.inner.length] C.start) = z at hn hv
  obtain ⟨d, _ | _, top, k⟩ := z
  · rw [← hv, ← hn]
    exact congrArg Γ.vert (Γ.flip_flip d).symm
  · rw [← hn] at hmid
    exact absurd hmid (by simp [joinPoint])

/-- **Winding once round a solid torus.** Let a lattice fill a space `X`, which `e` identifies with
the solid torus `D² × S¹`. A path just above the surface winds once exactly when it is closed and
the loop `γ` that runs along its edges is freely homotopic to the core circle `0 × S¹` or to the
reversed core circle, that is, when `γ` generates the first homology group `ℤ` of `X`.

The path comes to vertices along the edges of the darts `l`. In the `j`-th part of its time `γ` runs
along the edge of `l[j]`: over the middle of this edge, where the barycentric coordinate `t 1` is
one, to the vertex of `l[j]`, where `t 0` is one. -/
theorem SurfacePath.windsOnce_iff_homotopic (C : SurfacePath S K i q) {l : List D}
    (hl : l = ((C.start :: C.inner).filter fun x => x.2.1 = false).map (·.1))
    (φ : X ≃ₜ region L S.outside) (e : X ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle) :
    C.WindsOnce ↔ C.stop = C.start ∧ ∃ γ : C(Circle, X),
      (∀ (j : Fin l.length) (f : L.Flag) (t : stdSimplex ℝ (Fin 4)), t.1 2 = 0 → t.1 3 = 0 →
        (f.1.1.1 = Γ.flip l[j] →
          φ (γ (.exp (Real.pi * (2 * j + t.1 1) / l.length))) = L.toCellulatedSpace f t) ∧
        (f.1.1.1 = l[j] →
          φ (γ (.exp (Real.pi * (2 * j + 1 + t.1 0) / l.length))) = L.toCellulatedSpace f t)) ∧
      (γ.Homotopic ⟨fun z => e.symm (0, z), by fun_prop⟩ ∨
        γ.Homotopic ⟨fun z => e.symm (0, z⁻¹), by fun_prop⟩) := by
  have hl' : l = C.start.1 :: (C.inner.filter fun x => x.2.1 = false).map (·.1) := by
    rw [hl, List.filter_cons, if_pos (decide_eq_true C.ends_mid.1), List.map_cons]
  have hw : ∀ w : D → ℤ, ∑ d, w d * edgeChain (C.start :: C.inner) d =
      (l.map fun d => w d - w (Γ.flip d)).sum := fun w => by
    rw [sum_mul_edgeChain_eq, sum_edgeStep_eq, hl]
  clear hl
  subst hl'
  constructor
  · rintro ⟨hC, w, hcocycle, h1⟩
    obtain ⟨hchain, hclosed⟩ := C.isChain_darts hC
    obtain ⟨γ, hγ⟩ := exists_runsAlong S hchain hclosed
    -- the reversed cocycle turns forwards along the half edges
    obtain ⟨g, hg⟩ := exists_circleMap_of_cocycle (S := S) (w := fun d => -w d) fun p => by
      simp only [neg_mul, Finset.sum_neg_distrib, hcocycle, neg_zero]
    have hturn : ∀ d, S.turn g d = w d := fun d => by
      have h0 : ∀ s, g (S.halfEdge d s) = Circle.exp ((1 - s) * (-w d : ℤ) * (2 * Real.pi)) :=
        fun s => by
        refine (hg (S.flagAt d) (edgeSimplex s) _ rfl rfl).trans ?_
        rw [S.flagAt_dart]
        rfl
      have h2 := S.sub_eq_turn g d (ℓ := fun s => (1 - s) * (-w d : ℤ) * (2 * Real.pi))
        (by fun_prop) fun s => (h0 s).symm
      have h3 : g (S.halfEdge d 1) = g (S.halfEdge d 0) := by
        rw [h0, h0, Circle.exp_eq_exp]
        exact ⟨w d, by simp⟩
      rw [h3, sub_self, add_zero] at h2
      have h4 : (w d : ℝ) * (2 * Real.pi) = S.turn g d * (2 * Real.pi) := by
        rw [← h2]
        simp
      exact_mod_cast (mul_right_cancel₀ Real.two_pi_pos.ne' h4).symm
    have hdeg : Circle.degree (g.comp γ) = 1 := by
      rw [degree_eq_sum_turn S g hchain hclosed hγ]
      simp only [hturn]
      rw [← hw, h1]
    have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    refine ⟨hC, ⟨fun z => φ.symm (γ z), by fun_prop⟩, fun j f t h2 h3 => ?_,
      Circle.homotopic_core_or_of_degree_eq_one e 0 (u := ⟨fun x => g (φ x), by fun_prop⟩) ?_⟩
    · simpa using hγ j f t h2 h3
    · rw [← hdeg]
      congr 1
      ext z
      simp
  · rintro ⟨hC, γ, hγ, h⟩
    obtain ⟨hchain, hclosed⟩ := C.isChain_darts hC
    let p : C(X, Circle) := ⟨fun x => (e x).2, by fun_prop⟩
    let g : C(region L S.outside, Circle) := ⟨fun y => p (φ.symm y), by fun_prop⟩
    have hdeg := degree_eq_sum_turn S g hchain hclosed (γ := ⟨fun z => φ (γ z), by fun_prop⟩) hγ
    rw [← hw, show g.comp ⟨fun z => φ (γ z), by fun_prop⟩ = p.comp γ by ext; simp [g]] at hdeg
    rcases h with h | h
    · refine ⟨hC, S.turn g, S.sum_turn_mul_edgeChain g, ?_⟩
      rw [← hdeg, Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl p).comp h),
        ← Circle.degree_id]
      congr 1
      ext z
      simp [p]
    · refine ⟨hC, fun d => -S.turn g d, fun r => ?_, ?_⟩
      · simp only [neg_mul, Finset.sum_neg_distrib, S.sum_turn_mul_edgeChain g, neg_zero]
      · simp only [neg_mul, Finset.sum_neg_distrib]
        rw [← hdeg, Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl p).comp h),
          neg_eq_iff_eq_neg, ← Circle.degree_zpow (-1)]
        congr 1
        ext z
        simp [p]

end FurtherNotions.BoundaryStrings
