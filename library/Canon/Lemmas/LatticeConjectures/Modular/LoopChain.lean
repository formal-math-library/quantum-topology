import Canon.Lemmas.LatticeConjectures.Modular.LinkWeight

/-!
# The junctions of a curve chain the labels of its edges

Where an entry of `B_p^s` has a non-zero term, every visit finds its junction fitting the state
of its vertex, also a turn, which leaves state and junction alone: between two visits the two
ends of an edge show the same label, off the first edge, and on the first edge the two labels of
the waiting junction. So each visit may be restricted to fitting junctions. The first and the last
junction then show the labels of the configurations, and the weights of the edges no longer depend
on these.

## Main definitions

* `LatticeConjectures.PlaquetteCurves.fittedFactor`: the matrix of a visit at fitting junctions.

## Main results

* `LatticeConjectures.PlaquetteCurves.exists_endsAgree_of_linkWeight_ne_zero`: the invariant of
  the visits.
* `LatticeConjectures.PlaquetteCurves.fits_entry_of_linkWeight_ne_zero`: every visit fits.
* `LatticeConjectures.PlaquetteCurves.loopOp_eq_sum_prod_edgeLink_mul_prod`: the entries of
  `B_p^s` as sums of products over the edges and over the vertices.
-/

open CombinatorialMapB FusionTheory

open LatticeConjectures.Modular (siteProduct exists_path_of_siteProduct_ne_zero
  exists_path_of_siteProduct_ne)

namespace LatticeConjectures

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M} {B : T.Braiding}
  {b : {dir : E → D // Γ.IsBranching dir}}

omit [Fintype D] [DecidableEq D] [DecidableEq E] in
/-- The labels that a non-zero passage links: the string, and the segments of the edge. -/
theorem labels_of_passMatrix_ne_zero {s : M} {down above : Bool}
    {j' w' j w : Σ a b c, T.V a b c} (h : passMatrix T B s down above (j', w') (j, w) ≠ 0) :
    j'.1 = s ∧ if down then j'.2.2.1 = w.2.1 ∧ j'.2.1 = w'.2.1 ∧ w'.2.2.1 = j.2.1
      else j'.2.1 = w.2.2.1 ∧ j'.2.2.1 = w'.2.2.1 ∧ w'.2.1 = j.2.2.1 := by
  unfold passMatrix at h
  rw [Matrix.sum_apply] at h
  obtain ⟨U, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.sum_apply] at h
  obtain ⟨X, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.sum_apply] at h
  obtain ⟨W, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.sum_apply] at h
  obtain ⟨X', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.sum_apply] at h
  obtain ⟨ψ, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.sum_apply] at h
  obtain ⟨ψ₀, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.sum_apply] at h
  obtain ⟨ψ', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.sum_apply] at h
  obtain ⟨ψ₀', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  cases down <;> simp only [Bool.false_eq_true, if_false, if_true, Matrix.single_apply] at h ⊢ <;>
  · obtain ⟨⟨e₁, e₂⟩, -⟩ := ite_ne_right_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₂
    exact ⟨rfl, rfl, rfl, rfl⟩

omit [DecidableEq E] in
/-- A junction fits the state at a dart when it carries the string and shows the label of the dart
on the inner segment. -/
theorem fits_dart_iff {s : M} (d : D) (y j : Σ a b c, T.V a b c) :
    T.Fits Γ b s (d, decide (b.1 (Γ.edge d) = d)) (y, j) ↔
      j.1 = s ∧ stateLabel Γ b.1 y d = if b.1 (Γ.edge d) = d then j.2.2.1 else j.2.1 := by
  by_cases hd : b.1 (Γ.edge d) = d <;> simp [Fits, stringLabel, innerLabel, hd, eq_comm]

omit [DecidableEq E] in
/-- The outer segment at a dart as a junction there shows it. -/
theorem outerLabel_dart (d : D) (j : Σ a b c, T.V a b c) :
    T.outerLabel Γ b (d, decide (b.1 (Γ.edge d) = d)) j =
      if b.1 (Γ.edge d) = d then j.2.1 else j.2.2.1 := by
  by_cases hd : b.1 (Γ.edge d) = d <;> simp [outerLabel, hd]

variable (Γ T b) in
/-- The labels `lab` of the darts with the segment outside the junction `j` at the dart `d`. -/
def withEnd (lab : D → M) (d : D) (j : Σ a b c, T.V a b c) : D → M :=
  Function.update lab d (if b.1 (Γ.edge d) = d then j.2.1 else j.2.2.1)

variable (Γ T b) in
/-- The two ends of the edge `e` show the same label, on the edge `e₀` the two labels of the
waiting junction `w`. -/
def EndsAgree (e₀ : E) (w : Σ a b c, T.V a b c) (G : D → M) (e : E) : Prop :=
  if e = e₀ then G (b.1 e) = w.2.1 ∧ G (Γ.flip (b.1 e)) = w.2.2.1
  else G (b.1 e) = G (Γ.flip (b.1 e))

omit [DecidableEq E] in
/-- A change at a dart does not matter on other edges. -/
theorem withEnd_of_edge_ne (lab : D → M) {d d' : D} (j : Σ a b c, T.V a b c)
    (h : Γ.edge d' ≠ Γ.edge d) : withEnd Γ T b lab d j d' = lab d' :=
  Function.update_of_ne (fun e => h (congrArg Γ.edge e)) _ _

/-- **A crossing.** The junction `o` leaves at the other end of the edge of the dart `a` and `j`
enters at `a`; they are equal, on the edge `e₀` exchanged with the waiting one. Then `j` fits at
`a` and the ends of every edge still agree. -/
theorem endsAgree_crossing {s : M} {e₀ : E} {lab : D → M} {a : D} {j o w w' : Σ a b c, T.V a b c}
    (hs : o.1 = s)
    (hlab : lab (Γ.flip a) = if b.1 (Γ.edge a) = a then o.2.1 else o.2.2.1)
    (hrel : if Γ.edge a = e₀ then
        j.1 = s ∧ if b.1 (Γ.edge a) = a then
            j.2.2.1 = w.2.1 ∧ j.2.1 = w'.2.1 ∧ w'.2.2.1 = o.2.1
          else j.2.1 = w.2.2.1 ∧ j.2.2.1 = w'.2.2.1 ∧ w'.2.1 = o.2.2.1
      else j = o ∧ w' = w)
    (h : EndsAgree Γ T b e₀ w (withEnd Γ T b lab (Γ.flip a) o) (Γ.edge a)) :
    (j.1 = s ∧ lab a = if b.1 (Γ.edge a) = a then j.2.2.1 else j.2.1) ∧
      ∀ e, EndsAgree Γ T b e₀ w (withEnd Γ T b lab (Γ.flip a) o) e →
        EndsAgree Γ T b e₀ w' (withEnd Γ T b lab a j) e := by
  have hne : Γ.flip a ≠ a := Γ.flip_ne a
  have key : (j.1 = s ∧ lab a = if b.1 (Γ.edge a) = a then j.2.2.1 else j.2.1) ∧
      EndsAgree Γ T b e₀ w' (withEnd Γ T b lab a j) (Γ.edge a) := by
    unfold EndsAgree withEnd at *
    by_cases ho : b.1 (Γ.edge a) = a
    · simp only [ho, Γ.edge_flip_apply, hne.symm, if_true, if_false, Function.update_self,
        Function.update_of_ne hne, Function.update_of_ne hne.symm] at hlab hrel h ⊢
      by_cases h0 : Γ.edge a = e₀
      · rw [if_pos h0] at hrel h ⊢
        exact ⟨⟨hrel.1, h.1.trans hrel.2.1.symm⟩, hrel.2.2.1, hlab.trans hrel.2.2.2.symm⟩
      · rw [if_neg h0] at hrel h ⊢
        obtain ⟨rfl, rfl⟩ := hrel
        exact ⟨⟨hs, h⟩, hlab.symm⟩
    · have hf : b.1 (Γ.edge a) = Γ.flip a := b.2.dir_edge_eq_flip ho
      rw [hf, Γ.flip_flip] at h ⊢
      simp only [if_neg hne, Γ.edge_flip_apply, hf, if_true, Function.update_self,
        Function.update_of_ne hne, Function.update_of_ne hne.symm] at hlab hrel h ⊢
      by_cases h0 : Γ.edge a = e₀
      · rw [if_pos h0] at hrel h ⊢
        exact ⟨⟨hrel.1, h.2.trans hrel.2.1.symm⟩, hlab.trans hrel.2.2.2.symm, hrel.2.2.1⟩
      · rw [if_neg h0] at hrel h ⊢
        obtain ⟨rfl, rfl⟩ := hrel
        exact ⟨⟨hs, h.symm⟩, hlab⟩
  refine ⟨key.1, fun e he => ?_⟩
  by_cases hea : e = Γ.edge a
  · exact hea ▸ key.2
  · have h1 : Γ.edge (b.1 e) ≠ Γ.edge a := by rwa [b.2.1]
    have h2 : Γ.edge (Γ.flip (b.1 e)) ≠ Γ.edge a := by rwa [Γ.edge_flip_apply, b.2.1]
    unfold EndsAgree at *
    rw [withEnd_of_edge_ne _ _ (by rwa [Γ.edge_flip_apply a]),
      withEnd_of_edge_ne _ _ (by rwa [Γ.edge_flip_apply a])] at he
    rw [withEnd_of_edge_ne _ _ h1, withEnd_of_edge_ne _ _ h2]
    by_cases h0 : e = e₀
    · rw [if_neg fun e' => hea (h0.trans e'.symm)] at hrel
      rw [hrel.2]
      exact he
    · rw [if_neg h0] at he ⊢
      exact he

/-- **The start.** The junction `w` at the dart `a` shows on its inner segment the label that both
ends of the edge of `a` have; outside it the ends of every edge agree. -/
theorem endsAgree_start {lab : D → M} {a : D} {w : Σ a b c, T.V a b c} {old : M}
    (hlab : ∀ d, Γ.edge d = Γ.edge a → lab d = old)
    (hold : old = if b.1 (Γ.edge a) = a then w.2.2.1 else w.2.1) {e : E}
    (he : lab (b.1 e) = lab (Γ.flip (b.1 e))) :
    EndsAgree Γ T b (Γ.edge a) w (withEnd Γ T b lab a w) e := by
  unfold EndsAgree
  by_cases hk : e = Γ.edge a
  · rw [if_pos hk, hk, withEnd]
    by_cases ho : b.1 (Γ.edge a) = a
    · rw [if_pos ho] at hold
      rw [ho, if_pos rfl, Function.update_self, Function.update_of_ne (Γ.flip_ne _),
        hlab _ (Γ.edge_flip_apply _)]
      exact ⟨rfl, hold⟩
    · rw [if_neg ho] at hold
      rw [if_neg ho, b.2.dir_edge_eq_flip ho, Γ.flip_flip, Function.update_self,
        Function.update_of_ne (Γ.flip_ne _), hlab _ (Γ.edge_flip_apply _)]
      exact ⟨hold, rfl⟩
  · rw [if_neg hk, withEnd_of_edge_ne _ _ (by rwa [b.2.1]),
      withEnd_of_edge_ne _ _ (by rwa [Γ.edge_flip_apply, b.2.1])]
    exact he

namespace PlaquetteCurves

variable [DecidableEq V] {P : Type*} (L : PlaquetteCurves Γ P) (T B b)

/-- The matrix of visit number `i` at junctions of which the entering one fits the state. -/
noncomputable def fittedFactor (p : P) (s : M)
    (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c) (i : Fin (L.visitCount p)) :
    Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ :=
  Matrix.of fun y' y =>
    if (dep i).1 = s ∧ stateLabel Γ b.1 y (L.entryPoint p i).1 =
        (if b.1 (Γ.edge (L.entryPoint p i).1) = (L.entryPoint p i).1 then (dep i).2.2.1
          else (dep i).2.1) then
      L.visitFactor T B b p s dep arr i y' y
    else 0

variable {L T B b}

omit [DecidableEq V] [DecidableEq E] in
/-- A fitted factor is the factor of its visit or zero. -/
theorem fittedFactor_eq_zero_or (p : P) (s : M)
    (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c) (i : Fin (L.visitCount p))
    (y' y : Σ a b c, T.V a b c) :
    L.fittedFactor T B b p s dep arr i y' y = 0 ∨
      L.fittedFactor T B b p s dep arr i y' y = L.visitFactor T B b p s dep arr i y' y := by
  by_cases h : (dep i).1 = s ∧ stateLabel Γ b.1 y (L.entryPoint p i).1 =
      (if b.1 (Γ.edge (L.entryPoint p i).1) = (L.entryPoint p i).1 then (dep i).2.2.1
        else (dep i).2.1)
  · exact Or.inr (if_pos h)
  · exact Or.inl (if_neg h)

omit [DecidableEq V] [DecidableEq E] in
/-- A non-zero fitted factor fits and is the factor of its visit. -/
theorem of_fittedFactor_ne_zero {p : P} {s : M}
    {dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c} {i : Fin (L.visitCount p)}
    {y' y : Σ a b c, T.V a b c} (h : L.fittedFactor T B b p s dep arr i y' y ≠ 0) :
    T.Fits Γ b s ((L.entryPoint p i).1,
        decide (b.1 (Γ.edge (L.entryPoint p i).1) = (L.entryPoint p i).1)) (y, dep i) ∧
      L.visitFactor T B b p s dep arr i y' y ≠ 0 := by
  rw [fittedFactor, Matrix.of_apply] at h
  obtain ⟨hc, h⟩ := ite_ne_right_iff.1 h
  exact ⟨(fits_dart_iff _ _ _).2 hc, h⟩

/-- A start of a curve with non-zero weight carries the string beside the old label. -/
theorem label_of_endWeight_ne_zero {s old new : M} {out : Bool} {ψ ψ' : Σ a b c, T.V a b c}
    (h : endWeight T s old new out ψ ψ' ≠ 0) :
    ψ.1 = s ∧ old = if out then ψ.2.2.1 else ψ.2.1 := by
  unfold endWeight at h
  cases out <;> simp only [Bool.false_eq_true, if_false, if_true] at h ⊢ <;>
    exact ⟨(ite_ne_right_iff.1 h).1.1, (ite_ne_right_iff.1 h).1.2.2.1.symm⟩

variable (hΓ : Γ.IsTrivalent)
include hΓ

/-- **The invariant of the visits.** Along a history of the states with non-zero visits, at
junctions with a non-zero weight, that starts from labels of the edges, there is a history of the
waiting junction, ending as the last exit, such that the junction of each entry fits and the ends
of each edge of the curve agree outside it. -/
theorem exists_endsAgree_of_linkWeight_ne_zero {p : P} {s new : M}
    {dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c} (lab : E → M)
    (hlink : L.linkWeight T B b p s (lab (Γ.edge (L.start p).1)) new dep arr ≠ 0)
    (Y : Fin (L.visitCount p + 1) → V → Σ a b c, T.V a b c)
    (hY : ∀ (i : Fin (L.visitCount p)) v, (Γ.vert (L.entryPoint p i).1 = v →
        L.visitFactor T B b p s dep arr i (Y i.succ v) (Y i.castSucc v) ≠ 0) ∧
      (Γ.vert (L.entryPoint p i).1 ≠ v → Y i.succ v = Y i.castSucc v))
    (hinit : ∀ (i : Fin (L.visitCount p)) (d : D), Γ.edge d = Γ.edge (L.entryPoint p i).1 →
      stateLabel Γ b.1 (Y 0 (Γ.vert d)) d = lab (Γ.edge d)) :
    ∃ w : Fin (L.visitCount p + 1) → Σ a b c, T.V a b c,
      w (Fin.last _) = arr (L.lastVisit p) ∧ ∀ i : Fin (L.visitCount p),
        ((dep i).1 = s ∧ stateLabel Γ b.1 (Y i.castSucc (Γ.vert (L.entryPoint p i).1))
            (L.entryPoint p i).1 =
          if b.1 (Γ.edge (L.entryPoint p i).1) = (L.entryPoint p i).1 then (dep i).2.2.1
            else (dep i).2.1) ∧
        ∀ k : Fin (L.visitCount p), EndsAgree Γ T b (Γ.edge (L.start p).1) (w i.succ)
          (withEnd Γ T b (fun d => stateLabel Γ b.1 (Y i.castSucc (Γ.vert d)) d)
            (L.entryPoint p i).1 (dep i)) (Γ.edge (L.entryPoint p k).1) := by
  unfold linkWeight at hlink
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hlink
  obtain ⟨hclose, hw⟩ := ite_ne_right_iff.1 hw
  have hpass := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hw)
  have hend := left_ne_zero_of_mul hw
  have he0 : Γ.edge (L.start p).1 = Γ.edge (L.entryPoint p (L.firstVisit p)).1 := rfl
  -- the labels at time `t`, and those with the entering junction taken outside
  let St : Fin (L.visitCount p + 1) → D → M := fun t d =>
    stateLabel Γ b.1 (Y t (Γ.vert d)) d
  suffices H : ∀ (n : ℕ) (hn : n < L.visitCount p),
      ((dep ⟨n, hn⟩).1 = s ∧ St (Fin.castSucc ⟨n, hn⟩) (L.entryPoint p n).1 =
        if b.1 (Γ.edge (L.entryPoint p n).1) = (L.entryPoint p n).1 then (dep ⟨n, hn⟩).2.2.1
          else (dep ⟨n, hn⟩).2.1) ∧
      ∀ k : Fin (L.visitCount p), EndsAgree Γ T b (Γ.edge (L.start p).1) (w (Fin.succ ⟨n, hn⟩))
        (withEnd Γ T b (St (Fin.castSucc ⟨n, hn⟩)) (L.entryPoint p n).1 (dep ⟨n, hn⟩))
        (Γ.edge (L.entryPoint p k).1) from ⟨w, by
      have e : Fin.last (L.visitCount p) = (L.lastVisit p).succ :=
        Fin.ext (by have := L.visitCount_pos p; simp [lastVisit]; omega)
      rw [← hclose, e, Fin.cons_succ], fun i => H i i.isLt⟩
  intro n
  induction n with
  | zero =>
    intro hn
    have h0 := hpass ⟨0, hn⟩ (Finset.mem_univ _)
    rw [passFactor, if_neg fun h => h.1 rfl, Matrix.one_apply] at h0
    obtain ⟨hdep, hw1⟩ := Prod.mk.inj (ite_ne_right_iff.1 h0).1
    have hc : (Fin.castSucc ⟨0, hn⟩ : Fin (L.visitCount p + 1)) = 0 := rfl
    rw [hc, Fin.cons_zero] at hdep
    rw [hc] at hw1
    rw [hdep, hw1, hc, L.entryPoint_zero]
    have hl : ∀ d, Γ.edge d = Γ.edge (L.start p).1 → St 0 d = lab (Γ.edge (L.start p).1) :=
      fun d hd => (hinit (L.firstVisit p) d hd).trans (congrArg lab hd)
    have hold := label_of_endWeight_ne_zero hend
    simp only [decide_eq_true_eq] at hold
    exact ⟨⟨hold.1, (hl _ rfl).trans hold.2⟩, fun k => endsAgree_start hl hold.2
      ((hinit k _ (b.2.1 _)).trans (((congrArg lab (Γ.edge_flip_apply _)).symm).trans
        (hinit k _ ((Γ.edge_flip_apply _).trans (b.2.1 _))).symm))⟩
  | succ n ih =>
    intro hn
    have hn' : n < L.visitCount p := Nat.lt_of_succ_lt hn
    obtain ⟨hfit, hG⟩ := ih hn'
    have hside := L.entryPoint_side p n
    have hz : (L.exitPoint (L.entryPoint p n)).1 = Γ.flip (L.entryPoint p (n + 1)).1 := by
      rw [L.entryPoint_succ, L.nextEntry_dart hside, Γ.flip_flip]
    have hcast : Fin.succ ⟨n, hn'⟩ = (Fin.castSucc ⟨n + 1, hn⟩ : Fin (L.visitCount p + 1)) := rfl
    have hvis := (hY ⟨n, hn'⟩ (Γ.vert (L.entryPoint p n).1)).1 rfl
    rw [visitFactor, Matrix.of_apply, hcast] at hvis
    obtain ⟨hiff, -, hframe⟩ := fits_of_visitMatrix_ne_zero hΓ hside hvis
    have hQ := (fits_dart_iff _ _ _).1 (hiff.1 ((fits_dart_iff _ _ _).2 hfit))
    -- the labels outside the end are kept by the visit
    have hkeep : withEnd Γ T b (St (Fin.castSucc ⟨n + 1, hn⟩)) (L.exitPoint (L.entryPoint p n)).1
          (arr ⟨n, hn'⟩) =
        withEnd Γ T b (St (Fin.castSucc ⟨n, hn'⟩)) (L.entryPoint p n).1 (dep ⟨n, hn'⟩) := by
      funext d
      by_cases hd : Γ.vert d = Γ.vert (L.entryPoint p n).1
      · have h := hframe d hd
        simp only [frameLabel, outerLabel_dart] at h
        simp only [withEnd, Function.update_apply, St, hd]
        exact h
      · have h1 : d ≠ (L.exitPoint (L.entryPoint p n)).1 := fun e =>
          hd (e ▸ L.vert_exitPoint hside)
        have h2 : d ≠ (L.entryPoint p n).1 := fun e => hd (e ▸ rfl)
        simp only [withEnd, Function.update_of_ne h1, Function.update_of_ne h2, St, ← hcast]
        rw [(hY ⟨n, hn'⟩ (Γ.vert d)).2 fun e => hd e.symm]
    simp only [← hkeep] at hG
    rw [hz, hcast] at hG
    have hlabz : St (Fin.castSucc ⟨n + 1, hn⟩) (Γ.flip (L.entryPoint p (n + 1)).1) =
        if b.1 (Γ.edge (L.entryPoint p (n + 1)).1) = (L.entryPoint p (n + 1)).1 then
          (arr ⟨n, hn'⟩).2.1 else (arr ⟨n, hn'⟩).2.2.1 := by
      simp only [St]
      rw [← hz, L.vert_exitPoint hside, hQ.2, hz, Γ.edge_flip_apply]
      by_cases ho : b.1 (Γ.edge (L.entryPoint p (n + 1)).1) = (L.entryPoint p (n + 1)).1
      · rw [if_pos ho, if_neg (by rw [ho]; exact (Γ.flip_ne _).symm)]
      · rw [if_neg ho, if_pos (b.2.dir_edge_eq_flip ho)]
    have hstep := hpass ⟨n + 1, hn⟩ (Finset.mem_univ _)
    rw [← hcast, Fin.cons_succ, hcast] at hstep
    have hstart : L.entryPoint p (n + 1) ≠ L.start p := fun e =>
      Nat.succ_ne_zero n ((L.entryPoint_eq_start_iff p hn).1 e)
    have hrel : if Γ.edge (L.entryPoint p (n + 1)).1 = Γ.edge (L.start p).1 then
          (dep ⟨n + 1, hn⟩).1 = s ∧
          if b.1 (Γ.edge (L.entryPoint p (n + 1)).1) = (L.entryPoint p (n + 1)).1 then
            (dep ⟨n + 1, hn⟩).2.2.1 = (w (Fin.castSucc ⟨n + 1, hn⟩)).2.1 ∧
              (dep ⟨n + 1, hn⟩).2.1 = (w (Fin.succ ⟨n + 1, hn⟩)).2.1 ∧
              (w (Fin.succ ⟨n + 1, hn⟩)).2.2.1 = (arr ⟨n, hn'⟩).2.1
          else (dep ⟨n + 1, hn⟩).2.1 = (w (Fin.castSucc ⟨n + 1, hn⟩)).2.2.1 ∧
              (dep ⟨n + 1, hn⟩).2.2.1 = (w (Fin.succ ⟨n + 1, hn⟩)).2.2.1 ∧
              (w (Fin.succ ⟨n + 1, hn⟩)).2.1 = (arr ⟨n, hn'⟩).2.2.1
        else dep ⟨n + 1, hn⟩ = arr ⟨n, hn'⟩ ∧
          w (Fin.succ ⟨n + 1, hn⟩) = w (Fin.castSucc ⟨n + 1, hn⟩) := by
      by_cases h0 : Γ.edge (L.entryPoint p (n + 1)).1 = Γ.edge (L.start p).1
      · rw [if_pos h0]
        rw [passFactor, if_pos ⟨hstart, h0⟩] at hstep
        simpa only [decide_eq_true_eq] using labels_of_passMatrix_ne_zero hstep
      · rw [if_neg h0]
        rw [passFactor, if_neg fun h => h0 h.2, Matrix.one_apply] at hstep
        exact Prod.mk.inj (ite_ne_right_iff.1 hstep).1
    obtain ⟨h1, h2⟩ := endsAgree_crossing hQ.1 hlabz hrel (hG ⟨n + 1, hn⟩)
    exact ⟨h1, fun k => h2 _ (hG k)⟩

/-- **Every visit fits.** Along a history of the states with non-zero visits, at junctions with a
non-zero weight, that starts from labels of the edges, the junction of each entry fits. -/
theorem fits_entry_of_linkWeight_ne_zero {p : P} {s new : M}
    {dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c} (lab : E → M)
    (hlink : L.linkWeight T B b p s (lab (Γ.edge (L.start p).1)) new dep arr ≠ 0)
    (Y : Fin (L.visitCount p + 1) → V → Σ a b c, T.V a b c)
    (hY : ∀ (i : Fin (L.visitCount p)) v, (Γ.vert (L.entryPoint p i).1 = v →
        L.visitFactor T B b p s dep arr i (Y i.succ v) (Y i.castSucc v) ≠ 0) ∧
      (Γ.vert (L.entryPoint p i).1 ≠ v → Y i.succ v = Y i.castSucc v))
    (hinit : ∀ (i : Fin (L.visitCount p)) (d : D), Γ.edge d = Γ.edge (L.entryPoint p i).1 →
      stateLabel Γ b.1 (Y 0 (Γ.vert d)) d = lab (Γ.edge d))
    (i : Fin (L.visitCount p)) :
    T.Fits Γ b s ((L.entryPoint p i).1,
        decide (b.1 (Γ.edge (L.entryPoint p i).1) = (L.entryPoint p i).1))
      (Y i.castSucc (Γ.vert (L.entryPoint p i).1), dep i) := by
  obtain ⟨w, -, H⟩ := exists_endsAgree_of_linkWeight_ne_zero hΓ lab hlink Y hY hinit
  exact (fits_dart_iff _ _ _).2 (H i).1

variable [Fintype V]

omit [Fintype V] [DecidableEq E] hΓ in
/-- A non-zero factor of fitted visits has a path of fitting visits between states of the two
local configurations. -/
theorem exists_path_of_fitted_ne_zero {p : P} {s : M}
    {dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c} {v : V} {ℓ' ℓ : T.LocalConfig Γ v}
    (hv : v ∈ L.plaquetteVertices p)
    (h : L.siteTensor T b p (L.fittedFactor T B b p s dep arr) v ℓ' ℓ ≠ 0) :
    ∃ Y : Fin (L.visitCount p + 1) → Σ a b c, T.V a b c, stateConfig Γ b.1 v (Y 0) = ℓ ∧
      stateConfig Γ b.1 v (Y (Fin.last _)) = ℓ' ∧
      ∀ i : Fin (L.visitCount p), (Γ.vert (L.entryPoint p i).1 = v →
          L.fittedFactor T B b p s dep arr i (Y i.succ) (Y i.castSucc) ≠ 0) ∧
        (Γ.vert (L.entryPoint p i).1 ≠ v → Y i.succ = Y i.castSucc) := by
  rw [siteTensor, if_pos hv] at h
  obtain ⟨y', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨y, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hc, h⟩ := ite_ne_right_iff.1 h
  obtain ⟨Y, h0, h1, h2⟩ := exists_path_of_siteProduct_ne_zero _ _ v h
  exact ⟨Y, h0 ▸ hc.2, h1 ▸ hc.1, h2⟩

/-- At junctions with a non-zero weight the visits may be restricted to fitting junctions. -/
theorem prod_loopTensor_eq_prod_fitted {p : P} {s : M}
    {dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c} (c' c : (x : E ⊕ V) → T.SiteBasis Γ x)
    (hlink : L.linkWeight T B b p s (T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1)))
      (T.dartLabel Γ c' (b.1 (Γ.edge (L.start p).1))) dep arr ≠ 0) :
    (∏ v, L.loopTensor T B b p s dep arr v (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v)) =
      ∏ v, L.siteTensor T b p (L.fittedFactor T B b p s dep arr) v (localConfig Γ b.1 c' v)
        (localConfig Γ b.1 c v) := by
  by_contra hne
  obtain ⟨v₀, hv₀⟩ := not_forall.1 fun hall => hne (Finset.prod_congr rfl fun v _ => hall v)
  have hW : v₀ ∈ L.plaquetteVertices p := by
    by_contra h
    exact hv₀ (by rw [loopTensor, siteTensor, if_neg h, siteTensor, if_neg h])
  -- a path of non-zero visits at every vertex
  have hpath : ∀ v ∈ L.plaquetteVertices p, ∃ Y : Fin (L.visitCount p + 1) → Σ a b c, T.V a b c,
      stateConfig Γ b.1 v (Y 0) = localConfig Γ b.1 c v ∧
      ∀ i : Fin (L.visitCount p), (Γ.vert (L.entryPoint p i).1 = v →
          L.visitFactor T B b p s dep arr i (Y i.succ) (Y i.castSucc) ≠ 0) ∧
        (Γ.vert (L.entryPoint p i).1 ≠ v → Y i.succ = Y i.castSucc) := by
    intro v hv
    by_cases hl : L.loopTensor T B b p s dep arr v (localConfig Γ b.1 c' v)
        (localConfig Γ b.1 c v) = 0
    · have hf : L.siteTensor T b p (L.fittedFactor T B b p s dep arr) v (localConfig Γ b.1 c' v)
          (localConfig Γ b.1 c v) ≠ 0 := fun hf => hne <| by
        rw [Finset.prod_eq_zero (Finset.mem_univ v) hl, Finset.prod_eq_zero (Finset.mem_univ v) hf]
      obtain ⟨Y, h0, -, h2⟩ := exists_path_of_fitted_ne_zero hv hf
      exact ⟨Y, h0, fun i => ⟨fun e => (of_fittedFactor_ne_zero ((h2 i).1 e)).2, (h2 i).2⟩⟩
    · rw [loopTensor, siteTensor, if_pos hv] at hl
      obtain ⟨y', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
      obtain ⟨y, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨hc, h⟩ := ite_ne_right_iff.1 h
      obtain ⟨Y, h0, -, h2⟩ := exists_path_of_siteProduct_ne_zero _ _ v h
      exact ⟨Y, h0 ▸ hc.2, h2⟩
  rw [loopTensor, siteTensor, if_pos hW, siteTensor, if_pos hW] at hv₀
  obtain ⟨y', h⟩ := not_forall.1 fun hall => hv₀ (Finset.sum_congr rfl fun y' _ => hall y')
  obtain ⟨y, h⟩ := not_forall.1 fun hall => h (Finset.sum_congr rfl fun y _ => hall y)
  split_ifs at h with hc
  · obtain ⟨Y₀, h0, -, h2, i₀, hi₀, hbad⟩ := exists_path_of_siteProduct_ne _ _ _
      (fittedFactor_eq_zero_or p s dep arr) v₀ h
    choose Yv hYv0 hYv using hpath
    let Y : Fin (L.visitCount p + 1) → V → Σ a b c, T.V a b c := fun t v =>
      if v = v₀ then Y₀ t else if hv : v ∈ L.plaquetteVertices p then Yv v hv t else Y₀ 0
    have hY : ∀ (i : Fin (L.visitCount p)) v, (Γ.vert (L.entryPoint p i).1 = v →
          L.visitFactor T B b p s dep arr i (Y i.succ v) (Y i.castSucc v) ≠ 0) ∧
        (Γ.vert (L.entryPoint p i).1 ≠ v → Y i.succ v = Y i.castSucc v) := by
      intro i v
      by_cases hv : v = v₀
      · subst hv
        simpa [Y] using h2 i
      · by_cases hvW : v ∈ L.plaquetteVertices p
        · simpa [Y, hv, hvW] using hYv v hvW i
        · exact ⟨fun e => absurd (e ▸ vert_entryPoint_mem p i) hvW,
            fun _ => by simp [Y, hv, hvW]⟩
    refine hbad (if_pos ?_)
    have hfit := fits_entry_of_linkWeight_ne_zero hΓ (fun e => T.dartLabel Γ c (b.1 e))
      hlink Y hY (fun i d hd => ?_) i₀
    · simpa [Y, hi₀] using (fits_dart_iff _ _ _).1 hfit
    · have hvW : Γ.vert d ∈ L.plaquetteVertices p := vert_mem_of_edge_mem
        (L.entryPoint_mem_loop p i) (L.entryPoint_side p i) hd.symm
      have key : stateConfig Γ b.1 (Γ.vert d) (Y 0 (Γ.vert d)) =
          localConfig Γ b.1 c (Γ.vert d) := by
        by_cases hv : Γ.vert d = v₀
        · simp only [Y, if_pos hv, h0]
          exact hv ▸ hc.2
        · simpa [Y, hv, hvW] using hYv0 _ hvW
      exact congrFun (congrArg Prod.fst key) ⟨d, rfl⟩
  · exact h rfl

omit [DecidableEq E] in
/-- At fitting junctions the cut shows the labels of the configurations. -/
theorem cutLabels_of_prod_fitted_ne_zero {p : P} {s : M}
    {dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c} (c' c : (x : E ⊕ V) → T.SiteBasis Γ x)
    (h : (∏ v, L.siteTensor T b p (L.fittedFactor T B b p s dep arr) v (localConfig Γ b.1 c' v)
      (localConfig Γ b.1 c v)) ≠ 0) :
    T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1)) = L.cutOld T b p (dep (L.firstVisit p)) ∧
      T.dartLabel Γ c' (b.1 (Γ.edge (L.start p).1)) = L.cutNew T b p (arr (L.lastVisit p)) := by
  constructor
  · obtain ⟨Y, h0, -, h2⟩ := exists_path_of_fitted_ne_zero
      (vert_entryPoint_mem p (L.firstVisit p)) (Finset.prod_ne_zero_iff.1 h _ (Finset.mem_univ _))
    obtain ⟨hfit, -⟩ := of_fittedFactor_ne_zero ((h2 (L.firstVisit p)).1 rfl)
    exact (congrFun (congrArg Prod.fst h0) ⟨(L.start p).1, rfl⟩).symm.trans
      ((fits_dart_iff _ _ _).1 hfit).2
  · obtain ⟨Y, -, h1, h2⟩ := exists_path_of_fitted_ne_zero
      (vert_entryPoint_mem p (L.lastVisit p)) (Finset.prod_ne_zero_iff.1 h _ (Finset.mem_univ _))
    obtain ⟨hfit, hne⟩ := of_fittedFactor_ne_zero ((h2 (L.lastVisit p)).1 rfl)
    rw [visitFactor, Matrix.of_apply] at hne
    have hside := L.entryPoint_side p (L.lastVisit p)
    have hQ := ((fits_dart_iff _ _ _).1 ((fits_of_visitMatrix_ne_zero hΓ hside hne).1.1 hfit)).2
    have hlast : (L.lastVisit p).succ = Fin.last (L.visitCount p) :=
      Fin.ext (by have := L.visitCount_pos p; simp [lastVisit]; omega)
    have hnext : L.nextEntry (L.entryPoint p (L.lastVisit p)) = L.start p := by
      rw [← L.entryPoint_succ, show ((L.lastVisit p : ℕ) + 1) = L.visitCount p from
        Nat.sub_add_cancel (L.visitCount_pos p), L.entryPoint_visitCount]
    have hz : (L.exitPoint (L.entryPoint p (L.lastVisit p))).1 = Γ.flip (L.start p).1 := by
      rw [← hnext, L.nextEntry_dart hside, Γ.flip_flip]
    have hl := congrFun (congrArg Prod.fst h1)
      ⟨(L.exitPoint (L.entryPoint p (L.lastVisit p))).1, L.vert_exitPoint hside⟩
    rw [hlast] at hQ
    have hgoal := hl.symm.trans hQ
    change T.dartLabel Γ c' (b.1 (Γ.edge (L.exitPoint (L.entryPoint p (L.lastVisit p))).1)) = _
      at hgoal
    rw [hz, Γ.edge_flip_apply] at hgoal
    rw [cutNew, hgoal]
    by_cases ho : b.1 (Γ.edge (L.start p).1) = (L.start p).1
    · rw [if_pos ho, if_neg]
      rw [ho]
      exact (Γ.flip_ne _).symm
    · rw [if_neg ho, if_pos (b.2.dir_edge_eq_flip ho)]

/-- **The entries of `B_p^s`, edge by edge and vertex by vertex.** They are sums over the
junctions of the visits of the product of the weights of the edges, which no longer depend on the
configurations, and of the factors of fitted visits at the vertices. -/
theorem loopOp_eq_sum_prod_edgeLink_mul_prod (p : P) (s : M) [Fintype E] :
    L.loopOp T B b p s = Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun c' c =>
      ∑ dep, ∑ arr, (∏ e, L.edgeLink T B b p s dep arr e) *
        ∏ v, L.siteTensor T b p (L.fittedFactor T B b p s dep arr) v (localConfig Γ b.1 c' v)
          (localConfig Γ b.1 c v)) := by
  rw [loopOp_eq_sum_linkWeight_mul_prod hΓ]
  congr 2
  funext c' c
  refine Finset.sum_congr rfl fun dep _ => Finset.sum_congr rfl fun arr _ => ?_
  obtain ⟨f, hf⟩ : ∃ f, f = ∏ v, L.siteTensor T b p (L.fittedFactor T B b p s dep arr) v
      (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v) := ⟨_, rfl⟩
  rw [← hf]
  by_cases hl : L.linkWeight T B b p s (T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1)))
      (T.dartLabel Γ c' (b.1 (Γ.edge (L.start p).1))) dep arr = 0
  · rw [hl, zero_mul]
    by_cases h0 : f = 0
    · rw [h0, mul_zero]
    · rw [linkWeight_eq_prod_edgeLink,
        if_pos (cutLabels_of_prod_fitted_ne_zero hΓ c' c (hf ▸ h0))] at hl
      rw [hl, zero_mul]
  · rw [prod_loopTensor_eq_prod_fitted hΓ c' c hl, ← hf]
    rw [linkWeight_eq_prod_edgeLink] at hl ⊢
    split_ifs at hl ⊢ with hcut
    · rfl
    · exact absurd rfl hl

end PlaquetteCurves

end LatticeConjectures
