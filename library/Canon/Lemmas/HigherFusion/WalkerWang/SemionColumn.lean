/-
Columns of semion plaquette terms from the walk of the string.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.Semions
import Canon.Lemmas.HigherFusion.WalkerWang.Plaquette.Projection

/-!
# Columns of semion plaquette terms

In the example lattice the patch of a plaquette is computed from integers. If the semion string
takes the labels of a closed labelling round this patch with the phase `iⁿ`, the plaquette term
takes the configuration of the labelling to half of itself and half of `i⁻ⁿ` times that of the
labelling flipped along the plaquette.

## Main definitions

* `HigherFusion.WalkerWang.flipAlong`: a labelling flipped along the boundary of a plaquette.
* `HigherFusion.WalkerWang.IsSemionWalk`: what is checked by evaluation.

## Main results

* `HigherFusion.WalkerWang.plaquetteTerm_semion_column`: the column.
-/

namespace HigherFusion.WalkerWang

open CombinatorialMapB LatticeConjectures LatticeConjectures.SignModel FusionTheory Quantum.Lattice

set_option synthInstance.maxSize 2000

/-- An integer visit that stands for no visit. -/
def noVisit : IntVisit :=
  (⟨(0, 0, 0), ⟨0, by decide⟩⟩, Sum.inr true, Sum.inr true, fun _ => 0)

/-- The leg at an integer visit of the example. -/
def exampleLeg (v : IntVisit) : End :=
  (([Sum.inl (0, true), Sum.inl (0, false), Sum.inl (1, true), Sum.inl (1, false),
      Sum.inl (2, true), Sum.inl (2, false), Sum.inr true, Sum.inr false] : List End).filter
    fun e => decide (e ∈ intEnds ![1, 2, 3] (decide (v.1.1.2.2 = 0)) v.1.2) &&
      decide (e ≠ v.2.1) && decide (e ≠ v.2.2.1)).headD (Sum.inr true)

/-- The line of the table at an integer visit of the example. -/
def exampleLine (v : IntVisit) : LoopLine :=
  let u := intEndVec ![1, 2, 3] v.2.1
  let w := intEndVec ![1, 2, 3] v.2.2.1
  let l := intEndVec ![1, 2, 3] (exampleLeg v)
  (exampleLeg v, intCounterclockwise 1 1 u w l, intRoute 1 1 u w l v.2.2.2)

/-- The three parts of a line. -/
theorem exampleLine_eq (v : IntVisit) : exampleLine v = (exampleLeg v,
    intCounterclockwise 1 1 (intEndVec ![1, 2, 3] v.2.1) (intEndVec ![1, 2, 3] v.2.2.1)
      (intEndVec ![1, 2, 3] (exampleLeg v)),
    intRoute 1 1 (intEndVec ![1, 2, 3] v.2.1) (intEndVec ![1, 2, 3] v.2.2.1)
      (intEndVec ![1, 2, 3] (exampleLeg v)) v.2.2.2) := by
  simp only [exampleLine]

/-- A visit of a plaquette of the example. -/
def exampleVisit (P : Plaquette) {k : ℕ} (i : Fin k) : IntVisit :=
  (intVisits ![1, 2, 3] P).getD i noVisit

variable (P : Plaquette) (k : ℕ)

/-- The cyclic order at a visit. -/
def exampleOri (i : Fin k) : Bool := (exampleLine (exampleVisit P i)).2.1

/-- What the loop passes under at a visit. -/
def exampleRoute (i : Fin k) : Option (Fin 3 × Bool) := (exampleLine (exampleVisit P i)).2.2

/-- Whether the edge after a visit runs along the loop. -/
def exampleFwd (i : Fin k) : Bool :=
  decide (0 < intWeight ![1, 2, 3] (exampleVisit P i).2.2.1)

/-- Whether the leg at a visit leaves. -/
def exampleOut (i : Fin k) : Bool :=
  decide (0 < intWeight ![1, 2, 3] (exampleLeg (exampleVisit P i)))

/-- The edge after a visit. -/
def exampleCycleEdge (i : Fin k) : Edge :=
  endEdge (exampleVisit P i).1 (exampleVisit P i).2.2.1

/-- The edge of the leg at a visit. -/
def exampleLegEdge (i : Fin k) : Edge :=
  endEdge (exampleVisit P i).1 (exampleLeg (exampleVisit P i))

/-- The labels on the patch of a labelling of the lattice. -/
def exampleLabels (lab : Edge → ℤˣ) : Patch.Edge k → ℤˣ
  | Sum.inl (false, i) => lab (exampleCycleEdge P k i)
  | Sum.inl (true, _) => 1
  | Sum.inr i => lab (exampleLegEdge P k i)

/-- A labelling flipped along the boundary of a plaquette of the example. -/
def flipAlong (P : Plaquette) (lab : Edge → ℤˣ) (e : Edge) : ℤˣ :=
  if (intVisits ![1, 2, 3] P).any fun v => decide (endEdge v.1 v.2.2.1 = e) then -lab e else lab e

/-- A labelling is closed round a plaquette of the example, in the form that admissibility asks. -/
def IsClosedRound (lab : Edge → ℤˣ) : Prop :=
  ∀ i : Fin k,
    let x := (exampleVisit P i).1
    let t := orderedEnds (decide (x.1.2.2 = 0)) x.2
    lab (endEdge x t.2.1) * lab (endEdge x t.2.2) = lab (endEdge x t.1)

instance instDecidableIsClosedRound (lab : Edge → ℤˣ) : Decidable (IsClosedRound P k lab) := by
  unfold IsClosedRound
  infer_instance

variable [NeZero k]

/-- The root of a vertex of a patch. -/
def patchRoot {k : ℕ} [NeZero k] (ori : Fin k → Bool) (dir : Patch.Edge k → Patch.Dart k)
    (v : Bool × Fin k) : Patch.Dart k :=
  (v.1, v.2, ((List.finRange 3).find? fun j =>
    decide ((Patch.prism ori).IsRoot dir (v.1, v.2, j))).getD 0)

/-- The steps of the string along a loop of `n` points. -/
def patchSteps {k : ℕ} [NeZero k] {ori : Fin k → Bool} (route : Fin k → Option (Fin 3 × Bool))
    (b : {dir : Patch.Edge k → Patch.Dart k // (Patch.prism ori).IsBranching dir}) (n : ℕ) :
    List (LoopStep (Patch.Dart k)) :=
  let L := Patch.loopCurves ori route
  (List.iterate L.next (L.start ()) n).flatMap fun x =>
    (if x ≠ L.start () ∧ x.2.1 = false ∧
        (Patch.prism ori).edge x.1 = (Patch.prism ori).edge (L.start ()).1 then
      [Sum.inr (Sum.inr (decide (b.1 ((Patch.prism ori).edge x.1) = x.1),
        L.isHigher b (L.start ()) x))]
    else []) ++ L.chordSteps b x (L.chord x)

/-- The loop has `n` points, and the semion string takes the labels `l` of the patch to themselves
for the trivial charge and to `l'` with the phase `iᵖ` for the semion. -/
def IsSemionWalk {k : ℕ} [NeZero k] (ori : Fin k → Bool) (route : Fin k → Option (Fin 3 × Bool))
    (b : {dir : Patch.Edge k → Patch.Dart k // (Patch.prism ori).IsBranching dir}) (n : ℕ)
    (p : ZMod 4) (l l' : Patch.Edge k → ℤˣ) : Prop :=
  let L := Patch.loopCurves ori route
  let pts := List.iterate L.next (L.start ()) n
  let rt := patchRoot ori b.1
  n ≠ 0 ∧ L.next^[n] (L.start ()) = L.start () ∧
    (∀ j : Fin n, (j : ℕ) ≠ 0 → L.next^[j] (L.start ()) ≠ L.start ()) ∧
    (∀ v, (Patch.prism ori).vert (rt v) = v ∧ (Patch.prism ori).IsRoot b.1 (rt v) ∧
      ∀ r, (Patch.prism ori).vert r = v → (Patch.prism ori).IsRoot b.1 r → r = rt v) ∧
    (∀ v : Bool × Fin k, v ∈ pts.map (fun x => (Patch.prism ori).vert x.1) ↔ v.1 = false) ∧
    (∀ a ∈ patchSteps route b n,
      (match a with | Sum.inl (Sum.inl d) => d.1 | _ => false) = false) ∧
    (∀ i : Fin k, ∃ x ∈ pts, x.2.1 = false ∧ (Patch.prism ori).edge x.1 = Sum.inl (false, i)) ∧
    (∀ i : Fin k, Balanced b l (rt (false, i)) ∧ Balanced b l' (rt (false, i))) ∧
    (∀ e, (∀ i, e ≠ Sum.inl (false, i)) → l' e = l e) ∧
    ∀ c : Bool, let s : ℤˣ := if c then -1 else 1
      let m := if c then l' else l
      let out := decide (b.1 ((Patch.prism ori).edge (L.start ()).1) = (L.start ()).1)
      let e₀ := (Patch.prism ori).edge (b.1 ((Patch.prism ori).edge (L.start ()).1))
      let j₀ := firstJunction s (l e₀) out
      let j := firstJunction s (m e₀) (!out)
      walkFun b true s (patchSteps route b n) (stateAt b rt l, j₀, j₀) =
        some ((fun v => if v.1 then stateAt b rt l v else stateAt b rt m v, j, j),
          if c then p else 0)

instance instDecidableIsSemionWalk {k : ℕ} [NeZero k] (ori : Fin k → Bool)
    (route : Fin k → Option (Fin 3 × Bool))
    (b : {dir : Patch.Edge k → Patch.Dart k // (Patch.prism ori).IsBranching dir}) (n : ℕ)
    (p : ZMod 4) (l l' : Patch.Edge k → ℤˣ) : Decidable (IsSemionWalk ori route b n p l l') := by
  unfold IsSemionWalk
  infer_instance

/-- A checked walk gives the column of the plaquette operator of the patch. -/
theorem plaquetteOp_of_walk {k : ℕ} [NeZero k] {ori : Fin k → Bool}
    {route : Fin k → Option (Fin 3 × Bool)}
    {b : {dir : Patch.Edge k → Patch.Dart k // (Patch.prism ori).IsBranching dir}} {n : ℕ}
    {p : ZMod 4} {l l' : Patch.Edge k → ℤˣ} (h : IsSemionWalk ori route b n p l l') :
    (Patch.loopCurves ori route).plaquetteOp (signTheory true) (signBraiding true) b ()
        (EuclideanSpace.single (signConfig true l) 1) =
      (2⁻¹ : ℂ) • (EuclideanSpace.single (signConfig true l) 1 +
        iPow p • EuclideanSpace.single (signConfig true l') 1) := by
  obtain ⟨hn, hper, hmin, hrt, hvert, hon, hcyc, hbal, hoff, hwalk⟩ := h
  have hloop := (Patch.loopCurves ori route).loop_eq_iterate () n hn hper
    fun j hj hj0 => hmin ⟨j, hj⟩ hj0
  have hV : ∀ v, v ∈ (Patch.loopCurves ori route).plaquetteVertices () ↔ v.1 = false := fun v => by
    rw [PlaquetteCurves.plaquetteVertices, List.mem_toFinset, hloop]
    exact hvert v
  have hE : ∀ e, (∀ x ∈ (Patch.loopCurves ori route).loop (), x.2.1 = false →
      (Patch.prism ori).edge x.1 ≠ e) → ∀ i, e ≠ Sum.inl (false, i) := fun e he i hi => by
    obtain ⟨x, hx, hc, hxe⟩ := hcyc i
    exact he x (hloop ▸ hx) hc (hxe.trans hi.symm)
  have hone : ∀ c : Bool, (Patch.loopCurves ori route).loopOp (signTheory true) (signBraiding true)
      b () (if c then -1 else 1) (EuclideanSpace.single (signConfig true l) 1) =
        iPow (if c then p else 0) •
          EuclideanSpace.single (signConfig true (if c then l' else l)) 1 := by
    intro c
    refine loopOp_single_of_mem _ b true _ () (patchSteps route b n)
      (by rw [PlaquetteCurves.loopSteps, hloop]; rfl) (patchRoot ori b.1) hrt
      (fun d hd => (hV _).2 (hon _ hd)) (fun e => ?_) l _
      (fun v hv => ?_) (fun v hv => ?_) (fun e he => ?_)
      ⟨hwalk c, rfl, fun v hv => by simp [(hV v).1 hv]⟩
    · by_cases he : ∃ i, e = Sum.inl (false, i)
      · obtain ⟨i, rfl⟩ := he
        right
        refine ⟨(false, i), (hV _).2 rfl, ?_⟩
        have hedge : ∀ j : Fin 3,
            (Patch.prism ori).edge (false, i, j) =
                (Patch.prism ori).edge ((Patch.prism ori).firstLeg b.1 (patchRoot ori b.1 (false, i))) ∨
              (Patch.prism ori).edge (false, i, j) =
                (Patch.prism ori).edge
                  ((Patch.prism ori).secondLeg b.1 (patchRoot ori b.1 (false, i))) ∨
              (Patch.prism ori).edge (false, i, j) =
                (Patch.prism ori).edge (patchRoot ori b.1 (false, i)) := by
          intro j
          have hs : ∀ (o : Bool) (j r : Fin 3), j = r ∨ j = Patch.succSlot o r ∨
              j = Patch.succSlot o (Patch.succSlot o r) := by decide
          simp only [CombinatorialMapB.firstLeg, CombinatorialMapB.secondLeg]
          rcases hs (ori i) j (patchRoot ori b.1 (false, i)).2.2 with rfl | rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · split_ifs <;> [left; (right; left)] <;> rfl
          · split_ifs <;> [(right; left); left] <;> rfl
        exact hedge 1
      · left
        intro x hx hm hxe
        obtain ⟨hs, hon'⟩ := Patch.onSide_point ori route x
        obtain ⟨⟨t, i, j⟩, c₀, t', m⟩ := x
        obtain rfl : c₀ = false := hm
        obtain rfl : t = false := hs
        simp only [Patch.onSide, Bool.and_eq_true, decide_eq_true_eq] at hon'
        subst hxe
        fin_cases j
        · exact he ⟨_, rfl⟩
        · exact he ⟨_, rfl⟩
        · exact hon'.2 rfl
    · obtain ⟨t, i⟩ := v
      obtain rfl : t = false := (hV _).1 hv
      exact (hbal i).1
    · obtain ⟨t, i⟩ := v
      obtain rfl : t = false := (hV _).1 hv
      cases c
      · exact (hbal i).1
      · exact (hbal i).2
    · cases c
      · rfl
      · exact hoff e (hE e he)
  have h₁ := hone false
  have h₂ := hone true
  simp only [Bool.false_eq_true, if_false, if_true, iPow_values.1, one_smul] at h₁ h₂
  simp only [PlaquetteCurves.plaquetteOp, qdim_signTheory, UnitsInt.univ,
    Finset.sum_pair (show (1 : ℤˣ) ≠ -1 by decide), Complex.ofReal_one, one_mul, one_smul,
    FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, h₁, h₂]
  norm_num

/-- The same with the data of the patch given by equal functions. -/
theorem plaquetteOp_of_walk_cast {k k' : ℕ} [NeZero k] [NeZero k'] (hk : k' = k)
    {ori : Fin k → Bool} {route : Fin k → Option (Fin 3 × Bool)} {fwd out : Fin k → Bool}
    {h} {n : ℕ} {p : ZMod 4} {l l' : Patch.Edge k → ℤˣ}
    (hw : IsSemionWalk ori route (Patch.prismBranching ori fwd out h) n p l l')
    (ori' : Fin k' → Bool) (route' : Fin k' → Option (Fin 3 × Bool)) (fwd' out' : Fin k' → Bool)
    (h') (hd : ∀ i, ori' i = ori (Fin.cast hk i) ∧ route' i = route (Fin.cast hk i) ∧
      fwd' i = fwd (Fin.cast hk i) ∧ out' i = out (Fin.cast hk i))
    (m m' : Patch.Edge k' → ℤˣ)
    (hm : ∀ e, m e = l (Sum.map (Prod.map id (Fin.cast hk)) (Fin.cast hk) e) ∧
      m' e = l' (Sum.map (Prod.map id (Fin.cast hk)) (Fin.cast hk) e)) :
    (Patch.loopCurves ori' route').plaquetteOp (signTheory true) (signBraiding true)
        (Patch.prismBranching ori' fwd' out' h') ()
        (EuclideanSpace.single (signConfig true m) 1) =
      (2⁻¹ : ℂ) • (EuclideanSpace.single (signConfig true m) 1 +
        iPow p • EuclideanSpace.single (signConfig true m') 1) := by
  subst hk
  obtain rfl : ori' = ori := funext fun i => (hd i).1
  obtain rfl : route' = route := funext fun i => (hd i).2.1
  obtain rfl : fwd' = fwd := funext fun i => (hd i).2.2.1
  obtain rfl : out' = out := funext fun i => (hd i).2.2.2
  obtain rfl : m = l := funext fun e => (hm e).1.trans
    (congrArg l (by rcases e with ⟨_, _⟩ | _ <;> rfl))
  obtain rfl : m' = l' := funext fun e => (hm e).2.trans
    (congrArg l' (by rcases e with ⟨_, _⟩ | _ <;> rfl))
  exact plaquetteOp_of_walk hw

/-- A configuration goes to the patch as the configuration of its labels. -/
theorem patchConfig_sign {S : HalfSpaceLattice} {P : Plaquette} (w : Bool)
    (c : ∀ x : plaquetteSites S P, Fin (localDim (signTheory w) x)) :
    patchConfig S (signTheory w) P c = signConfig w (patchLabel S (signTheory w) P c) := by
  classical
  funext y
  rcases y with e | ⟨_ | _, i⟩
  · refine Subtype.ext (funext fun d => ?_)
    simp only [patchConfig, signConfig,
      show ∀ u : ℤˣ, (signTheory w).dual u = u from fun u => Int.units_inv_eq_self u, ite_self]
  · simp only [patchConfig, signConfig]
    split
    · refine dif_neg ?_
      exact not_lt.2 (Fintype.card_le_one_iff_subsingleton.2
        (inferInstanceAs (Subsingleton (PLift _))))
    · rfl
  · rfl

omit [NeZero k] in
-- unfolding these makes unification evaluate the visits
/-- The visits of a plaquette of the example, and their lines. -/
theorem exampleVisit_spec {S : HalfSpaceLattice}
    (hS : S = latticeAlong ![1, 2, 3] 1 1 isGoodDirection_example) (hk' : loopLength S P = k)
    (htable : ∀ q ∈ (intVisits ![1, 2, 3] P).zip ((intVisits ![1, 2, 3] P).map exampleLine),
      lineRight ![1, 2, 3] 1 1 q.1 q.2 = true) (i : Fin (loopLength S P)) :
    visit S P i = IntVisit.toVisit (exampleVisit P (Fin.cast hk' i)) ∧
      S.leg (visit S P i) = exampleLeg (exampleVisit P (Fin.cast hk' i)) ∧
      visitOri S P i = exampleOri P k (Fin.cast hk' i) ∧
      S.route (visit S P i) = exampleRoute P k (Fin.cast hk' i) := by
  subst hS
  have hi : (i : ℕ) < (intVisits ![1, 2, 3] P).length := i.isLt.trans_eq (loopLength_latticeAlong P)
  have hv : exampleVisit P (Fin.cast hk' i) = (intVisits ![1, 2, 3] P)[(i : ℕ)] := by
    simp [exampleVisit, hi]
  obtain ⟨hi', h₁, h₂, h₃⟩ := loopTable_eq (h := isGoodDirection_example) P
    ((intVisits ![1, 2, 3] P).map exampleLine) (by rw [List.length_map]) htable i
  have hv' := visit_latticeAlong (h := isGoodDirection_example) P i hi
  simp only [List.getElem_map] at h₁ h₂ h₃
  -- from here on the visit is a variable, or unification would evaluate the list of visits
  generalize (intVisits ![1, 2, 3] P)[(i : ℕ)]'hi = w at hv hv' h₁ h₂ h₃
  subst hv
  rw [exampleOri, exampleRoute]
  rw [exampleLine_eq] at h₁ h₂ h₃ ⊢
  generalize exampleVisit P (Fin.cast hk' i) = v at h₁ h₂ h₃ hv' ⊢
  dsimp only at h₁ h₂ h₃ ⊢
  exact ⟨hv', h₁, h₂, h₃⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
-- the configurations of a patch are functions into a dependent type with large instances
/-- **A column of a semion plaquette term of the example lattice**, from a checked walk. -/
theorem plaquetteTerm_semion_column (hk : (intVisits ![1, 2, 3] P).length = k)
    (htable : ∀ q ∈ (intVisits ![1, 2, 3] P).zip ((intVisits ![1, 2, 3] P).map exampleLine),
      lineRight ![1, 2, 3] 1 1 q.1 q.2 = true)
    (h : ∀ i, ¬(exampleFwd P k ((finRotate k).symm i) = !exampleFwd P k i ∧
      exampleOut P k i = exampleFwd P k i))
    (n : ℕ) (p : ZMod 4) (lab : Edge → ℤˣ)
    (hlab : IsClosedRound P k lab ∧ IsClosedRound P k (flipAlong P lab))
    (hwalk : IsSemionWalk (exampleOri P k) (exampleRoute P k)
      (Patch.prismBranching (exampleOri P k) (exampleFwd P k) (exampleOut P k) h) n p
      (exampleLabels P k lab) (exampleLabels P k (flipAlong P lab)))
    (a : ∀ x : plaquetteSites exampleLattice P, Fin (localDim (signTheory true) x)) :
    opMatrix (plaquetteTerm exampleLattice (signTheory true) (signBraiding true) P) a
        (semionConfig lab _) =
      2⁻¹ * ((if a = semionConfig lab _ then 1 else 0) +
        iPow (-p) * if a = semionConfig (flipAlong P lab) _ then 1 else 0) := by
  classical
  have hk' : loopLength exampleLattice P = k := (loopLength_latticeAlong _).trans hk
  have hspec := exampleVisit_spec P k (S := exampleLattice) rfl hk' htable
  have hvisit := fun i => (hspec i).1
  have hline := fun i => (hspec i).2
  have hadm : ∀ lab, IsClosedRound P k lab → ∀ i, IsAdmissibleAt exampleLattice (signTheory true)
      (semionConfig lab (plaquetteSites exampleLattice P)) (visit exampleLattice P i).node :=
    fun lab hl i => by
    rw [isAdmissibleAt_semionConfig _ _ (fun y hy =>
      show y ∈ plaquetteSites exampleLattice P from
        Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hy⟩), hvisit]
    have hi := hl (Fin.cast hk' i)
    revert hi
    generalize exampleVisit P (Fin.cast hk' i) = v
    exact id
  have hlabels : ∀ lab e, patchLabel exampleLattice (signTheory true) P
      (semionConfig lab (plaquetteSites exampleLattice P)) e =
        exampleLabels P k lab (Sum.map (Prod.map id (Fin.cast hk')) (Fin.cast hk') e) := by
    intro lab e
    rcases e with ⟨_ | _, i⟩ | i
    · refine (flowLabel_semionConfig lab _
        (endEdge_mem_plaquetteSites P i (visit_mem_ends P i).2.1)).trans (congrArg lab ?_)
      rw [hvisit]
      rfl
    · rfl
    · refine (flowLabel_semionConfig lab _
        (endEdge_mem_plaquetteSites P i ((exampleLattice.leg_iff P i _).1 rfl).1)).trans
        (congrArg lab ?_)
      rw [(hline i).1, hvisit]
      rfl
  have hcol := plaquetteOp_of_walk_cast hk' hwalk (visitOri exampleLattice P)
    (fun i => exampleLattice.route (visit exampleLattice P i)) (visitFwd exampleLattice P)
    (visitOut exampleLattice P) (not_source_or_sink exampleLattice P)
    (fun i => ⟨(hline i).2.1, (hline i).2.2, by
      rw [visitFwd, hvisit, leaves_exampleLattice]; rfl, by
      rw [visitOut_eq_leaves, (hline i).1, leaves_exampleLattice]; rfl⟩)
    _ _ fun e => ⟨hlabels lab e, hlabels (flipAlong P lab) e⟩
  have hiff : ∀ lab, IsClosedRound P k lab →
      (∀ i, IsAdmissibleAt exampleLattice (signTheory true) a (visit exampleLattice P i).node) →
      (patchConfig exampleLattice (signTheory true) P a = signConfig true
          (patchLabel exampleLattice (signTheory true) P (semionConfig lab _)) ↔
        a = semionConfig lab _) := fun lab hl ha => by
    rw [← patchConfig_sign]
    exact ⟨patchConfig_injOn P ha (hadm lab hl), congrArg _⟩
  rw [opMatrix, plaquetteTerm, StarAlgEquiv.symm_apply_apply, Matrix.of_apply]
  by_cases hA : ∀ i, IsAdmissibleAt exampleLattice (signTheory true) a
      (visit exampleLattice P i).node
  · rw [if_pos fun i => ⟨hA i, hadm lab hlab.1 i⟩]
    refine (entry_eq_symm_apply _ _ _).symm.trans ?_
    rw [patchConfig_sign (c := semionConfig lab _), plaquetteOp_mirror_entry]
    erw [hcol]
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply, map_mul, map_add, map_inv₀, map_ofNat,
      apply_ite (starRingEnd ℂ), map_one, map_zero, ← Complex.star_def, star_iPow]
    rw [if_congr (hiff lab hlab.1 hA) rfl rfl, if_congr (hiff _ hlab.2 hA) rfl rfl]
  · rw [if_neg fun h => hA fun i => (h i).1, if_neg, if_neg]
    · simp
    · rintro rfl; exact hA (hadm _ hlab.2)
    · rintro rfl; exact hA (hadm _ hlab.1)

end HigherFusion.WalkerWang
