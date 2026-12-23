/-
Semion configurations on the example lattice and entries of a plaquette term.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.Loop
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.Mirror
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.SurfacePatch

/-!
# Semion configurations near a square of the boundary plane

A labelling of the edges of the example lattice by `±1` gives a configuration whose nodes hold the
splittings of their labels. It is admissible at a node when the three labels there multiply to
one. An entry of the plaquette term of the square of the boundary plane is then the conjugate of
an entry of the semion plaquette operator of its patch.

## Main definitions

* `HigherFusion.WalkerWang.semionConfig`: the configuration of a labelling.

## Main results

* `HigherFusion.WalkerWang.isAdmissibleAt_semionConfig`: when it is admissible.
* `HigherFusion.WalkerWang.plaquetteTerm_semion_entry`: the entries.
-/

namespace HigherFusion.WalkerWang

open CombinatorialMapB LatticeConjectures LatticeConjectures.SignModel FusionTheory Quantum.Lattice

set_option synthInstance.maxSize 2000

/-- Whether the ends `r`, `a`, `b` are, in this order, the odd end and the two that follow it
counterclockwise, in the lattice split along `(1, 2, 3)`. -/
def inOrder (t : End × End × End) : Bool :=
  intCounterclockwise 1 1 (intEndVec ![1, 2, 3] t.1) (intEndVec ![1, 2, 3] t.2.1)
      (intEndVec ![1, 2, 3] t.2.2) &&
    (decide (0 < intWeight ![1, 2, 3] t.2.1) == decide (0 < intWeight ![1, 2, 3] t.2.2)) &&
    (decide (0 < intWeight ![1, 2, 3] t.1) != decide (0 < intWeight ![1, 2, 3] t.2.1))

/-- The ordered triple of the ends at a node of a vertex, on the boundary plane when `onPlane`. -/
def orderedEnds (onPlane : Bool) (q : ℕ) : End × End × End :=
  let all : List End := [Sum.inl (0, true), Sum.inl (0, false), Sum.inl (1, true),
    Sum.inl (1, false), Sum.inl (2, true), Sum.inl (2, false), Sum.inr true, Sum.inr false]
  let E := all.filter fun e => decide (e ∈ intEnds ![1, 2, 3] onPlane q)
  let ts := (E.flatMap fun r => E.flatMap fun a => E.map fun b => (r, a, b)).filter inOrder
  ts.headD (Sum.inr true, Sum.inr true, Sum.inr true)

/-- At every node one ordered triple is in order, and it lists the three ends. -/
theorem orderedEnds_spec : ∀ (onPlane : Bool) (q : Fin (nodeTotal onPlane)),
    intEnds ![1, 2, 3] onPlane q = {(orderedEnds onPlane q).1, (orderedEnds onPlane q).2.1,
        (orderedEnds onPlane q).2.2} ∧
      inOrder (orderedEnds onPlane q) = true ∧
      ∀ r ∈ intEnds ![1, 2, 3] onPlane q, ∀ a ∈ intEnds ![1, 2, 3] onPlane q,
        ∀ b ∈ intEnds ![1, 2, 3] onPlane q,
        (∀ v ∈ orderNumbers 1 1 (intEndVec ![1, 2, 3] r) (intEndVec ![1, 2, 3] a)
            (intEndVec ![1, 2, 3] b), QuadDecided v) ∧
          (inOrder (r, a, b) = true → (r, a, b) = orderedEnds onPlane q) := by
  decide +kernel

/-- The state of a node with the labels of `lab`. -/
def semionState (lab : Edge → ℤˣ) (x : Node) : Σ a b c, (signTheory true).V a b c :=
  let t := orderedEnds (decide (x.1.2.2 = 0)) x.2
  let u := lab (endEdge x t.2.1)
  let v := lab (endEdge x t.2.2)
  if 0 < intWeight ![1, 2, 3] t.1 then sst true u v else sst true v u

/-- The configuration of a labelling on a finite volume. -/
noncomputable def semionConfig (lab : Edge → ℤˣ) (X : Finset Site) :
    ∀ y : X, Fin (localDim (signTheory true) y) := fun y =>
  Fintype.equivFin (SiteState (signTheory true) y.1) (match (y.1 : Site) with
    | Sum.inl e => (lab e : SiteState (signTheory true) (Sum.inl e))
    | Sum.inr x => semionState lab x)

/-- The state of a configuration at a site. -/
theorem stateOn_semionConfig (lab : Edge → ℤˣ) {X : Finset Site} (e : Edge) (h : Sum.inl e ∈ X) :
    stateOn (signTheory true) (semionConfig lab X) (Sum.inl e) h = lab e := by
  exact (Fintype.equivFin _).symm_apply_apply _

/-- The node state of a configuration. -/
theorem nodeState_semionConfig (lab : Edge → ℤˣ) {X : Finset Site} (x : Node)
    (h : Sum.inr x ∈ X) :
    nodeState (signTheory true) (semionConfig lab X) x = some (semionState lab x) := by
  rw [nodeState, dif_pos h]
  exact congrArg some ((Fintype.equivFin _).symm_apply_apply _)

/-- The label read along `f`. -/
theorem flowLabel_semionConfig (lab : Edge → ℤˣ) {X : Finset Site} (e : Edge)
    (h : Sum.inl e ∈ X) :
    flowLabel exampleLattice (signTheory true) (semionConfig lab X) e = lab e := by
  rw [flowLabel, dif_pos h, stateOn_semionConfig]
  rfl

/-- A semion configuration is admissible at a node exactly when the three labels multiply to
one. -/
theorem isAdmissibleAt_semionConfig (lab : Edge → ℤˣ) {X : Finset Site} (x : Node)
    (hX : nodeSites exampleLattice x ⊆ X) :
    IsAdmissibleAt exampleLattice (signTheory true) (semionConfig lab X) x ↔
      lab (endEdge x (orderedEnds (decide (x.1.2.2 = 0)) x.2).2.1) *
          lab (endEdge x (orderedEnds (decide (x.1.2.2 = 0)) x.2).2.2) =
        lab (endEdge x (orderedEnds (decide (x.1.2.2 = 0)) x.2).1) := by
  classical
  set t := orderedEnds (decide (x.1.2.2 = 0)) x.2 with ht
  obtain ⟨hE, ho, huniq⟩ := orderedEnds_spec (decide (x.1.2.2 = 0))
    ⟨x.2, x.2.isLt.trans_eq (nodeTotal_eq x.1).symm⟩
  simp only [← ht] at hE ho huniq
  have hends : exampleLattice.ends x = {t.1, t.2.1, t.2.2} := (ends_latticeAlong _ _ _ _ x).trans hE
  have hmem : ∀ e ∈ exampleLattice.ends x, Sum.inl (endEdge x e) ∈ X := fun e he =>
    hX (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ he))
  have hnode : Sum.inr x ∈ X := hX (Finset.mem_insert_self _ _)
  have hw : ∀ e, exampleLattice.leaves e = decide (0 < intWeight ![1, 2, 3] e) :=
    fun e => leaves_latticeAlong _ _ _ _ e
  have hvec : ∀ e, exampleLattice.endVec e = fun i => (intEndVec ![1, 2, 3] e i : ℝ) :=
    fun e => endVec_latticeAlong _ _ _ _ e
  have hmul : semionState lab x = if 0 < intWeight ![1, 2, 3] t.1 then
      sst true (lab (endEdge x t.2.1)) (lab (endEdge x t.2.2))
      else sst true (lab (endEdge x t.2.2)) (lab (endEdge x t.2.1)) := rfl
  have hcc : ∀ r a b, r ∈ exampleLattice.ends x → a ∈ exampleLattice.ends x →
      b ∈ exampleLattice.ends x →
      (exampleLattice.IsCounterclockwise (exampleLattice.endVec r) (exampleLattice.endVec a)
          (exampleLattice.endVec b) ∧
          exampleLattice.leaves a = exampleLattice.leaves b ∧
          exampleLattice.leaves r ≠ exampleLattice.leaves a ↔ inOrder (r, a, b) = true) := by
    intro r a b hr ha hb
    rw [hends, ← hE] at hr ha hb
    simp only [hvec, hw]
    rw [exampleLattice, isCounterclockwise_iff (huniq r hr a ha b hb).1]
    simp [inOrder, and_assoc]
  constructor
  · rintro ⟨s, hs, hs'⟩
    rw [nodeState_semionConfig lab x hnode] at hs
    obtain rfl := (Option.some.inj hs).symm
    obtain ⟨h₁, h₂, h₃⟩ := (hcc t.1 t.2.1 t.2.2 (by simp [hends]) (by simp [hends])
      (by simp [hends])).2 ho
    have := hs' t.1 t.2.1 t.2.2 (by simp [hends]) (by simp [hends]) (by simp [hends]) h₁ h₂ h₃
    rw [hw, flowLabel_semionConfig lab _ (hmem _ (by simp [hends])),
      flowLabel_semionConfig lab _ (hmem _ (by simp [hends])),
      flowLabel_semionConfig lab _ (hmem _ (by simp [hends])), hmul] at this
    by_cases hp : 0 < intWeight ![1, 2, 3] t.1
    · rw [if_pos hp, if_pos (decide_eq_true hp)] at this
      exact congrArg (fun z => z.2.2) this
    · rw [if_neg hp, if_neg (by simpa using hp)] at this
      exact (mul_comm _ _).trans (congrArg (fun z => z.2.2) this)
  · intro hprod
    refine ⟨_, nodeState_semionConfig lab x hnode, fun r a b hr ha hb h₁ h₂ h₃ => ?_⟩
    have hr' := hr
    rw [hends, ← hE] at hr'
    have ha' := ha
    rw [hends, ← hE] at ha'
    have hb' := hb
    rw [hends, ← hE] at hb'
    have heq := (huniq r hr' a ha' b hb').2 ((hcc r a b hr ha hb).1 ⟨h₁, h₂, h₃⟩)
    obtain ⟨rfl, rfl, rfl⟩ : r = t.1 ∧ a = t.2.1 ∧ b = t.2.2 := by
      rw [← heq]; exact ⟨rfl, rfl, rfl⟩
    rw [hw, flowLabel_semionConfig lab _ (hmem _ hr), flowLabel_semionConfig lab _ (hmem _ ha),
      flowLabel_semionConfig lab _ (hmem _ hb), hmul]
    by_cases hp : 0 < intWeight ![1, 2, 3] t.1
    · rw [if_pos hp, if_pos (decide_eq_true hp)]
      exact congrArg (fun z => (lab (endEdge x t.2.1), lab (endEdge x t.2.2), z)) hprod
    · rw [if_neg hp, if_neg (by simpa using hp)]
      exact congrArg (fun z => (lab (endEdge x t.2.2), lab (endEdge x t.2.1), z))
        ((mul_comm _ _).trans hprod)

/-- In the example an end leaves its node when its weight is positive. -/
theorem leaves_exampleLattice (e : End) :
    exampleLattice.leaves e = decide (0 < intWeight ![1, 2, 3] e) :=
  leaves_latticeAlong _ _ _ _ e

/-- The ends of a node of the example. -/
theorem ends_exampleLattice (x : Node) :
    exampleLattice.ends x = intEnds ![1, 2, 3] (decide (x.1.2.2 = 0)) x.2 :=
  ends_latticeAlong _ _ _ _ x

/-- The labels of a patch with vacuum on the copy. -/
def prismLabels {k : ℕ} (cyc leg : Fin k → ℤˣ) : Patch.Edge k → ℤˣ
  | Sum.inl (false, i) => cyc i
  | Sum.inl (true, _) => 1
  | Sum.inr i => leg i

/-- The patch of any loop of eight nodes with the data of the square has its entries. -/
theorem surfacePatch_transport {k : ℕ} [NeZero k] (hk : k = 8) (ori fwd out : Fin k → Bool)
    (route : Fin k → Option (Fin 3 × Bool)) (h) (cyc cyc' leg : Fin k → ℤˣ)
    (cyc₈ cyc₈' leg₈ : Fin 8 → ℤˣ)
    (hd : ∀ i, ori i = surfaceOri (Fin.cast hk i) ∧ route i = surfaceRoute (Fin.cast hk i) ∧
      fwd i = surfaceFwd (Fin.cast hk i) ∧ out i = surfaceOut (Fin.cast hk i) ∧
      cyc i = cyc₈ (Fin.cast hk i) ∧ cyc' i = cyc₈' (Fin.cast hk i) ∧
      leg i = leg₈ (Fin.cast hk i))
    (C C' : (y : Patch.Edge k ⊕ (Bool × Fin k)) → (signTheory true).SiteBasis (Patch.prism ori) y)
    (hC : C = signConfig true (prismLabels cyc leg))
    (hC' : C' = signConfig true (prismLabels cyc' leg)) :
    (Patch.loopCurves ori route).plaquetteOp (signTheory true) (signBraiding true)
        (Patch.prismBranching ori fwd out h) () (EuclideanSpace.single C 1) C' =
      surfaceCurves.plaquetteOp (signTheory true) (signBraiding true) surfaceBranching ()
        (EuclideanSpace.single (signConfig true (surfaceLabels cyc₈ leg₈)) 1)
        (signConfig true (surfaceLabels cyc₈' leg₈)) := by
  subst hk
  obtain rfl : ori = surfaceOri := funext fun i => (hd i).1
  obtain rfl : route = surfaceRoute := funext fun i => (hd i).2.1
  obtain rfl : fwd = surfaceFwd := funext fun i => (hd i).2.2.1
  obtain rfl : out = surfaceOut := funext fun i => (hd i).2.2.2.1
  obtain rfl : cyc = cyc₈ := funext fun i => (hd i).2.2.2.2.1
  obtain rfl : cyc' = cyc₈' := funext fun i => (hd i).2.2.2.2.2.1
  obtain rfl : leg = leg₈ := funext fun i => (hd i).2.2.2.2.2.2
  subst hC hC'
  have hl : ∀ c, prismLabels c leg = surfaceLabels c leg := fun c =>
    funext fun e => by rcases e with ⟨_ | _, i⟩ | i <;> rfl
  rw [hl, hl]
  rfl

/-- The line of the table of the square of the boundary plane with the leg at each visit. -/
def surfaceLines : List LoopLine :=
  [(Sum.inl (2, true), true, some (2, false)), (Sum.inr false, false, none),
    (Sum.inl (1, false), false, none), (Sum.inl (0, true), false, none),
    (Sum.inl (2, true), false, none), (Sum.inr true, false, none),
    (Sum.inr true, false, none), (Sum.inl (0, false), false, none)]

/-- The visits of the square of the boundary plane at the origin. -/
def surfaceVisit (i : Fin 8) : IntVisit :=
  (intVisits ![1, 2, 3] ((0, 0, 0), 2))[(i : ℕ)]'(i.isLt.trans_eq (by decide +kernel))

/-- The edge of the loop after each visit. -/
def surfaceCycleEdge (i : Fin 8) : Edge := endEdge (surfaceVisit i).1 (surfaceVisit i).2.2.1

/-- The leg at each visit. -/
def surfaceLegEdge (i : Fin 8) : Edge :=
  endEdge (surfaceVisit i).1 (surfaceLines[(i : ℕ)]'i.isLt).1

/-- The labelling with given labels on the loop and on the legs, and one elsewhere. -/
def aroundSquare (cyc leg : Fin 8 → ℤˣ) (e : Edge) : ℤˣ :=
  match (List.finRange 8).find? fun i => decide (surfaceCycleEdge i = e) with
  | some i => cyc i
  | none => match (List.finRange 8).find? fun i => decide (surfaceLegEdge i = e) with
    | some i => leg i
    | none => 1

/-- The three labels multiply to one at each node of the square. -/
def IsClosedAround (cyc leg : Fin 8 → ℤˣ) : Prop :=
  ∀ i : Fin 8,
    let x := (surfaceVisit i).1
    let t := orderedEnds (decide (x.1.2.2 = 0)) x.2
    aroundSquare cyc leg (endEdge x t.2.1) * aroundSquare cyc leg (endEdge x t.2.2) =
      aroundSquare cyc leg (endEdge x t.1) ∧
    aroundSquare cyc leg (surfaceCycleEdge i) = cyc i ∧
    aroundSquare cyc leg (surfaceLegEdge i) = leg i

instance instDecidableIsClosedAround (cyc leg : Fin 8 → ℤˣ) :
    Decidable (IsClosedAround cyc leg) := by
  unfold IsClosedAround
  infer_instance

/-- The data of the visits of the square, from the table. -/
theorem surfaceTable_spec : ∀ j : Fin 8,
    (surfaceLines[(j : ℕ)]'j.isLt).2.1 = surfaceOri j ∧
    (surfaceLines[(j : ℕ)]'j.isLt).2.2 = surfaceRoute j ∧
    decide (0 < intWeight ![1, 2, 3] (surfaceVisit j).2.2.1) = surfaceFwd j ∧
    (if surfaceFwd ((finRotate 8).symm j) = surfaceFwd j then
        decide (0 < intWeight ![1, 2, 3] (surfaceLines[(j : ℕ)]'j.isLt).1)
      else !surfaceFwd j) = surfaceOut j ∧
    (surfaceVisit j).2.2.1 ∈ intEnds ![1, 2, 3] (decide ((surfaceVisit j).1.1.2.2 = 0))
      (surfaceVisit j).1.2 ∧
    (surfaceLines[(j : ℕ)]'j.isLt).1 ∈
      intEnds ![1, 2, 3] (decide ((surfaceVisit j).1.1.2.2 = 0)) (surfaceVisit j).1.2 := by
  decide +kernel

/-- The square has eight nodes on its loop. -/
theorem loopLength_surface : loopLength exampleLattice ((0, 0, 0), 2) = 8 :=
  (loopLength_latticeAlong _).trans (by decide +kernel)

/-- The visits of the square. -/
theorem visit_surface (i : Fin (loopLength exampleLattice ((0, 0, 0), 2))) :
    visit exampleLattice ((0, 0, 0), 2) i =
      IntVisit.toVisit (surfaceVisit (Fin.cast loopLength_surface i)) :=
  visit_latticeAlong (h := isGoodDirection_example) ((0, 0, 0), 2) i
    (i.isLt.trans_eq (loopLength_surface.trans (by decide +kernel)))

/-- Leg, order and route at the visits of the square. -/
theorem line_surface (i : Fin (loopLength exampleLattice ((0, 0, 0), 2))) :
    exampleLattice.leg (visit exampleLattice ((0, 0, 0), 2) i) =
        (surfaceLines[(Fin.cast loopLength_surface i : ℕ)]'(Fin.cast loopLength_surface i).isLt).1 ∧
      visitOri exampleLattice ((0, 0, 0), 2) i = surfaceOri (Fin.cast loopLength_surface i) ∧
      exampleLattice.route (visit exampleLattice ((0, 0, 0), 2) i) =
        surfaceRoute (Fin.cast loopLength_surface i) := by
  obtain ⟨hi, h₁, h₂, h₃⟩ := loopTable_eq (h := isGoodDirection_example) ((0, 0, 0), 2) surfaceLines
    (by decide +kernel) (by decide +kernel) i
  exact ⟨h₁, h₂.trans (surfaceTable_spec (Fin.cast loopLength_surface i)).1,
    h₃.trans (surfaceTable_spec (Fin.cast loopLength_surface i)).2.1⟩

/-- A node of the square lies in the volume of its plaquette term. -/
theorem nodeSites_subset_surface (i : Fin (loopLength exampleLattice ((0, 0, 0), 2))) :
    nodeSites exampleLattice (visit exampleLattice ((0, 0, 0), 2) i).node ⊆
      plaquetteSites exampleLattice ((0, 0, 0), 2) :=
  Finset.subset_biUnion_of_mem
    (fun j => nodeSites exampleLattice (visit exampleLattice ((0, 0, 0), 2) j).node)
    (Finset.mem_univ i)

/-- A closed labelling is admissible at the nodes of the square. -/
theorem isAdmissibleAt_around {cyc leg : Fin 8 → ℤˣ} (h : IsClosedAround cyc leg)
    (i : Fin (loopLength exampleLattice ((0, 0, 0), 2))) :
    IsAdmissibleAt exampleLattice (signTheory true)
      (semionConfig (aroundSquare cyc leg) (plaquetteSites exampleLattice ((0, 0, 0), 2)))
      (visit exampleLattice ((0, 0, 0), 2) i).node := by
  rw [isAdmissibleAt_semionConfig _ _ (nodeSites_subset_surface i), visit_surface]
  exact (h (Fin.cast loopLength_surface i)).1

/-- The labels on the loop and on the legs. -/
theorem flowLabel_around {cyc leg : Fin 8 → ℤˣ} (h : IsClosedAround cyc leg)
    (i : Fin (loopLength exampleLattice ((0, 0, 0), 2))) :
    let c := semionConfig (aroundSquare cyc leg) (plaquetteSites exampleLattice ((0, 0, 0), 2))
    let v := visit exampleLattice ((0, 0, 0), 2) i
    flowLabel exampleLattice (signTheory true) c (endEdge v.node v.forth) =
        cyc (Fin.cast loopLength_surface i) ∧
      flowLabel exampleLattice (signTheory true) c (endEdge v.node (exampleLattice.leg v)) =
        leg (Fin.cast loopLength_surface i) := by
  intro c v
  have hm : ∀ e ∈ exampleLattice.ends v.node,
      Sum.inl (endEdge v.node e) ∈ plaquetteSites exampleLattice ((0, 0, 0), 2) :=
    fun e he => nodeSites_subset_surface i
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ he))
  obtain ⟨-, -, -, -, h5, h6⟩ := surfaceTable_spec (Fin.cast loopLength_surface i)
  obtain ⟨-, h₁, h₂⟩ := h (Fin.cast loopLength_surface i)
  have hv : v = IntVisit.toVisit (surfaceVisit (Fin.cast loopLength_surface i)) := visit_surface i
  have hf : v.forth ∈ exampleLattice.ends v.node := by
    rw [hv, ends_exampleLattice]
    exact h5
  have hl : exampleLattice.leg v ∈ exampleLattice.ends v.node := by
    rw [show exampleLattice.leg v = _ from (line_surface i).1, hv, ends_exampleLattice]
    exact h6
  rw [flowLabel_semionConfig _ _ (hm _ hf), flowLabel_semionConfig _ _ (hm _ hl),
    show exampleLattice.leg v = _ from (line_surface i).1, hv]
  simp only [surfaceCycleEdge] at h₁
  simp only [surfaceLegEdge] at h₂
  exact ⟨h₁, h₂⟩

/-- The configuration of the patch. -/
theorem patchConfig_around {cyc leg : Fin 8 → ℤˣ} (h : IsClosedAround cyc leg) :
    patchConfig exampleLattice (signTheory true) ((0, 0, 0), 2)
        (semionConfig (aroundSquare cyc leg) (plaquetteSites exampleLattice ((0, 0, 0), 2))) =
      signConfig true (prismLabels (fun i => cyc (Fin.cast loopLength_surface i))
        fun i => leg (Fin.cast loopLength_surface i)) := by
  classical
  funext y
  rcases y with e | ⟨_ | _, i⟩
  · refine Subtype.ext (funext fun d => ?_)
    have hd : ∀ u : ℤˣ, (signTheory true).dual u = u := fun u => Int.units_inv_eq_self u
    simp only [patchConfig, signConfig, hd, ite_self]
    rcases e with ⟨_ | _, i⟩ | i <;> simp only [patchLabel]
    exacts [(flowLabel_around h i).1, rfl, (flowLabel_around h i).2]
  · simp only [patchConfig, signConfig]
    split
    · refine dif_neg ?_
      exact not_lt.2 (Fintype.card_le_one_iff_subsingleton.2
        (inferInstanceAs (Subsingleton (PLift _))))
    · rfl
  · rfl

/-- An entry of the matrix of an operator is its value at a basis vector. -/
theorem entry_eq_symm_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) (c c' : n) :
    A (EuclideanSpace.single c 1) c' = (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A c' c := by
  obtain ⟨m, rfl⟩ := EquivLike.surjective (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) A
  rw [StarAlgEquiv.symm_apply_apply, WalkerWangTest.toEuclideanCLM_single]

/-- The directions of the edges of the loop. -/
theorem visitFwd_surface (i : Fin (loopLength exampleLattice ((0, 0, 0), 2))) :
    visitFwd exampleLattice ((0, 0, 0), 2) i = surfaceFwd (Fin.cast loopLength_surface i) := by
  rw [visitFwd, visit_surface, leaves_exampleLattice]
  exact (surfaceTable_spec (Fin.cast loopLength_surface i)).2.2.1

/-- The directions of the legs. -/
theorem visitOut_surface (i : Fin (loopLength exampleLattice ((0, 0, 0), 2))) :
    visitOut exampleLattice ((0, 0, 0), 2) i = surfaceOut (Fin.cast loopLength_surface i) := by
  have hrot : ∀ {k : ℕ} (hk : k = 8) (i : Fin k),
      Fin.cast hk ((finRotate _).symm i) = (finRotate 8).symm (Fin.cast hk i) := by
    rintro k rfl i
    rfl
  rw [visitOut, visitFwd_surface, visitFwd_surface, hrot loopLength_surface, (line_surface i).1,
    leaves_exampleLattice]
  exact (surfaceTable_spec (Fin.cast loopLength_surface i)).2.2.2.1

/-- No node on the loop is a source or a sink. -/
theorem not_source_or_sink (S : HalfSpaceLattice) (P : Plaquette) (i : Fin (loopLength S P)) :
    ¬(visitFwd S P ((finRotate _).symm i) = !visitFwd S P i ∧
      visitOut S P i = visitFwd S P i) := by
  rintro ⟨h₁, h₂⟩
  rw [visitOut, h₁, if_neg (by cases visitFwd S P i <;> decide)] at h₂
  cases hi : visitFwd S P i <;> simp [hi] at h₂

/-- An entry of the plaquette term of the square of the boundary plane at the origin is the
conjugate of an entry of the operator of its patch. -/
theorem plaquetteTerm_semion_entry (cyc cyc' leg : Fin 8 → ℤˣ) (hc : IsClosedAround cyc leg)
    (hc' : IsClosedAround cyc' leg) :
    plaquetteTerm exampleLattice (signTheory true) (signBraiding true) ((0, 0, 0), 2)
        (EuclideanSpace.single
          (semionConfig (aroundSquare cyc leg) (plaquetteSites exampleLattice ((0, 0, 0), 2))) 1)
        (semionConfig (aroundSquare cyc' leg) (plaquetteSites exampleLattice ((0, 0, 0), 2))) =
      (starRingEnd ℂ)
        (surfaceCurves.plaquetteOp (signTheory true) (signBraiding true) surfaceBranching ()
          (EuclideanSpace.single (signConfig true (surfaceLabels cyc leg)) 1)
          (signConfig true (surfaceLabels cyc' leg))) := by
  classical
  rw [plaquetteTerm, WalkerWangTest.toEuclideanCLM_single]
  simp only [Matrix.of_apply]
  rw [if_pos fun i => ⟨isAdmissibleAt_around hc' i, isAdmissibleAt_around hc i⟩,
    patchConfig_around hc, patchConfig_around hc']
  rw [← surfacePatch_transport loopLength_surface _ _ _
    (fun i => exampleLattice.route (visit exampleLattice ((0, 0, 0), 2) i))
    (not_source_or_sink exampleLattice ((0, 0, 0), 2))
    (fun i => cyc (Fin.cast loopLength_surface i)) (fun i => cyc' (Fin.cast loopLength_surface i))
    (fun i => leg (Fin.cast loopLength_surface i)) cyc cyc' leg (fun i => ?_) _ _ rfl rfl]
  · rw [← entry_eq_symm_apply]
    exact plaquetteOp_mirror_entry _ _ _ _ _ _
  refine ⟨(line_surface i).2.1, (line_surface i).2.2, ?_, ?_, rfl, rfl, rfl⟩
  · exact visitFwd_surface i
  · exact visitOut_surface i

end HigherFusion.WalkerWang
