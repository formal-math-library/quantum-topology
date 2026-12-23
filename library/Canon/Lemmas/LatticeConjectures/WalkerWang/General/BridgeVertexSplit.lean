import Canon.Lemmas.LatticeConjectures.Modular.CornerPairing
import Canon.Lemmas.LatticeConjectures.Modular.LoopChain
import Canon.Lemmas.LatticeConjectures.Modular.VisitWalk
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.BridgeNetwork
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.BridgeWeights
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.RawChain
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitVectors
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitEnds
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitIdle

/-!
# A visit at a splitting vertex in the frames of its points

In the junctions of its points the family of the walk of a visit, scaled by the turn factor of
its steps and by its phase, has as matrix the fitted factor of the visit times the bends at its
entry and at its exit.

## Main results

* `LatticeConjectures.Modular.amplitude_visitFamily`: the amplitude between trees.
* `LatticeConjectures.Modular.smul_frameMatrix_visitFamily`: the matrix in the junctions.
* `LatticeConjectures.Modular.frameMatrix_eq_of_visitFamily`: the matrix of a family on the words
  of the exit and the entry that corresponds to the scaled one.
* `LatticeConjectures.Modular.frameMatrix_combedLayer_of_visitFamily`: that of the combed layer of
  a visit whose open vertex corresponds to the scaled family.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB FusionTheory FusionTheory.SplittingVertex
  LatticeConjectures.PlaquetteCurves

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

namespace Modular

/-- The raw junction of an exit at a splitting vertex is its vector. -/
theorem exitVec_self {s : M} : ∀ {o : Leg} {u a c : M} (t : Tree T s (o, true) u a c)
    {p : M × Bool} (_hp : p = (s, decide (o ≠ .root)))
    (he : pointObj T p = exitObj T s o o),
    simpleMap T (stateLeg o (t.state T)) (rawLeft p (t.junction T)) ≫
        rawStep p (t.junction T) (legLabel o u a c) ≫
          eqToHom he ▷ simpleObj T (legLabel o u a c) =
      exitVec o t
  | .root, u, a, c, t, _, rfl, he => by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (rawStep_raw (T := T) (s, false) (g := t.1) (h := u) t.2.1 u)).trans ?_)
    simp only [exitVec, bentVec, simpleMap_self, whiskerLeft_id, eqToHom_whiskerRight,
      Category.comp_id, ne_eq]
    exact Category.comp_id _
  | .fst, u, a, c, t, _, rfl, he => by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (rawStep_raw (T := T) (s, true) (g := t.1) (h := a) t.2.1 a)).trans ?_)
    simp only [exitVec, stepVec, cond_true, simpleMap_self, whiskerLeft_id, eqToHom_whiskerRight,
      Category.comp_id, ne_eq]
    exact Category.comp_id _
  | .snd, u, a, c, t, _, rfl, he => by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (rawStep_raw (T := T) (s, true) (g := t.1) (h := c) t.2.1 c)).trans ?_)
    simp only [exitVec, stepVec, cond_true, simpleMap_self, whiskerLeft_id, eqToHom_whiskerRight,
      Category.comp_id, ne_eq]
    exact Category.comp_id _

/-- The raw junction of an entry at a splitting vertex is its vector. -/
theorem entryVec_self {s : M} : ∀ {o : Leg} {u a c : M} (t : Tree T s (o, true) u a c)
    {p : M × Bool} (_hp : p = (s, decide (o = .root)))
    (he : pointObj T p = entryObj T s o o),
    simpleMap T (legLabel o u a c) (rawLeft p (t.junction T)) ≫
        rawStep p (t.junction T) (stateLeg o (t.state T)) ≫
          eqToHom he ▷ simpleObj T (stateLeg o (t.state T)) =
      entryVec o t
  | .root, u, a, c, t, _, rfl, he => by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (rawStep_raw (T := T) (s, true) (g := u) (h := t.1) t.2.1 t.1)).trans ?_)
    simp only [entryVec, stepVec, cond_true, simpleMap_self, whiskerLeft_id, eqToHom_whiskerRight,
      Category.comp_id]
    exact Category.comp_id _
  | .fst, u, a, c, t, _, rfl, he => by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (rawStep_raw (T := T) (s, false) (g := a) (h := t.1) t.2.1 t.1)).trans ?_)
    simp only [entryVec, bentVec, simpleMap_self, whiskerLeft_id, eqToHom_whiskerRight,
      Category.comp_id]
    exact Category.comp_id _
  | .snd, u, a, c, t, _, rfl, he => by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (rawStep_raw (T := T) (s, false) (g := c) (h := t.1) t.2.1 t.1)).trans ?_)
    simp only [entryVec, bentVec, simpleMap_self, whiskerLeft_id, eqToHom_whiskerRight,
      Category.comp_id]
    exact Category.comp_id _

/-- Two vectors, each carried to another bundle, carried as a pair. -/
theorem stackedPair_comp {X Y X' Y' : T.Obj} {t k k₀ a : M} {tx : M → M}
    (v : ∀ k, simpleObj T (tx k) ⟶ X ⊗ simpleObj T k)
    (w : simpleObj T k₀ ⟶ Y ⊗ simpleObj T a)
    (p : X ⟶ X') (q : Y ⟶ Y') (hk : k₀ = k) {e₁ : simpleObj T t ⟶ X' ⊗ simpleObj T k}
    {e₂ : simpleObj T k ⟶ Y' ⊗ simpleObj T a}
    (h₁ : simpleMap T t (tx k) ≫ v k ≫ p ▷ simpleObj T k = e₁)
    (h₂ : simpleMap T k k₀ ≫ w ≫ q ▷ simpleObj T a = e₂) :
    simpleMap T t (tx k₀) ≫
        (v k₀ ≫ X ◁ w ≫ (α_ _ _ _).inv) ≫ (p ⊗ₘ q) ▷ simpleObj T a =
      e₁ ≫ X' ◁ e₂ ≫ (α_ _ _ _).inv := by
  subst hk h₁ h₂
  simp only [simpleMap_self, Category.id_comp, Category.assoc]
  refine congrArg (simpleMap T t (tx k₀) ≫ ·) (congrArg (v k₀ ≫ ·) ?_)
  simp only [tensorHom_def, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← associator_inv_naturality_middle]

/-- The weight of an entry is the bend of its point. -/
theorem entryWeight_eq {s : M} : ∀ {o : Leg} {u a c : M} (t : Tree T s (o, true) u a c),
    entryWeight t = bendRatio (s, decide (o = .root)) (t.junction T)
  | .root, _, _, _, _ => rfl
  | .fst, _, _, _, _ => rfl
  | .snd, _, _, _, _ => rfl

/-- The weight of an exit is the inverse bend of its point. -/
theorem exitWeight_eq {s : M} : ∀ {o : Leg} {u a c : M} (t : Tree T s (o, true) u a c),
    exitWeight t = (bendRatio (s, decide (o ≠ .root)) (t.junction T))⁻¹
  | .root, u, _, _, t => by
    change (√(T.qdim u / T.qdim t.1) : ℂ) = (√(T.qdim t.1 / T.qdim u) : ℂ)⁻¹
    rw [← Complex.ofReal_inv, ← Real.sqrt_inv, inv_div]
  | .fst, _, _, _, _ => inv_one.symm
  | .snd, _, _, _, _ => inv_one.symm

/-- A state with a junction entering at a leg is a tree. -/
theorem exists_entryTree {s : M} {y j : Σ a b c, T.V a b c} : ∀ {o : Leg} {k : Leg → M},
    j.1 = s → rawRight (s, decide (o = .root)) j = stateLeg o y →
      k o = rawLeft (s, decide (o = .root)) j → (∀ l, o ≠ l → k l = stateLeg l y) →
        ∃ t : Tree T s (o, true) (k .root) (k .fst) (k .snd), treePair t = (y, j) := by
  obtain ⟨a, b, c, ψ⟩ := y
  obtain ⟨s', j₂, j₃, χ⟩ := j
  rintro o k (rfl : s' = s)
  cases o <;> intro hr hl hk
  · obtain rfl : j₂ = c := hr
    rw [show k .root = j₃ from hl, show k .fst = a from hk .fst (by decide),
      show k .snd = b from hk .snd (by decide)]
    exact ⟨⟨_, χ, ψ⟩, rfl⟩
  · obtain rfl : j₃ = a := hr
    rw [show k .root = c from hk .root (by decide), show k .fst = j₂ from hl,
      show k .snd = b from hk .snd (by decide)]
    exact ⟨⟨_, χ, ψ⟩, rfl⟩
  · obtain rfl : j₃ = b := hr
    rw [show k .root = c from hk .root (by decide), show k .fst = a from hk .fst (by decide),
      show k .snd = j₂ from hl]
    exact ⟨⟨_, χ, ψ⟩, rfl⟩

/-- A state with a junction leaving at a leg is a tree. -/
theorem exists_exitTree {s : M} {y j : Σ a b c, T.V a b c} : ∀ {o : Leg} {k : Leg → M},
    j.1 = s → rawLeft (s, decide (o ≠ .root)) j = stateLeg o y →
      k o = rawRight (s, decide (o ≠ .root)) j → (∀ l, o ≠ l → k l = stateLeg l y) →
        ∃ t : Tree T s (o, true) (k .root) (k .fst) (k .snd), treePair t = (y, j) := by
  obtain ⟨a, b, c, ψ⟩ := y
  obtain ⟨s', j₂, j₃, χ⟩ := j
  rintro o k (rfl : s' = s)
  cases o <;> intro hl hr hk
  · obtain rfl : j₂ = c := hl
    rw [show k .root = j₃ from hr, show k .fst = a from hk .fst (by decide),
      show k .snd = b from hk .snd (by decide)]
    exact ⟨⟨_, χ, ψ⟩, rfl⟩
  · obtain rfl : j₃ = a := hl
    rw [show k .root = c from hk .root (by decide), show k .fst = j₂ from hr,
      show k .snd = b from hk .snd (by decide)]
    exact ⟨⟨_, χ, ψ⟩, rfl⟩
  · obtain rfl : j₃ = b := hl
    rw [show k .root = c from hk .root (by decide), show k .fst = a from hk .fst (by decide),
      show k .snd = j₂ from hr]
    exact ⟨⟨_, χ, ψ⟩, rfl⟩

/-- The gap that a tree shows above its entry. -/
theorem rawLeft_entryTree {s : M} : ∀ {o : Leg} {u a c : M} (t : Tree T s (o, true) u a c),
    rawLeft (s, decide (o = .root)) (t.junction T) = legLabel o u a c
  | .root, _, _, _, _ => rfl
  | .fst, _, _, _, _ => rfl
  | .snd, _, _, _, _ => rfl

/-- Off its end a tree shows the labels outside. -/
theorem stateLeg_tree {s : M} : ∀ {o l : Leg} {u a c : M} (t : Tree T s (o, true) u a c),
    o ≠ l → stateLeg l (t.state T) = legLabel l u a c := by
  intro o l u a c t h
  cases o <;> cases l <;> first | exact absurd rfl h | rfl

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}

/-- The two junctions of a visit on the edge of a leg as one vector, the exit outside. -/
noncomputable def treeVec {s : M} {i o : Leg} {u a c : M} (l : Leg)
    (t : Tree T s (i, true) u a c) (t' : Tree T s (o, true) u a c) :
    simpleObj T (stateLeg l (t'.state T)) ⟶
      (exitObj T s o l ⊗ entryObj T s i l) ⊗ simpleObj T (stateLeg l (t.state T)) :=
  exitVec l t' ≫ exitObj T s o l ◁ entryVec l t ≫ (α_ _ _ _).inv

section Legs

variable {b : {dir : E → D // Γ.IsBranching dir}} (hΓ : Γ.IsTrivalent) {P : Type*}
  {L : PlaquetteCurves Γ P} {p : P} {lab : P → M} {r : D} (hr : Γ.IsRoot b.1 r)
  (hin : b.1 (Γ.edge r) ≠ r) {i : ℕ} (hv : Γ.vert (L.entryPoint p i).1 = Γ.vert r)
include hΓ hr hin hv

omit [Fintype M] [DecidableEq M] in
/-- The label of the point of an exit at a splitting vertex. -/
theorem pointLabel_splitExit :
    pointLabel L lab (edgePoint L b.1 (L.exitPoint (L.entryPoint p i))) =
      (lab p, decide (legOf Γ r (L.exitPoint (L.entryPoint p i)).1 ≠ .root)) := by
  have h := dir_dartOf_iff (Γ := Γ) hr hin (legOf Γ r (L.exitPoint (L.entryPoint p i)).1)
  rw [dartOf_legOf hΓ ((L.vert_exitPoint (L.entryPoint_side p i)).trans hv)] at h
  unfold edgePoint
  revert h
  generalize legOf Γ r (L.exitPoint (L.entryPoint p i)).1 = o
  intro h
  cases o <;> simp [h, pointLabel_exitPoint, pointLabel_joinPoint]

omit [Fintype M] [DecidableEq M] in
/-- The label of the point of an entry at a splitting vertex. -/
theorem pointLabel_splitEntry :
    pointLabel L lab (edgePoint L b.1 (L.entryPoint p i)) =
      (lab p, decide (legOf Γ r (L.entryPoint p i).1 = .root)) := by
  have h := dir_dartOf_iff (Γ := Γ) hr hin (legOf Γ r (L.entryPoint p i).1)
  rw [dartOf_legOf hΓ hv] at h
  unfold edgePoint
  revert h
  generalize legOf Γ r (L.entryPoint p i).1 = o
  intro h
  cases o <;> simp [h, pointLabel_entryPoint, pointLabel_joinPoint]

/-- The list of an exit on the edge of a leg is its vector. -/
theorem exitVec_eq_rawVec (T : FusionTheory M) (l : Leg) {u a c : M}
    (t : Tree T (lab p) (legOf Γ r (L.exitPoint (L.entryPoint p i)).1, true) u a c)
    {js : List (Σ a b c, T.V a b c)}
    (hjs : js = if legOf Γ r (L.exitPoint (L.entryPoint p i)).1 = l then [t.junction T] else []) :
    simpleMap T (stateLeg l (t.state T))
        (rawTop (pointLabel L lab) (exitWord L b.1 p (dartOf Γ r l) i) js (legLabel l u a c)) ≫
      rawVec (pointLabel L lab) (exitWord L b.1 p (dartOf Γ r l) i) js (legLabel l u a c) ≫
        (exitIso L T lab hΓ hr hin hv l).inv ▷ simpleObj T (legLabel l u a c) =
      exitVec l t := by
  by_cases h : legOf Γ r (L.exitPoint (L.entryPoint p i)).1 = l
  · rw [if_pos h] at hjs
    subst h hjs
    have key := exitVec_self t (pointLabel_splitExit (lab := lab) hΓ hr hin hv)
      (exitObj_self L T lab hΓ hr hin hv).symm
    rw [exitIso, dif_pos rfl, ← Category.assoc,
      rawVec_eq_of_singleton (f := exitVec _ t) ((exitWord_dartOf L hΓ hv _).trans (if_pos rfl)) rfl
        (exitObj_self L T lab hΓ hr hin hv) (by rw [← key]; simp)]
    simp [← comp_whiskerRight]
  · rw [if_neg h] at hjs
    subst hjs
    rw [exitIso, dif_neg h]
    have key : ∀ {W : List (Γ.SidePoint L.mid L.corner)}, W = [] →
        ∀ (e : exitObj T (lab p) (legOf Γ r (L.exitPoint (L.entryPoint p i)).1) l =
          pointsObj T (pointLabel L lab) W),
        simpleMap T (stateLeg l (t.state T))
            (rawTop (pointLabel L lab) W [] (legLabel l u a c)) ≫
          rawVec (pointLabel L lab) W [] (legLabel l u a c) ≫
            (eqToIso e).inv ▷ simpleObj T (legLabel l u a c) = exitVec l t := by
      rintro _ rfl e
      simp only [eqToIso.inv]
      revert e h t
      generalize legOf Γ r (L.exitPoint (L.entryPoint p i)).1 = o
      intro t h e
      cases o <;> cases l <;>
        first
        | exact absurd rfl h
        | exact (congrArg (· ≫ _) (simpleMap_self _)).trans ((Category.id_comp _).trans
            ((congrArg (_ ≫ ·) (id_whiskerRight _ _)).trans (Category.comp_id _)))
    exact key ((exitWord_dartOf L hΓ hv l).trans (if_neg h)) _

/-- The list of an entry on the edge of a leg is its vector. -/
theorem entryVec_eq_rawVec (T : FusionTheory M) (l : Leg) {u a c : M}
    (t : Tree T (lab p) (legOf Γ r (L.entryPoint p i).1, true) u a c)
    {js : List (Σ a b c, T.V a b c)}
    (hjs : js = if legOf Γ r (L.entryPoint p i).1 = l then [t.junction T] else []) :
    simpleMap T (legLabel l u a c)
        (rawTop (pointLabel L lab) (entryWord L b.1 p (dartOf Γ r l) i) js
          (stateLeg l (t.state T))) ≫
      rawVec (pointLabel L lab) (entryWord L b.1 p (dartOf Γ r l) i) js
          (stateLeg l (t.state T)) ≫
        (entryIso L T lab hΓ hr hin hv l).inv ▷ simpleObj T (stateLeg l (t.state T)) =
      entryVec l t := by
  by_cases h : legOf Γ r (L.entryPoint p i).1 = l
  · rw [if_pos h] at hjs
    subst h hjs
    have key := entryVec_self t (pointLabel_splitEntry (lab := lab) hΓ hr hin hv)
      (entryObj_self L T lab hΓ hr hin hv).symm
    rw [entryIso, dif_pos rfl, ← Category.assoc,
      rawVec_eq_of_singleton (f := entryVec _ t) ((entryWord_dartOf L hΓ hv _).trans (if_pos rfl))
        rfl
        (entryObj_self L T lab hΓ hr hin hv) (by rw [← key]; simp)]
    simp [← comp_whiskerRight]
  · rw [if_neg h] at hjs
    subst hjs
    rw [entryIso, dif_neg h]
    have key : ∀ {W : List (Γ.SidePoint L.mid L.corner)}, W = [] →
        ∀ (e : entryObj T (lab p) (legOf Γ r (L.entryPoint p i).1) l =
          pointsObj T (pointLabel L lab) W),
        simpleMap T (legLabel l u a c)
            (rawTop (pointLabel L lab) W [] (stateLeg l (t.state T))) ≫
          rawVec (pointLabel L lab) W [] (stateLeg l (t.state T)) ≫
            (eqToIso e).inv ▷ simpleObj T (stateLeg l (t.state T)) = entryVec l t := by
      rintro _ rfl e
      simp only [eqToIso.inv]
      revert e h t
      generalize legOf Γ r (L.entryPoint p i).1 = o
      intro t h e
      cases o <;> cases l <;>
        first
        | exact absurd rfl h
        | exact (congrArg (· ≫ _) (simpleMap_self _)).trans ((Category.id_comp _).trans
            ((congrArg (_ ≫ ·) (id_whiskerRight _ _)).trans (Category.comp_id _)))
    exact key ((entryWord_dartOf L hΓ hv l).trans (if_neg h)) _

end Legs

section Trees

variable [Fintype E] [DecidableEq E] [DecidableEq V] {b : {dir : E → D // Γ.IsBranching dir}}
  (hΓ : Γ.IsTrivalent) {P : Type*} {L : PlaquetteCurves Γ P} {r : D} (hr : Γ.IsRoot b.1 r)
  (hin : b.1 (Γ.edge r) ≠ r) {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false)
  {w : Walk (legOf Γ r x.1, true) (legOf Γ r (L.exitPoint x).1, true)}
  (hw : w.steps.map (localOf Γ r) = (L.visitSteps b x).filterMap Sum.getLeft?)
include hΓ hr hin hx hw

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
/-- The amplitude of the family of a visit between trees: its matrix times the two weights. -/
theorem amplitude_visitFamily (B : T.Braiding) {s u a c : M}
    (t : Tree T s (legOf Γ r x.1, true) u a c)
    (t' : Tree T s (legOf Γ r (L.exitPoint x).1, true) u a c) :
    turnFactor B s (L.visitSteps b x) * w.phase B s *
      (visitFamily B s w).amplitude (t'.state T) (t.state T) (treeVec .root t t')
        (treeVec .fst t t') (treeVec .snd t t') =
      entryWeight t * L.visitMatrix T B b s x (treePair t') (treePair t) * exitWeight t' := by
  have h := congrArg scalarOf (smul_visitFamily_amplitude B hΓ hr hin hx hw t t')
  rw [scalarOf_smul, scalarOf_smul_id] at h
  refine Eq.trans ?_ h
  refine congrArg (fun z : ℂ => turnFactor B s (L.visitSteps b x) * w.phase B s * z) ?_
  simp only [SplitFamily.amplitude, treeVec, adjointHom_comp, adjointHom_whiskerLeft,
    Modular.adjointHom_associator_inv, Category.assoc]

end Trees

section Main

variable [Fintype E] [DecidableEq E] [DecidableEq V] {b : {dir : E → D // Γ.IsBranching dir}}
  (hΓ : Γ.IsTrivalent) {P : Type*} {L : PlaquetteCurves Γ P} {p : P} {lab : P → M} {r : D}
  (hr : Γ.IsRoot b.1 r) (hin : b.1 (Γ.edge r) ≠ r) {i : Fin (L.visitCount p)}
  (hv : Γ.vert (L.entryPoint p i).1 = Γ.vert r)
include hΓ hr hin hv

omit [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E] [DecidableEq V] in
/-- The point of a visit is that of its entry. -/
theorem visitPoint_entry :
    L.visitPoint b p (lab p) i = (lab p, decide (legOf Γ r (L.entryPoint p i).1 = .root)) := by
  have h := dir_dartOf_iff (Γ := Γ) hr hin (legOf Γ r (L.entryPoint p i).1)
  rw [dartOf_legOf hΓ hv] at h
  simp [visitPoint, h]

omit [Fintype M] [DecidableEq M] [Fintype E] [DecidableEq E] [DecidableEq V] in
/-- The point of the next visit is that of the exit. -/
theorem visitPoint_exit :
    L.visitPoint b p (lab p) (i + 1) =
      (lab p, decide (legOf Γ r (L.exitPoint (L.entryPoint p i)).1 ≠ .root)) := by
  have hside := L.entryPoint_side p i
  have h := dir_dartOf_iff (Γ := Γ) hr hin (legOf Γ r (L.exitPoint (L.entryPoint p i)).1)
  rw [dartOf_legOf hΓ ((L.vert_exitPoint hside).trans hv)] at h
  have hz : (L.entryPoint p (i + 1)).1 = Γ.flip (L.exitPoint (L.entryPoint p i)).1 := by
    rw [L.entryPoint_succ, L.nextEntry_dart hside]
  simp only [visitPoint, hz, Γ.edge_flip_apply]
  refine Prod.ext rfl ?_
  simp only [← decide_not, decide_eq_decide]
  exact ⟨fun e => h.1 (Decidable.not_not.1 fun e' => e (b.2.dir_edge_eq_flip e')),
    fun e e' => Γ.flip_ne _ (e'.symm.trans (h.2 e))⟩

omit [Fintype E] [DecidableEq E] [DecidableEq V] hr hin in
/-- The junctions of a visit on the edge of a leg. -/
theorem endJunctions_dartOf (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c) (l : Leg) :
    visitExitJunctions L arr (dartOf Γ r l) i =
        (if legOf Γ r (L.exitPoint (L.entryPoint p i)).1 = l then [arr i] else []) ∧
      visitEntryJunctions L dep (dartOf Γ r l) i =
        (if legOf Γ r (L.entryPoint p i).1 = l then [dep i] else []) := by
  have hz := (L.vert_exitPoint (L.entryPoint_side p i)).trans hv
  refine ⟨if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl,
    if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl⟩
  · rw [h, legOf_dartOf hΓ]
  · rw [← h, dartOf_legOf hΓ hz]
  · rw [h, legOf_dartOf hΓ]
  · rw [← h, dartOf_legOf hΓ hv]

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
/-- The changes to the words of the exit and of the entry are unitary. -/
theorem adjointHom_exitIso_entryIso (T : FusionTheory M) (l : Leg) :
    adjointHom (exitIso L T lab hΓ hr hin hv l).hom = (exitIso L T lab hΓ hr hin hv l).inv ∧
      adjointHom (entryIso L T lab hΓ hr hin hv l).hom =
        (entryIso L T lab hΓ hr hin hv l).inv := by
  constructor <;> simp only [exitIso, entryIso] <;> split <;>
    simp [adjointHom_comp, adjointHom_eqToHom, adjointHom_rightUnitor_inv]

variable (B : T.Braiding)
  {w : Walk (legOf Γ r (L.entryPoint p i).1, true)
    (legOf Γ r (L.exitPoint (L.entryPoint p i)).1, true)}
  (hw : w.steps.map (localOf Γ r) = (L.visitSteps b (L.entryPoint p i)).filterMap Sum.getLeft?)
include hw

omit [Fintype E] [DecidableEq E] [DecidableEq V] hw in
/-- Where on the edge of every leg the vectors of the junctions meet two states without vanishing,
the junctions and the states are those of trees that enter and leave. -/
theorem exists_trees_of_visitVec_leg_ne_zero (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c)
    {y' y : Σ a b c, T.V a b c}
    (hleg : ∀ l : Leg, simpleMap T (stateLeg l y') _ ≫
      visitVec L b.1 p lab dep arr (dartOf Γ r l) i (stateLeg l y) ≫
        ((exitIso L T lab hΓ hr hin hv l).inv ⊗ₘ (entryIso L T lab hΓ hr hin hv l).inv) ▷
          simpleObj T (stateLeg l y) ≠ 0) :
    ∃ (u a c : M) (t : Tree T (lab p) (legOf Γ r (L.entryPoint p i).1, true) u a c)
      (t' : Tree T (lab p) (legOf Γ r (L.exitPoint (L.entryPoint p i)).1, true) u a c),
      treePair t = (y, dep i) ∧ treePair t' = (y', arr i) := by
  have hk : ∀ l : Leg, ∀ {W W' : List (Γ.SidePoint L.mid L.corner)}
      {js ks : List (Σ a b c, T.V a b c)},
      exitWord L b.1 p (dartOf Γ r l) i = W → entryWord L b.1 p (dartOf Γ r l) i = W' →
      visitExitJunctions L arr (dartOf Γ r l) i = js →
      visitEntryJunctions L dep (dartOf Γ r l) i = ks →
      stateLeg l y' = rawTop (pointLabel L lab) W js
          (rawTop (pointLabel L lab) W' ks (stateLeg l y)) ∧
        rawVec (pointLabel L lab) W js (rawTop (pointLabel L lab) W' ks (stateLeg l y)) ≠ 0 ∧
        rawVec (pointLabel L lab) W' ks (stateLeg l y) ≠ 0 := by
    rintro l _ _ _ _ rfl rfl rfl rfl
    refine ⟨by_contra fun e => hleg l ?_, fun e => hleg l ?_, fun e => hleg l ?_⟩
    · rw [simpleMap_of_ne e, Limits.zero_comp]
    · simp [visitVec, pairVec, e]
    · simp [visitVec, pairVec, e]
  let k : Leg → M := fun l => rawTop (pointLabel L lab) (entryWord L b.1 p (dartOf Γ r l) i)
    (visitEntryJunctions L dep (dartOf Γ r l) i) (stateLeg l y)
  have hentry : ∀ l, legOf Γ r (L.entryPoint p i).1 ≠ l → k l = stateLeg l y :=
      fun l h => by
    simp only [k]
    rw [entryWord_dartOf L hΓ hv l, (endJunctions_dartOf hΓ hv dep arr l).2, if_neg h, if_neg h]
    rfl
  have hexit : ∀ l, legOf Γ r (L.exitPoint (L.entryPoint p i)).1 ≠ l →
      k l = stateLeg l y' :=
    fun l h => ((hk l (by rw [exitWord_dartOf L hΓ hv l, if_neg h]) rfl
      (by rw [(endJunctions_dartOf hΓ hv dep arr l).1, if_neg h]) rfl).1).symm
  -- the entry
  have hi₀ := hk (legOf Γ r (L.entryPoint p i).1) rfl
    (by rw [entryWord_dartOf L hΓ hv, if_pos rfl]) rfl
    (by rw [(endJunctions_dartOf hΓ hv dep arr _).2, if_pos rfl])
  obtain ⟨hs, hright⟩ := of_rawVec_singleton_ne_zero hi₀.2.2
  rw [pointLabel_splitEntry hΓ hr hin hv] at hs hright
  have hkl : k (legOf Γ r (L.entryPoint p i).1) =
      rawLeft (lab p, decide (legOf Γ r (L.entryPoint p i).1 = .root)) (dep i) := by
    simp only [k]
    rw [entryWord_dartOf L hΓ hv, (endJunctions_dartOf hΓ hv dep arr _).2, if_pos rfl,
      if_pos rfl]
    change rawLeft (pointLabel L lab _) _ = _
    rw [pointLabel_splitEntry hΓ hr hin hv]
  obtain ⟨t, ht⟩ := exists_entryTree hs hright hkl hentry
  -- the exit
  have ho := hk (legOf Γ r (L.exitPoint (L.entryPoint p i)).1)
    (by rw [exitWord_dartOf L hΓ hv, if_pos rfl]) rfl
    (by rw [(endJunctions_dartOf hΓ hv dep arr _).1, if_pos rfl]) rfl
  obtain ⟨hs', hright'⟩ := of_rawVec_singleton_ne_zero ho.2.1
  have htop := ho.1.symm
  change rawLeft _ _ = _ at htop
  rw [pointLabel_splitExit hΓ hr hin hv] at hs' hright' htop
  obtain ⟨t', ht'⟩ := exists_exitTree hs' htop hright'.symm hexit
  exact ⟨_, _, _, t, t', ht, ht'⟩

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
/-- **A visit at a splitting vertex in the junctions of its points**: the scaled family of its
walk has as matrix the fitted factor times the bends at the two ends. -/
theorem smul_frameMatrix_visitFamily (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c) :
    (turnFactor B (lab p) (L.visitSteps b (L.entryPoint p i)) * w.phase B (lab p)) •
      (visitFamily B (lab p) w).frameMatrix false
        (fun a => visitVec L b.1 p lab dep arr (dartOf Γ r .root) i a ≫
          ((exitIso L T lab hΓ hr hin hv .root).inv ⊗ₘ
            (entryIso L T lab hΓ hr hin hv .root).inv) ▷ simpleObj T a)
        (fun a => visitVec L b.1 p lab dep arr (dartOf Γ r .fst) i a ≫
          ((exitIso L T lab hΓ hr hin hv .fst).inv ⊗ₘ
            (entryIso L T lab hΓ hr hin hv .fst).inv) ▷ simpleObj T a)
        (fun a => visitVec L b.1 p lab dep arr (dartOf Γ r .snd) i a ≫
          ((exitIso L T lab hΓ hr hin hv .snd).inv ⊗ₘ
            (entryIso L T lab hΓ hr hin hv .snd).inv) ▷ simpleObj T a) =
      visitWeight T b L p (lab p) dep arr i • L.fittedFactor T B b p (lab p) dep arr i := by
  have hside := L.entryPoint_side p i
  ext y' y
  simp only [Matrix.smul_apply, smul_eq_mul, SplitFamily.frameMatrix, Matrix.of_apply, cond_false]
  by_cases htr : ∃ (u a c : M) (t : Tree T (lab p) (legOf Γ r (L.entryPoint p i).1, true) u a c)
      (t' : Tree T (lab p) (legOf Γ r (L.exitPoint (L.entryPoint p i)).1, true) u a c),
      treePair t = (y, dep i) ∧ treePair t' = (y', arr i)
  · obtain ⟨u, a, c, t, t', ht, ht'⟩ := htr
    obtain ⟨hy, hdep⟩ : t.state T = y ∧ t.junction T = dep i := Prod.ext_iff.1 ht
    obtain ⟨hy', harr⟩ : t'.state T = y' ∧ t'.junction T = arr i := Prod.ext_iff.1 ht'
    subst hy hy'
    have hl : ∀ l : Leg, simpleMap T (stateLeg l (t'.state T)) _ ≫
        visitVec L b.1 p lab dep arr (dartOf Γ r l) i (stateLeg l (t.state T)) ≫
          ((exitIso L T lab hΓ hr hin hv l).inv ⊗ₘ (entryIso L T lab hΓ hr hin hv l).inv) ▷
            simpleObj T (stateLeg l (t.state T)) = treeVec l t t' := by
      intro l
      obtain ⟨he, hn⟩ := endJunctions_dartOf hΓ hv dep arr l
      refine stackedPair_comp (k := legLabel l u a c) _ _ _ _ ?_
        (exitVec_eq_rawVec hΓ hr hin hv T l t' (by rw [he, harr]))
        (entryVec_eq_rawVec hΓ hr hin hv T l t (by rw [hn, hdep]))
      rw [entryWord_dartOf L hΓ hv l, hn]
      by_cases h : legOf Γ r (L.entryPoint p i).1 = l
      · subst h
        rw [if_pos rfl, if_pos rfl, ← hdep]
        change rawLeft (pointLabel L lab _) _ = _
        rw [pointLabel_splitEntry hΓ hr hin hv]
        exact rawLeft_entryTree t
      · rw [if_neg h, if_neg h]
        exact stateLeg_tree t h
    have key := amplitude_visitFamily hΓ hr hin hside hw B t t'
    rw [← hl .root, ← hl .fst, ← hl .snd] at key
    refine key.trans ?_
    have hfit : (dep i).1 = lab p ∧ stateLabel Γ b.1 (t.state T) (L.entryPoint p i).1 =
        if b.1 (Γ.edge (L.entryPoint p i).1) = (L.entryPoint p i).1 then (dep i).2.2.1
          else (dep i).2.1 := by
      have h := (fits_treePair hΓ hr hin t).1
      rw [seenPos_legOf hΓ hr hin hv] at h
      rw [← hdep]
      exact (fits_dart_iff _ _ _).1 h
    rw [fittedFactor, Matrix.of_apply, if_pos hfit, visitFactor, Matrix.of_apply, visitWeight,
      visitPoint_entry hΓ hr hin hv, visitPoint_exit hΓ hr hin hv, entryWeight_eq, exitWeight_eq,
      ← hdep, ← harr]
    simp only [treePair]
    ring
  · have hR : L.fittedFactor T B b p (lab p) dep arr i y' y = 0 := by
      by_contra h
      obtain ⟨hf, hne⟩ := of_fittedFactor_ne_zero h
      rw [visitFactor, Matrix.of_apply] at hne
      exact htr (exists_treePair_of_visitMatrix_ne_zero B hΓ hr hin hside hv hf hne)
    rw [hR, mul_zero]
    refine mul_eq_zero_of_right _ (by_contra fun hne => htr ?_)
    -- a non-zero vector on the edge of a leg
    have hleg : ∀ l : Leg, simpleMap T (stateLeg l y') _ ≫
        visitVec L b.1 p lab dep arr (dartOf Γ r l) i (stateLeg l y) ≫
          ((exitIso L T lab hΓ hr hin hv l).inv ⊗ₘ (entryIso L T lab hΓ hr hin hv l).inv) ▷
            simpleObj T (stateLeg l y) ≠ 0 := by
      intro l h0
      apply hne
      cases l <;> simp only [stateLeg, legLabel] at h0 <;>
        simp [SplitFamily.amplitude, h0, adjointHom_zero]
    exact exists_trees_of_visitVec_leg_ne_zero hΓ hr hin hv dep arr hleg

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
/-- **A layer that is the family of a visit** on the words of its exit and its entry has the
fitted factor times the bends as matrix. -/
theorem frameMatrix_eq_of_visitFamily (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c)
    {μ : SplitFamily
      (pointsObj T (pointLabel L lab) (exitWord L b.1 p (dartOf Γ r .root) i) ⊗
        pointsObj T (pointLabel L lab) (entryWord L b.1 p (dartOf Γ r .root) i))
      (pointsObj T (pointLabel L lab) (exitWord L b.1 p (dartOf Γ r .fst) i) ⊗
        pointsObj T (pointLabel L lab) (entryWord L b.1 p (dartOf Γ r .fst) i))
      (pointsObj T (pointLabel L lab) (exitWord L b.1 p (dartOf Γ r .snd) i) ⊗
        pointsObj T (pointLabel L lab) (entryWord L b.1 p (dartOf Γ r .snd) i))}
    (h : ∀ A A', ((exitIso L T lab hΓ hr hin hv .root).hom ⊗ₘ
          (entryIso L T lab hΓ hr hin hv .root).hom) ▷ (A ⊗ A') ≫ μ.app A A' =
      (turnFactor B (lab p) (L.visitSteps b (L.entryPoint p i)) * w.phase B (lab p)) •
        ((visitFamily B (lab p) w).app A A' ≫
          ((((exitIso L T lab hΓ hr hin hv .fst).hom ⊗ₘ
              (entryIso L T lab hΓ hr hin hv .fst).hom) ▷ A) ⊗ₘ
            (((exitIso L T lab hΓ hr hin hv .snd).hom ⊗ₘ
              (entryIso L T lab hΓ hr hin hv .snd).hom) ▷ A')))) :
    μ.frameMatrix false (visitVec L b.1 p lab dep arr (dartOf Γ r .root) i)
        (visitVec L b.1 p lab dep arr (dartOf Γ r .fst) i)
        (visitVec L b.1 p lab dep arr (dartOf Γ r .snd) i) =
      visitWeight T b L p (lab p) dep arr i • L.fittedFactor T B b p (lab p) dep arr i := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  let c : ℂ := turnFactor B (lab p) (L.visitSteps b (L.entryPoint p i)) * w.phase B (lab p)
  let ν : SplitFamily
      (exitObj T (lab p) (legOf Γ r (L.exitPoint (L.entryPoint p i)).1) .root ⊗
        entryObj T (lab p) (legOf Γ r (L.entryPoint p i).1) .root)
      (exitObj T (lab p) (legOf Γ r (L.exitPoint (L.entryPoint p i)).1) .fst ⊗
        entryObj T (lab p) (legOf Γ r (L.entryPoint p i).1) .fst)
      (exitObj T (lab p) (legOf Γ r (L.exitPoint (L.entryPoint p i)).1) .snd ⊗
        entryObj T (lab p) (legOf Γ r (L.entryPoint p i).1) .snd) :=
    ⟨fun A A' => c • (visitFamily B (lab p) w).app A A', fun f g => by
      rw [Linear.comp_smul, Linear.smul_comp, (visitFamily B (lab p) w).naturality]⟩
  have hscale : ∀ {tr t₁ t₂ : M → M}
      (vr : ∀ a, simpleObj T (tr a) ⟶ _ ⊗ simpleObj T a)
      (v₁ : ∀ a, simpleObj T (t₁ a) ⟶ _ ⊗ simpleObj T a)
      (v₂ : ∀ a, simpleObj T (t₂ a) ⟶ _ ⊗ simpleObj T a),
      ν.frameMatrix false vr v₁ v₂ =
        c • (visitFamily B (lab p) w).frameMatrix false vr v₁ v₂ := by
    intro _ _ _ vr v₁ v₂
    ext y' y
    simp [SplitFamily.frameMatrix, SplitFamily.amplitude, ν, scalarOf_smul]
  have hu : ∀ l, ((exitIso L T lab hΓ hr hin hv l).hom ⊗ₘ
      (entryIso L T lab hΓ hr hin hv l).hom) ≫
        adjointHom ((exitIso L T lab hΓ hr hin hv l).hom ⊗ₘ
          (entryIso L T lab hΓ hr hin hv l).hom) = 𝟙 _ := fun l => by
    rw [adjointHom_tensorHom, tensorHom_comp_tensorHom,
      (adjointHom_exitIso_entryIso hΓ hr hin hv T l).1,
      (adjointHom_exitIso_entryIso hΓ hr hin hv T l).2,
      Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id]
  have hvec : ∀ l, visitVec L b.1 p lab dep arr (dartOf Γ r l) i = fun a =>
      (visitVec L b.1 p lab dep arr (dartOf Γ r l) i a ≫
        ((exitIso L T lab hΓ hr hin hv l).inv ⊗ₘ (entryIso L T lab hΓ hr hin hv l).inv) ▷
          simpleObj T a) ≫
        ((exitIso L T lab hΓ hr hin hv l).hom ⊗ₘ (entryIso L T lab hΓ hr hin hv l).hom) ▷
          simpleObj T a := fun l => funext fun a => by
    rw [Category.assoc, ← comp_whiskerRight, tensorHom_comp_tensorHom, Iso.inv_hom_id,
      Iso.inv_hom_id, id_tensorHom_id, id_whiskerRight, Category.comp_id]
  rw [hvec .root, hvec .fst, hvec .snd, ← smul_frameMatrix_visitFamily hΓ hr hin hv B hw dep arr,
    ← hscale]
  exact SplitFamily.frameMatrix_of_intertwines (ν := ν)
    (fun A A' => by rw [h A A', ← Linear.smul_comp]) (hu .fst) (hu .snd) false _ _ _

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
open Classical in
/-- **The layer of a visit at a splitting vertex**: where the open vertex of the visit is the
scaled family in the combed exit and entry, the combed layer has the fitted factor times the
bends as matrix. -/
theorem frameMatrix_combedLayer_of_visitFamily
    (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c)
    (h : ∀ A A', (((exitIso L T lab hΓ hr hin hv .root).hom ⊗ₘ
            (entryIso L T lab hΓ hr hin hv .root).hom) ≫
          combedVisit L b.2 i.isLt T lab B) ▷ (A ⊗ A') ≫
          (visitLayer L T lab B p b.1 r false i).app A A' =
      (turnFactor B (lab p) (L.visitSteps b (L.entryPoint p i)) * w.phase B (lab p)) •
        ((visitFamily B (lab p) w).app A A' ≫
          ((((((exitIso L T lab hΓ hr hin hv .fst).hom ⊗ₘ
              (entryIso L T lab hΓ hr hin hv .fst).hom) ≫ combedVisit L b.2 i.isLt T lab B) ≫
              eqToHom (congrArg (fun d => visitBundle L T lab p b.1 d i)
                (show dartOf Γ r .fst = Γ.firstLeg b.1 r from (if_neg hin).symm))) ▷ A) ⊗ₘ
            (((((exitIso L T lab hΓ hr hin hv .snd).hom ⊗ₘ
              (entryIso L T lab hΓ hr hin hv .snd).hom) ≫ combedVisit L b.2 i.isLt T lab B) ≫
              eqToHom (congrArg (fun d => visitBundle L T lab p b.1 d i)
                (show dartOf Γ r .snd = Γ.secondLeg b.1 r from (if_neg hin).symm))) ▷ A')))) :
    (combedLayer T L b lab B p r false i).frameMatrix false (visitVec L b.1 p lab dep arr r i)
        (visitVec L b.1 p lab dep arr (Γ.firstLeg b.1 r) i)
        (visitVec L b.1 p lab dep arr (Γ.secondLeg b.1 r) i) =
      visitWeight T b L p (lab p) dep arr i • L.fittedFactor T B b p (lab p) dep arr i := by
  have key : ∀ {d₁ d₂ : D} (e₁ : dartOf Γ r .fst = d₁) (e₂ : dartOf Γ r .snd = d₂)
      (ν : SplitFamily (visitBundle L T lab p b.1 r i) (visitBundle L T lab p b.1 d₁ i)
        (visitBundle L T lab p b.1 d₂ i)),
      (∀ A A', (((exitIso L T lab hΓ hr hin hv .root).hom ⊗ₘ
            (entryIso L T lab hΓ hr hin hv .root).hom) ≫
          combedVisit L b.2 i.isLt T lab B) ▷ (A ⊗ A') ≫ ν.app A A' =
        (turnFactor B (lab p) (L.visitSteps b (L.entryPoint p i)) * w.phase B (lab p)) •
          ((visitFamily B (lab p) w).app A A' ≫
            ((((((exitIso L T lab hΓ hr hin hv .fst).hom ⊗ₘ
                (entryIso L T lab hΓ hr hin hv .fst).hom) ≫ combedVisit L b.2 i.isLt T lab B) ≫
                eqToHom (congrArg (fun d => visitBundle L T lab p b.1 d i) e₁)) ▷ A) ⊗ₘ
              (((((exitIso L T lab hΓ hr hin hv .snd).hom ⊗ₘ
                (entryIso L T lab hΓ hr hin hv .snd).hom) ≫ combedVisit L b.2 i.isLt T lab B) ≫
                eqToHom (congrArg (fun d => visitBundle L T lab p b.1 d i) e₂)) ▷ A')))) →
      (ν.restrict (combedVisit L b.2 i.isLt T lab B)
          (adjointHom (combedVisit L b.2 i.isLt T lab B))
          (adjointHom (combedVisit L b.2 i.isLt T lab B))).frameMatrix false
          (visitVec L b.1 p lab dep arr r i) (visitVec L b.1 p lab dep arr d₁ i)
          (visitVec L b.1 p lab dep arr d₂ i) =
        visitWeight T b L p (lab p) dep arr i • L.fittedFactor T B b p (lab p) dep arr i := by
    intro d₁ d₂ e₁ e₂ ν hν
    subst e₁ e₂
    refine frameMatrix_eq_of_visitFamily hΓ hr hin hv B hw dep arr fun A A' => ?_
    refine SplitFamily.restrict_intertwines (hν A A') ?_ ?_ <;>
      simp [(combedVisit_unitary L b.2 i.isLt T lab B).1]
  exact key (if_neg hin).symm (if_neg hin).symm _ h

end Main

end Modular

end LatticeConjectures
