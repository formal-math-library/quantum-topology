/-
The vectors of a visit at a fusion vertex.
-/
import Canon.Lemmas.LatticeConjectures.Modular.FusionVisitEnds
import Canon.Lemmas.LatticeConjectures.Modular.LoopChain
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.BridgeNetwork
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.BridgeWeights
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitIdle
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitVectors

/-!
# A visit at a fusion vertex in the junctions of its edges

In the junctions with which a visit enters and leaves, read on the points in the order of time,
a layer that is the family of a visit at a fusion vertex has as matrix the fitted factor of the
visit times the bends of its two ends and the ratio of the weights of the new and the old state.

## Main results

* `LatticeConjectures.Modular.visitVec_dart`: the vectors of a visit in the junctions of trees.
* `LatticeConjectures.Modular.exists_trees_of_visitVec_ne_zero`: they vanish otherwise.
* `LatticeConjectures.Modular.frameMatrix_fusionVisit`: the matrix.
* `LatticeConjectures.Modular.frameMatrix_combedLayer_of_fusionVisitFamily`: that of the layer of
  a visit on the words of its exit and its entry.
-/

open CategoryTheory MonoidalCategory FusionTheory FusionTheory.SplittingVertex CombinatorialMapB

universe u w

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The point of a string `s` that enters a fusion vertex across the leg `l`, seen from the tail
of its edge. -/
abbrev fusionEntryPoint (s : M) (l : Leg) : M × Bool := (s, !decide (l = Leg.root))

/-- The point of a string `s` that leaves a fusion vertex across the leg `l`. -/
abbrev fusionExitPoint (s : M) (l : Leg) : M × Bool := (s, decide (l = Leg.root))

/-- The plain junction of a junction beside the gap on its right. -/
theorem rawStep_raw_self {p : M × Bool} {g h : M} (φ : Step T p g h) :
    simpleMap T g (rawLeft p (Junction.raw ⟨p, g, h, φ⟩)) ≫
        rawStep p (Junction.raw ⟨p, g, h, φ⟩) h = stepVec φ ≫ 𝟙 (pointObj T p) ▷ simpleObj T h := by
  rw [rawStep_raw, simpleMap_self]
  simp

/-- The junction of a leaving point beside the label outside it. -/
theorem rawStep_exit : ∀ {s : M} {o : Leg} {u a b : M}
    (t : FusionVertex.Tree T s (o, true) u a b)
    (e : entryObj T s o o = pointObj T (fusionExitPoint s o)),
    simpleMap T (stateLeg o (FusionVertex.place T s t).1)
        (rawLeft (fusionExitPoint s o) (FusionVertex.place T s t).2) ≫
      rawStep (fusionExitPoint s o) (FusionVertex.place T s t).2 (legLabel o u a b) =
      pointExitVec o t ≫ eqToHom e ▷ _ := by
  intro s o u a b t e
  rcases o with _ | _ | _ <;> obtain ⟨d, φ, x⟩ := t
  · exact rawStep_raw_self (p := (s, true)) (g := d) (h := u) φ
  · exact rawStep_raw_self (p := (s, false)) (g := d) (h := a) φ
  · exact rawStep_raw_self (p := (s, false)) (g := d) (h := b) φ

/-- The junction of an entering point beside the old label. -/
theorem rawStep_entry : ∀ {s : M} {i : Leg} {u a b : M}
    (t : FusionVertex.Tree T s (i, true) u a b)
    (e : exitObj T s i i = pointObj T (fusionEntryPoint s i)),
    simpleMap T (legLabel i u a b)
        (rawLeft (fusionEntryPoint s i) (FusionVertex.place T s t).2) ≫
      rawStep (fusionEntryPoint s i) (FusionVertex.place T s t).2
        (stateLeg i (FusionVertex.place T s t).1) =
      pointEntryVec i t ≫ eqToHom e ▷ _ := by
  intro s i u a b t e
  rcases i with _ | _ | _ <;> obtain ⟨d, φ, x⟩ := t
  · exact rawStep_raw_self (p := (s, false)) (g := u) (h := d) φ
  · exact rawStep_raw_self (p := (s, true)) (g := a) (h := d) φ
  · exact rawStep_raw_self (p := (s, true)) (g := b) (h := d) φ

/-- The bend of an entry over the weight of the old state. -/
theorem bendRatio_entry_div {s u a b : M} : ∀ {i : Leg}
    (t : FusionVertex.Tree T s (i, true) u a b),
    bendRatio (fusionEntryPoint s i) (FusionVertex.place T s t).2 /
        (fusionVertexWeight T ((FusionVertex.place T s t).1.1, (FusionVertex.place T s t).1.2.1,
          (FusionVertex.place T s t).1.2.2.1) : ℂ) =
      fusionEntryWeight t / (fusionVertexWeight T (a, b, u) : ℂ) := by
  intro i t
  have hn : ∀ x : M, (√(T.qdim x) : ℂ) ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (T.qdim_pos x))
  have hd : ∀ x y : M, (√(T.qdim x / T.qdim y) : ℂ) = (√(T.qdim x) : ℂ) / √(T.qdim y) :=
    fun x y => by rw [Real.sqrt_div (T.qdim_pos x).le, Complex.ofReal_div]
  have hw : ∀ x y z : M, (fusionVertexWeight T (x, y, z) : ℂ) =
      (√(T.qdim x) : ℂ) * √(T.qdim y) / √(T.qdim z) := fun x y z => by
    rw [fusionVertexWeight, Real.sqrt_div (mul_pos (T.qdim_pos x) (T.qdim_pos y)).le,
      Real.sqrt_mul (T.qdim_pos x).le, Complex.ofReal_div, Complex.ofReal_mul]
  rcases i with _ | _ | _ <;> obtain ⟨d, φ, x⟩ := t <;>
    simp only [bendRatio, fusionEntryWeight, FusionVertex.place, hd, hw, decide_true, decide_false,
      Bool.not_true, Bool.not_false, cond_true, cond_false, reduceCtorEq] <;>
    have := hn d <;> have := hn u <;> have := hn a <;> have := hn b <;>
    field_simp

/-- The weight of the new state over the bend of an exit. -/
theorem div_bendRatio_exit {s u a b : M} : ∀ {o : Leg}
    (t : FusionVertex.Tree T s (o, true) u a b),
    (fusionVertexWeight T ((FusionVertex.place T s t).1.1, (FusionVertex.place T s t).1.2.1,
          (FusionVertex.place T s t).1.2.2.1) : ℂ) /
        bendRatio (fusionExitPoint s o) (FusionVertex.place T s t).2 =
      (fusionVertexWeight T (a, b, u) : ℂ) * fusionExitWeight t := by
  intro o t
  have hn : ∀ x : M, (√(T.qdim x) : ℂ) ≠ 0 := fun x =>
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (T.qdim_pos x))
  have hd : ∀ x y : M, (√(T.qdim x / T.qdim y) : ℂ) = (√(T.qdim x) : ℂ) / √(T.qdim y) :=
    fun x y => by rw [Real.sqrt_div (T.qdim_pos x).le, Complex.ofReal_div]
  have hw : ∀ x y z : M, (fusionVertexWeight T (x, y, z) : ℂ) =
      (√(T.qdim x) : ℂ) * √(T.qdim y) / √(T.qdim z) := fun x y z => by
    rw [fusionVertexWeight, Real.sqrt_div (mul_pos (T.qdim_pos x) (T.qdim_pos y)).le,
      Real.sqrt_mul (T.qdim_pos x).le, Complex.ofReal_div, Complex.ofReal_mul]
  rcases o with _ | _ | _ <;> obtain ⟨d, φ, x⟩ := t <;>
    simp only [bendRatio, fusionExitWeight, FusionVertex.place, hd, hw, decide_true, decide_false,
      cond_true, cond_false, reduceCtorEq, div_one, mul_one] <;>
    have := hn d <;> have := hn u <;> have := hn a <;> have := hn b <;>
    field_simp

/-- Off the leg of an exit the junction is that of no string. -/
theorem pointExitVec_of_ne : ∀ {s : M} {o : Leg} {u a b : M}
    (t : FusionVertex.Tree T s (o, true) u a b) {l : Leg}, o ≠ l →
    ∀ e : entryObj T s o l = 𝟙_ T.Obj,
      simpleMap T (stateLeg l (FusionVertex.place T s t).1) (legLabel l u a b) ≫ (λ_ _).inv =
        pointExitVec l t ≫ eqToHom e ▷ _ := by
  intro s o u a b t l h e
  have key : ∀ k : M, simpleMap T k k ≫ (λ_ (simpleObj T k)).inv =
      (λ_ (simpleObj T k)).inv ≫ 𝟙 (𝟙_ T.Obj) ▷ simpleObj T k := fun k => by simp [simpleMap_self]
  rcases o with _ | _ | _ <;> rcases l with _ | _ | _ <;> obtain ⟨d, φ, x⟩ := t <;>
    first
      | exact absurd rfl h
      | exact key _

/-- Off the leg of an entry the junction is that of no string. -/
theorem pointEntryVec_of_ne : ∀ {s : M} {i : Leg} {u a b : M}
    (t : FusionVertex.Tree T s (i, true) u a b) {l : Leg}, i ≠ l →
    ∀ e : exitObj T s i l = 𝟙_ T.Obj,
      simpleMap T (legLabel l u a b) (stateLeg l (FusionVertex.place T s t).1) ≫ (λ_ _).inv =
        pointEntryVec l t ≫ eqToHom e ▷ _ := by
  intro s i u a b t l h e
  have key : ∀ k : M, simpleMap T k k ≫ (λ_ (simpleObj T k)).inv =
      (λ_ (simpleObj T k)).inv ≫ 𝟙 (𝟙_ T.Obj) ▷ simpleObj T k := fun k => by simp [simpleMap_self]
  rcases i with _ | _ | _ <;> rcases l with _ | _ | _ <;> obtain ⟨d, φ, x⟩ := t <;>
    first
      | exact absurd rfl h
      | exact key _

/-- The gap outside an entering point is the label outside it. -/
theorem rawLeft_fusionEntryPoint : ∀ {s : M} {i : Leg} {u a b : M}
    (t : FusionVertex.Tree T s (i, true) u a b),
    rawLeft (fusionEntryPoint s i) (FusionVertex.place T s t).2 = legLabel i u a b := by
  intro s i u a b t
  rcases i with _ | _ | _ <;> obtain ⟨d, φ, x⟩ := t <;> rfl

/-- Off the leg of an entry the state shows the label outside it. -/
theorem stateLeg_entry_of_ne : ∀ {s : M} {i : Leg} {u a b : M}
    (t : FusionVertex.Tree T s (i, true) u a b) {l : Leg}, i ≠ l →
    stateLeg l (FusionVertex.place T s t).1 = legLabel l u a b := by
  intro s i u a b t l h
  rcases i with _ | _ | _ <;> rcases l with _ | _ | _ <;> obtain ⟨d, φ, x⟩ := t <;>
    simp_all [FusionVertex.place]

/-- The weights of the ends of a visit at a fusion vertex are real. -/
theorem star_fusionWeights {s u a c : M} {l l' : Leg}
    (t : FusionVertex.Tree T s (l, true) u a c) (t' : FusionVertex.Tree T s (l', true) u a c) :
    star (fusionEntryWeight t) = fusionEntryWeight t ∧
      star (fusionExitWeight t') = fusionExitWeight t' := by
  constructor
  · cases l <;> simp [fusionEntryWeight]
  · cases l' <;> simp [fusionExitWeight]

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {p : P} {b : {dir : E → D // Γ.IsBranching dir}}
  {dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c}
  (hΓ : Γ.IsTrivalent) {r : D} (hr : Γ.IsRoot b.1 r) (ho : b.1 (Γ.edge r) = r)
  {i : Fin (L.visitCount p)} (hv : Γ.vert (L.entryPoint p i).1 = Γ.vert r)
include hΓ

omit [Fintype M] [DecidableEq M] in
/-- A dart at a vertex is the dart of its leg. -/
theorem dart_eq_iff {d : D} (hd : Γ.vert d = Γ.vert r) (l : Leg) :
    d = FusionVertex.dart Γ r l ↔ FusionVertex.leg Γ r d = l :=
  ⟨fun h => by rw [h, leg_dart hΓ], fun h => by rw [← h, FusionVertex.dart_leg hΓ hd]⟩

include hr ho

/-- The label of a dart of a fusion vertex in a state. -/
theorem stateLabel_dart (y : Σ a b c, T.V a b c) (l : Leg) :
    stateLabel Γ b.1 y (FusionVertex.dart Γ r l) = stateLeg l y := by
  have r1 := (FusionVertex.not_isRoot_legs hΓ hr).1
  have r2 := (FusionVertex.not_isRoot_legs hΓ hr).2
  have o1 : ¬ b.1 (Γ.edge (Γ.rot r)) = Γ.rot r := hr.1.1 ho
  have o2 : ¬ b.1 (Γ.edge (Γ.rot (Γ.rot r))) = Γ.rot (Γ.rot r) := hr.2.1 ho
  cases l <;> simp [FusionVertex.dart, stateLabel, hr, r1, r2, o1, o2, hΓ.rot_rot_rot]

omit hΓ in
/-- The labels of a junction at the mirror of the middle of a leg. -/
theorem labels_seenPos (s : M) (l : Leg) (j : Σ a b c, T.V a b c) :
    T.stringLabel Γ b (FusionVertex.seenPos Γ r (l, true)) j = j.1 ∧
      T.innerLabel Γ b (FusionVertex.seenPos Γ r (l, true)) j =
        rawRight (fusionEntryPoint s l) j ∧
      T.outerLabel Γ b (FusionVertex.seenPos Γ r (l, true)) j =
        rawLeft (fusionEntryPoint s l) j ∧
      T.outerLabel Γ b (FusionVertex.seenPos Γ r (l, true)) j =
        rawRight (fusionExitPoint s l) j := by
  have o1 : ¬ b.1 (Γ.edge (Γ.rot r)) = Γ.rot r := hr.1.1 ho
  have o2 : ¬ b.1 (Γ.edge (Γ.rot (Γ.rot r))) = Γ.rot (Γ.rot r) := hr.2.1 ho
  cases l <;> simp [FusionVertex.seenPos, FusionVertex.dart, stringLabel, innerLabel, outerLabel,
    rawLeft, rawRight, ho, o1, o2]

/-- The label outside an end at the mirror of the middle of a leg. -/
theorem frameLabel_seenPos (i₀ l : Leg) (X : FusionVertex.Pairs T) :
    T.frameLabel Γ b (FusionVertex.seenPos Γ r (i₀, true)) X (FusionVertex.dart Γ r l) =
      if i₀ = l then T.outerLabel Γ b (FusionVertex.seenPos Γ r (i₀, true)) X.2
      else stateLeg l X.1 := by
  rw [frameLabel, stateLabel_dart hΓ hr ho]
  refine if_congr ?_ rfl rfl
  have h : (FusionVertex.seenPos Γ r (i₀, true)).1 = FusionVertex.dart Γ r i₀ := by
    cases i₀ <;> rfl
  rw [h]
  exact ⟨fun e => by simpa [leg_dart hΓ] using (congrArg (FusionVertex.leg Γ r) e).symm,
    fun e => by rw [e]⟩

include hv

omit [Fintype M] [DecidableEq M] in
/-- The point with which a visit enters a fusion vertex. -/
theorem visitPoint_fusionEntry (s : M) :
    L.visitPoint b p s i = fusionEntryPoint s (FusionVertex.leg Γ r (L.entryPoint p i).1) := by
  have h := dir_dart_iff (Γ := Γ) hr ho (FusionVertex.leg Γ r (L.entryPoint p i).1)
  rw [FusionVertex.dart_leg hΓ hv] at h
  simp [PlaquetteCurves.visitPoint, fusionEntryPoint, h]

omit [Fintype M] [DecidableEq M] in
/-- The point with which a visit leaves a fusion vertex. -/
theorem visitPoint_fusionExit (s : M) :
    L.visitPoint b p s (i + 1) =
      fusionExitPoint s (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1) := by
  have hz := (L.vert_exitPoint (L.entryPoint_side p i)).trans hv
  have h := dir_dart_iff (Γ := Γ) hr ho (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1)
  rw [FusionVertex.dart_leg hΓ hz] at h
  simp only [PlaquetteCurves.visitPoint, L.entryPoint_succ,
    L.nextEntry_dart (L.entryPoint_side p i), Γ.edge_flip_apply, fusionExitPoint, ← h]
  by_cases e : b.1 (Γ.edge (L.exitPoint (L.entryPoint p i)).1) = (L.exitPoint (L.entryPoint p i)).1
  · simp [e, (Γ.flip_ne _).symm]
  · simp [b.2.dir_edge_eq_flip e, Γ.flip_ne]

omit [Fintype M] [DecidableEq M] in
/-- The label of the point of the entry. -/
theorem pointLabel_fusionEntry (s : M) :
    pointLabel L (fun _ => s) (edgePoint L b.1 (L.entryPoint p i)) =
      fusionEntryPoint s (FusionVertex.leg Γ r (L.entryPoint p i).1) :=
  (L.pointLabel_edgePoint_entryPoint (b := b) p s i).trans (visitPoint_fusionEntry hΓ hr ho hv s)

omit [Fintype M] [DecidableEq M] in
/-- The label of the point of the exit. -/
theorem pointLabel_fusionExit (s : M) :
    pointLabel L (fun _ => s) (edgePoint L b.1 (L.exitPoint (L.entryPoint p i))) =
      fusionExitPoint s (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1) := by
  rw [edgePoint_exitPoint L b.2, L.pointLabel_edgePoint_entryPoint]
  exact visitPoint_fusionExit hΓ hr ho hv s

/-- The exit of a visit at a leg in the junctions of its point. -/
theorem rawVec_exitWord_dart {s u a c : M}
    (t' : FusionVertex.Tree T s
      (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1, true) u a c)
    (ht : (FusionVertex.place T s t').2 = arr i) (l : Leg) :
    simpleMap T (stateLeg l (FusionVertex.place T s t').1)
        (rawTop (pointLabel L fun _ => s) (exitWord L b.1 p (FusionVertex.dart Γ r l) i)
          (visitExitJunctions L arr (FusionVertex.dart Γ r l) i) (legLabel l u a c)) ≫
      rawVec (pointLabel L fun _ => s) (exitWord L b.1 p (FusionVertex.dart Γ r l) i)
        (visitExitJunctions L arr (FusionVertex.dart Γ r l) i) (legLabel l u a c) =
      pointExitVec l t' ≫ (fusionExitIso L T (fun _ => s) hΓ hr ho hv l).hom ▷ _ := by
  have hd := dart_eq_iff hΓ ((L.vert_exitPoint (L.entryPoint_side p i)).trans hv) l
  rw [fusionExitIso]
  split_ifs with h
  · obtain rfl := h
    have e := entryObj_leg_exit L T (fun _ => s) hΓ hr ho hv
    refine rawVec_eq_of_singleton ((exitWord_dart L hΓ hv _).trans (if_pos rfl))
      ((if_pos (hd.2 rfl)).trans (congrArg (fun j => [j]) ht.symm)) e _ ?_
    revert e
    rw [pointLabel_fusionExit hΓ hr ho hv s]
    exact fun e => rawStep_exit t' e
  · exact rawVec_eq_of_nil ((exitWord_dart L hΓ hv l).trans (if_neg h))
      (if_neg fun e => h (hd.1 e)) _ (exitObj_of_ne T s h).2 _
      (pointExitVec_of_ne t' h (exitObj_of_ne T s h).2)

/-- The entry of a visit at a leg in the junctions of its point. -/
theorem rawVec_entryWord_dart {s u a c : M}
    (t : FusionVertex.Tree T s (FusionVertex.leg Γ r (L.entryPoint p i).1, true) u a c)
    (ht : (FusionVertex.place T s t).2 = dep i) (l : Leg) :
    rawTop (pointLabel L fun _ => s) (entryWord L b.1 p (FusionVertex.dart Γ r l) i)
          (visitEntryJunctions L dep (FusionVertex.dart Γ r l) i)
          (stateLeg l (FusionVertex.place T s t).1) = legLabel l u a c ∧
    simpleMap T (legLabel l u a c)
        (rawTop (pointLabel L fun _ => s) (entryWord L b.1 p (FusionVertex.dart Γ r l) i)
          (visitEntryJunctions L dep (FusionVertex.dart Γ r l) i)
          (stateLeg l (FusionVertex.place T s t).1)) ≫
      rawVec (pointLabel L fun _ => s) (entryWord L b.1 p (FusionVertex.dart Γ r l) i)
        (visitEntryJunctions L dep (FusionVertex.dart Γ r l) i)
        (stateLeg l (FusionVertex.place T s t).1) =
      pointEntryVec l t ≫ (fusionEntryIso L T (fun _ => s) hΓ hr ho hv l).hom ▷ _ := by
  have hd := dart_eq_iff hΓ hv l
  rw [fusionEntryIso]
  split_ifs with h
  · obtain rfl := h
    have hw := (entryWord_dart L (dir := b.1) hΓ hv
      (FusionVertex.leg Γ r (L.entryPoint p i).1)).trans (if_pos rfl)
    have hj : visitEntryJunctions L dep
        (FusionVertex.dart Γ r (FusionVertex.leg Γ r (L.entryPoint p i).1)) i = [dep i] :=
      if_pos (hd.2 rfl)
    refine ⟨?_, rawVec_eq_of_singleton hw (hj.trans (congrArg (fun j => [j]) ht.symm))
      (exitObj_leg_entry L T (fun _ => s) hΓ hr ho hv) _ ?_⟩
    · rw [hw, hj, ← ht]
      exact (congrArg (fun q => rawLeft q _) (pointLabel_fusionEntry hΓ hr ho hv s)).trans
        (rawLeft_fusionEntryPoint t)
    · generalize exitObj_leg_entry L T (fun _ => s) hΓ hr ho hv = e
      revert e
      rw [pointLabel_fusionEntry hΓ hr ho hv s]
      exact fun e => rawStep_entry t e
  · have hw := (entryWord_dart L (dir := b.1) hΓ hv l).trans (if_neg h)
    have hj : visitEntryJunctions L dep (FusionVertex.dart Γ r l) i = [] :=
      if_neg fun e => h (hd.1 e)
    refine ⟨?_, rawVec_eq_of_nil hw hj _ (exitObj_of_ne T s h).1 _
      (pointEntryVec_of_ne t h (exitObj_of_ne T s h).1)⟩
    rw [hw, hj]
    exact stateLeg_entry_of_ne t h

/-- **The vector of a visit at a leg** is the pair of junctions of its trees. -/
theorem visitVec_dart {s u a c : M}
    (t : FusionVertex.Tree T s (FusionVertex.leg Γ r (L.entryPoint p i).1, true) u a c)
    (t' : FusionVertex.Tree T s
      (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1, true) u a c)
    (ht : (FusionVertex.place T s t).2 = dep i) (ht' : (FusionVertex.place T s t').2 = arr i)
    (l : Leg) :
    simpleMap T (stateLeg l (FusionVertex.place T s t').1) _ ≫
        visitVec L b.1 p (fun _ => s) dep arr (FusionVertex.dart Γ r l) i
          (stateLeg l (FusionVertex.place T s t).1) =
      (pointExitVec l t' ≫ entryObj T s _ l ◁ pointEntryVec l t ≫ (α_ _ _ _).inv) ≫
        ((fusionExitIso L T (fun _ => s) hΓ hr ho hv l).hom ⊗ₘ
          (fusionEntryIso L T (fun _ => s) hΓ hr ho hv l).hom) ▷ _ := by
  obtain ⟨hR, hE⟩ := rawVec_entryWord_dart (dep := dep) hΓ hr ho hv t ht l
  have hX := rawVec_exitWord_dart (arr := arr) hΓ hr ho hv t' ht' l
  have key : ∀ {A B E I : T.Obj} {q K R y : M} (τ : M → M) (V₁ : ∀ R, simpleObj T (τ R) ⟶
      A ⊗ simpleObj T R) (V₂ : simpleObj T R ⟶ B ⊗ simpleObj T y)
      (x : simpleObj T q ⟶ E ⊗ simpleObj T K) (z : simpleObj T K ⟶ I ⊗ simpleObj T y)
      (g : E ⟶ A) (h : I ⟶ B), R = K → simpleMap T q (τ K) ≫ V₁ K = x ≫ g ▷ _ →
      simpleMap T K R ≫ V₂ = z ≫ h ▷ _ →
      simpleMap T q (τ R) ≫ V₁ R ≫ A ◁ V₂ ≫ (α_ _ _ _).inv =
        (x ≫ E ◁ z ≫ (α_ _ _ _).inv) ≫ (g ⊗ₘ h) ▷ _ := by
    intro A B E I q K R y τ V₁ V₂ x z g h hR h₁ h₂
    subst hR
    rw [simpleMap_self, Category.id_comp] at h₂
    rw [reassoc_of% h₁, h₂]
    simpa using (root_comp_rename x z g h).symm
  exact key (fun R => rawTop (pointLabel L fun _ => s)
      (exitWord L b.1 p (FusionVertex.dart Γ r l) i)
      (visitExitJunctions L arr (FusionVertex.dart Γ r l) i) R)
    (fun R => rawVec (pointLabel L fun _ => s) (exitWord L b.1 p (FusionVertex.dart Γ r l) i)
      (visitExitJunctions L arr (FusionVertex.dart Γ r l) i) R) _ _ _ _ _ hR hX hE

/-- Vectors of a visit that do not vanish have trees at both ends. -/
theorem exists_trees_of_visitVec_ne_zero {s : M} {y' y : Σ a b c, T.V a b c}
    (h : ∀ l, simpleMap T (stateLeg l y') _ ≫
      visitVec L b.1 p (fun _ => s) dep arr (FusionVertex.dart Γ r l) i (stateLeg l y) ≠ 0) :
    ∃ (u a c : M)
      (t : FusionVertex.Tree T s (FusionVertex.leg Γ r (L.entryPoint p i).1, true) u a c)
      (t' : FusionVertex.Tree T s
        (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1, true) u a c),
      FusionVertex.place T s t = (y, dep i) ∧ FusionVertex.place T s t' = (y', arr i) := by
  have hz := (L.vert_exitPoint (L.entryPoint_side p i)).trans hv
  have hparts : ∀ l, stateLeg l y' = rawTop (pointLabel L fun _ => s)
        (exitWord L b.1 p (FusionVertex.dart Γ r l) i)
        (visitExitJunctions L arr (FusionVertex.dart Γ r l) i)
        (rawTop (pointLabel L fun _ => s) (entryWord L b.1 p (FusionVertex.dart Γ r l) i)
          (visitEntryJunctions L dep (FusionVertex.dart Γ r l) i) (stateLeg l y)) ∧
      rawVec (pointLabel L fun _ => s) (entryWord L b.1 p (FusionVertex.dart Γ r l) i)
          (visitEntryJunctions L dep (FusionVertex.dart Γ r l) i) (stateLeg l y) ≠ 0 ∧
      rawVec (pointLabel L fun _ => s) (exitWord L b.1 p (FusionVertex.dart Γ r l) i)
        (visitExitJunctions L arr (FusionVertex.dart Γ r l) i)
        (rawTop (pointLabel L fun _ => s) (entryWord L b.1 p (FusionVertex.dart Γ r l) i)
          (visitEntryJunctions L dep (FusionVertex.dart Γ r l) i) (stateLeg l y)) ≠ 0 := fun l =>
    ⟨by_contra fun e => h l ((congrArg (· ≫ _) (simpleMap_of_ne e)).trans Limits.zero_comp),
      fun e => h l (by simp [visitVec, pairVec, e]),
      fun e => h l (by simp [visitVec, pairVec, e])⟩
  -- the labels between the two points of the visit
  let mid : Leg → M := fun l => if FusionVertex.leg Γ r (L.entryPoint p i).1 = l
    then rawLeft (fusionEntryPoint s l) (dep i) else stateLeg l y
  have hmid : ∀ l, rawTop (pointLabel L fun _ => s)
      (entryWord L b.1 p (FusionVertex.dart Γ r l) i)
      (visitEntryJunctions L dep (FusionVertex.dart Γ r l) i) (stateLeg l y) = mid l := fun l => by
    have hd := dart_eq_iff hΓ hv l
    rw [entryWord_dart L hΓ hv, visitEntryJunctions]
    by_cases e : FusionVertex.leg Γ r (L.entryPoint p i).1 = l
    · rw [if_pos e, if_pos (hd.2 e)]
      simp [mid, rawTop, pointLabel_fusionEntry hΓ hr ho hv, e]
    · rw [if_neg e, if_neg fun e' => e (hd.1 e')]
      simp only [mid, if_neg e, rawTop]
  have hin : (dep i).1 = s ∧
      rawRight (fusionEntryPoint s (FusionVertex.leg Γ r (L.entryPoint p i).1)) (dep i) =
        stateLeg (FusionVertex.leg Γ r (L.entryPoint p i).1) y := by
    have hn := (hparts (FusionVertex.leg Γ r (L.entryPoint p i).1)).2.1
    revert hn
    rw [entryWord_dart L hΓ hv, if_pos rfl, visitEntryJunctions,
      if_pos ((dart_eq_iff hΓ hv _).2 rfl)]
    intro hn
    simpa [pointLabel_fusionEntry hΓ hr ho hv] using of_rawVec_singleton_ne_zero hn
  have hout : (arr i).1 = s ∧
      rawLeft (fusionExitPoint s (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1))
          (arr i) = stateLeg (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1) y' ∧
      ∀ l, (if FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1 = l
        then rawRight (fusionExitPoint s l) (arr i) else stateLeg l y') = mid l := by
    have key : ∀ l, stateLeg l y' = (if FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1 = l
          then rawLeft (fusionExitPoint s l) (arr i) else mid l) ∧
        (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1 = l →
          (arr i).1 = s ∧ rawRight (fusionExitPoint s l) (arr i) = mid l) := fun l => by
      obtain ⟨h₁, -, h₃⟩ := hparts l
      revert h₁ h₃
      rw [hmid, exitWord_dart L hΓ hv, visitExitJunctions]
      by_cases e : FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1 = l
      · rw [if_pos e, if_pos e, if_pos ((dart_eq_iff hΓ hz l).2 e)]
        intro h₁ h₃
        refine ⟨h₁.trans ?_, fun _ => ?_⟩
        · simp only [rawTop, pointLabel_fusionExit hΓ hr ho hv, e]
        · simpa [pointLabel_fusionExit hΓ hr ho hv, e] using of_rawVec_singleton_ne_zero h₃
      · rw [if_neg e, if_neg e, if_neg fun e' => e ((dart_eq_iff hΓ hz l).1 e')]
        exact fun h₁ _ => ⟨h₁, fun e' => absurd e' e⟩
    obtain ⟨h₁, h₂⟩ := key (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1)
    refine ⟨(h₂ rfl).1, (h₁.trans (if_pos rfl)).symm, fun l => ?_⟩
    obtain ⟨k₁, k₂⟩ := key l
    split_ifs with e
    · exact (k₂ e).2
    · exact k₁.trans (if_neg e)
  obtain ⟨l₁, l₂, -, -⟩ :=
    labels_seenPos hr ho s (FusionVertex.leg Γ r (L.entryPoint p i).1) (dep i)
  obtain ⟨l₁', l₂', -, -⟩ :=
    labels_seenPos hr ho s (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1) (arr i)
  have hseen : ∀ l, (FusionVertex.seenPos Γ r (l, true)).1 = FusionVertex.dart Γ r l := fun l => by
    cases l <;> rfl
  have hf : T.Fits Γ b s
      (FusionVertex.seenPos Γ r (FusionVertex.leg Γ r (L.entryPoint p i).1, true)) (y, dep i) :=
    ⟨l₁.trans hin.1, by rw [l₂, hin.2, hseen, stateLabel_dart hΓ hr ho]⟩
  have hf' : T.Fits Γ b s
      (FusionVertex.seenPos Γ r (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1, true))
      (y', arr i) := by
    refine ⟨l₁'.trans hout.1, ?_⟩
    rw [l₂', hseen, stateLabel_dart hΓ hr ho]
    refine Eq.trans ?_ hout.2.1
    generalize FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1 = o
    cases o <;> rfl
  have hK : ∀ l, T.frameLabel Γ b
        (FusionVertex.seenPos Γ r (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1, true))
        (y', arr i) (FusionVertex.dart Γ r l) = mid l ∧
      T.frameLabel Γ b
        (FusionVertex.seenPos Γ r (FusionVertex.leg Γ r (L.entryPoint p i).1, true))
        (y, dep i) (FusionVertex.dart Γ r l) = mid l := fun l => by
    rw [frameLabel_seenPos hΓ hr ho, frameLabel_seenPos hΓ hr ho]
    constructor
    · refine Eq.trans ?_ (hout.2.2 l)
      split_ifs with e
      · subst e
        exact (labels_seenPos hr ho s _ _).2.2.2
      · rfl
    · simp only [mid]
      split_ifs with e
      · subst e
        exact (labels_seenPos hr ho s _ _).2.2.1
      · rfl
  obtain ⟨t, ht⟩ := FusionVertex.exists_place_eq hΓ hr ho hf (mid .root, mid .fst, mid .snd)
    (hK .root).2 (hK .fst).2 (hK .snd).2
  obtain ⟨t', ht'⟩ := FusionVertex.exists_place_eq hΓ hr ho hf' (mid .root, mid .fst, mid .snd)
    (hK .root).1 (hK .fst).1 (hK .snd).1
  exact ⟨_, _, _, t, t', ht, ht'⟩

/-- The changes of the strings to the words of points are isometries. -/
theorem fusionIso_comp_adjointHom (lab : P → M) (l : Leg) :
    ((fusionExitIso L T lab hΓ hr ho hv l).hom ⊗ₘ (fusionEntryIso L T lab hΓ hr ho hv l).hom) ≫
        adjointHom ((fusionExitIso L T lab hΓ hr ho hv l).hom ⊗ₘ
          (fusionEntryIso L T lab hΓ hr ho hv l).hom) = 𝟙 _ := by
  have hX : (fusionExitIso L T lab hΓ hr ho hv l).hom ≫
      adjointHom (fusionExitIso L T lab hΓ hr ho hv l).hom = 𝟙 _ := by
    rw [fusionExitIso]
    split_ifs <;> simp [adjointHom_comp, adjointHom_eqToHom, adjointHom_rightUnitor_inv]
  have hE : (fusionEntryIso L T lab hΓ hr ho hv l).hom ≫
      adjointHom (fusionEntryIso L T lab hΓ hr ho hv l).hom = 𝟙 _ := by
    rw [fusionEntryIso]
    split_ifs <;> simp [adjointHom_comp, adjointHom_eqToHom, adjointHom_rightUnitor_inv]
  rw [LatticeConjectures.adjointHom_tensorHom, tensorHom_comp_tensorHom, hX, hE, id_tensorHom_id]

open Classical in
/-- **A visit at a fusion vertex in the junctions of its edges.** A family that is, on the words
of the points, that of the mirrored walk times the conjugate of the scalar of the visit has as
matrix the fitted factor of the visit, weighted by the bends of its ends and by the ratio of the
weights of the new and the old state. -/
theorem frameMatrix_fusionVisit (B : T.Braiding) {s : M} {d₁ d₂ : D}
    (e₁ : d₁ = FusionVertex.dart Γ r .fst) (e₂ : d₂ = FusionVertex.dart Γ r .snd)
    {w : Walk (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1, true)
      (FusionVertex.leg Γ r (L.entryPoint p i).1, true)}
    (hw : (w.steps.map (FusionVertex.mirrorStep Γ r)).reverse =
      (L.visitSteps b (L.entryPoint p i)).filterMap Sum.getLeft?)
    (ν : SplitFamily (curveObj T L b (fun _ => s) p r i) (curveObj T L b (fun _ => s) p d₁ i)
      (curveObj T L b (fun _ => s) p d₂ i))
    (hν : ∀ A A', ((fusionExitIso L T (fun _ => s) hΓ hr ho hv .root).hom ⊗ₘ
          (fusionEntryIso L T (fun _ => s) hΓ hr ho hv .root).hom) ▷ (A ⊗ A') ≫ ν.app A A' =
      star (turnFactor B s (L.visitSteps b (L.entryPoint p i)) *
          FusionVertex.walkScalar B s w * w.phase B (T.dual s)) •
        ((fusionVisitFamily B s w).app A A' ≫
          ((((fusionExitIso L T (fun _ => s) hΓ hr ho hv .fst).hom ⊗ₘ
              (fusionEntryIso L T (fun _ => s) hΓ hr ho hv .fst).hom) ≫
            eqToHom (congrArg (fun d => curveObj T L b (fun _ => s) p d i) e₁.symm)) ▷ A ⊗ₘ
          (((fusionExitIso L T (fun _ => s) hΓ hr ho hv .snd).hom ⊗ₘ
              (fusionEntryIso L T (fun _ => s) hΓ hr ho hv .snd).hom) ≫
            eqToHom (congrArg (fun d => curveObj T L b (fun _ => s) p d i) e₂.symm)) ▷ A'))) :
    ν.frameMatrix true (visitVec L b.1 p (fun _ => s) dep arr r i)
        (visitVec L b.1 p (fun _ => s) dep arr d₁ i) (visitVec L b.1 p (fun _ => s) dep arr d₂ i) =
      Matrix.of fun y' y => visitWeight T b L p s dep arr i *
        ((rootWeight T b r y' : ℂ) / rootWeight T b r y) *
          L.fittedFactor T B b p s dep arr i y' y := by
  subst e₁ e₂
  simp only [eqToHom_refl, Category.comp_id] at hν
  have hx := L.entryPoint_side p i
  ext y' y
  have h0 : rootWeight T b r y' = fusionVertexWeight T (y'.1, y'.2.1, y'.2.2.1) ∧
      rootWeight T b r y = fusionVertexWeight T (y.1, y.2.1, y.2.2.1) := ⟨if_pos ho, if_pos ho⟩
  by_cases htree : ∃ (u a c : M)
      (t : FusionVertex.Tree T s (FusionVertex.leg Γ r (L.entryPoint p i).1, true) u a c)
      (t' : FusionVertex.Tree T s
        (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1, true) u a c),
      FusionVertex.place T s t = (y, dep i) ∧ FusionVertex.place T s t' = (y', arr i)
  · obtain ⟨u, a, c, t, t', ht, ht'⟩ := htree
    obtain rfl : (FusionVertex.place T s t).1 = y := congrArg Prod.fst ht
    obtain rfl : (FusionVertex.place T s t').1 = y' := congrArg Prod.fst ht'
    have hd : (FusionVertex.place T s t).2 = dep i := congrArg Prod.snd ht
    have ha : (FusionVertex.place T s t').2 = arr i := congrArg Prod.snd ht'
    have hvec := visitVec_dart hΓ hr ho hv t t' hd ha
    -- the amplitude is the conjugate of the matrix of the visit, weighted
    have hamp : ν.amplitude (FusionVertex.place T s t').1 (FusionVertex.place T s t).1
        (simpleMap T _ _ ≫ visitVec L b.1 p (fun _ => s) dep arr r i _)
        (simpleMap T _ _ ≫
          visitVec L b.1 p (fun _ => s) dep arr (FusionVertex.dart Γ r .fst) i _)
        (simpleMap T _ _ ≫
          visitVec L b.1 p (fun _ => s) dep arr (FusionVertex.dart Γ r .snd) i _) =
        fusionEntryWeight t *
          star (L.visitMatrix T B b s (L.entryPoint p i) (FusionVertex.place T s t')
            (FusionVertex.place T s t)) * fusionExitWeight t' := by
      refine Eq.trans ?_ ((congrArg scalarOf
        (fusionVisitFamily_visitMatrix B hΓ hr ho hx hw t t')).trans (scalarOf_smul_id _ _))
      rw [scalarOf_smul]
      refine Eq.trans (congrArg₂ (fun f g => ν.amplitude _ _ f g _) (hvec .root) (hvec .fst)) ?_
      refine Eq.trans (congrArg (fun f => ν.amplitude _ _ _ _ f) (hvec .snd)) ?_
      refine (SplitFamily.amplitude_of_intertwines hν
        (fusionIso_comp_adjointHom hΓ hr ho hv _ _) (fusionIso_comp_adjointHom hΓ hr ho hv _ _)
        _ _ _ _ _).trans (congrArg₂ (· * ·) rfl ?_)
      simp only [SplitFamily.amplitude, adjointHom_comp, adjointHom_whiskerLeft,
        adjointHom_associator_inv, Category.assoc]
    have hfit := (FusionVertex.fits_place hΓ hr ho t).1
    rw [mirrorPos_leg hΓ hr ho hv, fits_dart_iff] at hfit
    have hF : L.fittedFactor T B b p s dep arr i (FusionVertex.place T s t').1
        (FusionVertex.place T s t).1 = L.visitMatrix T B b s (L.entryPoint p i)
          (FusionVertex.place T s t') (FusionVertex.place T s t) := by
      rw [PlaquetteCurves.fittedFactor, Matrix.of_apply, if_pos (hd ▸ hfit),
        PlaquetteCurves.visitFactor, Matrix.of_apply, ← hd, ← ha]
    obtain ⟨hwt, hwt'⟩ := star_fusionWeights t t'
    simp only [SplitFamily.frameMatrix, Matrix.of_apply, cond_true]
    refine (congrArg star hamp).trans ?_
    rw [star_mul', star_mul', star_star, hwt, hwt', hF, h0.1, h0.2, visitWeight,
      visitPoint_fusionEntry hΓ hr ho hv, visitPoint_fusionExit hΓ hr ho hv, ← hd, ← ha]
    have hG : (fusionVertexWeight T (a, c, u) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
      (Real.sqrt_ne_zero'.2 (div_pos (mul_pos (T.qdim_pos a) (T.qdim_pos c)) (T.qdim_pos u)))
    have h1 := bendRatio_entry_div t
    have h2 := div_bendRatio_exit t'
    calc _ = (fusionEntryWeight t / (fusionVertexWeight T (a, c, u) : ℂ)) *
          ((fusionVertexWeight T (a, c, u) : ℂ) * fusionExitWeight t') *
          L.visitMatrix T B b s (L.entryPoint p i) (FusionVertex.place T s t')
            (FusionVertex.place T s t) := by field_simp
      _ = _ := by
        rw [← h1, ← h2]
        ring
  · have hR : L.fittedFactor T B b p s dep arr i y' y = 0 := by
      by_contra hne
      obtain ⟨hf, hne⟩ := PlaquetteCurves.of_fittedFactor_ne_zero hne
      rw [PlaquetteCurves.visitFactor, Matrix.of_apply] at hne
      exact htree (exists_place_of_visitMatrix_ne_zero B hΓ hr ho hx hv hf hne)
    have hvec : ∃ l, simpleMap T (stateLeg l y') _ ≫
        visitVec L b.1 p (fun _ => s) dep arr (FusionVertex.dart Γ r l) i (stateLeg l y) = 0 := by
      by_contra hne
      exact htree (exists_trees_of_visitVec_ne_zero hΓ hr ho hv fun l e => hne ⟨l, e⟩)
    simp only [SplitFamily.frameMatrix, Matrix.of_apply, cond_true, hR, mul_zero, star_eq_zero]
    obtain ⟨l, hl⟩ := hvec
    have key : ∀ {Zr Z₁ Z₂ : T.Obj} (μ : SplitFamily Zr Z₁ Z₂)
        (g : simpleObj T y'.2.2.1 ⟶ Zr ⊗ simpleObj T y.2.2.1)
        (g₁ : simpleObj T y'.1 ⟶ Z₁ ⊗ simpleObj T y.1)
        (g₂ : simpleObj T y'.2.1 ⟶ Z₂ ⊗ simpleObj T y.2.1),
        g = 0 ∨ g₁ = 0 ∨ g₂ = 0 → μ.amplitude y' y g g₁ g₂ = 0 := by
      have hz : ∀ {W W' : T.Obj}, adjointHom (0 : W ⟶ W') = 0 := fun {W W'} => by
        simpa using adjointHom_smul (0 : ℂ) (0 : W ⟶ W')
      rintro Zr Z₁ Z₂ μ g g₁ g₂ (rfl | rfl | rfl) <;> simp [SplitFamily.amplitude, hz]
    refine key ν _ _ _ ?_
    cases l
    · exact Or.inl hl
    · exact Or.inr (Or.inl hl)
    · exact Or.inr (Or.inr hl)

open Classical in
/-- **The layer of a visit at a fusion vertex on the words of its exit and its entry.** If combed
it is the family of the visit times the conjugate of the scalar of the visit, then it has as
matrix the fitted factor, weighted by the bends and by the ratio of the weights of the states. -/
theorem frameMatrix_combedLayer_of_fusionVisitFamily (B : T.Braiding) {s : M}
    {w : Walk (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1, true)
      (FusionVertex.leg Γ r (L.entryPoint p i).1, true)}
    (hw : (w.steps.map (FusionVertex.mirrorStep Γ r)).reverse =
      (L.visitSteps b (L.entryPoint p i)).filterMap Sum.getLeft?)
    (h : ∀ A A', (((fusionExitIso L T (fun _ => s) hΓ hr ho hv .root).hom ⊗ₘ
            (fusionEntryIso L T (fun _ => s) hΓ hr ho hv .root).hom) ≫
          combedVisit L b.2 i.isLt T (fun _ => s) B) ▷ (A ⊗ A') ≫
          (visitLayer L T (fun _ => s) B p b.1 r true i).app A A' =
      star (turnFactor B s (L.visitSteps b (L.entryPoint p i)) *
          FusionVertex.walkScalar B s w * w.phase B (T.dual s)) •
        ((fusionVisitFamily B s w).app A A' ≫
          ((((((fusionExitIso L T (fun _ => s) hΓ hr ho hv .fst).hom ⊗ₘ
              (fusionEntryIso L T (fun _ => s) hΓ hr ho hv .fst).hom) ≫
              combedVisit L b.2 i.isLt T (fun _ => s) B) ≫
              eqToHom (congrArg (fun d => visitBundle L T (fun _ => s) p b.1 d i)
                (show FusionVertex.dart Γ r .fst = Γ.firstLeg b.1 r from (if_pos ho).symm))) ▷ A) ⊗ₘ
            (((((fusionExitIso L T (fun _ => s) hΓ hr ho hv .snd).hom ⊗ₘ
              (fusionEntryIso L T (fun _ => s) hΓ hr ho hv .snd).hom) ≫
              combedVisit L b.2 i.isLt T (fun _ => s) B) ≫
              eqToHom (congrArg (fun d => visitBundle L T (fun _ => s) p b.1 d i)
                (show FusionVertex.dart Γ r .snd = Γ.secondLeg b.1 r from
                  (if_pos ho).symm))) ▷ A')))) :
    (combedLayer T L b (fun _ => s) B p r true i).frameMatrix true
        (visitVec L b.1 p (fun _ => s) dep arr r i)
        (visitVec L b.1 p (fun _ => s) dep arr (Γ.firstLeg b.1 r) i)
        (visitVec L b.1 p (fun _ => s) dep arr (Γ.secondLeg b.1 r) i) =
      Matrix.of fun y' y => visitWeight T b L p s dep arr i *
        ((rootWeight T b r y' : ℂ) / rootWeight T b r y) *
          L.fittedFactor T B b p s dep arr i y' y := by
  have hu := fun d : D => (combedVisit_unitary L b.2 i.isLt T (fun _ => s) B (d := d)).1
  refine frameMatrix_fusionVisit hΓ hr ho hv B (d₁ := Γ.firstLeg b.1 r)
    (d₂ := Γ.secondLeg b.1 r) (if_pos ho) (if_pos ho) hw _ fun A A' => ?_
  have hcast : ∀ {d d' : D} (e : d = d'),
      combedVisit L b.2 i.isLt T (fun _ => s) B (d := d) ≫
          eqToHom (congrArg (fun d => visitBundle L T (fun _ => s) p b.1 d i) e) ≫
          adjointHom (combedVisit L b.2 i.isLt T (fun _ => s) B (d := d')) =
        eqToHom (congrArg (fun d => curveObj T L b (fun _ => s) p d i) e) := by
    rintro d _ rfl
    simpa using hu d
  refine SplitFamily.restrict_intertwines (h A A') ?_ ?_ <;>
    simp only [Category.assoc,
      hcast (show FusionVertex.dart Γ r .fst = Γ.firstLeg b.1 r from (if_pos ho).symm),
      hcast (show FusionVertex.dart Γ r .snd = Γ.secondLeg b.1 r from (if_pos ho).symm)]

end LatticeConjectures.Modular
