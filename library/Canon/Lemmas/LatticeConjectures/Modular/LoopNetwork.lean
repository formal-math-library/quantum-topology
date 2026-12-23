import Canon.Lemmas.LatticeConjectures.Modular.OrderedProduct
import Canon.Lemmas.LatticeConjectures.Modular.VisitSupport

/-!
# The loop operator as a network over the visits of its curve

Every visit of a curve has a junction where it enters its vertex and one where it leaves. An entry
of `B_p^s` is a sum over these junctions of a weight, which says how the junctions fit on the
edges, times a product over the vertices. At a vertex it is the product, in time order, of the
matrices of its visits. On an edge other than the first, the junction with which a visit leaves is
the one with which the next enters; on the first edge the passages of the waiting junction link
them, and the two ends are joined with the weight of the cut.

## Main definitions

* `LatticeConjectures.PlaquetteCurves.passFactor`: what happens to the two junctions before a
  visit.
* `LatticeConjectures.PlaquetteCurves.linkWeight`: the weight of the junctions of the visits.
* `LatticeConjectures.PlaquetteCurves.loopTensor`: the factor at a vertex, a case of `siteTensor`.

## Main results

* `LatticeConjectures.PlaquetteCurves.loopOp_eq_sum_linkWeight_mul_prod`: the entries of `B_p^s`.
* `LatticeConjectures.PlaquetteCurves.localConfig_eq_or_exists_state`: what a non-zero factor
  forces.
-/

-- the matrices on the states of all vertices of a curve need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory

open LatticeConjectures.Modular (auxLift siteProduct prod_step_apply sum_ite_first_eq
  siteProduct_eq_zero siteProduct_comp apply_eq_of_siteProduct_ne_zero)

namespace LatticeConjectures.PlaquetteCurves

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P)
  (T : FusionTheory M) (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})

/-- What happens to the moving and the waiting junction before visit number `i`: on the middle
of the first edge, after the first visit, they pass each other. -/
noncomputable def passFactor (p : P) (s : M) (i : Fin (L.visitCount p)) :
    Matrix ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
      ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ :=
  if L.entryPoint p i ≠ L.start p ∧ Γ.edge (L.entryPoint p i).1 = Γ.edge (L.start p).1 then
    passMatrix T B s
      (decide (b.1 (Γ.edge (L.entryPoint p i).1) = (L.entryPoint p i).1))
      (L.isHigher b (L.start p) (L.entryPoint p i))
  else 1

/-- The weight of junctions `dep i` with which the visits enter and `arr i` with which they leave,
for the labels `old` and `new` of the first edge: the sum over the waiting junctions `w i` of the
weight of the cut times the passages, the moving end starting as the waiting one and ending as
it. -/
noncomputable def linkWeight (p : P) (s old new : M)
    (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c) : ℂ :=
  ∑ w : Fin (L.visitCount p + 1) → Σ a b c, T.V a b c,
    if (Fin.cons (w 0) arr : Fin (L.visitCount p + 1) → Σ a b c, T.V a b c) (Fin.last _) =
        w (Fin.last _) then
      endWeight T s old new
          (decide (b.1 (Γ.edge (L.start p).1) = (L.start p).1)) (w 0) (w (Fin.last _)) *
        ∏ i, L.passFactor T B b p s i (dep i, w i.succ)
          ((Fin.cons (w 0) arr : Fin (L.visitCount p + 1) → Σ a b c, T.V a b c) i.castSucc,
            w i.castSucc)
    else 0

/-- The matrix of visit number `i` on the state of its vertex, at given junctions. -/
noncomputable def visitFactor (p : P) (s : M)
    (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c) (i : Fin (L.visitCount p)) :
    Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ :=
  Matrix.of fun y' y => L.visitMatrix T B b s (L.entryPoint p i) (y', arr i) (y, dep i)

/-- Matrices `A i` of the visits at the vertex `v`: their time-ordered product between the states
of the local configurations; away from the curve these agree. -/
noncomputable def siteTensor (p : P)
    (A : Fin (L.visitCount p) → Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ) (v : V)
    (ℓ' ℓ : T.LocalConfig Γ v) : ℂ :=
  if v ∈ L.plaquetteVertices p then
    ∑ y' : Σ a b c, T.V a b c, ∑ y : Σ a b c, T.V a b c,
      if stateConfig Γ b.1 v y' = ℓ' ∧ stateConfig Γ b.1 v y = ℓ then
        siteProduct (fun i : Fin (L.visitCount p) => Γ.vert (L.entryPoint p i).1) A v y' y
      else 0
  else if ℓ' = ℓ then 1 else 0

/-- The factor of `B_p^s` at the vertex `v`: that of the matrices of its visits. -/
noncomputable def loopTensor (p : P) (s : M)
    (dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c) (v : V)
    (ℓ' ℓ : T.LocalConfig Γ v) : ℂ :=
  L.siteTensor T b p (L.visitFactor T B b p s dep arr) v ℓ' ℓ

/-- A matrix on a state and the moving junction, keeping the waiting junction. -/
noncomputable def keepWaiting
    (K : Matrix ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
      ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ) :
    Matrix ((Σ a b c, T.V a b c) × ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)))
      ((Σ a b c, T.V a b c) × ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))) ℂ :=
  Matrix.of fun X' X => if X'.2.2 = X.2.2 then K (X'.1, X'.2.1) (X.1, X.2.1) else 0

/-- Keeping the waiting junction respects the identity. -/
theorem keepWaiting_one : keepWaiting T (1 : Matrix ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
    ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ) = 1 := by
  ext ⟨y', j', w'⟩ ⟨y, j, w⟩
  simp only [keepWaiting, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : w' = w <;> simp [h]

/-- Keeping the waiting junction respects products. -/
theorem keepWaiting_mul
    (K K' : Matrix ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
      ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ) :
    keepWaiting T (K * K') = keepWaiting T K * keepWaiting T K' := by
  ext ⟨y', j', w'⟩ ⟨y, j, w⟩
  simp only [keepWaiting, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  symm
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ =>
    Fintype.sum_eq_single w' fun z hz => by rw [if_neg fun e => hz e.symm, zero_mul]]
  by_cases h : w' = w <;> simp [h]

/-- Keeping the waiting junction respects products of lists. -/
theorem keepWaiting_list_prod
    (l : List (Matrix ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
      ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ)) :
    keepWaiting T l.prod = (l.map (keepWaiting T)).prod := by
  induction l with
  | nil => simp [keepWaiting_one]
  | cons K l ih => rw [List.prod_cons, List.map_cons, List.prod_cons, keepWaiting_mul, ih]

variable {L T B b}

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A step other than a passage, at the vertex `w`, acts on the state of `w` and the moving
junction. -/
theorem stepMatrix_eq_liftAt {p : P} {s : M} (w : L.plaquetteVertices p) {σ : LoopStep D}
    (hσ : ∀ d, σ = Sum.inl (Sum.inl d) → Γ.vert d = w) (hpass : ∀ q, σ ≠ Sum.inr (Sum.inr q)) :
    L.stepMatrix T B b p s σ =
      FusionTheory.liftAt w (keepWaiting T (localStep (Γ := Γ) T B b s σ)) := by
  obtain ⟨w, hw⟩ := w
  ext X' X
  rcases σ with (d | ⟨d, top, back⟩) | top | q
  · obtain rfl : Γ.vert d = w := hσ d rfl
    simp only [stepMatrix, FusionTheory.liftAt, keepWaiting, localStep, Matrix.of_apply,
      dif_pos hw, ite_and]
  · simp only [stepMatrix, FusionTheory.liftAt, keepWaiting, localStep, Matrix.of_apply]
    by_cases h : X'.1 = X.1
    · simp [h]
    · rw [if_neg fun e => h e.1]
      split_ifs with h1 h2 h3
      · exact absurd (funext fun u => if hu : u = ⟨w, hw⟩ then hu ▸ h3 else h1 u hu) h
      all_goals rfl
  · simp only [stepMatrix, FusionTheory.liftAt, keepWaiting, localStep, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : X' = X
    · subst h
      simp
    · rw [if_neg h, mul_zero, eq_comm, ite_eq_right_iff]
      intro h1
      rw [ite_eq_right_iff]
      intro h2
      rw [if_neg (c := (X'.1 ⟨w, hw⟩, X'.2.1) = (X.1 ⟨w, hw⟩, X.2.1)), mul_zero]
      intro h3
      refine h (Prod.ext (funext fun u => ?_) (Prod.ext (congrArg (·.2) h3) h2))
      rcases eq_or_ne u ⟨w, hw⟩ with rfl | hu
      · exact congrArg (·.1) h3
      · exact h1 u hu
  · exact absurd rfl (hpass q)

omit [Fintype V] [Fintype E] in
/-- The passage before a visit changes the two junctions alone. -/
theorem auxLift_passFactor (p : P) (s : M) (i : Fin (L.visitCount p)) :
    auxLift (ι := L.plaquetteVertices p) (S := Σ a b c, T.V a b c) (L.passFactor T B b p s i) =
      (((if L.entryPoint p i ≠ L.start p ∧
            Γ.edge (L.entryPoint p i).1 = Γ.edge (L.start p).1 then
          [Sum.inr (Sum.inr (decide (b.1 (Γ.edge (L.entryPoint p i).1) = (L.entryPoint p i).1),
            L.isHigher b (L.start p) (L.entryPoint p i)))]
        else []) : List (LoopStep D)).map (L.stepMatrix T B b p s)).reverse.prod := by
  unfold passFactor
  split_ifs with h
  · simp only [List.map_cons, List.map_nil, List.reverse_singleton, List.prod_singleton]
    rfl
  · simp only [List.map_nil, List.reverse_nil, List.prod_nil]
    ext X' X
    simp [auxLift, Matrix.one_apply, Prod.ext_iff, ite_and]

omit [Fintype V] [Fintype E] [DecidableEq V] in
/-- The steps of a curve are, visit by visit, a passage and the steps of the visit. -/
theorem loopSteps_eq_flatMap (p : P) :
    L.loopSteps b p = (List.range (L.visitCount p)).flatMap fun i =>
      (if L.entryPoint p i ≠ L.start p ∧
          Γ.edge (L.entryPoint p i).1 = Γ.edge (L.start p).1 then
        [Sum.inr (Sum.inr (decide (b.1 (Γ.edge (L.entryPoint p i).1) = (L.entryPoint p i).1),
          L.isHigher b (L.start p) (L.entryPoint p i)))]
      else []) ++ L.visitSteps b (L.entryPoint p i) := by
  unfold loopSteps
  rw [L.loop_eq_flatMap, List.flatMap_assoc, List.flatMap_map]
  refine congrArg (fun f => List.flatMap f (List.range (L.visitCount p))) (funext fun i => ?_)
  have hx := L.entryPoint_side p i
  obtain ⟨k, hk⟩ : ∃ k, L.visitLength (L.entryPoint p i) = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (L.visitLength_spec hx).1).symm⟩
  simp only [visitSteps, visitPoints, hk, List.iterate, List.flatMap_cons, hx, true_and,
    List.append_assoc]
  congr 2
  simp only [List.flatMap]
  refine congrArg List.flatten (List.map_congr_left fun y hy => ?_)
  obtain ⟨j, hj, rfl⟩ := List.mem_iterate.1 hy
  have hside : (L.next^[j] (L.next (L.entryPoint p i))).2.1 = true := by
    rw [← Function.iterate_succ_apply]
    exact L.side_iterate_of_lt j.succ_pos (by omega)
  rw [if_neg (fun h => by rw [hside] at h; exact absurd h.2.1 (by simp)), List.nil_append]

omit [Fintype V] [Fintype E] in
/-- The transfer matrix is, visit by visit, a passage and the matrix of the visit. -/
theorem transferMatrix_eq_prod (p : P) (s : M) :
    L.transferMatrix T B b p s =
      ((List.ofFn fun i : Fin (L.visitCount p) => FusionTheory.liftAt
          (⟨_, vert_entryPoint_mem p i⟩ : L.plaquetteVertices p)
          (keepWaiting T (L.visitMatrix T B b s (L.entryPoint p i))) *
        auxLift (L.passFactor T B b p s i)).reverse).prod := by
  have hvisit : ∀ i : Fin (L.visitCount p),
      (((L.visitSteps b (L.entryPoint p i)).map (L.stepMatrix T B b p s)).reverse).prod =
        FusionTheory.liftAt (⟨_, vert_entryPoint_mem p i⟩ : L.plaquetteVertices p)
          (keepWaiting T (L.visitMatrix T B b s (L.entryPoint p i))) := by
    intro i
    rw [visitMatrix, keepWaiting_list_prod, FusionTheory.liftAt_list_prod, List.map_reverse,
      List.map_reverse, List.map_map, List.map_map]
    refine congrArg List.prod (congrArg List.reverse (List.map_congr_left fun σ hσ => ?_))
    obtain ⟨h1, h2⟩ := vert_of_mem_visitSteps hσ
    exact stepMatrix_eq_liftAt _ h1 h2
  have h : ∀ l : List (Fin (L.visitCount p)),
      (((l.flatMap fun i : Fin (L.visitCount p) =>
        (if L.entryPoint p i ≠ L.start p ∧
            Γ.edge (L.entryPoint p i).1 = Γ.edge (L.start p).1 then
          [Sum.inr (Sum.inr (decide (b.1 (Γ.edge (L.entryPoint p i).1) = (L.entryPoint p i).1),
            L.isHigher b (L.start p) (L.entryPoint p i)))]
        else []) ++ L.visitSteps b (L.entryPoint p i)).map
          (L.stepMatrix T B b p s)).reverse).prod =
      ((l.map fun i => FusionTheory.liftAt
          (⟨_, vert_entryPoint_mem p i⟩ : L.plaquetteVertices p)
          (keepWaiting T (L.visitMatrix T B b s (L.entryPoint p i))) *
        auxLift (L.passFactor T B b p s i)).reverse).prod := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.flatMap_cons, List.map_append, List.reverse_append, List.prod_append,
        List.map_cons, List.reverse_cons, List.prod_singleton, ih, hvisit, auxLift_passFactor]
  rw [List.ofFn_eq_map, ← h, transferMatrix, loopSteps_eq_flatMap,
    ← List.map_coe_finRange_eq_range, List.flatMap_map]

omit [Fintype V] [Fintype E] in
/-- **The sum over the cuts of the entries of the transfer matrix.** It is a sum over the
junctions of the visits of their weight times a product over the vertices of the curve. -/
theorem sum_endWeight_mul_transferMatrix (p : P) (s old new : M)
    (X' X : L.plaquetteVertices p → Σ a b c, T.V a b c) :
    (∑ ψ : Σ a b c, T.V a b c, ∑ ψ' : Σ a b c, T.V a b c,
      endWeight T s old new (decide (b.1 (Γ.edge (L.start p).1) = (L.start p).1)) ψ ψ' *
        L.transferMatrix T B b p s (X', (ψ', ψ')) (X, (ψ, ψ))) =
      ∑ dep, ∑ arr, L.linkWeight T B b p s old new dep arr *
        ∏ u : L.plaquetteVertices p,
          siteProduct (fun i : Fin (L.visitCount p) => Γ.vert (L.entryPoint p i).1)
            (L.visitFactor T B b p s dep arr) u.1 (X' u) (X u) := by
  let J := (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)
  let W : Fin (L.visitCount p) → L.plaquetteVertices p := fun i =>
    ⟨_, vert_entryPoint_mem p i⟩
  let Fac : (Fin (L.visitCount p + 1) → J) → (Fin (L.visitCount p) → J) → ℂ := fun g h =>
    (∏ i, L.passFactor T B b p s i (h i) (g i.castSucc)) *
      ∏ u, siteProduct W (fun i => Matrix.of fun y' y =>
        keepWaiting T (L.visitMatrix T B b s (L.entryPoint p i)) (y', g i.succ) (y, h i))
          u (X' u) (X u)
  let out := decide (b.1 (Γ.edge (L.start p).1) = (L.start p).1)
  -- the cut fixes both components of the ends
  have h1 : (∑ ψ : Σ a b c, T.V a b c, ∑ ψ' : Σ a b c, T.V a b c, endWeight T s old new out ψ ψ' *
        L.transferMatrix T B b p s (X', (ψ', ψ')) (X, (ψ, ψ))) =
      ∑ g : Fin (L.visitCount p + 1) → J, ∑ h : Fin (L.visitCount p) → J,
        if (g 0).1 = (g 0).2 ∧ (g (Fin.last _)).1 = (g (Fin.last _)).2 then
          endWeight T s old new out (g 0).2 (g (Fin.last _)).2 * Fac g h else 0 := by
    simp only [transferMatrix_eq_prod, prod_step_apply, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun ψ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_congr rfl fun ψ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hg : (g 0).1 = (g 0).2 ∧ (g (Fin.last _)).1 = (g (Fin.last _)).2
    · rw [if_pos hg, Fintype.sum_eq_single (g 0).2, Fintype.sum_eq_single (g (Fin.last _)).2]
      · rw [if_pos ⟨Prod.ext hg.1 rfl, Prod.ext hg.2 rfl⟩]
      · intro ψ' hψ'
        rw [if_neg fun e => hψ' (congrArg (·.2) e.2).symm, mul_zero]
      · intro ψ hψ
        exact Finset.sum_eq_zero fun ψ' _ => by
          rw [if_neg fun e => hψ (congrArg (·.2) e.1).symm, mul_zero]
    · rw [if_neg hg]
      refine Finset.sum_eq_zero fun ψ _ => Finset.sum_eq_zero fun ψ' _ => ?_
      rw [if_neg fun e => hg ⟨(congrArg (·.1) e.1).trans (congrArg (·.2) e.1).symm,
        (congrArg (·.1) e.2).trans (congrArg (·.2) e.2).symm⟩, mul_zero]
  -- a visit keeps the waiting junction
  have h2 : ∀ g h, Fac g h ≠ 0 → ∀ i, (g i.succ).2 = (h i).2 := by
    intro g h hne i
    by_contra hw
    refine hne (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ (W i)) ?_))
    rw [siteProduct_eq_zero rfl]
    · rfl
    · ext y' y
      simp [keepWaiting, hw]
  rw [h1, Finset.sum_comm (γ := Fin (L.visitCount p) → Σ a b c, T.V a b c)]
  -- the junctions of the visits and the waiting ones
  let e : (Fin (L.visitCount p) → Σ a b c, T.V a b c) ×
      (Fin (L.visitCount p + 1) → Σ a b c, T.V a b c) → Fin (L.visitCount p + 1) → J :=
    fun q i => ((Fin.cons (q.2 0) q.1 : Fin (L.visitCount p + 1) → Σ a b c, T.V a b c) i, q.2 i)
  have hFac : ∀ arr w dep, Fac (e (arr, w)) (fun i => (dep i, w i.succ)) =
      (∏ i, L.passFactor T B b p s i (dep i, w i.succ)
          ((Fin.cons (w 0) arr : Fin (L.visitCount p + 1) → Σ a b c, T.V a b c) i.castSucc,
            w i.castSucc)) *
        ∏ u : L.plaquetteVertices p,
          siteProduct (fun i : Fin (L.visitCount p) => Γ.vert (L.entryPoint p i).1)
            (L.visitFactor T B b p s dep arr) u.1 (X' u) (X u) := by
    intro arr w dep
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun u _ => ?_)
    rw [← siteProduct_comp Subtype.val_injective W]
    congr 2
    funext i
    ext y' y
    simp [e, keepWaiting, visitFactor]
  calc _ = ∑ g : Fin (L.visitCount p + 1) → J, if (g 0).1 = (g 0).2 then
          ∑ h : Fin (L.visitCount p) → J, if (g (Fin.last _)).1 = (g (Fin.last _)).2 then
            endWeight T s old new out (g 0).2 (g (Fin.last _)).2 * Fac g h else 0 else 0 := by
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases h0 : (g 0).1 = (g 0).2 <;> simp [h0]
    _ = ∑ q : (Fin (L.visitCount p) → Σ a b c, T.V a b c) ×
          (Fin (L.visitCount p + 1) → Σ a b c, T.V a b c),
        ∑ h : Fin (L.visitCount p) → J,
          if ((e q) (Fin.last _)).1 = ((e q) (Fin.last _)).2 then
            endWeight T s old new out (e q 0).2 (e q (Fin.last _)).2 * Fac (e q) h else 0 := by
        exact sum_ite_first_eq _
    _ = _ := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun arr _ => ?_
        simp only [linkWeight, Finset.sum_mul]
        refine Eq.trans ?_ Finset.sum_comm
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← (Equiv.arrowProdEquivProdArrow (Fin (L.visitCount p)) (fun _ => Σ a b c, T.V a b c)
          (fun _ => Σ a b c, T.V a b c)).symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun dep _ => ?_
        rw [Fintype.sum_eq_single (fun i => w i.succ)]
        · simp only [ite_mul, zero_mul]
          refine if_congr Iff.rfl ?_ rfl
          rw [mul_assoc]
          exact congrArg (_ * ·) (hFac arr w dep)
        · intro x hx
          have hF : Fac (e (arr, w)) (fun i => (dep i, x i)) = 0 := by
            by_contra hF
            exact hx (funext fun i => (h2 _ _ hF i).symm)
          split_ifs
          · exact mul_eq_zero_of_right _ hF
          · rfl

section Global

variable (hΓ : Γ.IsTrivalent)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Both ends of an edge of a curve are vertices of its plaquette. -/
theorem vert_mem_of_edge_mem {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hx0 : x.2.1 = false) {d : D} (h : Γ.edge x.1 = Γ.edge d) :
    Γ.vert d ∈ L.plaquetteVertices p := by
  obtain ⟨i, hi, rfl⟩ := L.exists_entryPoint_eq hx hx0
  rcases (Γ.edge_eq_iff _ d).1 h with rfl | rfl
  · exact L.mem_plaquetteVertices_iff_exists_entryPoint.2 ⟨i, hi, rfl⟩
  · obtain ⟨k, hk, hkx⟩ : ∃ k < L.visitCount p,
        L.nextEntry (L.entryPoint p k) = L.entryPoint p i := by
      cases i with
      | zero =>
        refine ⟨L.visitCount p - 1, by have := L.visitCount_pos p; omega, ?_⟩
        rw [← L.entryPoint_succ, Nat.sub_add_cancel (L.visitCount_pos p), L.entryPoint_visitCount]
        rfl
      | succ i => exact ⟨i, by omega, (L.entryPoint_succ p i).symm⟩
    refine L.mem_plaquetteVertices_iff_exists_entryPoint.2 ⟨k, hk, ?_⟩
    rw [← hkx, L.nextEntry_dart (L.entryPoint_side p k), Γ.flip_flip,
      L.vert_exitPoint (L.entryPoint_side p k)]

include hΓ

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- States at the roots of the vertices of a curve are those of their local configurations. -/
theorem forall_isStateAt_iff (p : P) (c : (x : E ⊕ V) → T.SiteBasis Γ x)
    (X : L.plaquetteVertices p → Σ a b c, T.V a b c) :
    (∀ (u : L.plaquetteVertices p) (r : D), Γ.vert r = u → Γ.IsRoot b.1 r →
        T.IsStateAt Γ b.1 c r (X u)) ↔
      ∀ u : L.plaquetteVertices p, stateConfig Γ b.1 u.1 (X u) = localConfig Γ b.1 c u.1 := by
  constructor
  · intro h u
    obtain ⟨r, ⟨hr1, hr2⟩, -⟩ := b.2.existsUnique_isRoot hΓ u.1
    have a1 := h u r hr1 hr2
    rw [isStateAt_iff_localConfig_eq b.2 hΓ hr2, hr1] at a1
    exact a1.symm
  · intro h u r hr1 hr2
    rw [isStateAt_iff_localConfig_eq b.2 hΓ hr2, hr1]
    exact (h u).symm

omit [Fintype E] [DecidableEq E] [Fintype V] in
/-- The visits at a vertex keep the labels of the darts whose edges are not on the curve. -/
theorem stateLabel_eq_of_siteProduct_ne_zero {p : P} {s : M}
    {dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c} {v : V} {y' y : Σ a b c, T.V a b c}
    (h : siteProduct (fun i : Fin (L.visitCount p) => Γ.vert (L.entryPoint p i).1)
      (L.visitFactor T B b p s dep arr) v y' y ≠ 0)
    {d : D} (hd : Γ.vert d = v) (hoff : ∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ Γ.edge d) :
    stateLabel Γ b.1 y' d = stateLabel Γ b.1 y d := by
  refine apply_eq_of_siteProduct_ne_zero (fun y => stateLabel Γ b.1 y d) _ _ _
    (fun i hi z' z hz => ?_) h
  refine stateLabel_eq_of_visitMatrix_ne_zero hΓ (L.entryPoint_side p i) hz (hd.trans hi.symm)
    (fun e => hoff _ (L.entryPoint_mem_loop p i) (L.entryPoint_side p i)
      (congrArg Γ.edge e.symm)) fun e => ?_
  obtain ⟨x, hx, hx0, he⟩ := L.exitPoint_edge_mem (p := p) (i := (i : ℕ))
  exact hoff x hx hx0 (he.trans (congrArg Γ.edge e.symm))

omit [Fintype E] in
/-- **The entries of `B_p^s`.** They are sums over the junctions of the visits of their weight
times the product over all vertices of the factors there. -/
theorem loopOp_eq_sum_linkWeight_mul_prod (p : P) (s : M) [Fintype E] :
    L.loopOp T B b p s = Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun c' c =>
      ∑ dep, ∑ arr,
        L.linkWeight T B b p s (T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1)))
            (T.dartLabel Γ c' (b.1 (Γ.edge (L.start p).1))) dep arr *
          ∏ v, L.loopTensor T B b p s dep arr v (localConfig Γ b.1 c' v)
            (localConfig Γ b.1 c v)) := by
  unfold loopOp
  congr 2
  funext c' c
  let Inside : (Fin (L.visitCount p) → Σ a b c, T.V a b c) →
      (Fin (L.visitCount p) → Σ a b c, T.V a b c) → ℂ := fun dep arr =>
    ∑ X' : L.plaquetteVertices p → Σ a b c, T.V a b c,
      ∑ X : L.plaquetteVertices p → Σ a b c, T.V a b c,
        if ∀ u : L.plaquetteVertices p, stateConfig Γ b.1 u.1 (X' u) = localConfig Γ b.1 c' u.1 ∧
            stateConfig Γ b.1 u.1 (X u) = localConfig Γ b.1 c u.1 then
          ∏ u : L.plaquetteVertices p,
            siteProduct (fun i : Fin (L.visitCount p) => Γ.vert (L.entryPoint p i).1)
              (L.visitFactor T B b p s dep arr) u.1 (X' u) (X u)
        else 0
  have hprod : ∀ dep arr, (∏ v, L.loopTensor T B b p s dep arr v (localConfig Γ b.1 c' v)
        (localConfig Γ b.1 c v)) =
      (if ∀ v, v ∉ L.plaquetteVertices p → localConfig Γ b.1 c' v = localConfig Γ b.1 c v
        then 1 else 0) * Inside dep arr := by
    intro dep arr
    rw [← Finset.prod_mul_prod_compl (L.plaquetteVertices p), mul_comm]
    congr 1
    · rw [Finset.prod_congr rfl (g := fun v =>
        if localConfig (T := T) Γ b.1 c' v = localConfig Γ b.1 c v then (1 : ℂ) else 0)]
      · split_ifs with hall
        · exact Finset.prod_eq_one fun v hv => if_pos (hall v (Finset.mem_compl.1 hv))
        · push Not at hall
          obtain ⟨v, hv, hne⟩ := hall
          exact Finset.prod_eq_zero (Finset.mem_compl.2 hv) (if_neg hne)
      · exact fun v hv => by rw [loopTensor, siteTensor, if_neg (Finset.mem_compl.1 hv)]
    · rw [← Finset.prod_coe_sort,
        Finset.prod_congr rfl fun u _ => by rw [loopTensor, siteTensor, if_pos u.2],
        Fintype.prod_sum]
      refine Finset.sum_congr rfl fun X' _ => ?_
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [Finset.prod_ite_zero]
      simp only [Finset.mem_univ, forall_const]
  -- at junctions with a non-zero factor, the two conditions of agreement are the same
  have hiff : ∀ dep arr, Inside dep arr ≠ 0 →
      (((∀ e, (∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ e) →
          T.dartLabel Γ c' (b.1 e) = T.dartLabel Γ c (b.1 e)) ∧
        ∀ v, v ∉ L.plaquetteVertices p → c' (Sum.inr v) = c (Sum.inr v)) ↔
      ∀ v, v ∉ L.plaquetteVertices p →
        localConfig Γ b.1 c' v = localConfig Γ b.1 c v) := by
    intro dep arr hI
    constructor
    · rintro ⟨he, hs⟩ v hv
      refine Prod.ext (funext fun ⟨d, hd⟩ => he _ fun x hx hx0 e => hv ?_) (hs v hv)
      rw [← hd]
      exact vert_mem_of_edge_mem hx hx0 e
    · intro hv
      refine ⟨fun e he => ?_, fun v hv' => congrArg Prod.snd (hv v hv')⟩
      obtain ⟨d, rfl⟩ := Γ.edge_surjective e
      by_cases hW : Γ.vert d ∈ L.plaquetteVertices p
      · obtain ⟨X', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hI
        obtain ⟨X, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        split_ifs at h with hc
        · have hl := stateLabel_eq_of_siteProduct_ne_zero hΓ
            (Finset.prod_ne_zero_iff.1 h ⟨_, hW⟩ (Finset.mem_univ _)) rfl he
          have l' := congrFun (congrArg Prod.fst (hc ⟨_, hW⟩).1) ⟨d, rfl⟩
          have l := congrFun (congrArg Prod.fst (hc ⟨_, hW⟩).2) ⟨d, rfl⟩
          exact (l'.symm.trans hl).trans l
        · exact absurd rfl h
      · exact congrFun (congrArg Prod.fst (hv _ hW)) ⟨d, rfl⟩
  simp only [hprod]
  by_cases hO : (∀ e, (∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ e) →
      T.dartLabel Γ c' (b.1 e) = T.dartLabel Γ c (b.1 e)) ∧
    ∀ v, v ∉ L.plaquetteVertices p → c' (Sum.inr v) = c (Sum.inr v)
  · simp only [if_pos hO]
    refine Eq.trans (b := ∑ dep, ∑ arr,
      L.linkWeight T B b p s (T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1)))
        (T.dartLabel Γ c' (b.1 (Γ.edge (L.start p).1))) dep arr * Inside dep arr) ?_ ?_
    · have hstate : ∀ X' X : L.plaquetteVertices p → Σ a b c, T.V a b c,
          (∀ (u : L.plaquetteVertices p) (r : D), Γ.vert r = u → Γ.IsRoot b.1 r →
            T.IsStateAt Γ b.1 c' r (X' u) ∧ T.IsStateAt Γ b.1 c r (X u)) ↔
          ∀ u : L.plaquetteVertices p,
            stateConfig Γ b.1 u.1 (X' u) = localConfig Γ b.1 c' u.1 ∧
              stateConfig Γ b.1 u.1 (X u) = localConfig Γ b.1 c u.1 := fun X' X => by
        simp only [imp_and, forall_and, forall_isStateAt_iff hΓ p]
      simp only [hstate, sum_endWeight_mul_transferMatrix, Inside, Finset.mul_sum, mul_ite,
        mul_zero]
      symm
      refine Eq.trans (Finset.sum_congr rfl fun dep _ => Finset.sum_comm) ?_
      refine Eq.trans Finset.sum_comm (Finset.sum_congr rfl fun X' _ => ?_)
      refine Eq.trans (Finset.sum_congr rfl fun dep _ => Finset.sum_comm) ?_
      refine Eq.trans Finset.sum_comm (Finset.sum_congr rfl fun X _ => ?_)
      split_ifs <;> simp
    · refine Finset.sum_congr rfl fun dep _ => Finset.sum_congr rfl fun arr _ => ?_
      by_cases hI : Inside dep arr = 0
      · simp [hI]
      · rw [if_pos ((hiff dep arr hI).1 hO), one_mul]
  · simp only [if_neg hO]
    refine (Finset.sum_eq_zero fun dep _ => Finset.sum_eq_zero fun arr _ => ?_).symm
    by_cases hI : Inside dep arr = 0
    · simp [hI]
    · rw [if_neg fun h => hO ((hiff dep arr hI).2 h), zero_mul, mul_zero]

omit hΓ [Fintype E] [Fintype V] [DecidableEq E] in
/-- What a non-zero factor at a vertex forces: equal local configurations away from the curve,
states on both sides on it. -/
theorem localConfig_eq_or_exists_state {p : P} {s : M}
    {dep arr : Fin (L.visitCount p) → Σ a b c, T.V a b c} {v : V} {ℓ' ℓ : T.LocalConfig Γ v}
    (h : L.loopTensor T B b p s dep arr v ℓ' ℓ ≠ 0) :
    (v ∉ L.plaquetteVertices p ∧ ℓ' = ℓ) ∨
      v ∈ L.plaquetteVertices p ∧ ∃ y' y, stateConfig Γ b.1 v y' = ℓ' ∧
        stateConfig Γ b.1 v y = ℓ ∧
        siteProduct (fun i : Fin (L.visitCount p) => Γ.vert (L.entryPoint p i).1)
          (L.visitFactor T B b p s dep arr) v y' y ≠ 0 := by
  unfold loopTensor siteTensor at h
  split_ifs at h with hv he
  · obtain ⟨y', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨y, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    split_ifs at h with hc
    · exact Or.inr ⟨hv, y', y, hc.1, hc.2, h⟩
    · exact absurd rfl h
  · exact Or.inl ⟨hv, he⟩
  · exact absurd rfl h

omit [Fintype E] in
/-- `B_p^s` keeps admissibility, so it commutes with the vertex projections. -/
theorem commute_vertexProj_loopOp [Fintype E] (v : V) (p : P) (s : M) :
    Commute (T.vertexProj Γ b v) (L.loopOp T B b p s) := by
  rw [loopOp_eq_sum_linkWeight_mul_prod hΓ, vertexProj, Commute, SemiconjBy, ← map_mul,
    ← map_mul]
  congr 1
  ext c' c
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun dep _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun arr _ => ?_
  by_cases h : (∏ w, L.loopTensor T B b p s dep arr w (localConfig Γ b.1 c' w)
      (localConfig Γ b.1 c w)) = 0
  · rw [h, mul_zero, mul_zero, zero_mul]
  · have hiff : T.IsAdmissibleAt Γ b.1 c' v ↔ T.IsAdmissibleAt Γ b.1 c v := by
      rw [isAdmissibleAt_iff_exists_stateConfig b.2 hΓ,
        isAdmissibleAt_iff_exists_stateConfig b.2 hΓ]
      rcases localConfig_eq_or_exists_state (Finset.prod_ne_zero_iff.1 h v (Finset.mem_univ v))
        with ⟨-, he⟩ | ⟨-, y', y, h1, h2, -⟩
      · rw [he]
      · exact iff_of_true ⟨y', h1.symm⟩ ⟨y, h2.symm⟩
    rw [if_congr hiff rfl rfl, mul_comm]

end Global

end LatticeConjectures.PlaquetteCurves
