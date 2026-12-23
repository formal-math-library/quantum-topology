import Canon.Lemmas.FusionTheory.WalkerWang.StepProduct
import Canon.Lemmas.FusionTheory.WalkerWang.VisitMatrix

/-!
# The plaquette operator as a network of local tensors

An entry of `B_p^s` is a sum over one optional junction on each edge, of the product over all
vertices of a local tensor that depends on the local configurations and the junctions at the darts
of the vertex alone. At a vertex of the loop it is the matrix of the visit, at another vertex it
is one when the local configurations agree and no junction is there.

## Main definitions

* `FusionTheory.visitTensor`, `FusionTheory.loopTensor`: the local tensors.

## Main results

* `FusionTheory.visitTensor_apply`: the tensor of a visit in terms of its matrix.
* `FusionTheory.toMatrix_walkerWangLoopOp`: the entries of `B_p^s`.
-/

-- the matrices on the states of all vertices of a plaquette need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FusionTheory

open CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (T : FusionTheory M) (B : T.Braiding) (Γ : CombinatorialMapB D V E F)
  (b : {dir : E → D // Γ.IsBranching dir}) {P : Type*} (L : Γ.PlaquetteSystem P)

/-- The junctions at the darts of a visit that starts at `x`: `j` at the entry, `j'` at the exit,
none at the other darts. -/
noncomputable def visitBond (x : Γ.SidePoint L.mid L.corner) (j' j : Σ a b c, T.V a b c) (d : D) :
    Option (Σ a b c, T.V a b c) :=
  if d = x.1 then some j else if d = (L.exitPoint x).1 then some j' else none

/-- The tensor of the visit that starts at `x`, at the vertex `v`. -/
noncomputable def visitTensor (s : M) (x : Γ.SidePoint L.mid L.corner) (v : V)
    (ℓ' ℓ : T.LocalConfig Γ v) (g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) : ℂ :=
  ∑ y' : Σ a b c, T.V a b c, ∑ y : Σ a b c, T.V a b c, ∑ j' : Σ a b c, T.V a b c,
    ∑ j : Σ a b c, T.V a b c,
      if stateConfig Γ b.1 v y' = ℓ' ∧ stateConfig Γ b.1 v y = ℓ ∧
          ∀ d, g d = T.visitBond Γ L x j' j d.1 then
        T.visitMatrix B Γ b L s x (y', j') (y, j)
      else 0

/-- The local tensor of `B_p^s` at the vertex `v`. -/
noncomputable def loopTensor (p : P) (s : M) (v : V) (ℓ' ℓ : T.LocalConfig Γ v)
    (g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) : ℂ :=
  if v ∈ plaquetteVertices Γ L p then
    ∑ i ∈ (Finset.range (L.visitCount p)).filter fun i => Γ.vert (L.entryPoint p i).1 = v,
      T.visitTensor B Γ b L s (L.entryPoint p i) v ℓ' ℓ g
  else if ℓ' = ℓ ∧ ∀ d, g d = none then 1 else 0

variable {T B Γ b L}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The steps along a chord slide at the vertex of the chord alone. -/
theorem vert_of_mem_chordSteps {x y : Γ.SidePoint L.mid L.corner} {d : D}
    (h : Sum.inl d ∈ chordSteps Γ b L x y) : Γ.vert d = Γ.vert x.1 := by
  simp only [chordSteps, List.mem_append, List.mem_flatMap, List.mem_cons] at h
  rcases h with h | ⟨j, -, h | h⟩
  · split_ifs at h <;> simp at h
  · rw [Sum.inl.inj h, Γ.vert_rot_pow_apply]
  · split_ifs at h <;> simp at h

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A step at the vertex `w` acts on the state of `w` and the junction. -/
theorem stepMatrix_eq_liftAt {p : P} {s : M} (w : plaquetteVertices Γ L p)
    {σ : D ⊕ (D × Bool × Bool)} (hσ : ∀ d, σ = Sum.inl d → Γ.vert d = w) :
    T.stepMatrix B Γ b L p s σ = liftAt w (T.localStep B Γ b s σ) := by
  obtain ⟨w, hw⟩ := w
  ext X' X
  rcases σ with d | ⟨d, top, back⟩
  · obtain rfl : Γ.vert d = w := hσ d rfl
    simp only [stepMatrix, liftAt, localStep, Matrix.of_apply, dif_pos hw]
  · simp only [stepMatrix, liftAt, localStep, Matrix.of_apply]
    by_cases h : X'.1 = X.1
    · simp [h]
    · rw [if_neg h]
      split_ifs with h1 h2
      · exact absurd (funext fun u => if hu : u = ⟨w, hw⟩ then hu ▸ h2 else h1 u hu) h
      all_goals rfl

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The vertex of visit number `i` is a vertex of the plaquette. -/
theorem vert_entryPoint_mem (p : P) (i : ℕ) :
    Γ.vert (L.entryPoint p i).1 ∈ plaquetteVertices Γ L p :=
  List.mem_toFinset.2 (List.mem_map.2 ⟨_, L.entryPoint_mem_loop p i, rfl⟩)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The transfer matrix is the product of the lifted matrices of the visits. -/
theorem transferMatrix_eq_prod_visitMatrix (p : P) (s : M) {n : ℕ} (hn : L.visitCount p = n) :
    T.transferMatrix B Γ b L p s =
      ((List.ofFn fun i : Fin n => liftAt
        (⟨_, vert_entryPoint_mem (L := L) p i⟩ : plaquetteVertices Γ L p)
        (T.visitMatrix B Γ b L s (L.entryPoint p i))).reverse).prod := by
  have h : ∀ l : List ℕ,
      ((((l.map (L.entryPoint p)).flatMap L.visitPoints).flatMap fun x =>
        chordSteps Γ b L x (L.chord x)).map (T.stepMatrix B Γ b L p s)).reverse.prod =
      ((l.map fun i => liftAt
        (⟨_, vert_entryPoint_mem (L := L) p i⟩ : plaquetteVertices Γ L p)
        (T.visitMatrix B Γ b L s (L.entryPoint p i))).reverse).prod := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.flatMap_cons, List.flatMap_append, List.map_append,
        List.reverse_append, List.prod_append, List.reverse_cons, List.prod_singleton, ih]
      congr 1
      rw [visitMatrix, liftAt_list_prod, List.map_reverse, List.map_map, visitSteps]
      refine congrArg List.prod (congrArg List.reverse (List.map_congr_left fun σ hσ => ?_))
      refine stepMatrix_eq_liftAt _ fun d hd => ?_
      obtain ⟨y, hy, hyσ⟩ := List.mem_flatMap.1 hσ
      subst hd
      exact (vert_of_mem_chordSteps hyσ).trans (L.vert_of_mem_visitPoints hy)
  unfold transferMatrix
  rw [L.loop_eq_flatMap, h, hn]
  refine congrArg List.prod (congrArg List.reverse
    (List.ext_getElem (by simp) fun k h1 h2 => ?_))
  simp

variable (hΓ : Γ.IsTrivalent)
include hΓ

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A vertex of a plaquette is the vertex of exactly one of its visits. -/
theorem existsUnique_visit {p : P} {v : V} (hv : v ∈ plaquetteVertices Γ L p) :
    ∃! i, i < L.visitCount p ∧ Γ.vert (L.entryPoint p i).1 = v := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
  obtain ⟨i, hi, hxi⟩ := L.exists_mem_visitPoints hx
  refine ⟨i, ⟨hi, (L.vert_of_mem_visitPoints hxi).symm⟩, ?_⟩
  rintro j ⟨hj, hjv⟩
  refine L.entryPoint_injOn p hj hi (L.eq_of_vert_eq hΓ (L.entryPoint_mem_loop p j)
    (L.entryPoint_mem_loop p i) (L.entryPoint_side p j) (L.entryPoint_side p i) ?_)
  rw [hjv, L.vert_of_mem_visitPoints hxi]

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The local tensor at the vertex of a visit is the tensor of the visit. -/
theorem loopTensor_vert_entryPoint {p : P} {i : ℕ} (hi : i < L.visitCount p) (s : M)
    (ℓ' ℓ : T.LocalConfig Γ (Γ.vert (L.entryPoint p i).1))
    (g : {d // Γ.vert d = Γ.vert (L.entryPoint p i).1} → Option (Σ a b c, T.V a b c)) :
    T.loopTensor B Γ b L p s _ ℓ' ℓ g =
      T.visitTensor B Γ b L s (L.entryPoint p i) _ ℓ' ℓ g := by
  rw [loopTensor, if_pos (vert_entryPoint_mem p i)]
  refine Finset.sum_eq_single_of_mem i (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, rfl⟩)
    fun j hj hne => absurd ?_ hne
  obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
  exact (existsUnique_visit hΓ (vert_entryPoint_mem p i)).unique
    ⟨Finset.mem_range.1 hj1, hj2⟩ ⟨hi, rfl⟩

omit hΓ [Fintype V] [Fintype E] [DecidableEq E] in
/-- The tensor of a visit at given junctions is the entry of its matrix between the states. -/
theorem visitTensor_apply {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hx0 : x.2.1 = false) (s : M) (ℓ' ℓ : T.LocalConfig Γ (Γ.vert x.1))
    (g : {d // Γ.vert d = Γ.vert x.1} → Option (Σ a b c, T.V a b c))
    {j' j : Σ a b c, T.V a b c} (hg : ∀ d, g d = T.visitBond Γ L x j' j d.1) :
    T.visitTensor B Γ b L s x _ ℓ' ℓ g = ∑ y', ∑ y,
      if stateConfig Γ b.1 _ y' = ℓ' ∧ stateConfig Γ b.1 _ y = ℓ then
        T.visitMatrix B Γ b L s x (y', j') (y, j)
      else 0 := by
  have hne : (L.exitPoint x).1 ≠ x.1 := (L.dart_ne_exitPoint_dart hx hx hx0 hx0).symm
  refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun y _ => ?_
  have key : ∀ k' k, (∀ d, g d = T.visitBond Γ L x k' k d.1) → k' = j' ∧ k = j := by
    intro k' k hk
    have a := (hk ⟨x.1, rfl⟩).symm.trans (hg ⟨x.1, rfl⟩)
    have z := (hk ⟨_, L.vert_exitPoint hx0⟩).symm.trans (hg ⟨_, L.vert_exitPoint hx0⟩)
    simp only [visitBond, if_true, if_neg hne, Option.some.injEq] at a z
    exact ⟨z, a⟩
  rw [Finset.sum_eq_single j', Finset.sum_eq_single j]
  · simp only [hg, implies_true, and_true]
  · intro k _ hk
    exact if_neg fun h => hk (key j' k h.2.2).2
  · simp
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun k _ => if_neg fun h => hk' (key k' k h.2.2).1
  · simp

omit hΓ [Fintype V] [DecidableEq V] in
/-- A sum over optional junctions on the edges of a function that vanishes unless the junctions
are on the edges of the loop alone is a sum over one junction for each visit. -/
theorem sum_bonds_eq_sum_fun {p : P} {n : ℕ} (hn : L.visitCount p = n + 1) {N : Type*}
    [AddCommMonoid N] (Φ : (E → Option (Σ a b c, T.V a b c)) → N)
    (hsome : ∀ g, Φ g ≠ 0 → ∀ i : Fin (n + 1), (g (Γ.edge (L.entryPoint p i).1)).isSome)
    (hnone : ∀ g, Φ g ≠ 0 →
      ∀ e, (∀ i : Fin (n + 1), Γ.edge (L.entryPoint p i).1 ≠ e) → g e = none) :
    ∑ g, Φ g = ∑ h : Fin (n + 1) → Σ a b c, T.V a b c,
      Φ (Function.extend (fun i : Fin (n + 1) => Γ.edge (L.entryPoint p i).1)
        (fun i => some (h i)) fun _ => none) := by
  have hinj : Function.Injective fun i : Fin (n + 1) => Γ.edge (L.entryPoint p i).1 := fun i k h =>
    Fin.ext (L.entryPoint_injOn p (hn.symm ▸ i.isLt) (hn.symm ▸ k.isLt)
      (L.eq_of_edge_eq (L.entryPoint_mem_loop p i) (L.entryPoint_mem_loop p k)
        (L.entryPoint_side p i) (L.entryPoint_side p k) h))
  symm
  refine Finset.sum_bij_ne_zero (fun h _ _ => Function.extend
    (fun i : Fin (n + 1) => Γ.edge (L.entryPoint p i).1) (fun i => some (h i)) fun _ => none)
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ fun _ _ _ => rfl
  · intro h _ _ k _ _ e
    funext i
    simpa [hinj.extend_apply] using congrFun e (Γ.edge (L.entryPoint p i).1)
  · intro g _ hg
    have hs := hsome g hg
    have heq : Function.extend (fun i : Fin (n + 1) => Γ.edge (L.entryPoint p i).1)
        (fun i => some ((g (Γ.edge (L.entryPoint p i).1)).get (hs i))) (fun _ => none) = g := by
      funext e
      by_cases he : ∃ i : Fin (n + 1), Γ.edge (L.entryPoint p i).1 = e
      · obtain ⟨i, rfl⟩ := he
        rw [hinj.extend_apply, Option.some_get]
      · rw [Function.extend_apply' _ _ _ he, hnone g hg e fun i hi => he ⟨i, hi⟩]
    exact ⟨_, Finset.mem_univ _, by rwa [heq], heq⟩

omit hΓ [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The edge of the exit of visit number `i` is that of the entry of the next visit. -/
theorem edge_exitPoint_entryPoint {p : P} {n : ℕ} (hn : L.visitCount p = n + 1)
    (i : Fin (n + 1)) :
    Γ.edge (L.exitPoint (L.entryPoint p i)).1 = Γ.edge (L.entryPoint p (i + 1 : Fin (n + 1))).1 := by
  rw [← L.edge_nextEntry (L.entryPoint_side p i), ← L.entryPoint_succ]
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
  · simp [Fin.coeSucc_eq_succ]
  · rw [Fin.last_add_one, Fin.val_last,
      show L.entryPoint p (n + 1) = L.start p by rw [← hn]; exact L.entryPoint_visitCount p]
    rfl

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The bonds of one junction for each visit, at the darts of a visit. -/
theorem extend_eq_visitBond {p : P} {n : ℕ} (hn : L.visitCount p = n + 1)
    (h : Fin (n + 1) → Σ a b c, T.V a b c) (i : Fin (n + 1)) (d : D)
    (hd : Γ.vert d = Γ.vert (L.entryPoint p i).1) :
    Function.extend (fun i : Fin (n + 1) => Γ.edge (L.entryPoint p i).1)
        (fun i => some (h i)) (fun _ => none) (Γ.edge d) =
      T.visitBond Γ L (L.entryPoint p i) (h (i + 1)) (h i) d := by
  have hinj : Function.Injective fun i : Fin (n + 1) => Γ.edge (L.entryPoint p i).1 := fun i k h =>
    Fin.ext (L.entryPoint_injOn p (hn.symm ▸ i.isLt) (hn.symm ▸ k.isLt)
      (L.eq_of_edge_eq (L.entryPoint_mem_loop p i) (L.entryPoint_mem_loop p k)
        (L.entryPoint_side p i) (L.entryPoint_side p k) h))
  unfold visitBond
  split_ifs with ha hz
  · subst ha
    exact hinj.extend_apply ..
  · subst hz
    rw [edge_exitPoint_entryPoint hn i]
    exact hinj.extend_apply ..
  · refine Function.extend_apply' _ _ _ ?_
    rintro ⟨k, hk⟩
    exact L.edge_ne_of_dart_ne hΓ (L.entryPoint_mem_loop p i) (L.entryPoint_mem_loop p k)
      (L.entryPoint_side p i) (L.entryPoint_side p k) hd ha hz hk.symm

omit hΓ [Fintype V] [Fintype E] [DecidableEq E] in
/-- Both ends of an edge of a loop are vertices of its plaquette. -/
theorem vert_mem_of_edge_eq {p : P} {n : ℕ} (hn : L.visitCount p = n + 1)
    {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p) (hx0 : x.2.1 = false) {d : D}
    (h : Γ.edge x.1 = Γ.edge d) : Γ.vert d ∈ plaquetteVertices Γ L p := by
  rcases (Γ.edge_eq_iff x.1 d).1 h with rfl | rfl
  · exact List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, rfl⟩)
  · obtain ⟨i, hi, rfl⟩ := L.exists_entryPoint_eq hx hx0
    obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), k + 1 = ⟨i, hn ▸ hi⟩ := ⟨_, sub_add_cancel _ 1⟩
    have e2 := edge_exitPoint_entryPoint hn k
    rw [hk] at e2
    refine List.mem_toFinset.2 (List.mem_map.2 ⟨_, L.entryPoint_mem_loop p k, ?_⟩)
    rcases (Γ.edge_eq_iff _ _).1 e2 with e' | e'
    · exact absurd e' (L.dart_ne_exitPoint_dart (L.entryPoint_mem_loop p i)
        (L.entryPoint_mem_loop p k) (L.entryPoint_side p i) (L.entryPoint_side p k))
    · rw [e', Γ.flip_flip, L.vert_exitPoint (L.entryPoint_side p k)]

omit [Fintype E] [DecidableEq E] in
/-- The product of the local tensors at bonds of one junction for each visit. -/
theorem prod_loopTensor_extend {p : P} {n : ℕ} (hn : L.visitCount p = n + 1) (s : M)
    (c' c : (x : E ⊕ V) → T.SiteBasis Γ x) (h : Fin (n + 1) → Σ a b c, T.V a b c) :
    (∏ v, T.loopTensor B Γ b L p s v (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v) fun d =>
      Function.extend (fun i : Fin (n + 1) => Γ.edge (L.entryPoint p i).1)
        (fun i => some (h i)) (fun _ => none) (Γ.edge d.1)) =
    (if ∀ v, v ∉ plaquetteVertices Γ L p → localConfig Γ b.1 c' v = localConfig Γ b.1 c v
      then 1 else 0) *
    ∏ i : Fin (n + 1), ∑ y', ∑ y,
      if stateConfig Γ b.1 _ y' = localConfig Γ b.1 c' (Γ.vert (L.entryPoint p i).1) ∧
          stateConfig Γ b.1 _ y = localConfig Γ b.1 c (Γ.vert (L.entryPoint p i).1) then
        T.visitMatrix B Γ b L s (L.entryPoint p i) (y', h (i + 1)) (y, h i)
      else 0 := by
  rw [← Finset.prod_mul_prod_compl (plaquetteVertices Γ L p), mul_comm]
  congr 1
  · rw [Finset.prod_congr rfl (g := fun v =>
      if localConfig (T := T) Γ b.1 c' v = localConfig Γ b.1 c v then (1 : ℂ) else 0)]
    · split_ifs with hall
      · exact Finset.prod_eq_one fun v hv => if_pos (hall v (Finset.mem_compl.1 hv))
      · push Not at hall
        obtain ⟨v, hv, hne⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_compl.2 hv) (if_neg hne)
    · intro v hv
      rw [loopTensor, if_neg (Finset.mem_compl.1 hv)]
      refine if_congr (and_iff_left fun d => Function.extend_apply' _ _ _ ?_) rfl rfl
      rintro ⟨k, hk⟩
      exact Finset.mem_compl.1 hv (d.2 ▸ vert_mem_of_edge_eq hn
        (L.entryPoint_mem_loop p k) (L.entryPoint_side p k) hk)
  · refine (Finset.prod_bij (fun (i : Fin (n + 1)) _ => Γ.vert (L.entryPoint p i).1)
      (fun i _ => vert_entryPoint_mem p i) ?_ ?_ fun i _ => ?_).symm
    · intro i _ k _ e
      exact Fin.ext ((existsUnique_visit hΓ (vert_entryPoint_mem (L := L) p i)).unique
        ⟨hn.symm ▸ i.isLt, rfl⟩ ⟨hn.symm ▸ k.isLt, e.symm⟩)
    · intro v hv
      obtain ⟨i, ⟨hi, hiv⟩, -⟩ := existsUnique_visit hΓ hv
      exact ⟨⟨i, hn ▸ hi⟩, Finset.mem_univ _, hiv⟩
    · rw [loopTensor_vert_entryPoint hΓ (hn.symm ▸ i.isLt)]
      exact (visitTensor_apply (L.entryPoint_mem_loop p i) (L.entryPoint_side p i) s _ _ _
        fun d => extend_eq_visitBond hΓ hn h i d.1 d.2).symm

omit [Fintype E] [DecidableEq E] in
/-- A non-zero local tensor has junctions on the edges of the loop alone. -/
theorem bonds_of_prod_loopTensor_ne_zero {p : P} {n : ℕ} (hn : L.visitCount p = n + 1) {s : M}
    {ℓ' ℓ : ∀ v, T.LocalConfig Γ v} {g : E → Option (Σ a b c, T.V a b c)}
    (hg : (∏ v, T.loopTensor B Γ b L p s v (ℓ' v) (ℓ v) fun d => g (Γ.edge d.1)) ≠ 0) :
    (∀ i : Fin (n + 1), (g (Γ.edge (L.entryPoint p i).1)).isSome) ∧
      ∀ e, (∀ i : Fin (n + 1), Γ.edge (L.entryPoint p i).1 ≠ e) → g e = none := by
  have hv := fun v => Finset.prod_ne_zero_iff.1 hg v (Finset.mem_univ v)
  refine ⟨fun i => ?_, fun e he => ?_⟩
  · have h := hv (Γ.vert (L.entryPoint p i).1)
    rw [loopTensor_vert_entryPoint hΓ (hn.symm ▸ i.isLt), visitTensor] at h
    obtain ⟨y', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨y, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨j', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨j, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    split_ifs at h with hc
    · simp [hc.2.2 ⟨(L.entryPoint p i).1, rfl⟩, visitBond]
    · exact absurd rfl h
  · obtain ⟨d, rfl⟩ := Γ.edge_surjective e
    have h := hv (Γ.vert d)
    by_cases hW : Γ.vert d ∈ plaquetteVertices Γ L p
    · rw [loopTensor, if_pos hW] at h
      obtain ⟨i, hi, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      rw [Finset.mem_range] at hi1
      rw [visitTensor] at h
      obtain ⟨y', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨y, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨j', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨j, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      split_ifs at h with hc
      · have h1 : d ≠ (L.entryPoint p i).1 := fun e' =>
          he ⟨i, hn ▸ hi1⟩ (congrArg Γ.edge e'.symm)
        have h2 : d ≠ (L.exitPoint (L.entryPoint p i)).1 := fun e' =>
          he (⟨i, hn ▸ hi1⟩ + 1)
            ((edge_exitPoint_entryPoint hn ⟨i, hn ▸ hi1⟩).symm.trans
              (congrArg Γ.edge e'.symm))
        simpa [visitBond, h1, h2] using hc.2.2 ⟨d, rfl⟩
      · exact absurd rfl h
    · rw [loopTensor, if_neg hW] at h
      split_ifs at h with hc
      · exact hc.2 ⟨d, rfl⟩
      · exact absurd rfl h

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The visits of a plaquette are in bijection with its vertices. -/
theorem bijective_vert_entryPoint {p : P} {n : ℕ} (hn : L.visitCount p = n + 1) :
    Function.Bijective fun i : Fin (n + 1) =>
      (⟨_, vert_entryPoint_mem (L := L) p i⟩ : plaquetteVertices Γ L p) :=
  ⟨fun i k e => Fin.ext ((existsUnique_visit hΓ (vert_entryPoint_mem (L := L) p i)).unique
      ⟨hn.symm ▸ i.isLt, rfl⟩ ⟨hn.symm ▸ k.isLt, (congrArg Subtype.val e).symm⟩),
    fun v => by
      obtain ⟨i, ⟨hi, hiv⟩, -⟩ := existsUnique_visit hΓ v.2
      exact ⟨⟨i, hn ▸ hi⟩, Subtype.ext hiv⟩⟩

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The labels that an entry of a visit matrix forces on configurations with the given states. -/
theorem dartLabel_of_visitMatrix_ne_zero {p : P} {x : Γ.SidePoint L.mid L.corner}
    (hx : x ∈ L.loop p) (hx0 : x.2.1 = false) {s : M} {y' y j' j : Σ a b c, T.V a b c}
    (hK : T.visitMatrix B Γ b L s x (y', j') (y, j) ≠ 0)
    {c' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (h' : stateConfig Γ b.1 _ y' = localConfig Γ b.1 c' (Γ.vert x.1))
    (h : stateConfig Γ b.1 _ y = localConfig Γ b.1 c (Γ.vert x.1)) :
    (j.1 = s ∧
      T.dartLabel Γ c (b.1 (Γ.edge x.1)) =
        (if b.1 (Γ.edge x.1) = x.1 then j.2.2.1 else j.2.1) ∧
      T.dartLabel Γ c' (b.1 (Γ.edge x.1)) =
        (if b.1 (Γ.edge x.1) = x.1 then j.2.1 else j.2.2.1)) ∧
    ∀ d, Γ.vert d = Γ.vert x.1 → (∀ z ∈ L.loop p, z.2.1 = false → Γ.edge z.1 ≠ Γ.edge d) →
      T.dartLabel Γ c' (b.1 (Γ.edge d)) = T.dartLabel Γ c (b.1 (Γ.edge d)) := by
  obtain ⟨⟨e1, e2, e3⟩, -, e5⟩ := stateLabel_of_visitMatrix_ne_zero L hΓ hx hx0 hK
  have l' : ∀ d, Γ.vert d = Γ.vert x.1 →
      stateLabel Γ b.1 y' d = T.dartLabel Γ c' (b.1 (Γ.edge d)) :=
    fun d hd => congrFun (congrArg Prod.fst h') ⟨d, hd⟩
  have l : ∀ d, Γ.vert d = Γ.vert x.1 →
      stateLabel Γ b.1 y d = T.dartLabel Γ c (b.1 (Γ.edge d)) :=
    fun d hd => congrFun (congrArg Prod.fst h) ⟨d, hd⟩
  refine ⟨⟨e1, (l _ rfl).symm.trans e2, (l' _ rfl).symm.trans e3⟩, fun d hd hk => ?_⟩
  rw [← l d hd, ← l' d hd]
  refine e5 d hd (fun e => hk _ hx hx0 (congrArg Γ.edge e.symm)) fun e => ?_
  exact hk _ (L.nextEntry_mem_loop hx) (L.visitLength_spec hx0).2
    ((L.edge_nextEntry hx0).trans (congrArg Γ.edge e.symm))

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A configuration has given states at the roots of the vertices of a plaquette exactly when it
has their local configurations at the vertices of the visits. -/
theorem forall_isStateAt_iff {p : P} {n : ℕ} (hn : L.visitCount p = n + 1)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) (X : plaquetteVertices Γ L p → Σ a b c, T.V a b c) :
    (∀ (u : plaquetteVertices Γ L p) (r : D), Γ.vert r = u → Γ.IsRoot b.1 r →
        T.IsStateAt Γ b.1 c r (X u)) ↔
      ∀ i : Fin (n + 1), stateConfig Γ b.1 _ (X ⟨_, vert_entryPoint_mem p i⟩) =
        localConfig Γ b.1 c (Γ.vert (L.entryPoint p i).1) := by
  constructor
  · intro h i
    obtain ⟨r, ⟨hr1, hr2⟩, -⟩ := b.2.existsUnique_isRoot hΓ (Γ.vert (L.entryPoint p i).1)
    have a1 := h ⟨_, vert_entryPoint_mem p i⟩ r hr1 hr2
    rw [isStateAt_iff_localConfig_eq b.2 hΓ hr2, hr1] at a1
    exact a1.symm
  · intro h u r hr1 hr2
    obtain ⟨i, rfl⟩ := (bijective_vert_entryPoint hΓ hn).2 u
    rw [isStateAt_iff_localConfig_eq b.2 hΓ hr2, hr1]
    exact (h i).symm

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The partial trace of the transfer matrix, over the junctions with the string label and the
labels of the first edge, as a sum over one junction for each visit. -/
theorem sum_transferMatrix_diag {p : P} {n : ℕ} (hn : L.visitCount p = n + 1) {s : M}
    {c' c : (x : E ⊕ V) → T.SiteBasis Γ x} {o : Bool} {old new : M}
    (ho : o = decide (b.1 (Γ.edge (L.start p).1) = (L.start p).1))
    (hold : old = T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1)))
    (hnew : new = T.dartLabel Γ c' (b.1 (Γ.edge (L.start p).1)))
    (X' X : plaquetteVertices Γ L p → Σ a b c, T.V a b c)
    (h' : stateConfig Γ b.1 _ (X' ⟨_, vert_entryPoint_mem p ((0 : Fin (n + 1)) : ℕ)⟩) =
      localConfig Γ b.1 c' (Γ.vert (L.entryPoint p ((0 : Fin (n + 1)) : ℕ)).1))
    (h : stateConfig Γ b.1 _ (X ⟨_, vert_entryPoint_mem p ((0 : Fin (n + 1)) : ℕ)⟩) =
      localConfig Γ b.1 c (Γ.vert (L.entryPoint p ((0 : Fin (n + 1)) : ℕ)).1)) :
    (∑ ψ : T.V s (bif o then new else old) (bif o then old else new),
        T.transferMatrix B Γ b L p s (X', ⟨s, _, _, ψ⟩) (X, ⟨s, _, _, ψ⟩)) =
      ∑ k : Fin (n + 1) → Σ a b c, T.V a b c, ∏ i : Fin (n + 1),
        T.visitMatrix B Γ b L s (L.entryPoint p i)
          (X' ⟨_, vert_entryPoint_mem p i⟩, k (i + 1)) (X ⟨_, vert_entryPoint_mem p i⟩, k i) := by
  refine Eq.trans ?_ ((congrArg (fun A => ∑ j, A (X', j) (X, j))
    (transferMatrix_eq_prod_visitMatrix (B := B) (b := b) p s hn)).trans
      (sum_prod_liftAt_diag _ (bijective_vert_entryPoint hΓ hn) _ X' X))
  have hzero : ∀ j : Σ a b c, T.V a b c, T.transferMatrix B Γ b L p s (X', j) (X, j) ≠ 0 →
      j.1 = s ∧ j.2.1 = (bif o then new else old) ∧ j.2.2.1 = (bif o then old else new) := by
    intro j hj
    rw [transferMatrix_eq_prod_visitMatrix p s hn,
      prod_liftAt_apply _ (bijective_vert_entryPoint hΓ hn).1] at hj
    split_ifs at hj
    · obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
      split_ifs at hg with hg0
      · have hK := Finset.prod_ne_zero_iff.1 hg (0 : Fin (n + 1)) (Finset.mem_univ _)
        rw [Fin.castSucc_zero, hg0.1] at hK
        obtain ⟨⟨e1, e2, e3⟩, -⟩ := dartLabel_of_visitMatrix_ne_zero hΓ
          (L.entryPoint_mem_loop p _) (L.entryPoint_side p _) hK h' h
        have e0 : L.entryPoint p ((0 : Fin (n + 1)) : ℕ) = L.start p := rfl
        rw [e0] at e2 e3
        rw [ho, hold, hnew, e2, e3]
        refine ⟨e1, ?_⟩
        by_cases hh : b.1 (Γ.edge (L.start p).1) = (L.start p).1
        · rw [decide_eq_true hh, if_pos hh, if_pos hh]
          exact ⟨rfl, rfl⟩
        · rw [decide_eq_false hh, if_neg hh, if_neg hh]
          exact ⟨rfl, rfl⟩
      · exact absurd rfl hg
    · exact absurd rfl hj
  refine Finset.sum_bij_ne_zero (fun ψ _ _ => ⟨s, _, _, ψ⟩) (fun _ _ _ => Finset.mem_univ _)
    (fun ψ _ _ ψ' _ _ e => by simpa using e) (fun j _ hj => ?_) fun _ _ _ => rfl
  obtain ⟨a, a', a'', ψ⟩ := j
  obtain ⟨ea, eb, ec⟩ := hzero _ hj
  dsimp only at ea eb ec
  subst ea eb ec
  exact ⟨ψ, Finset.mem_univ _, hj, rfl⟩

/-- **The entries of `B_p^s`.** The operator is the contraction of its local tensors. -/
theorem toMatrix_walkerWangLoopOp (p : P) (s : M) :
    T.walkerWangLoopOp B Γ b L p s = Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.of fun c' c => ∑ g : E → Option (Σ a b c, T.V a b c), ∏ v,
        T.loopTensor B Γ b L p s v (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v)
          fun d => g (Γ.edge d.1)) := by
  obtain ⟨n, hn⟩ : ∃ n, L.visitCount p = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (L.visitCount_pos p)).symm⟩
  unfold walkerWangLoopOp
  congr 2
  funext c' c
  rw [sum_bonds_eq_sum_fun hn _
    (fun g hg => (bonds_of_prod_loopTensor_ne_zero hΓ hn hg).1)
    (fun g hg => (bonds_of_prod_loopTensor_ne_zero hΓ hn hg).2)]
  simp only [prod_loopTensor_extend hΓ hn]
  -- away from the loop the two configurations agree
  have hoff : ∀ h : Fin (n + 1) → Σ a b c, T.V a b c,
      (∏ i : Fin (n + 1), ∑ y', ∑ y,
        if stateConfig Γ b.1 _ y' = localConfig Γ b.1 c' (Γ.vert (L.entryPoint p i).1) ∧
            stateConfig Γ b.1 _ y = localConfig Γ b.1 c (Γ.vert (L.entryPoint p i).1) then
          T.visitMatrix B Γ b L s (L.entryPoint p i) (y', h (i + 1)) (y, h i) else 0) ≠ 0 →
      (((∀ e, (∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ e) →
          T.dartLabel Γ c' (b.1 e) = T.dartLabel Γ c (b.1 e)) ∧
        ∀ v, v ∉ plaquetteVertices Γ L p → c' (Sum.inr v) = c (Sum.inr v)) ↔
      ∀ v, v ∉ plaquetteVertices Γ L p →
        localConfig Γ b.1 c' v = localConfig Γ b.1 c v) := by
    intro h hh
    constructor
    · rintro ⟨he, hs⟩ v hv
      refine Prod.ext (funext fun ⟨d, hd⟩ => he _ fun x hx hx0 e => hv ?_) (hs v hv)
      rw [← hd]
      exact vert_mem_of_edge_eq hn hx hx0 e
    · intro hv
      refine ⟨fun e he => ?_, fun v hv' => congrArg Prod.snd (hv v hv')⟩
      obtain ⟨d, rfl⟩ := Γ.edge_surjective e
      by_cases hW : Γ.vert d ∈ plaquetteVertices Γ L p
      · obtain ⟨i, ⟨hi, hiv⟩, -⟩ := existsUnique_visit hΓ hW
        obtain ⟨y', -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero
          (Finset.prod_ne_zero_iff.1 hh ⟨i, hn ▸ hi⟩ (Finset.mem_univ _))
        obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
        split_ifs at hy with hc
        · exact (dartLabel_of_visitMatrix_ne_zero hΓ (L.entryPoint_mem_loop p _)
            (L.entryPoint_side p _) hy hc.1 hc.2).2 d hiv.symm he
        · exact absurd rfl hy
      · exact congrFun (congrArg Prod.fst (hv _ hW)) ⟨d, rfl⟩
  by_cases hO : (∀ e, (∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ e) →
      T.dartLabel Γ c' (b.1 e) = T.dartLabel Γ c (b.1 e)) ∧
    ∀ v, v ∉ plaquetteVertices Γ L p → c' (Sum.inr v) = c (Sum.inr v)
  · simp only [if_pos hO]
    refine Eq.trans (b := ∑ X' : plaquetteVertices Γ L p → Σ a b c, T.V a b c,
      ∑ X : plaquetteVertices Γ L p → Σ a b c, T.V a b c,
        ∑ h : Fin (n + 1) → Σ a b c, T.V a b c,
          ∏ i : Fin (n + 1),
            if stateConfig Γ b.1 _ (X' ⟨_, vert_entryPoint_mem p i⟩) =
                  localConfig Γ b.1 c' (Γ.vert (L.entryPoint p i).1) ∧
                stateConfig Γ b.1 _ (X ⟨_, vert_entryPoint_mem p i⟩) =
                  localConfig Γ b.1 c (Γ.vert (L.entryPoint p i).1) then
              T.visitMatrix B Γ b L s (L.entryPoint p i)
                (X' ⟨_, vert_entryPoint_mem p i⟩, h (i + 1)) (X ⟨_, vert_entryPoint_mem p i⟩, h i)
            else 0) ?_ ?_
    · refine Finset.sum_congr rfl fun X' _ => Finset.sum_congr rfl fun X _ => ?_
      simp only [Finset.prod_ite_zero, Finset.mem_univ, forall_const]
      by_cases hs : ∀ i : Fin (n + 1),
          stateConfig Γ b.1 _ (X' ⟨_, vert_entryPoint_mem p i⟩) =
              localConfig Γ b.1 c' (Γ.vert (L.entryPoint p i).1) ∧
            stateConfig Γ b.1 _ (X ⟨_, vert_entryPoint_mem p i⟩) =
              localConfig Γ b.1 c (Γ.vert (L.entryPoint p i).1)
      · have hst : ∀ (u : plaquetteVertices Γ L p) (r : D), Γ.vert r = u → Γ.IsRoot b.1 r →
            T.IsStateAt Γ b.1 c' r (X' u) ∧ T.IsStateAt Γ b.1 c r (X u) := fun u r h1 h2 =>
          ⟨(forall_isStateAt_iff hΓ hn c' X').2 (fun i => (hs i).1) u r h1 h2,
            (forall_isStateAt_iff hΓ hn c X).2 (fun i => (hs i).2) u r h1 h2⟩
        simp only [if_pos hs, if_pos hst]
        exact sum_transferMatrix_diag hΓ hn rfl rfl rfl X' X (hs 0).1 (hs 0).2
      · simp only [if_neg hs, Finset.sum_const_zero]
        refine Finset.sum_eq_zero fun ψ _ => if_neg fun h => hs fun i => ?_
        exact ⟨(forall_isStateAt_iff hΓ hn c' X').1 (fun u r h1 h2 => (h u r h1 h2).1) i,
          (forall_isStateAt_iff hΓ hn c X).1 (fun u r h1 h2 => (h u r h1 h2).2) i⟩
    · refine Eq.trans ((Finset.sum_congr rfl fun X' _ => Finset.sum_comm).trans Finset.sum_comm)
        (Finset.sum_congr rfl fun h _ => ?_)
      by_cases hh : (∏ i : Fin (n + 1), ∑ y', ∑ y,
          if stateConfig Γ b.1 _ y' = localConfig Γ b.1 c' (Γ.vert (L.entryPoint p i).1) ∧
              stateConfig Γ b.1 _ y = localConfig Γ b.1 c (Γ.vert (L.entryPoint p i).1) then
            T.visitMatrix B Γ b L s (L.entryPoint p i) (y', h (i + 1)) (y, h i) else 0) = 0
      · rw [hh, mul_zero]
        refine Eq.trans ?_ hh
        rw [Fintype.prod_sum]
        let w := Equiv.ofBijective _ (bijective_vert_entryPoint hΓ hn)
        refine Fintype.sum_equiv (Equiv.arrowCongr w (Equiv.refl _)).symm _ _ fun X' => ?_
        rw [Fintype.prod_sum]
        exact Fintype.sum_equiv (Equiv.arrowCongr w (Equiv.refl _)).symm _ _ fun X => rfl
      · rw [if_pos ((hoff h hh).1 hO), one_mul, Fintype.prod_sum]
        let w := Equiv.ofBijective _ (bijective_vert_entryPoint hΓ hn)
        refine Fintype.sum_equiv (Equiv.arrowCongr w (Equiv.refl _)).symm _ _ fun X' => ?_
        rw [Fintype.prod_sum]
        exact Fintype.sum_equiv (Equiv.arrowCongr w (Equiv.refl _)).symm _ _ fun X => rfl
  · simp only [if_neg hO]
    refine (Finset.sum_eq_zero fun h _ => ?_).symm
    by_cases hh : (∏ i : Fin (n + 1), ∑ y', ∑ y,
        if stateConfig Γ b.1 _ y' = localConfig Γ b.1 c' (Γ.vert (L.entryPoint p i).1) ∧
            stateConfig Γ b.1 _ y = localConfig Γ b.1 c (Γ.vert (L.entryPoint p i).1) then
          T.visitMatrix B Γ b L s (L.entryPoint p i) (y', h (i + 1)) (y, h i) else 0) = 0
    · rw [hh, mul_zero]
    · rw [if_neg fun h' => hO ((hoff h hh).2 h'), zero_mul]

end FusionTheory
