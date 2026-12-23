/-
Strings along paths as tensor networks.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.PassTensor
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathEnds
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathEntries

/-!
# The operator of a string as a tensor network

The operator of a string along a path is the contraction of local tensors. At a vertex that the path
passes the tensor is that of the visit of the path. At the source and at the target of an open path
one leg takes the new label of the edge on which the string ends, and elsewhere nothing changes.

## Main definitions

* `FurtherNotions.BoundaryStrings.StringPath.tensor`: the local tensors of a string.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.op_eq_tensorNetwork`
* `FurtherNotions.BoundaryStrings.StringPath.layOp_eq_tensorNetwork`
* `FurtherNotions.BoundaryStrings.StringPath.labels_of_tensor_ne_zero`: the labels in a non-zero tensor.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.PlaquetteCurves
  FurtherTheorems.WalkerWang

universe u

namespace FurtherTheorems.WalkerWang

/-- A sum over families of optional values of a function that vanishes unless the values are
present exactly at the points `ε i` is a sum over one value for each `i`, with the same value where
two of the points agree. -/
theorem sum_eq_sum_factorsThrough {E ι J N : Type*} [Fintype E] [DecidableEq E] [Fintype ι]
    [DecidableEq ι] [Fintype J] [AddCommMonoid N] (ε : ι → E) (Φ : (E → Option J) → N)
    (hΦ : ∀ g, Φ g ≠ 0 → (∀ i, (g (ε i)).isSome) ∧ ∀ e, (∀ i, ε i ≠ e) → g e = none) :
    ∑ g, Φ g = open scoped Classical in ∑ h : ι → J, if h.FactorsThrough ε then
      Φ (Function.extend ε (fun i => some (h i)) fun _ => none) else 0 := by
  classical
  have hf : ∀ {h : ι → J}, h.FactorsThrough ε → ∀ i,
      Function.extend ε (fun i => some (h i)) (fun _ => none) (ε i) = some (h i) :=
    fun {h} hh i => Function.FactorsThrough.extend_apply (g := fun i => some (h i))
      (fun i j hij => congrArg some (hh hij)) _ i
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij_ne_zero (fun h _ _ => Function.extend ε (fun i => some (h i)) fun _ => none)
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ fun _ _ _ => rfl
  · intro h hh _ k hk _ e
    funext i
    have := congrFun e (ε i)
    rw [hf (Finset.mem_filter.1 hh).2, hf (Finset.mem_filter.1 hk).2] at this
    exact Option.some.inj this
  · intro g _ hg
    obtain ⟨hs, hn⟩ := hΦ g hg
    have hfac : Function.FactorsThrough (fun i => (g (ε i)).get (hs i)) ε := fun i j hij => by
      simp only [hij]
    have heq : Function.extend ε (fun i => some ((g (ε i)).get (hs i))) (fun _ => none) = g := by
      funext e
      by_cases he : ∃ i, ε i = e
      · obtain ⟨i, rfl⟩ := he
        rw [hf hfac, Option.some_get]
      · rw [Function.extend_apply' _ _ _ he, hn e fun i hi => he ⟨i, hi⟩]
    exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hfac⟩, by rwa [heq], heq⟩

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F} {Q : Type*} {K : PlaquetteCurves Γ Q}
  {b : {dir : E → D // Γ.IsBranching dir}}

/-- The steps of a visit that does not turn back are slides and swings. -/
theorem exists_eq_inl_of_mem_visitSteps {x : Γ.SidePoint K.mid K.corner}
    (hz : (K.exitPoint x).1 ≠ x.1) {σ : LoopStep D} (h : σ ∈ K.visitSteps b x) :
    ∃ τ, σ = Sum.inl τ := by
  obtain ⟨y, hy, hσ⟩ := List.mem_flatMap.1 h
  have hturn : ¬(legsPassed y (K.chord y) = 0 ∧ y.2.1 = false ∧ (K.chord y).2.1 = false) := by
    rintro ⟨h₀, h₁, h₂⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iterate.1 hy
    obtain rfl : k = 0 := by
      by_contra hk₀
      rw [K.side_iterate_of_lt (Nat.pos_of_ne_zero hk₀) hk] at h₁
      exact Bool.noConfusion h₁
    have h₃ : K.visitLength x = 1 := K.visitLength_eq_one ((joinPoint_side _).trans h₂)
    refine hz ?_
    have h₄ := K.trivalent.rot_pow_legsPassed (K.chord_vert x)
    rw [show legsPassed x (K.chord x) = 0 from h₀, pow_zero, Equiv.Perm.one_apply] at h₄
    rw [PlaquetteCurves.exitPoint, h₃]
    exact h₄.symm
  rw [PlaquetteCurves.chordSteps, if_neg hturn] at hσ
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons] at hσ
  rcases hσ with h | ⟨j, -, h | h⟩
  · split_ifs at h
    · exact ⟨_, List.mem_singleton.1 h⟩
    · simp at h
  · exact ⟨_, h⟩
  · split_ifs at h
    · exact ⟨_, List.mem_singleton.1 h⟩
    · simp at h
    · exact ⟨_, List.mem_singleton.1 h⟩

end FurtherTheorems.WalkerWang

namespace FurtherNotions.BoundaryStrings.StringPath

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V]
  {Γ : CombinatorialMapB D V E F} {Q : Type*} {K : PlaquetteCurves Γ Q} (C : StringPath K)
  (T : FusionTheory M) (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})

/-- The local tensors of a string with label `s` along a path: at a vertex that the path passes that
of its visit, elsewhere nothing changes but the labels of the first and the last edge of an open
path, as their junctions show. These junctions are restricted by `A`. -/
noncomputable def tensor (s : M) (A : D → (Σ a b c, T.V a b c) → Prop) (v : V)
    (ℓ' ℓ : T.LocalConfig Γ v) (g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) : ℂ :=
  open scoped Classical in
  if v ∈ C.vertices then
    ∑ i ∈ Finset.range C.visitCount with Γ.vert (C.entryPoint i).1 = v,
      passTensor b (K.visitMatrix T B b s (C.entryPoint i)) (C.entryPoint i).1
        (K.exitPoint (C.entryPoint i)).1 v ℓ' ℓ g
  else if ℓ'.2 = ℓ.2 ∧ ∀ d, if d.1 = C.stop.1 ∨ d.1 = Γ.flip C.start.1 then
      ∃ j, g d = some j ∧ A d.1 j ∧
        ℓ'.1 d = junctionNew (runsAlong Γ b (decide (d.1 = C.stop.1)) d.1) j
    else g d = none ∧ ℓ'.1 d = ℓ.1 d then 1 else 0

variable {C T B b}

/-- The tensor at the vertex of a visit is that of the visit. -/
theorem tensor_vert_entryPoint {i : ℕ} (hi : i < C.visitCount) (s : M)
    (A : D → (Σ a b c, T.V a b c) → Prop) (ℓ' ℓ : T.LocalConfig Γ (Γ.vert (C.entryPoint i).1))
    (g : {d // Γ.vert d = Γ.vert (C.entryPoint i).1} → Option (Σ a b c, T.V a b c)) :
    C.tensor T B b s A _ ℓ' ℓ g =
      passTensor b (K.visitMatrix T B b s (C.entryPoint i)) (C.entryPoint i).1
        (K.exitPoint (C.entryPoint i)).1 _ ℓ' ℓ g := by
  classical
  rw [tensor, if_pos (C.mem_vertices_iff.2 ⟨i, hi, rfl⟩)]
  refine Finset.sum_eq_single_of_mem i (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, rfl⟩)
    fun j hj hne => absurd ?_ hne
  obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
  exact C.eq_of_vert_eq (Finset.mem_range.1 hj1) hi hj2

/-- The vertex of a visit is a vertex of the path. -/
theorem vert_entryPoint_mem (i : Fin C.visitCount) : Γ.vert (C.entryPoint i).1 ∈ C.vertices :=
  C.mem_vertices_iff.2 ⟨i, i.isLt, rfl⟩

/-- The visits are in bijection with the vertices of the path. -/
theorem bijective_vert_entryPoint : Function.Bijective fun i : Fin C.visitCount =>
    (⟨_, vert_entryPoint_mem i⟩ : C.vertices) :=
  ⟨fun i j h => Fin.ext (C.eq_of_vert_eq i.isLt j.isLt (congrArg Subtype.val h)),
    fun v => by
      obtain ⟨i, hi, hv⟩ := C.mem_vertices_iff.1 v.2
      exact ⟨⟨i, hi⟩, Subtype.ext hv⟩⟩

variable (T B b) in
/-- The transfer matrix is the product of the matrices of the visits. -/
theorem transferMatrix_eq_prod (s : M) : C.transferMatrix T B b s =
    ((List.ofFn fun i : Fin C.visitCount => liftAt (⟨_, vert_entryPoint_mem i⟩ : C.vertices)
      (K.visitMatrix T B b s (C.entryPoint i))).reverse).prod := by
  have h : ∀ l : List (Fin C.visitCount),
      ((((l.map fun i : Fin C.visitCount => C.entryPoint i).flatMap K.visitPoints).flatMap fun x =>
        K.chordSteps b x (K.chord x)).map (C.stepMatrix T B b s)).reverse.prod =
      ((l.map fun i => liftAt (⟨_, vert_entryPoint_mem i⟩ : C.vertices)
        (K.visitMatrix T B b s (C.entryPoint i))).reverse).prod := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.flatMap_cons, List.flatMap_append, List.map_append,
        List.reverse_append, List.prod_append, List.reverse_cons, List.prod_singleton, ih]
      congr 1
      rw [PlaquetteCurves.visitMatrix, liftAt_list_prod, List.map_reverse, List.map_map]
      refine congrArg List.prod (congrArg List.reverse (List.map_congr_left fun σ hσ => ?_))
      have hv : ∀ d, σ = Sum.inl (Sum.inl d) → Γ.vert d =
          (⟨_, vert_entryPoint_mem i⟩ : C.vertices).1 := (vert_of_mem_visitSteps hσ).1
      obtain ⟨σ, rfl⟩ := exists_eq_inl_of_mem_visitSteps (C.exitPoint_dart_ne i.isLt i.isLt) hσ
      generalize (⟨_, vert_entryPoint_mem i⟩ : C.vertices) = w at hv ⊢
      obtain ⟨w, hw⟩ := w
      ext Y' Y
      obtain d | ⟨d, top, back⟩ := σ
      · obtain rfl : Γ.vert d = w := hv d rfl
        simp only [Function.comp_apply, stepMatrix, liftAt, PlaquetteCurves.localStep,
          Matrix.of_apply, dif_pos hw]
      · simp only [Function.comp_apply, stepMatrix, liftAt, PlaquetteCurves.localStep,
          Matrix.of_apply]
        by_cases h : Y'.1 = Y.1
        · simp [h]
        · rw [if_neg h]
          split_ifs with h1 h2
          · exact absurd (funext fun u => if hu : u = ⟨w, hw⟩ then hu ▸ h2 else h1 u hu) h
          all_goals rfl
  rw [transferMatrix, cons_inner_eq_flatMap, List.ofFn_eq_map, ← h]
  congr 5
  refine List.ext_getElem (by simp [visitCount]) fun i h₁ h₂ => ?_
  rw [List.getElem_map, List.getElem_finRange]
  exact (C.entryPoint_of_lt h₁).symm

variable [Fintype V] [Fintype E] [DecidableEq E]

/-- The contribution of the junctions `h` on the edges between the visits to an entry of the string:
the product over the visits of the entries of their matrices between the states of the two
configurations. -/
noncomputable def visitProduct (C : StringPath K) (B : T.Braiding)
    (b : {dir : E → D // Γ.IsBranching dir}) (s : M) (c' c : (x : E ⊕ V) → T.SiteBasis Γ x)
    (h : Fin (C.visitCount + 1) → Σ a b c, T.V a b c) : ℂ :=
  ∏ i : Fin C.visitCount, ∑ y', ∑ y,
    if localConfig Γ b.1 c' (Γ.vert (C.entryPoint i).1) = stateConfig Γ b.1 _ y' ∧
        localConfig Γ b.1 c (Γ.vert (C.entryPoint i).1) = stateConfig Γ b.1 _ y then
      K.visitMatrix T B b s (C.entryPoint i) (y', h i.succ) (y, h i.castSucc)
    else 0

/-- The entries of a string with given junctions at its ends. -/
theorem layOp_eq (s : M) (ψ' ψ : Σ a b c, T.V a b c) : C.layOp T B b s ψ' ψ =
    Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun c' c =>
      open scoped Classical in
      if C.AgreeOff b c' c then ∑ h : Fin (C.visitCount + 1) → Σ a b c, T.V a b c,
        if h 0 = ψ ∧ h (Fin.last _) = ψ' then C.visitProduct B b s c' c h else 0 else 0) := by
  classical
  rw [layOp]
  congr 2
  funext c' c
  refine if_congr Iff.rfl ?_ rfl
  have hw := bijective_vert_entryPoint (C := C)
  have htr : ∀ X' X : C.vertices → Σ a b c, T.V a b c,
      C.transferMatrix T B b s (X', ψ') (X, ψ) =
      ∑ h : Fin (C.visitCount + 1) → Σ a b c, T.V a b c, if h 0 = ψ ∧ h (Fin.last _) = ψ' then
        ∏ i : Fin C.visitCount, K.visitMatrix T B b s (C.entryPoint i)
          (X' ⟨_, vert_entryPoint_mem i⟩, h i.succ) (X ⟨_, vert_entryPoint_mem i⟩, h i.castSucc)
      else 0 := by
    intro X' X
    have hoff : ∀ u, (∀ i : Fin C.visitCount, (⟨_, vert_entryPoint_mem i⟩ : C.vertices) ≠ u) →
        X' u = X u := fun u hu => absurd (hw.2 u) fun ⟨i, hi⟩ => hu i hi
    rw [transferMatrix_eq_prod, prod_liftAt_apply _ hw.1, if_pos hoff]
  have hst : ∀ (c : (x : E ⊕ V) → T.SiteBasis Γ x) (X : C.vertices → Σ a b c, T.V a b c),
      (∀ w : C.vertices, localConfig Γ b.1 c w = stateConfig Γ b.1 w (X w)) ↔
        ∀ i : Fin C.visitCount, localConfig Γ b.1 c (Γ.vert (C.entryPoint i).1) =
          stateConfig Γ b.1 _ (X ⟨_, vert_entryPoint_mem i⟩) :=
    fun c X => ⟨fun h i => h ⟨_, vert_entryPoint_mem i⟩, fun h w => by
      obtain ⟨i, rfl⟩ := hw.2 w
      exact h i⟩
  simp only [htr, forall_isStateAt_iff, hst, ← forall_and]
  refine Eq.trans (b := ∑ h : Fin (C.visitCount + 1) → Σ a b c, T.V a b c,
    if h 0 = ψ ∧ h (Fin.last _) = ψ' then
      ∑ X' : C.vertices → Σ a b c, T.V a b c, ∑ X : C.vertices → Σ a b c, T.V a b c,
        ∏ i : Fin C.visitCount,
          if localConfig Γ b.1 c' (Γ.vert (C.entryPoint i).1) =
                stateConfig Γ b.1 _ (X' ⟨_, vert_entryPoint_mem i⟩) ∧
              localConfig Γ b.1 c (Γ.vert (C.entryPoint i).1) =
                stateConfig Γ b.1 _ (X ⟨_, vert_entryPoint_mem i⟩) then
            K.visitMatrix T B b s (C.entryPoint i)
              (X' ⟨_, vert_entryPoint_mem i⟩, h i.succ) (X ⟨_, vert_entryPoint_mem i⟩, h i.castSucc)
          else 0
    else 0) ?_ ?_
  · simp only [Finset.prod_ite_zero, Finset.mem_univ, forall_const, ← Finset.sum_filter]
    exact (Finset.sum_comm.trans (Finset.sum_congr rfl fun X' _ => Finset.sum_comm)).symm
  · refine Finset.sum_congr rfl fun h _ => if_congr Iff.rfl ?_ rfl
    let w := Equiv.ofBijective _ hw
    rw [visitProduct, Fintype.prod_sum]
    refine Fintype.sum_equiv (Equiv.arrowCongr w (Equiv.refl _)).symm _ _ fun X' => ?_
    rw [Fintype.prod_sum]
    exact Fintype.sum_equiv (Equiv.arrowCongr w (Equiv.refl _)).symm _ _ fun X => rfl

/-- The junctions at the two ends of a string have its label. -/
theorem layOp_eq_zero {s : M} {ψ' ψ : Σ a b c, T.V a b c} (hs : ¬(ψ'.1 = s ∧ ψ.1 = s)) :
    C.layOp T B b s ψ' ψ = 0 := by
  classical
  rw [layOp_eq, ← map_zero (Matrix.toEuclideanCLM (𝕜 := ℂ))]
  refine congrArg _ (Matrix.ext fun c' c => ite_eq_right_iff.2 fun _ => Finset.sum_eq_zero
    fun j _ => ite_eq_right_iff.2 ?_)
  rintro ⟨rfl, rfl⟩
  by_contra h
  have key (i : Fin C.visitCount) : (j i.succ).1 = s ∧ (j i.castSucc).1 = s := by
    obtain ⟨y', -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ _))
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have hz := C.exitPoint_dart_ne i.isLt i.isLt
    have hl {d k} := labels_of_visitMatrix_ne_zero (C.entryPoint_side i) hz
      (ite_ne_right_iff.1 hy).2 (d := d) (k := k)
    exact ⟨(hl (d := (K.exitPoint (C.entryPoint i)).1) (by rw [passBond, if_neg hz, if_pos rfl])).1,
      (hl (d := (C.entryPoint i).1) (by rw [passBond, if_pos rfl])).1⟩
  have hn := C.visitCount_pos
  exact hs ⟨(congrArg (fun i => (j i).1) (Fin.ext (Nat.sub_add_cancel hn).symm)).trans
    (key ⟨C.visitCount - 1, by omega⟩).1, (key ⟨0, hn⟩).2⟩

/-- A sum over all junctions is one over those of the string if the others do not count. -/
theorem sum_junction {A : Type*} [AddCommMonoid A] {s : M} {f : (Σ a b c, T.V a b c) → A}
    (hf : ∀ ψ, ψ.1 ≠ s → f ψ = 0) : ∑ ψ : Σ d u, T.V s d u, f ⟨s, ψ⟩ = ∑ ψ, f ψ :=
  ((Fintype.sum_sigma _).trans (Fintype.sum_eq_single s fun _ ha =>
    Finset.sum_eq_zero fun _ _ => hf _ ha)).symm

/-- The string operator as a sum over all junctions at the ends. -/
theorem op_eq_sum_layOp (s : M) : C.op T B b s =
    if C.stop = C.start then ∑ ψ, C.layOp T B b s ψ ψ else ∑ ψ', ∑ ψ, C.layOp T B b s ψ' ψ :=
  if_congr Iff.rfl (sum_junction (f := fun ψ => C.layOp T B b s ψ ψ) fun _ hψ =>
    layOp_eq_zero fun h => hψ h.1) ((Finset.sum_congr rfl fun ψ' _ =>
      sum_junction (f := fun ψ => C.layOp T B b s ⟨s, ψ'⟩ ψ) fun _ hψ =>
        layOp_eq_zero fun h => hψ h.2).trans
          (sum_junction (f := fun ψ' => ∑ ψ, C.layOp T B b s ψ' ψ) fun _ hψ =>
            Finset.sum_eq_zero fun _ _ => layOp_eq_zero fun h => hψ h.1))

variable (C) in
/-- The junctions `h` on the edges between the visits as a family on all edges. -/
noncomputable def bonds {J : Type*} (h : Fin (C.visitCount + 1) → J) : E → Option J :=
  Function.extend (fun i : Fin (C.visitCount + 1) => Γ.edge (C.entryPoint i).1)
    (fun i => some (h i)) fun _ => none

section Bonds

variable {J : Type*} {h : Fin (C.visitCount + 1) → J}
  (hh : h.FactorsThrough fun i => Γ.edge (C.entryPoint i).1)
include hh

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] in
/-- The junction before a visit. -/
theorem bonds_entryPoint (i : Fin (C.visitCount + 1)) :
    C.bonds h (Γ.edge (C.entryPoint i).1) = some (h i) :=
  Function.FactorsThrough.extend_apply (g := fun i => some (h i))
    (fun _ _ hij => congrArg some (hh hij)) _ i

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The junctions at the darts of a visit. -/
theorem bonds_eq_passBond (i : Fin C.visitCount) {d : D}
    (hd : Γ.vert d = Γ.vert (C.entryPoint i).1) : C.bonds h (Γ.edge d) =
      passBond (C.entryPoint i).1 (K.exitPoint (C.entryPoint i)).1 (h i.succ) (h i.castSucc) d := by
  unfold passBond
  split_ifs with ha hz
  · rw [ha]
    exact bonds_entryPoint hh i.castSucc
  · rw [hz, ← Γ.edge_flip_apply, ← C.entryPoint_succ_dart i.isLt]
    exact bonds_entryPoint hh i.succ
  · refine Function.extend_apply' _ _ _ ?_
    rintro ⟨k, hk⟩
    rcases C.exists_dart_eq (Nat.lt_succ_iff.1 k.isLt) hk with ⟨j, hj, h'⟩ | ⟨hC, h'⟩
    · have hv : Γ.vert (C.entryPoint j).1 = Γ.vert (C.entryPoint i).1 := by
        rw [← hd]
        rcases h' with rfl | rfl
        · rfl
        · exact (K.vert_exitPoint (C.entryPoint_side j)).symm
      rw [C.eq_of_vert_eq hj i.isLt hv] at h'
      exact h'.elim ha hz
    · have hv := vert_entryPoint_mem i
      rw [← hd] at hv
      rcases h' with rfl | rfl
      exacts [(ends_notMem_vertices hC).2 hv, (ends_notMem_vertices hC).1 hv]

end Bonds

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The new labels at a vertex of the path in a non-zero contribution: the old ones, except where a
junction shows the new one. -/
theorem dartLabel_of_visitProduct_ne_zero {s : M} {c' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    {h : Fin (C.visitCount + 1) → Σ a b c, T.V a b c} (hne : C.visitProduct B b s c' c h ≠ 0)
    (i : Fin C.visitCount) {d : D} (hd : Γ.vert d = Γ.vert (C.entryPoint i).1) :
    T.dartLabel Γ c' (b.1 (Γ.edge d)) =
      (passBond (C.entryPoint i).1 (K.exitPoint (C.entryPoint i)).1 (h i.succ) (h i.castSucc)
        d).elim (T.dartLabel Γ c (b.1 (Γ.edge d)))
          (junctionNew (runsAlong Γ b (decide (d = (C.entryPoint i).1)) d)) := by
  obtain ⟨y', -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (Finset.prod_ne_zero_iff.1 hne i (Finset.mem_univ _))
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  obtain ⟨⟨h₁, h₂⟩, hy⟩ := ite_ne_right_iff.1 hy
  have l' : T.dartLabel Γ c' (b.1 (Γ.edge d)) = stateLabel Γ b.1 y' d :=
    congrFun (congrArg Prod.fst h₁) ⟨d, hd⟩
  have l : T.dartLabel Γ c (b.1 (Γ.edge d)) = stateLabel Γ b.1 y d :=
    congrFun (congrArg Prod.fst h₂) ⟨d, hd⟩
  have hz := C.exitPoint_dart_ne i.isLt i.isLt
  rw [l', l]
  rcases hb : passBond (C.entryPoint i).1 (K.exitPoint (C.entryPoint i)).1 (h i.succ)
    (h i.castSucc) d with _ | k
  · unfold passBond at hb
    split_ifs at hb with ha hz'
    exact stateLabel_eq_of_visitMatrix_ne_zero K.trivalent (C.entryPoint_side i) hy hd ha hz'
  · exact (labels_of_visitMatrix_ne_zero (C.entryPoint_side i) hz hy hb).2.2

omit [Fintype E] [DecidableEq E] in
/-- A non-zero term of the network has junctions exactly on the edges of the path. -/
theorem bonds_of_prod_tensor_ne_zero {s : M} {A : D → (Σ a b c, T.V a b c) → Prop}
    {ℓ' ℓ : ∀ v, T.LocalConfig Γ v} {g : E → Option (Σ a b c, T.V a b c)}
    (hg : (∏ v, C.tensor T B b s A v (ℓ' v) (ℓ v) fun d => g (Γ.edge d.1)) ≠ 0) :
    (∀ i : Fin (C.visitCount + 1), (g (Γ.edge (C.entryPoint i).1)).isSome) ∧
      ∀ e, (∀ i : Fin (C.visitCount + 1), Γ.edge (C.entryPoint i).1 ≠ e) → g e = none := by
  classical
  have hv := fun v => Finset.prod_ne_zero_iff.1 hg v (Finset.mem_univ v)
  -- the bonds at a visited vertex
  have hvisit : ∀ i < C.visitCount, ∃ j' j, ∀ d : {d // Γ.vert d = Γ.vert (C.entryPoint i).1},
      g (Γ.edge d.1) = passBond (C.entryPoint i).1 (K.exitPoint (C.entryPoint i)).1 j' j d.1 := by
    intro i hi
    have h := hv (Γ.vert (C.entryPoint i).1)
    rw [tensor_vert_entryPoint hi] at h
    obtain ⟨-, -, j', j, -, -, h, -⟩ := exists_of_passTensor_ne_zero h
    exact ⟨j', j, h⟩
  refine ⟨fun i => ?_, fun e he => ?_⟩
  · rcases Nat.lt_or_ge i C.visitCount with hi | hi
    · obtain ⟨j', j, h⟩ := hvisit i hi
      rw [h ⟨_, rfl⟩, passBond, if_pos rfl]
      rfl
    · obtain ⟨k, hk⟩ : ∃ k, C.visitCount = k + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos C.visitCount_pos).symm⟩
      have hik : (i : ℕ) = k + 1 := by omega
      obtain ⟨j', j, h⟩ := hvisit k (by omega)
      rw [hik, C.entryPoint_succ_dart (by omega), Γ.edge_flip_apply,
        h ⟨_, K.vert_exitPoint (C.entryPoint_side k)⟩, passBond]
      split_ifs with h1 h2
      · rfl
      · rfl
      · exact absurd rfl h2
  · obtain ⟨d, rfl⟩ := Γ.edge_surjective e
    by_cases hW : Γ.vert d ∈ C.vertices
    · obtain ⟨i, hi, hiv⟩ := C.mem_vertices_iff.1 hW
      obtain ⟨j', j, h⟩ := hvisit i hi
      rw [h ⟨d, hiv.symm⟩, passBond, if_neg, if_neg]
      · rintro rfl
        exact he ⟨i + 1, by omega⟩ (by rw [C.entryPoint_succ_dart hi, Γ.edge_flip_apply])
      · rintro rfl
        exact he ⟨i, by omega⟩ rfl
    · have h := hv (Γ.vert d)
      rw [tensor, if_neg hW] at h
      have hd := (ite_ne_right_iff.1 h).1.2 ⟨d, rfl⟩
      rw [if_neg] at hd
      · exact hd.1
      · rintro (rfl | rfl)
        · exact he (Fin.last _) (by rw [Fin.val_last, entryPoint_visitCount])
        · exact he 0 (by rw [Fin.val_zero, entryPoint_zero, Γ.edge_flip_apply])

omit [Fintype E] [DecidableEq E] in
/-- The product of the local tensors at the junctions `h` on the edges between the visits. -/
theorem prod_tensor_bonds (s : M) (A : D → (Σ a b c, T.V a b c) → Prop)
    (c' c : (x : E ⊕ V) → T.SiteBasis Γ x) {h : Fin (C.visitCount + 1) → Σ a b c, T.V a b c}
    (hh : h.FactorsThrough fun i => Γ.edge (C.entryPoint i).1) :
    (∏ v, C.tensor T B b s A v (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v) fun d =>
      C.bonds h (Γ.edge d.1)) =
      open scoped Classical in
      if C.AgreeOff b c' c ∧ (C.stop ≠ C.start →
          A C.stop.1 (h (Fin.last _)) ∧ A (Γ.flip C.start.1) (h 0)) then
        C.visitProduct B b s c' c h else 0 := by
  classical
  have hin : ∏ v ∈ C.vertices, C.tensor T B b s A v (localConfig Γ b.1 c' v)
      (localConfig Γ b.1 c v) (fun d => C.bonds h (Γ.edge d.1)) =
        C.visitProduct B b s c' c h := by
    refine (Finset.prod_bij (fun (i : Fin C.visitCount) _ => Γ.vert (C.entryPoint i).1)
      (fun i _ => vert_entryPoint_mem i)
      (fun i _ j _ e => Fin.ext (C.eq_of_vert_eq i.isLt j.isLt e)) (fun v hv => ?_)
      fun i _ => ?_).symm
    · obtain ⟨i, hi, hiv⟩ := C.mem_vertices_iff.1 hv
      exact ⟨⟨i, hi⟩, Finset.mem_univ _, hiv⟩
    · rw [tensor_vert_entryPoint i.isLt, passTensor_apply rfl
        (K.vert_exitPoint (C.entryPoint_side i)) (C.exitPoint_dart_ne i.isLt i.isLt) _ _
        fun d => bonds_eq_passBond hh i d.2]
      exact Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun y _ =>
        if_congr (and_congr eq_comm eq_comm) rfl rfl
  rw [← Finset.prod_mul_prod_compl C.vertices, hin]
  by_cases hne : C.visitProduct B b s c' c h = 0
  · rw [hne, zero_mul, ite_self]
  have hlab := fun (i : Fin C.visitCount) {d : D} (hd : Γ.vert d = Γ.vert (C.entryPoint i).1) =>
    dartLabel_of_visitProduct_ne_zero hne i hd
  -- the junctions and the labels at the two ends
  obtain ⟨k, hk⟩ : ∃ k, C.visitCount = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos C.visitCount_pos).symm⟩
  have hstop : C.bonds h (Γ.edge C.stop.1) = some (h (Fin.last _)) := by
    have h₁ := bonds_entryPoint hh (Fin.last _)
    rwa [Fin.val_last, entryPoint_visitCount] at h₁
  have hstart : C.bonds h (Γ.edge (Γ.flip C.start.1)) = some (h 0) := by
    have h₁ := bonds_entryPoint hh 0
    rwa [Fin.val_zero, entryPoint_zero, ← Γ.edge_flip_apply] at h₁
  have hlstop : T.dartLabel Γ c' (b.1 (Γ.edge C.stop.1)) =
      junctionNew (runsAlong Γ b true C.stop.1) (h (Fin.last _)) := by
    have h₁ := C.entryPoint_succ_dart (i := k) (by omega)
    have hz := C.exitPoint_dart_ne (i := k) (j := k) (by omega) (by omega)
    have h₂ := hlab ⟨k, by omega⟩ (K.vert_exitPoint (C.entryPoint_side k))
    rw [← hk, entryPoint_visitCount] at h₁
    rw [passBond, if_neg hz, if_pos rfl, decide_eq_false hz] at h₂
    rw [h₁, Γ.edge_flip_apply, h₂, ← Bool.not_false, runsAlong_flip]
    exact congrArg (fun i => junctionNew _ (h i)) (Fin.ext hk.symm)
  have hlstart : T.dartLabel Γ c' (b.1 (Γ.edge (Γ.flip C.start.1))) =
      junctionNew (runsAlong Γ b false (Γ.flip C.start.1)) (h 0) := by
    have h₂ := hlab ⟨0, C.visitCount_pos⟩ (d := C.start.1) (by rw [← C.entryPoint_zero])
    rw [passBond, C.entryPoint_zero, if_pos rfl, decide_eq_true rfl] at h₂
    rw [Γ.edge_flip_apply, h₂, ← Bool.not_true, runsAlong_flip]
    rfl
  have hstops : C.stop ≠ C.start → Γ.flip C.start.1 ≠ C.stop.1 := fun hC h' =>
    (((C.closed_or_open.resolve_left hC) _ List.mem_cons_self).1 C.ends_mid.1)
      (by rw [← h', Γ.edge_flip_apply])
  have hcompl : ∏ v ∈ C.verticesᶜ, C.tensor T B b s A v (localConfig Γ b.1 c' v)
      (localConfig Γ b.1 c v) (fun d => C.bonds h (Γ.edge d.1)) =
      if C.AgreeOff b c' c ∧ (C.stop ≠ C.start →
        A C.stop.1 (h (Fin.last _)) ∧ A (Γ.flip C.start.1) (h 0)) then 1 else 0 := by
    split_ifs with hall
    · refine Finset.prod_eq_one fun v hv => ?_
      rw [tensor, if_neg (Finset.mem_compl.1 hv), if_pos]
      refine ⟨hall.1.2 v (Finset.mem_compl.1 hv), fun d => ?_⟩
      have hdv : Γ.vert d.1 ∉ C.vertices := by
        rw [d.2]
        exact Finset.mem_compl.1 hv
      have hopen : d.1 = C.stop.1 ∨ d.1 = Γ.flip C.start.1 → C.stop ≠ C.start := by
        intro h' hC
        refine hdv ?_
        rcases h' with h' | h'
        · rw [h', hC]
          exact vert_mem_vertices List.mem_cons_self
        · have h₁ := C.entryPoint_succ_dart (i := k) (by omega)
          rw [← hk, entryPoint_visitCount, hC] at h₁
          rw [h', h₁, Γ.flip_flip, K.vert_exitPoint (C.entryPoint_side k)]
          exact vert_entryPoint_mem ⟨k, by omega⟩
      split_ifs with he
      · obtain ⟨hA, hA'⟩ := hall.2 (hopen he)
        simp only [localConfig]
        by_cases he' : d.1 = C.stop.1
        · exact ⟨h (Fin.last _), by rw [he', hstop], by rwa [he'],
            by rw [decide_eq_true he', he', hlstop]⟩
        · rw [decide_eq_false he', he.resolve_left he']
          exact ⟨h 0, hstart, hA', hlstart⟩
      · rw [not_or] at he
        refine ⟨Function.extend_apply' _ _ _ ?_,
          hall.1.1 _ fun x hx hx0 => C.edge_ne hdv he.2 he.1 hx hx0⟩
        rintro ⟨j, hj⟩
        rcases C.exists_dart_eq (Nat.lt_succ_iff.1 j.isLt) hj with ⟨i, hi, h'⟩ | ⟨-, h'⟩
        · refine hdv (C.mem_vertices_iff.2 ⟨i, hi, ?_⟩)
          rcases h' with h' | h'
          · rw [h']
          · rw [h', K.vert_exitPoint (C.entryPoint_side i)]
        · exact h'.elim he.1 he.2
    · refine by_contra fun hne' => hall ?_
      have hv : ∀ v (hv : v ∉ C.vertices), _ := fun v hv =>
        (ite_ne_right_iff.1 (((if_neg hv).symm.trans_ne
          (Finset.prod_ne_zero_iff.1 hne' v (Finset.mem_compl.2 hv))))).1
      refine ⟨⟨fun e he => ?_, fun v hvm => (hv v hvm).1⟩, fun hC => ⟨?_, ?_⟩⟩
      · obtain ⟨d, rfl⟩ := Γ.edge_surjective e
        have hn : ∀ j < C.visitCount, Γ.edge (C.entryPoint j).1 ≠ Γ.edge d := fun j hj =>
          he _ (List.mem_cons_of_mem _ (C.entryPoint_mem hj)) (C.entryPoint_side j)
        have hs := he C.stop List.mem_cons_self C.ends_mid.2
        by_cases hvd : Γ.vert d ∈ C.vertices
        · obtain ⟨i, hi, hiv⟩ := C.mem_vertices_iff.1 hvd
          have hl := hlab ⟨i, hi⟩ (d := d) hiv.symm
          rw [passBond, if_neg, if_neg] at hl
          · exact hl
          · rintro rfl
            have h₁ := C.entryPoint_succ_dart hi
            rcases Nat.lt_or_ge (i + 1) C.visitCount with h' | h'
            · exact hn _ h' (by rw [h₁, Γ.edge_flip_apply])
            · rw [show i + 1 = C.visitCount by omega, entryPoint_visitCount] at h₁
              exact hs (by rw [h₁, Γ.edge_flip_apply])
          · rintro rfl
            exact hn i hi rfl
        · have h₃ := (hv _ hvd).2 ⟨d, rfl⟩
          rw [if_neg] at h₃
          · exact h₃.2
          · rintro (rfl | rfl)
            · exact hs rfl
            · exact he C.start (by simp) C.ends_mid.1 (Γ.edge_flip_apply _).symm
      · have h₃ := (hv _ (ends_notMem_vertices hC).2).2 ⟨C.stop.1, rfl⟩
        rw [if_pos (Or.inl rfl)] at h₃
        obtain ⟨j, hj, hA, -⟩ := h₃
        exact Option.some.inj (hstop.symm.trans hj) ▸ hA
      · have h₃ := (hv _ (ends_notMem_vertices hC).1).2 ⟨Γ.flip C.start.1, rfl⟩
        rw [if_pos (Or.inr rfl)] at h₃
        obtain ⟨j, hj, hA, -⟩ := h₃
        exact Option.some.inj (hstart.symm.trans hj) ▸ hA
  rw [hcompl, mul_ite, mul_one, mul_zero]

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] in
/-- Junctions on the edges between the visits agree where the path comes back to its start. -/
theorem factorsThrough_iff {J : Type*} {h : Fin (C.visitCount + 1) → J} :
    (h.FactorsThrough fun i => Γ.edge (C.entryPoint i).1) ↔
      (C.stop = C.start → h 0 = h (Fin.last _)) := by
  refine ⟨fun hh hC => hh ?_, fun hh => ?_⟩
  · simp only [Fin.val_zero, Fin.val_last, entryPoint_zero, entryPoint_visitCount, hC]
  · have key : ∀ i j : Fin (C.visitCount + 1), i < j →
        Γ.edge (C.entryPoint i).1 = Γ.edge (C.entryPoint j).1 → h i = h j := by
      intro i j hij he
      obtain ⟨h₁, h₂, h₃⟩ := C.eq_zero_of_edge_eq (Fin.lt_def.1 hij) (Nat.lt_succ_iff.1 j.isLt) he
      rw [show i = 0 from Fin.ext h₁, show j = Fin.last _ from Fin.ext h₂, hh h₃]
    intro i j he
    rcases lt_trichotomy i j with h' | h' | h'
    · exact key i j h' he
    · rw [h']
    · exact (key j i h' he.symm).symm

/-- The entries of the network of a string: `R` says which junctions on the edges between the visits
are allowed. -/
theorem tensorNetwork_tensor (s : M) (A : D → (Σ a b c, T.V a b c) → Prop)
    {R : (Fin (C.visitCount + 1) → Σ a b c, T.V a b c) → Prop} [DecidablePred R]
    (hR : ∀ h, R h ↔ (C.stop = C.start → h 0 = h (Fin.last _)) ∧
      (C.stop ≠ C.start → A C.stop.1 (h (Fin.last _)) ∧ A (Γ.flip C.start.1) (h 0))) :
    tensorNetwork Γ b (C.tensor T B b s A) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun c' c =>
        open scoped Classical in
        if C.AgreeOff b c' c then ∑ h : Fin (C.visitCount + 1) → Σ a b c, T.V a b c,
          if R h then C.visitProduct B b s c' c h else 0 else 0) := by
  classical
  rw [tensorNetwork]
  congr 2
  funext c' c
  rw [sum_eq_sum_factorsThrough (fun i : Fin (C.visitCount + 1) => Γ.edge (C.entryPoint i).1) _
    fun g hg => bonds_of_prod_tensor_ne_zero hg]
  by_cases hc : C.AgreeOff b c' c
  · rw [if_pos hc]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hh : h.FactorsThrough fun i => Γ.edge (C.entryPoint i).1
    · rw [if_pos hh]
      exact (prod_tensor_bonds s A c' c hh).trans (if_congr ((and_congr
        (iff_of_true hc (factorsThrough_iff.1 hh)) Iff.rfl).trans (hR h).symm) rfl rfl)
    · rw [if_neg hh, if_neg fun h' => hh (factorsThrough_iff.2 ((hR h).1 h').1)]
  · rw [if_neg hc]
    refine Finset.sum_eq_zero fun h _ => ite_eq_right_iff.2 fun hh => ?_
    exact (prod_tensor_bonds s A c' c hh).trans (if_neg fun h => hc h.1)

/-- **The operator of a string with given junctions at its ends** is a tensor network. -/
theorem layOp_eq_tensorNetwork (hC : C.stop ≠ C.start) (s : M) (ψ' ψ : Σ a b c, T.V a b c) :
    C.layOp T B b s ψ' ψ =
      tensorNetwork Γ b (C.tensor T B b s fun d j => j = if d = C.stop.1 then ψ' else ψ) := by
  have h₁ : Γ.flip C.start.1 ≠ C.stop.1 := fun h' =>
    (((C.closed_or_open.resolve_left hC) _ List.mem_cons_self).1 C.ends_mid.1)
      (by rw [← h', Γ.edge_flip_apply])
  rw [layOp_eq, tensorNetwork_tensor (R := fun h => h 0 = ψ ∧ h (Fin.last _) = ψ') s _
    fun h => by simp [hC, h₁, and_comm]]

/-- **The operator of a string is a tensor network.** -/
theorem op_eq_tensorNetwork (s : M) :
    C.op T B b s = tensorNetwork Γ b (C.tensor T B b s fun _ _ => True) := by
  classical
  rw [op_eq_sum_layOp, tensorNetwork_tensor
    (R := fun h => C.stop = C.start → h 0 = h (Fin.last _)) s _ fun h => by simp]
  by_cases hC : C.stop = C.start
  · simp only [layOp_eq, if_pos hC, ← map_sum]
    congr 1
    ext c' c
    simp only [Matrix.sum_apply, Matrix.of_apply]
    split_ifs
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_eq_single (h 0) (fun ψ _ hψ => if_neg fun h' => hψ h'.1.symm) (by simp)]
      exact if_congr (by simp [hC, eq_comm]) rfl rfl
    · exact Finset.sum_const_zero
  · simp only [layOp_eq, if_neg hC, ← map_sum]
    congr 1
    ext c' c
    simp only [Matrix.sum_apply, Matrix.of_apply]
    split_ifs
    · rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp [hC, ite_and]
    · simp

/-! ### Labels -/

section Along

variable (C b)

/-- Whether the string runs along the branching on an edge of its path. -/
noncomputable def along (e : E) : Bool :=
  decide (∃ i ≤ C.visitCount, Γ.edge (C.entryPoint i).1 = e ∧ b.1 e ≠ (C.entryPoint i).1)

omit [DecidableEq V] [Fintype V] [Fintype E] in
/-- The sense of the string before a visit. -/
theorem along_entryPoint {i : ℕ} (hi : i ≤ C.visitCount) :
    C.along b (Γ.edge (C.entryPoint i).1) = runsAlong Γ b true (C.entryPoint i).1 := by
  have key : ∀ j ≤ C.visitCount, Γ.edge (C.entryPoint j).1 = Γ.edge (C.entryPoint i).1 →
      (C.entryPoint j).1 = (C.entryPoint i).1 := by
    have h : ∀ k l, k < l → l ≤ C.visitCount → Γ.edge (C.entryPoint k).1 =
        Γ.edge (C.entryPoint l).1 → C.entryPoint k = C.entryPoint l := by
      intro k l hkl hl he
      obtain ⟨rfl, rfl, hC⟩ := C.eq_zero_of_edge_eq hkl hl he
      rw [entryPoint_zero, entryPoint_visitCount, hC]
    intro j hj he
    rcases lt_trichotomy j i with h' | h' | h'
    · rw [h j i h' hi he]
    · rw [h']
    · rw [h i j h' hj he.symm]
  rw [along, runsAlong, Bool.true_xor, ← decide_not, decide_eq_decide]
  exact ⟨fun ⟨j, hj, he, h⟩ => key j hj he ▸ h, fun h => ⟨i, hi, rfl, h⟩⟩

omit [DecidableEq V] [Fintype V] [Fintype E] in
/-- The sense of the string at a dart of a visit. -/
theorem along_edge {i : ℕ} (hi : i < C.visitCount) {d : D}
    (hd : d = (C.entryPoint i).1 ∨ d = (K.exitPoint (C.entryPoint i)).1) :
    C.along b (Γ.edge d) = runsAlong Γ b (decide (d = (C.entryPoint i).1)) d := by
  by_cases h : d = (C.entryPoint i).1
  · rw [decide_eq_true h, h, along_entryPoint C b hi.le]
  · rw [decide_eq_false h, hd.resolve_left h, ← Γ.edge_flip_apply, ← C.entryPoint_succ_dart hi,
      along_entryPoint C b hi, C.entryPoint_succ_dart hi, ← Bool.not_false, runsAlong_flip]

end Along

omit [Fintype V] [Fintype E] in
/-- The labels at the darts of a vertex in a non-zero tensor of a string: those without a junction
do not change, and a junction shows the new label. At a vertex of the path it also shows the label
of the string and the old label. -/
theorem labels_of_tensor_ne_zero {s : M} {A : D → (Σ a b c, T.V a b c) → Prop} {v : V}
    {ℓ' ℓ : T.LocalConfig Γ v} {g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)}
    (h : C.tensor T B b s A v ℓ' ℓ g ≠ 0) (d : {d // Γ.vert d = v}) :
    (g d = none → ℓ'.1 d = ℓ.1 d) ∧ ∀ j, g d = some j →
      ℓ'.1 d = junctionNew (C.along b (Γ.edge d.1)) j ∧
        (v ∈ C.vertices → j.1 = s ∧ ℓ.1 d = junctionOld (C.along b (Γ.edge d.1)) j) := by
  classical
  by_cases hv : v ∈ C.vertices
  · obtain ⟨i, hi, rfl⟩ := C.mem_vertices_iff.1 hv
    rw [tensor_vert_entryPoint hi] at h
    obtain ⟨y', y, j', j, rfl, rfl, hb, hN⟩ := exists_of_passTensor_ne_zero h
    refine ⟨fun hd => ?_, fun k hk => ?_⟩
    · rw [hb, passBond] at hd
      split_ifs at hd with ha hz
      exact stateLabel_eq_of_visitMatrix_ne_zero K.trivalent (C.entryPoint_side i) hN d.2 ha hz
    · rw [hb] at hk
      have h₁ := labels_of_visitMatrix_ne_zero (C.entryPoint_side i) (C.exitPoint_dart_ne hi hi)
        hN hk
      rw [C.along_edge b hi (dart_eq_of_isSome_passBond (Option.isSome_iff_exists.2 ⟨k, hk⟩))]
      exact ⟨h₁.2.2, fun _ => ⟨h₁.1, h₁.2.1⟩⟩
  · rw [tensor, if_neg hv] at h
    have h₁ := (ite_ne_right_iff.1 h).1.2 d
    split_ifs at h₁ with he
    · obtain ⟨j, hj, -, hl⟩ := h₁
      refine ⟨fun hd => absurd (hd.symm.trans hj) (by simp), fun k hk => ⟨?_, fun h => absurd h hv⟩⟩
      obtain rfl := Option.some.inj (hk.symm.trans hj)
      rw [hl]
      congr 1
      by_cases h₂ : d.1 = C.stop.1
      · rw [decide_eq_true h₂, h₂, ← entryPoint_visitCount, along_entryPoint C b le_rfl]
      · rw [decide_eq_false h₂, he.resolve_left h₂, Γ.edge_flip_apply, ← entryPoint_zero,
          along_entryPoint C b (Nat.zero_le _), ← Bool.not_true, runsAlong_flip]
    · exact ⟨fun _ => h₁.2, fun k hk => absurd (hk.symm.trans h₁.1) (by simp)⟩

omit [Fintype E] in
/-- The tensors of a string determine the new labels. -/
theorem determinesLabels_tensor (s : M) (A : D → (Σ a b c, T.V a b c) → Prop) :
    DeterminesLabels Γ b (C.tensor T B b s A) := by
  intro c ℓ g hg d
  have key : ∀ d : D, (ℓ (Γ.vert d)).1 ⟨d, rfl⟩ = (g (Γ.edge d)).elim
      (T.dartLabel Γ c (b.1 (Γ.edge d))) (junctionNew (C.along b (Γ.edge d))) := fun d => by
    have h := labels_of_tensor_ne_zero
      (Finset.prod_ne_zero_iff.1 hg (Γ.vert d) (Finset.mem_univ _)) ⟨d, rfl⟩
    rcases hd : g (Γ.edge d) with _ | j
    · exact h.1 hd
    · exact (h.2 j hd).1
  rw [key, key]
  simp only [b.2.1]

end FurtherNotions.BoundaryStrings.StringPath
