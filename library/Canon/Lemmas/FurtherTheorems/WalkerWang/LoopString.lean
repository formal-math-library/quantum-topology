/-
Strings along the curves of two-cells, as strings along closed paths.
-/
import Canon.Lemmas.LatticeConjectures.Modular.LoopNetwork
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathFusion
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The strings of the plaquette operators as strings along paths

A closed path that runs once round a curve carries the string that the plaquette operators lay along
this curve: the two ends of the string are joined where it starts, so they hang from the same
junction. Every curve that runs along no edge twice is such a path.

## Main definitions

* `FurtherNotions.BoundaryStrings.StringPath.ofLoop`: the path once round a curve.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.op_eq_loopOp`: the string along a closed path.
-/

-- the matrices of the steps need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.PlaquetteCurves
  FurtherTheorems.WalkerWang Kronecker

universe u

namespace FurtherTheorems.WalkerWang

/-- A product of matrices that leave a further index as it is. -/
theorem prod_map_kronecker_one {R A J : Type*} [CommSemiring R] [Fintype A] [DecidableEq A]
    [Fintype J] [DecidableEq J] (l : List (Matrix (A × J) (A × J) R)) :
    (l.map fun N => (N ⊗ₖ (1 : Matrix J J R)).submatrix (Equiv.prodAssoc A J J).symm
      (Equiv.prodAssoc A J J).symm).prod =
        (l.prod ⊗ₖ (1 : Matrix J J R)).submatrix (Equiv.prodAssoc A J J).symm
          (Equiv.prodAssoc A J J).symm := by
  induction l with
  | nil => simp
  | cons N l ih =>
    rw [List.map_cons, List.prod_cons, ih, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      one_mul, List.prod_cons]

end FurtherTheorems.WalkerWang

namespace FurtherNotions.BoundaryStrings.StringPath

variable {D : Type u} {V E F Q : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {K : PlaquetteCurves Γ Q} {q : Q}

/-- A curve begins with its start. -/
theorem loop_eq_cons (K : PlaquetteCurves Γ Q) (q : Q) :
    K.loop q = K.start q :: (K.loop q).tail := by
  obtain ⟨n, hn⟩ : ∃ n, Function.minimalPeriod K.next (K.start q) = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (K.minimalPeriod_next_pos _)).symm⟩
  rw [PlaquetteCurves.loop, hn]
  rfl

/-- The closed path once round a curve that runs along no edge twice. -/
noncomputable def ofLoop (h : (K.loop q).Pairwise fun x y =>
    x.2.1 = false → y.2.1 = false → Γ.edge x.1 ≠ Γ.edge y.1) : StringPath K where
  start := K.start q
  inner := (K.loop q).tail
  stop := K.start q
  source := Γ.vert (Γ.flip (K.start q).1)
  target := Γ.vert (K.start q).1
  ends_mid := ⟨K.start_mid q, K.start_mid q⟩
  source_eq := rfl
  target_eq := rfl
  isChain := by
    have h : K.start q :: ((K.loop q).tail ++ [K.start q]) =
        List.iterate K.next (K.start q) (Function.minimalPeriod K.next (K.start q) + 1) := by
      rw [List.iterate_add, Function.iterate_minimalPeriod, ← List.cons_append, ← loop_eq_cons]
      rfl
    rw [h]
    refine List.isChain_iff_getElem.2 fun i hi => Or.inl ?_
    rw [List.getElem_iterate, List.getElem_iterate, Function.iterate_succ_apply']
  once := loop_eq_cons K q ▸ h
  closed_or_open := Or.inl rfl

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {b : {dir : E → D // Γ.IsBranching dir}} (C : StringPath K)

/-- The labels at the start in a non-zero entry of the transfer matrix. -/
theorem labels_start_of_ne_zero [DecidableEq V] {s : M} {X' X : C.vertices → Σ a b c, T.V a b c}
    {ψ' ψ : Σ a b c, T.V a b c} (h : C.transferMatrix T B b s (X', ψ') (X, ψ) ≠ 0) :
    ψ.1 = s ∧ stateLabel Γ b.1 (X ⟨_, vert_mem_vertices List.mem_cons_self⟩) C.start.1 =
        junctionOld (runsAlong Γ b true C.start.1) ψ ∧
      stateLabel Γ b.1 (X' ⟨_, vert_mem_vertices List.mem_cons_self⟩) C.start.1 =
        junctionNew (runsAlong Γ b true C.start.1) ψ := by
  rw [transferMatrix_apply, prod_reverse_ofFn_apply] at h
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨⟨h₁, -⟩, h₂⟩ := ite_ne_right_iff.1 hg
  have h₃ := FurtherTheorems.WalkerWang.labels_of_visitMatrix_ne_zero (C.entryPoint_side 0)
    (C.exitPoint_dart_ne C.visitCount_pos C.visitCount_pos)
    (Finset.prod_ne_zero_iff.1 h₂ ⟨0, C.visitCount_pos⟩ (Finset.mem_univ _))
    (d := (C.entryPoint 0).1) (by rw [passBond, if_pos rfl])
  simp only [C.entryPoint_zero, decide_true] at h₃
  rw [← h₁]
  exact h₃

/-- The steps along a closed path are those of its curve, where the end never comes past the
junction that waits at the start. -/
theorem exists_loopSteps_eq [DecidableEq E] (hq : K.loop q = C.start :: C.inner) :
    ∃ l : List (D ⊕ (D × Bool × Bool)), K.loopSteps b q = l.map Sum.inl ∧
      ((C.start :: C.inner).flatMap fun x => K.chordSteps b x (K.chord x)) = l.map Sum.inl := by
  have hstart : K.start q = C.start := (List.cons.inj ((loop_eq_cons K q).symm.trans hq)).1
  have h₁ : K.loopSteps b q =
      (C.start :: C.inner).flatMap fun x => K.chordSteps b x (K.chord x) := by
    rw [PlaquetteCurves.loopSteps, hq]
    refine List.flatMap_congr fun x hx => ?_
    rw [if_neg, List.nil_append]
    rintro ⟨h₁, h₂, h₃⟩
    rw [hstart] at h₁ h₃
    exact (List.pairwise_cons.1 C.once).1 x ((List.mem_cons.1 hx).resolve_left h₁) C.ends_mid.1 h₂
      h₃.symm
  obtain ⟨l, hl⟩ : ((C.start :: C.inner).flatMap fun x => K.chordSteps b x (K.chord x)) ∈
      Set.range (List.map Sum.inl) := by
    rw [Set.range_list_map]
    intro σ hσ
    rw [C.cons_inner_eq_flatMap, List.flatMap_assoc] at hσ
    obtain ⟨x, hx, hσ⟩ := List.mem_flatMap.1 hσ
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    rw [← C.entryPoint_of_lt hi] at hσ
    obtain ⟨τ, rfl⟩ := exists_eq_inl_of_mem_visitSteps (C.exitPoint_dart_ne hi hi) hσ
    exact ⟨τ, rfl⟩
  exact ⟨l, h₁.trans hl.symm, hl.symm⟩

variable [DecidableEq V] [DecidableEq E]

/-- If the steps along a curve keep the waiting junction, the string closes up to a trace. -/
theorem sum_endWeight_mul_eq {s old new : M} {out : Bool}
    {l : List (D ⊕ (D × Bool × Bool))} (hl : K.loopSteps b q = l.map Sum.inl)
    {X' X : K.plaquetteVertices q → Σ a b c, T.V a b c}
    {N : LoopStep D → Matrix ((K.plaquetteVertices q → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
      ((K.plaquetteVertices q → Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ}
    (hN : ∀ τ, K.stepMatrix T B b q s (Sum.inl τ) =
      (N (Sum.inl τ) ⊗ₖ (1 : Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ)).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) :
    (∑ ψ, endWeight T s old new out ψ ψ *
      ((l.map Sum.inl).map N).reverse.prod (X', ψ) (X, ψ)) =
      ∑ ψ : Σ a b c, T.V a b c, ∑ ψ' : Σ a b c, T.V a b c, endWeight T s old new out ψ ψ' *
        K.transferMatrix T B b q s (X', (ψ', ψ')) (X, (ψ, ψ)) := by
  have h : ((l.map Sum.inl).map (K.stepMatrix T B b q s)).reverse.prod =
      (((l.map Sum.inl).map N).reverse.prod ⊗ₖ
        (1 : Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ)).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
    rw [← prod_map_kronecker_one, List.map_reverse, List.map_map, List.map_map, List.map_map]
    exact congrArg (fun l => (List.reverse l).prod) (List.map_congr_left fun τ _ => hN τ)
  rw [PlaquetteCurves.transferMatrix, hl, h]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  simp [-List.map_map, Matrix.one_apply]

variable [Fintype V] [Fintype E]

/-- **The string along a closed path is that of its curve.** -/
theorem op_eq_loopOp (hC : C.stop = C.start) (hq : K.loop q = C.start :: C.inner) (s : M) :
    C.op T B b s = K.loopOp T B b q s := by
  have hstart : K.start q = C.start := (List.cons.inj ((loop_eq_cons K q).symm.trans hq)).1
  have hmem : ∀ e, (∀ x ∈ C.stop :: C.start :: C.inner, x.2.1 = false → Γ.edge x.1 ≠ e) ↔
      ∀ x ∈ K.loop q, x.2.1 = false → Γ.edge x.1 ≠ e := fun e => by
    rw [hq, hC, List.forall_mem_cons, and_iff_right_iff_imp]
    exact fun h => h _ List.mem_cons_self
  have hv : C.vertices = K.plaquetteVertices q := by
    rw [StringPath.vertices, ← hq]
    rfl
  obtain ⟨l, hl, hl'⟩ := C.exists_loopSteps_eq (b := b) hq
  -- the first junction shows the string and the labels of its edge
  have hend : ∀ c' c : (x : E ⊕ V) → T.SiteBasis Γ x, ∀ X' X : C.vertices → Σ a b c, T.V a b c,
      (∀ (w : C.vertices) (r : D), Γ.vert r = w → Γ.IsRoot b.1 r →
        T.IsStateAt Γ b.1 c' r (X' w) ∧ T.IsStateAt Γ b.1 c r (X w)) → ∀ ψ,
      C.transferMatrix T B b s (X', ψ) (X, ψ) =
        endWeight T s (T.dartLabel Γ c (b.1 (Γ.edge (K.start q).1)))
            (T.dartLabel Γ c' (b.1 (Γ.edge (K.start q).1)))
            (decide (b.1 (Γ.edge (K.start q).1) = (K.start q).1)) ψ ψ *
          C.transferMatrix T B b s (X', ψ) (X, ψ) := by
    intro c' c X' X h ψ
    by_cases h₀ : C.transferMatrix T B b s (X', ψ) (X, ψ) = 0
    · rw [h₀, mul_zero]
    obtain ⟨h₁, h₂, h₃⟩ := C.labels_start_of_ne_zero h₀
    obtain ⟨r, ⟨hr, hr'⟩, -⟩ := b.2.existsUnique_isRoot K.trivalent (Γ.vert C.start.1)
    have hw := h ⟨_, vert_mem_vertices List.mem_cons_self⟩ r hr hr'
    rw [isStateAt_iff_localConfig_eq b.2 K.trivalent hr',
      isStateAt_iff_localConfig_eq b.2 K.trivalent hr', hr] at hw
    have e' := congrFun (congrArg Prod.fst hw.1) ⟨C.start.1, rfl⟩
    have e := congrFun (congrArg Prod.fst hw.2) ⟨C.start.1, rfl⟩
    simp only [localConfig, stateConfig, h₂, h₃] at e e'
    rw [hstart, e, e', endWeight]
    by_cases ho : b.1 (Γ.edge C.start.1) = C.start.1
    · have hd : ∀ x, ((T.qdim x : ℝ) : ℂ) ≠ 0 := fun x =>
        Complex.ofReal_ne_zero.2 (T.qdim_pos x).ne'
      simp only [ho, h₁, runsAlong, junctionOld, junctionNew, decide_true, if_true,
        bne_self_eq_false, cond_false, and_self, Complex.ofReal_div, Complex.ofReal_mul]
      rw [mul_comm ((T.qdim ψ.2.2.1 : ℝ) : ℂ), div_self (mul_ne_zero (hd _) (hd _)), one_mul]
    · simp [ho, h₁, runsAlong, junctionOld, junctionNew]
  rw [StringPath.op_eq_sum_layOp, if_pos hC, PlaquetteCurves.loopOp]
  refine (map_sum _ _ _).symm.trans (congrArg _ (Matrix.ext fun c' c => ?_))
  rw [Matrix.sum_apply]
  simp only [Matrix.of_apply, hmem]
  refine Finset.sum_ite_irrel _ _ _ _ |>.trans (if_congr (by rw [hv]) ?_ Finset.sum_const_zero)
  refine Eq.trans (b := ∑ X' : C.vertices → Σ a b c, T.V a b c,
    ∑ X : C.vertices → Σ a b c, T.V a b c,
      if ∀ (w : C.vertices) (r : D), Γ.vert r = w → Γ.IsRoot b.1 r →
          T.IsStateAt Γ b.1 c' r (X' w) ∧ T.IsStateAt Γ b.1 c r (X w) then
        ∑ ψ, endWeight T s (T.dartLabel Γ c (b.1 (Γ.edge (K.start q).1)))
            (T.dartLabel Γ c' (b.1 (Γ.edge (K.start q).1)))
            (decide (b.1 (Γ.edge (K.start q).1) = (K.start q).1)) ψ ψ *
          C.transferMatrix T B b s (X', ψ) (X, ψ)
      else 0) ?_ ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ => ?_
    refine Finset.sum_ite_irrel _ _ _ _ |>.trans (if_ctx_congr Iff.rfl (fun h => ?_) fun _ =>
      Finset.sum_const_zero)
    exact Finset.sum_congr rfl fun ψ _ => hend c' c X' X h ψ
  · unfold StringPath.transferMatrix StringPath.stepMatrix
    rw [hl', hv]
    refine Finset.sum_congr rfl fun X' _ => Finset.sum_congr rfl fun X _ => if_congr Iff.rfl ?_ rfl
    refine sum_endWeight_mul_eq hl ?_
    rintro (d | ⟨d, top, back⟩) <;> ext Y' Y <;>
      by_cases h : Y'.2.2 = Y.2.2 <;> simp [PlaquetteCurves.stepMatrix, h]

end FurtherNotions.BoundaryStrings.StringPath
