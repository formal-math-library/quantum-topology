/-
The labels of an edge in a ground state of the Walker–Wang model.
-/
import Canon.Lemmas.LatticeConjectures.Modular.KirbyColour
import Canon.Lemmas.LatticeConjectures.Modular.LoopVisits
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.LoopNorm
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.StartPoint

/-!
# The labels of an edge in a ground state

If the curve of a two-cell runs along an edge exactly once, then in every state fixed by the
plaquette operator of this two-cell the edge has the label `a` with probability `d_a² / D²`; in
particular it is empty with positive probability. The string `s` of the two-cell takes the label
`a` of the edge to `a'` with norm at most the multiplicity of `a'` in `s a`, so the square roots of
the probabilities are a subsolution, hence a multiple, of the quantum dimensions.

## Main definitions

* `FurtherNotions.WalkerWang.labelPart`: the part of a state with a given label on an edge.

## Main results

* `FurtherNotions.WalkerWang.norm_labelPart_loopOp_le`: the bound between two labels.
* `FurtherNotions.WalkerWang.norm_labelPart_sq`: the probabilities of the labels of an edge.
-/

-- the steps act on states and pairs of junctions, whose types need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherNotions.WalkerWang

open CombinatorialMapB FusionTheory LatticeConjectures

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M} (B : T.Braiding) {P : Type*}
  (L : PlaquetteCurves Γ P) (b : {dir : E → D // Γ.IsBranching dir}) {p : P}

variable (T) in
/-- The part of a state in which the edge `e`, read along the branching, has the label `a`. -/
noncomputable def labelPart (e : E) (a : M) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.diagonal fun c => if T.dartLabel Γ c (b.1 e) = a then 1 else 0)

/-- The amplitudes of the part with a given label. -/
theorem labelPart_apply (e : E) (a : M)
    (x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) (c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    labelPart T b e a x c = if T.dartLabel Γ c (b.1 e) = a then x c else 0 := by
  simp [labelPart, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

/-- A state is the sum of its parts with the labels of an edge. -/
theorem sum_labelPart (e : E) (x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :
    ∑ a, labelPart T b e a x = x := by
  refine PiLp.ext fun c => ?_
  simp [labelPart_apply]

/-- The squared norm of a state is the sum of those of its parts with the labels of an edge. -/
theorem sum_norm_labelPart_sq (e : E) (x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :
    ∑ a, ‖labelPart T b e a x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, labelPart_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_eq_single (T.dartLabel Γ c (b.1 e)) fun a ha => by simp [Ne.symm ha], if_pos rfl]

/-- A part of a state is not longer than the state. -/
theorem norm_labelPart_le (e : E) (a : M)
    (x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) : ‖labelPart T b e a x‖ ≤ ‖x‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) ?_
  rw [← sum_norm_labelPart_sq b e x]
  exact Finset.single_le_sum (f := fun a => ‖labelPart T b e a x‖ ^ 2)
    (fun a _ => sq_nonneg _) (Finset.mem_univ a)

variable {L}

omit [Fintype V] [Fintype E] in
/-- Along a curve that comes back to its first edge only at its end the waiting junction stays as
it is. -/
theorem waiting_eq_of_transferMatrix_ne_zero
    (hp : ∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 = Γ.edge (L.start p).1 → x = L.start p) (s : M)
    {Z' Z : (L.plaquetteVertices p → Σ a b c, T.V a b c) ×
      ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))}
    (h : L.transferMatrix T B b p s Z' Z ≠ 0) : Z'.2.2 = Z.2.2 := by
  have key : ∀ l : List (LoopStep D), (∀ y ∈ l, ∀ z, y ≠ Sum.inr (Sum.inr z)) → ∀ Z' Z,
      ((l.map (L.stepMatrix T B b p s)).reverse).prod Z' Z ≠ 0 → Z'.2.2 = Z.2.2 := by
    intro l
    induction l with
    | nil =>
      intro _ Z' Z h
      by_contra hne
      exact h (Matrix.one_apply_ne fun e => hne (e ▸ rfl))
    | cons y l ih =>
      intro hl Z' Z h
      rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
        Matrix.mul_apply] at h
      obtain ⟨Y, -, hY⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      refine (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) Z' Y
        (left_ne_zero_of_mul hY)).trans ?_
      have hy := right_ne_zero_of_mul hY
      rcases y with (d | ⟨d, top, back⟩) | (top | z)
      · simp only [PlaquetteCurves.stepMatrix, Matrix.of_apply] at hy
        split_ifs at hy with h₁ h₂
        · exact h₂.2
        · exact absurd rfl hy
        · exact absurd rfl hy
      · simp only [PlaquetteCurves.stepMatrix, Matrix.of_apply] at hy
        exact (ite_ne_right_iff.1 hy).1.2
      · simp only [PlaquetteCurves.stepMatrix, Matrix.smul_apply, smul_eq_mul] at hy
        by_contra hne
        exact right_ne_zero_of_mul hy (Matrix.one_apply_ne fun e => hne (e ▸ rfl))
      · exact absurd rfl (hl _ List.mem_cons_self z)
  refine key _ (fun y hy z => ?_) Z' Z h
  rintro rfl
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
  rcases List.mem_append.1 hy with hy | hy
  · split_ifs at hy with h₁
    · exact h₁.1 (hp x hx h₁.2.1 h₁.2.2)
    · exact absurd hy List.not_mem_nil
  · unfold PlaquetteCurves.chordSteps at hy
    split_ifs at hy <;>
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, reduceCtorEq,
        Sum.inr.injEq, or_false, false_or] at hy
    all_goals
      obtain ⟨j, -, hj⟩ := hy
      split_ifs at hj <;> simp at hj

/-- The cut of a string with label `s` by one junction at both ends, on an edge whose label changes
from `old` to `new`. -/
theorem endWeight_self (s old new : M) (out : Bool) (ψ : Σ a b c, T.V a b c) :
    PlaquetteCurves.endWeight T s old new out ψ ψ =
      if ψ.1 = s ∧ ψ.2.1 = (bif out then new else old) ∧ ψ.2.2.1 = (bif out then old else new)
      then 1 else 0 := by
  have ho := (T.qdim_pos old).ne'
  have hn := (T.qdim_pos new).ne'
  cases out
  · simp only [PlaquetteCurves.endWeight, Bool.false_eq_true, if_false, cond_false]
    exact if_congr (by tauto) rfl rfl
  · simp only [PlaquetteCurves.endWeight, if_true, cond_true]
    by_cases h : ψ.1 = s ∧ ψ.2.1 = new ∧ ψ.2.2.1 = old
    · rw [if_pos h, if_pos (by tauto), h.2.2, h.2.1, mul_comm, div_self (mul_ne_zero ho hn),
        Complex.ofReal_one]
    · rw [if_neg h, if_neg (by tauto)]

omit [Fintype V] [Fintype E] [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq E] in
/-- A sum over junctions with given labels. -/
theorem sum_junction {R : Type*} [AddCommMonoid R] (s x y : M) (f : (Σ a b c, T.V a b c) → R) :
    (∑ ψ : Σ a b c, T.V a b c, if ψ.1 = s ∧ ψ.2.1 = x ∧ ψ.2.2.1 = y then f ψ else 0) =
      ∑ v : T.V s x y, f ⟨s, x, y, v⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single s fun a ha => by simp [ha], Fintype.sum_sigma,
    Fintype.sum_eq_single x fun a ha => by simp [ha], Fintype.sum_sigma,
    Fintype.sum_eq_single y fun a ha => by simp [ha]]
  simp

/-- A sum moves into a double sum under two conditions. -/
theorem sum_ite_sum_ite {ι X R : Type*} [Fintype ι] [Fintype X] [AddCommMonoid R] {p : Prop}
    [Decidable p] {q : X → X → Prop} [∀ x x', Decidable (q x x')] (f : ι → X → X → R) :
    (∑ v, if p then ∑ x', ∑ x, if q x' x then f v x' x else 0 else 0) =
      if p then ∑ x', ∑ x, if q x' x then ∑ v, f v x' x else 0 else 0 := by
  split_ifs
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  · simp

/-- **The bound between two labels.** The string of a curve that comes back to its first edge only
at its end takes the label `old` of this edge to `new` with norm at most the multiplicity. -/
theorem norm_labelPart_loopOp_le
    (hp : ∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 = Γ.edge (L.start p).1 → x = L.start p)
    (s old new : M) (x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :
    let e := Γ.edge (L.start p).1
    let out := decide (b.1 e = (L.start p).1)
    ‖labelPart T b e new (L.loopOp T B b p s (labelPart T b e old x))‖ ≤
      Fintype.card (T.V s (bif out then new else old) (bif out then old else new)) *
        ‖labelPart T b e old x‖ := by
  classical
  intro e out
  let r : ((x : E ⊕ V) → T.SiteBasis Γ x) →
      ({e : E // ∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ e} → M) ×
        ((v : {v : V // v ∉ L.plaquetteVertices p}) → T.SiteBasis Γ (Sum.inr v.1)) :=
    fun c => (fun e => T.dartLabel Γ c (b.1 e.1), fun v => c (Sum.inr v.1))
  let Rel : ((x : E ⊕ V) → T.SiteBasis Γ x) →
      (L.plaquetteVertices p → Σ a b c, T.V a b c) → Prop := fun c X =>
    ∀ (w : L.plaquetteVertices p) (d : D), Γ.vert d = w → Γ.IsRoot b.1 d →
      T.IsStateAt Γ b.1 c d (X w)
  have hloc : ∀ c X, Rel c X → ∀ w : L.plaquetteVertices p,
      localConfig Γ b.1 c w.1 = stateConfig Γ b.1 w.1 (X w) := fun c X h w => by
    obtain ⟨d, ⟨hd, hr⟩, -⟩ := b.2.existsUnique_isRoot L.trivalent w.1
    have := (isStateAt_iff_localConfig_eq b.2 L.trivalent hr c (X w)).1 (h w d hd hr)
    rwa [hd] at this
  let N := L.transferMatrix T B b p s
  let K : (Σ a b c, T.V a b c) → Matrix ((x : E ⊕ V) → T.SiteBasis Γ x)
      ((x : E ⊕ V) → T.SiteBasis Γ x) ℂ := fun ψ => Matrix.of fun c' c =>
    if r c' = r c then ∑ X', ∑ X, if Rel c' X' ∧ Rel c X then N (X', (ψ, ψ)) (X, (ψ, ψ)) else 0
    else 0
  have hK : ∀ ψ y, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (K ψ) y‖ ≤ ‖y‖ := by
    intro ψ y
    have hg := waitingWeight_pos T ψ
    have hs := Real.sq_sqrt hg.le
    have hsq : ∀ f : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x),
        ‖f‖ ^ 2 = ∑ c, Complex.normSq (f c) := fun f => by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun c _ => (Complex.normSq_eq_norm_sq _).symm
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg y) ?_
    rw [hsq, hsq]
    simp only [Matrix.ofLp_toEuclideanCLM]
    refine (sum_normSq_mulVec_le_of_factor (r := r) (Rel := Rel)
      (fun c X X' h h' => funext fun w =>
        stateConfig_injective b.2 L.trivalent w.1 ((hloc c X h w).symm.trans (hloc c X' h' w)))
      (fun c c' X hr h h' => L.config_ext_of_states b p
        (fun e he => congrFun (congrArg Prod.fst hr) ⟨e, he⟩)
        (fun v hv => congrFun (congrArg Prod.snd hr) ⟨v, hv⟩)
        fun w hw => (hloc c X h ⟨w, hw⟩).trans (hloc c' X h' ⟨w, hw⟩).symm)
      (waitingWeight_pos T) zero_le_one
      (a := fun _ ψ' => if ψ' = ψ then ((√(waitingWeight T ψ))⁻¹ : ℝ) else 0)
      (b := fun _ ψ' => if ψ' = ψ then (√(waitingWeight T ψ) : ℝ) else 0)
      (fun _ => ?_) (fun _ => ?_) (N := N)
      (L.isWeightedContraction_transferMatrix B s p (isWeightedContraction_passMatrix T B s))
      (fun c' c => ?_) y.ofLp).trans (by rw [one_pow, one_mul])
    · rw [Fintype.sum_eq_single ψ fun ψ' h => by simp [h], if_pos rfl, Complex.normSq_ofReal,
        ← mul_inv, ← pow_two, hs, mul_inv_cancel₀ hg.ne']
    · rw [Fintype.sum_eq_single ψ fun ψ' h => by simp [h], if_pos rfl, Complex.normSq_ofReal,
        ← pow_two, hs, div_self hg.ne']
    · simp only [K, Matrix.of_apply]
      refine if_congr Iff.rfl (Finset.sum_congr rfl fun X' _ => Finset.sum_congr rfl fun X _ =>
        if_congr Iff.rfl ?_ rfl) rfl
      rw [Fintype.sum_eq_single ψ fun ψ' h => by simp [h],
        Fintype.sum_eq_single ψ fun ψ' h => by simp [h], if_pos rfl, if_pos rfl,
        ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.2 hg).ne', Complex.ofReal_one, one_mul]
  have hsum : labelPart T b e new (L.loopOp T B b p s (labelPart T b e old x)) =
      ∑ v : T.V s (bif out then new else old) (bif out then old else new),
        labelPart T b e new (Matrix.toEuclideanCLM (𝕜 := ℂ) (K ⟨s, _, _, v⟩)
          (labelPart T b e old x)) := by
    obtain ⟨W, hW⟩ : ∃ W, Matrix.toEuclideanCLM (𝕜 := ℂ) W = L.loopOp T B b p s := ⟨_, rfl⟩
    have hentry : ∀ c' c, T.dartLabel Γ c' (b.1 e) = new → T.dartLabel Γ c (b.1 e) = old →
        W c' c = ∑ v : T.V s (bif out then new else old) (bif out then old else new),
            K ⟨s, _, _, v⟩ c' c := by
      intro c' c hc' hc
      simp only [K, Matrix.of_apply]
      rw [sum_ite_sum_ite, (Matrix.toEuclideanCLM (𝕜 := ℂ)).injective hW, Matrix.of_apply]
      refine if_congr ⟨fun h => Prod.ext (funext fun e => h.1 e.1 e.2)
          (funext fun v => h.2 v.1 v.2),
        fun h => ⟨fun e he => congrFun (congrArg Prod.fst h) ⟨e, he⟩,
          fun v hv => congrFun (congrArg Prod.snd h) ⟨v, hv⟩⟩⟩ ?_ rfl
      refine Finset.sum_congr rfl fun X' _ => Finset.sum_congr rfl fun X _ => if_congr
        ⟨fun h => ⟨fun w d h₁ h₂ => (h w d h₁ h₂).1, fun w d h₁ h₂ => (h w d h₁ h₂).2⟩,
          fun h w d h₁ h₂ => ⟨h.1 w d h₁ h₂, h.2 w d h₁ h₂⟩⟩ ?_ rfl
      refine Eq.trans (Finset.sum_congr rfl fun ψ _ => (Fintype.sum_eq_single ψ fun ψ' h =>
        mul_eq_zero_of_right _ (by_contra fun h₀ =>
          h (waiting_eq_of_transferMatrix_ne_zero B b hp s h₀))).trans
            (congrArg (· * _) (endWeight_self s _ _ _ ψ))) ?_
      rw [hc', hc]
      simp only [ite_mul, one_mul, zero_mul]
      exact sum_junction s _ _ fun ψ => N (X', (ψ, ψ)) (X, (ψ, ψ))
    refine PiLp.ext fun c' => ?_
    simp only [WithLp.ofLp_sum, Finset.sum_apply, labelPart_apply, ← hW,
      Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    by_cases hc' : T.dartLabel Γ c' (b.1 e) = new
    · simp only [if_pos hc']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : T.dartLabel Γ c (b.1 e) = old
      · rw [hentry c' c hc' hc, Finset.sum_mul]
      · simp [hc]
    · simp [hc']
  rw [hsum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun v _ => ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  exact (norm_labelPart_le b _ _ _).trans (hK _ _)

/-- The probabilities of the labels of the first edge of a curve that comes back to it only at its
end, in a state fixed by the plaquette operator of the curve. -/
theorem norm_labelPart_sq_start
    (hp : ∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 = Γ.edge (L.start p).1 → x = L.start p)
    {x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hx : L.plaquetteOp T B b p x = x)
    (a : M) :
    ‖labelPart T b (Γ.edge (L.start p).1) a x‖ ^ 2 =
      T.qdim a ^ 2 / (∑ s, T.qdim s ^ 2) * ‖x‖ ^ 2 := by
  set e := Γ.edge (L.start p).1 with he
  set D2 := ∑ s, T.qdim s ^ 2 with hD2
  have hpos : 0 < D2 :=
    Finset.sum_pos (fun s _ => pow_pos (T.qdim_pos s) 2) ⟨T.one, Finset.mem_univ _⟩
  set q : M → ℝ := fun a => ‖labelPart T b e a x‖ with hq
  set A := ∑ a, T.qdim a * q a with hA
  have hle : ∀ a', q a' ≤ T.qdim a' / D2 * A := by
    intro a'
    have hexp : labelPart T b e a' x = (D2 : ℂ)⁻¹ • ∑ s, (T.qdim s : ℂ) •
        ∑ a, labelPart T b e a' (L.loopOp T B b p s (labelPart T b e a x)) := by
      conv_lhs => rw [← hx]
      simp only [PlaquetteCurves.plaquetteOp, smul_apply, _root_.sum_apply, map_smul, map_sum]
      rw [show ∑ s, T.qdim s * T.qdim s = D2 from Finset.sum_congr rfl fun s _ => (sq _).symm]
      refine congrArg _ (Finset.sum_congr rfl fun s _ => congrArg _ ?_)
      conv_lhs => rw [← sum_labelPart b e x]
      simp only [map_sum]
    calc q a' = ‖(D2 : ℂ)⁻¹ • ∑ s, (T.qdim s : ℂ) •
          ∑ a, labelPart T b e a' (L.loopOp T B b p s (labelPart T b e a x))‖ :=
          congrArg norm hexp
      _ ≤ D2⁻¹ * ∑ s, T.qdim s * ∑ a, Fintype.card (T.V s
          (bif decide (b.1 e = (L.start p).1) then a' else a)
          (bif decide (b.1 e = (L.start p).1) then a else a')) * q a := by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun s _ => ?_)) (inv_nonneg.2 hpos.le)
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (T.qdim_pos s).le]
          exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
            norm_labelPart_loopOp_le B b hp s a a' x)) (T.qdim_pos s).le
      _ = T.qdim a' / D2 * A := by
          simp only [A, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          have h := Modular.sum_qdim_mul_card_V_first T
            (bif decide (b.1 e = (L.start p).1) then a' else a)
            (bif decide (b.1 e = (L.start p).1) then a else a')
          calc _ = (∑ s, T.qdim s * (Fintype.card (T.V s
                (bif decide (b.1 e = (L.start p).1) then a' else a)
                (bif decide (b.1 e = (L.start p).1) then a else a')) : ℝ)) * (D2⁻¹ * q a) := by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun s _ => by ring
            _ = _ := by
                rw [h]
                cases decide (b.1 e = (L.start p).1) <;> simp only [cond_true, cond_false] <;> ring
  have heq : ∀ a, q a = T.qdim a / D2 * A := by
    have hsum : ∑ a, T.qdim a * q a = ∑ a, T.qdim a * (T.qdim a / D2 * A) := by
      rw [← hA, Finset.sum_congr rfl fun a _ => show T.qdim a * (T.qdim a / D2 * A) =
        T.qdim a ^ 2 * (D2⁻¹ * A) by ring, ← Finset.sum_mul, ← hD2, ← mul_assoc,
        mul_inv_cancel₀ hpos.ne', one_mul]
    have h := (Finset.sum_eq_sum_iff_of_le fun a _ =>
      mul_le_mul_of_nonneg_left (hle a) (T.qdim_pos a).le).1 hsum
    exact fun a => mul_left_cancel₀ (T.qdim_pos a).ne' (h a (Finset.mem_univ a))
  have hx2 : ‖x‖ ^ 2 = A ^ 2 / D2 := by
    rw [← sum_norm_labelPart_sq b e x, Finset.sum_congr rfl fun a _ => show
      ‖labelPart T b e a x‖ ^ 2 = T.qdim a ^ 2 * (A ^ 2 / D2 ^ 2) by
        rw [show ‖labelPart T b e a x‖ = T.qdim a / D2 * A from heq a]; ring, ← Finset.sum_mul,
      ← hD2]
    field_simp
  rw [show ‖labelPart T b e a x‖ = T.qdim a / D2 * A from heq a, hx2]
  ring

/-- **The labels of an edge.** If the curve of `p` runs along the edge of its point `y` only there,
then in every admissible state fixed by the plaquette operator of `p`, in particular in every
ground state, the edge has the label `a` with probability `d_a² / D²`. -/
theorem norm_labelPart_sq {y : Γ.SidePoint L.mid L.corner} (hy : y ∈ L.loop p)
    (hmid : y.2.1 = false)
    (hp : ∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 = Γ.edge y.1 → x = y)
    {w : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hw : ∀ v, T.vertexProj Γ b v w = w)
    (hpw : L.plaquetteOp T B b p w = w) (a : M) :
    ‖labelPart T b (Γ.edge y.1) a w‖ ^ 2 = T.qdim a ^ 2 / (∑ s, T.qdim s ^ 2) * ‖w‖ ^ 2 := by
  classical
  have hm : ∀ q, (Function.update L.start p y q).2.1 = false := fun q => by
    by_cases h : q = p
    · subst h
      rwa [Function.update_self]
    · rw [Function.update_of_ne h]
      exact L.start_mid q
  have hfwd : ∀ q, ∃ n, L.next^[n] (L.start q) = Function.update L.start p y q := fun q => by
    by_cases h : q = p
    · subst h
      rw [Function.update_self]
      exact L.mem_loop_iff_iterate.1 hy
    · rw [Function.update_of_ne h]
      exact ⟨0, rfl⟩
  let L' := L.restart (Function.update L.start p y) hm fun q => (hfwd q).imp fun _ => Or.inl
  have hstart : L'.start p = y := by
    change Function.update L.start p y p = y
    exact Function.update_self ..
  have hL' : L'.plaquetteOp T B b p w = w :=
    ((Modular.plaquetteOp_restart_forward L B b hm hfwd).2.1 p w hw).trans hpw
  have h := norm_labelPart_sq_start B b (L := L') (p := p) (fun x hx h₁ h₂ => ?_) hL' a
  · rwa [hstart] at h
  · rw [hstart] at h₂ ⊢
    refine hp x ?_ h₁ h₂
    obtain ⟨n, hn⟩ := L'.mem_loop_iff_iterate.1 hx
    rw [hstart] at hn
    rw [← hn]
    exact L.iterate_next_mem_loop hy n

end FurtherNotions.WalkerWang
