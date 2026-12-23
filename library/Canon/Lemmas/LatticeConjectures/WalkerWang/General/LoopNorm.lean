import Canon.Lemmas.LatticeConjectures.Quantum.FactorBound
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.PassNorm

/-!
# The string operators are bounded by the quantum dimension

The two cuts of a string with label `s` have squared norms `d_s` for the weight of the waiting
junction. As the steps between them are contractions, `B_p^s` has norm at most `d_s`, and
`B_p = D⁻² ∑_s d_s B_p^s` has norm at most one.

## Main definitions

* `LatticeConjectures.cutStart`, `LatticeConjectures.cutEnd`: the two factors of the weight with
  which a string is cut.

## Main results

* `LatticeConjectures.PlaquetteCurves.norm_loopOp_apply_le`: `B_p^s` has norm at most `d_s`.
* `LatticeConjectures.PlaquetteCurves.norm_plaquetteOp_apply_le`: `B_p` has norm at most one.
-/

open Matrix

namespace LatticeConjectures

open FusionTheory CombinatorialMapB

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- The factor of the cut at the start of the string: the junction shows the old label outside,
and a string that sets out against the branching brings a ratio of quantum dimensions. -/
noncomputable def cutStart (s old : M) (out : Bool) (ψ : Σ a b c, T.V a b c) : ℂ :=
  if out then
    if ψ.1 = s ∧ ψ.2.2.1 = old then ((T.qdim ψ.2.1 / T.qdim old : ℝ) : ℂ) else 0
  else if ψ.1 = s ∧ ψ.2.1 = old then 1 else 0

/-- The factor of the cut at the end of the string, which shows the new label outside. -/
noncomputable def cutEnd (s new : M) (out : Bool) (ψ : Σ a b c, T.V a b c) : ℂ :=
  if out then
    if ψ.1 = s ∧ ψ.2.1 = new then ((T.qdim ψ.2.2.1 / T.qdim new : ℝ) : ℂ) else 0
  else if ψ.1 = s ∧ ψ.2.2.1 = new then 1 else 0

/-- The weight with which a string is cut is the product of the factors at its two ends. -/
theorem endWeight_eq_cutStart_mul_cutEnd (s old new : M) (out : Bool)
    (ψ ψ' : Σ a b c, T.V a b c) :
    PlaquetteCurves.endWeight T s old new out ψ ψ' =
      cutStart T s old out ψ * cutEnd T s new out ψ' := by
  unfold PlaquetteCurves.endWeight cutStart cutEnd
  cases out
  · simp only [Bool.false_eq_true, if_false, ite_mul, one_mul, zero_mul, ← ite_and]
    exact if_congr (by tauto) rfl rfl
  · simp only [if_true, ite_mul, mul_ite, mul_zero, zero_mul, ← Complex.ofReal_mul,
        div_mul_div_comm,
      ← ite_and]
    exact if_congr (by tauto) rfl rfl

/-- A sum over junctions with a given string and a given label before it. -/
theorem sum_junction_before {N : Type*} [AddCommMonoid N] (s x : M)
    (f : (Σ a b c, T.V a b c) → N) :
    (∑ ψ : Σ a b c, T.V a b c, if ψ.1 = s ∧ ψ.2.1 = x then f ψ else 0) =
      ∑ y, ∑ v : T.V s x y, f ⟨s, x, y, v⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single s fun a ha => by simp [ha], Fintype.sum_sigma,
    Fintype.sum_eq_single x fun a ha => by simp [ha]]
  simp [Fintype.sum_sigma]

/-- A sum over junctions with a given string and a given label after it. -/
theorem sum_junction_after {N : Type*} [AddCommMonoid N] (s y : M)
    (f : (Σ a b c, T.V a b c) → N) :
    (∑ ψ : Σ a b c, T.V a b c, if ψ.1 = s ∧ ψ.2.2.1 = y then f ψ else 0) =
      ∑ x, ∑ v : T.V s x y, f ⟨s, x, y, v⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single s fun a ha => by simp [ha], Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_sigma, Fintype.sum_eq_single y fun a ha => by simp [ha]]
  simp

/-- The cut at the start has squared norm `d_s`. -/
theorem sum_waitingWeight_normSq_cutStart (s old : M) (out : Bool) :
    ∑ ψ, waitingWeight T ψ * Complex.normSq (cutStart T s old out ψ) = T.qdim s := by
  have ho := (T.qdim_pos old).ne'
  unfold cutStart
  cases out
  · simp only [Bool.false_eq_true, if_false, apply_ite Complex.normSq, map_one, map_zero, mul_ite,
      mul_zero, mul_one, sum_junction_before, waitingWeight, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← mul_div_assoc, ← Finset.sum_div, T.sum_card_V_mul_qdim]
    field_simp
  · simp only [if_true, apply_ite Complex.normSq, map_zero, mul_ite, mul_zero, sum_junction_after,
      waitingWeight, Complex.normSq_ofReal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc _ = (∑ x, (Fintype.card (T.V s x old) : ℝ) * T.qdim x) / T.qdim old := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun x _ => ?_
          have := (T.qdim_pos x).ne'
          field_simp
      _ = _ := by
          rw [T.sum_card_V_middle_mul_qdim, mul_div_assoc, div_self ho, mul_one]

/-- The cut at the end has squared norm `d_s` for the inverse weight. -/
theorem sum_normSq_cutEnd_div_waitingWeight (s new : M) (out : Bool) :
    ∑ ψ, Complex.normSq (cutEnd T s new out ψ) / waitingWeight T ψ = T.qdim s := by
  have hn := (T.qdim_pos new).ne'
  unfold cutEnd
  cases out
  · simp only [Bool.false_eq_true, if_false, apply_ite Complex.normSq, map_one, map_zero,
      ite_div, zero_div, sum_junction_after, waitingWeight, one_div_div, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc, ← Finset.sum_div,
      T.sum_card_V_middle_mul_qdim]
    field_simp
  · simp only [if_true, apply_ite Complex.normSq, map_zero, ite_div, zero_div, sum_junction_before,
      waitingWeight, Complex.normSq_ofReal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc _ = (∑ y, (Fintype.card (T.V s new y) : ℝ) * T.qdim y) / T.qdim new := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun y _ => ?_
          have := (T.qdim_pos y).ne'
          field_simp
      _ = _ := by rw [T.sum_card_V_mul_qdim, mul_div_assoc, div_self hn, mul_one]

namespace PlaquetteCurves

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F} {P : Type*}
  (L : PlaquetteCurves Γ P) {T} (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})

omit [Fintype V] [Fintype E] in
/-- A configuration is determined by the labels of the edges that a curve does not run along, the
other vertices and its states at the vertices of the curve. -/
theorem config_ext_of_states (p : P) {c c' : (x : E ⊕ V) → T.SiteBasis Γ x}
    (he : ∀ e, (∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ e) →
      T.dartLabel Γ c (b.1 e) = T.dartLabel Γ c' (b.1 e))
    (hv : ∀ v, v ∉ L.plaquetteVertices p → c (Sum.inr v) = c' (Sum.inr v))
    (hloc : ∀ w ∈ L.plaquetteVertices p,
      localConfig Γ b.1 c w = localConfig Γ b.1 c' w) : c = c' := by
  have hedge : ∀ e, T.dartLabel Γ c (b.1 e) = T.dartLabel Γ c' (b.1 e) := by
    intro e
    by_cases h : ∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ e
    · exact he e h
    · push Not at h
      obtain ⟨x, hx, -, rfl⟩ := h
      exact congrFun (congrArg Prod.fst (hloc (Γ.vert x.1)
        (List.mem_toFinset.2 (List.mem_map_of_mem hx)))) ⟨x.1, rfl⟩
  refine localConfig_injective b.2 (funext fun v => ?_)
  refine Prod.ext (funext fun d => hedge (Γ.edge d.1)) ?_
  by_cases h : v ∈ L.plaquetteVertices p
  · exact congrArg Prod.snd (hloc v h)
  · exact hv v h

/-- The loop operator `B_p^s` has norm at most `d_s`. -/
theorem norm_loopOp_apply_le (p : P) (s : M)
    (x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :
    ‖L.loopOp T B b p s x‖ ≤ T.qdim s * ‖x‖ := by
  classical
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
  have hsq : ∀ f : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x),
      ‖f‖ ^ 2 = ∑ c, Complex.normSq (f c) := fun f => by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun c _ => (Complex.normSq_eq_norm_sq _).symm
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (T.qdim_pos s).le (norm_nonneg x)) ?_
  rw [mul_pow, hsq, hsq, loopOp]
  simp only [Matrix.ofLp_toEuclideanCLM]
  set out : Bool := decide (b.1 (Γ.edge (L.start p).1) = (L.start p).1)
  refine sum_normSq_mulVec_le_of_factor (r := r) (Rel := Rel)
    (fun c X X' h h' => funext fun w =>
      stateConfig_injective b.2 L.trivalent w.1 ((hloc c X h w).symm.trans (hloc c X' h' w)))
    (fun c c' X hr h h' => L.config_ext_of_states b p
      (fun e he => congrFun (congrArg Prod.fst hr) ⟨e, he⟩)
      (fun v hv => congrFun (congrArg Prod.snd hr) ⟨v, hv⟩)
      fun w hw => (hloc c X h ⟨w, hw⟩).trans (hloc c' X h' ⟨w, hw⟩).symm)
    (waitingWeight_pos T) (T.qdim_pos s).le
    (a := fun c => cutStart T s (T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1))) out)
    (b := fun c => cutEnd T s (T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1))) out)
    (fun c => (sum_waitingWeight_normSq_cutStart T s _ _).le)
    (fun c => (sum_normSq_cutEnd_div_waitingWeight T s _ _).le)
    (N := L.transferMatrix T B b p s)
    (L.isWeightedContraction_transferMatrix B s p (isWeightedContraction_passMatrix T B s))
    (fun c' c => ?_) x.ofLp
  simp only [Matrix.of_apply, endWeight_eq_cutStart_mul_cutEnd]
  refine if_congr ⟨fun h => Prod.ext (funext fun e => h.1 e.1 e.2) (funext fun v => h.2 v.1 v.2),
    fun h => ⟨fun e he => congrFun (congrArg Prod.fst h) ⟨e, he⟩,
      fun v hv => congrFun (congrArg Prod.snd h) ⟨v, hv⟩⟩⟩ ?_ rfl
  refine Finset.sum_congr rfl fun X' _ => Finset.sum_congr rfl fun X _ => if_congr ?_ rfl rfl
  exact ⟨fun h => ⟨fun w d h₁ h₂ => (h w d h₁ h₂).1, fun w d h₁ h₂ => (h w d h₁ h₂).2⟩,
    fun h w d h₁ h₂ => ⟨h.1 w d h₁ h₂, h.2 w d h₁ h₂⟩⟩

/-- The plaquette operator does not increase norms. -/
theorem norm_plaquetteOp_apply_le (p : P)
    (x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :
    ‖L.plaquetteOp T B b p x‖ ≤ ‖x‖ := by
  have hD : 0 < ∑ s : M, T.qdim s * T.qdim s :=
    Finset.sum_pos (fun s _ => mul_pos (T.qdim_pos s) (T.qdim_pos s)) ⟨T.one, Finset.mem_univ _⟩
  rw [plaquetteOp, _root_.smul_apply, _root_.sum_apply, norm_smul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg hD.le, inv_mul_le_iff₀ hD, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [_root_.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (T.qdim_pos s).le, mul_assoc]
  exact mul_le_mul_of_nonneg_left (L.norm_loopOp_apply_le B b p s x)
    (T.qdim_pos s).le

end PlaquetteCurves

end LatticeConjectures
