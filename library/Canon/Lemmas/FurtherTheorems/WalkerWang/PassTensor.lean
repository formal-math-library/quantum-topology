/-
Tensors of a string at a vertex that it passes.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.LoopExchange
import Canon.Lemmas.FurtherTheorems.WalkerWang.VisitExchange

/-!
# The tensor of a string at a vertex that it passes

A string that comes in at one dart of a vertex and goes out at another acts there by a matrix on the
state of the vertex and the junction of the string. This matrix gives the tensor of the string at
the vertex in a tensor network. If the matrices of two strings exchange, so do their tensors.

## Main definitions

* `FurtherTheorems.WalkerWang.passTensor`: the tensor of a string at a vertex that it passes.

## Main results

* `FurtherTheorems.WalkerWang.mulTensor_passTensor_eq_exchange`: the exchange of the tensors.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherTheorems.WalkerWang

open CombinatorialMapB FusionTheory

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V] {T : FusionTheory M}
  {Γ : CombinatorialMapB D V E F} (b : {dir : E → D // Γ.IsBranching dir})

/-- The tensor at the vertex `v` of a string that comes in at the dart `a`, goes out at the dart `z`
and acts by the matrix `N` on the state of the vertex and the junction. -/
noncomputable def passTensor
    (N : Matrix ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
      ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ) (a z : D) (v : V)
    (ℓ' ℓ : T.LocalConfig Γ v) (g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) : ℂ :=
  ∑ y', ∑ y, ∑ j', ∑ j, if stateConfig Γ b.1 v y' = ℓ' ∧ stateConfig Γ b.1 v y = ℓ ∧
    ∀ d, g d = passBond a z j' j d.1 then N (y', j') (y, j) else 0

variable {b} {N N' : Matrix ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
  ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ} {a z a' z' : D} {v : V}

omit [DecidableEq V] in
/-- The junctions at the darts of a string that passes a vertex determine those at its two ends. -/
theorem eq_of_passBond (ha : Γ.vert a = v) (hz : Γ.vert z = v) (haz : z ≠ a)
    {j' j k' k : Σ a b c, T.V a b c}
    (h : ∀ d : {d // Γ.vert d = v}, passBond a z j' j d.1 = passBond a z k' k d.1) :
    j' = k' ∧ j = k := by
  have h1 := h ⟨a, ha⟩
  have h2 := h ⟨z, hz⟩
  simp only [passBond, if_true, if_neg haz, Option.some.injEq] at h1 h2
  exact ⟨h2, h1⟩

/-- The tensor of a string at a vertex that it passes, for given junctions. -/
theorem passTensor_apply (ha : Γ.vert a = v) (hz : Γ.vert z = v) (haz : z ≠ a)
    (ℓ' ℓ : T.LocalConfig Γ v) {g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)}
    {j' j : Σ a b c, T.V a b c} (hg : ∀ d, g d = passBond a z j' j d.1) :
    passTensor b N a z v ℓ' ℓ g = ∑ y', ∑ y,
      if stateConfig Γ b.1 v y' = ℓ' ∧ stateConfig Γ b.1 v y = ℓ then N (y', j') (y, j) else 0 := by
  refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun y _ => ?_
  have key : ∀ k' k, (∀ d, g d = passBond a z k' k d.1) → k' = j' ∧ k = j := fun k' k hk =>
    eq_of_passBond ha hz haz fun d => (hk d).symm.trans (hg d)
  rw [Finset.sum_eq_single j', Finset.sum_eq_single j]
  · simp only [hg, implies_true, and_true]
  · exact fun k _ hk => if_neg fun h => hk (key j' k h.2.2).2
  · simp
  · exact fun k' _ hk' => Finset.sum_eq_zero fun k _ => if_neg fun h => hk' (key k' k h.2.2).1
  · simp

/-- Integrating the tensor of a string at a vertex against a function of the junctions. -/
theorem sum_passTensor_mul (ℓ' ℓ : T.LocalConfig Γ v)
    (Φ : ({d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) → ℂ) :
    ∑ g, passTensor b N a z v ℓ' ℓ g * Φ g =
      ∑ jj : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c),
        (∑ y', ∑ y, if stateConfig Γ b.1 v y' = ℓ' ∧ stateConfig Γ b.1 v y = ℓ then
          N (y', jj.1) (y, jj.2) else 0) * Φ fun d => passBond a z jj.1 jj.2 d.1 := by
  simp only [passTensor, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (fun d : {d // Γ.vert d = v} => passBond a z j' j d.1)]
  · simp
  · exact fun g _ hne => if_neg fun hh => hne (funext hh.2.2)
  · simp

/-- The tensor of a product of two strings at a vertex that both pass, integrated against a function
of the junctions. -/
theorem sum_mulTensor_passTensor_mul (hΓ : Γ.IsTrivalent) (ℓ'' ℓ : T.LocalConfig Γ v)
    (Φ : ({d // Γ.vert d = v} →
      Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) → ℂ) :
    ∑ Y, mulTensor Γ (passTensor b N a z) (passTensor b N' a' z') v ℓ'' ℓ Y * Φ Y =
      ∑ y'', ∑ y, if stateConfig Γ b.1 v y'' = ℓ'' ∧ stateConfig Γ b.1 v y = ℓ then
        ∑ j', ∑ j, ∑ k', ∑ k, (∑ y', N (y'', j') (y', j) * N' (y', k') (y, k)) *
          Φ fun d => (passBond a z j' j d.1, passBond a' z' k' k d.1)
      else 0 := by
  have hsplit : ∀ Ψ : ({d // Γ.vert d = v} →
      Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) → ℂ,
      ∑ Y, Ψ Y = ∑ g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c),
        ∑ g' : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c), Ψ fun d => (g d, g' d) := by
    intro Ψ
    rw [← Fintype.sum_prod_type']
    exact (Equiv.sum_comp (Equiv.arrowProdEquivProdArrow _
      (fun _ => Option (Σ a b c, T.V a b c)) fun _ => Option (Σ a b c, T.V a b c)).symm Ψ).symm
  simp only [mulTensor, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [hsplit, mul_assoc, ← Finset.mul_sum, sum_passTensor_mul]
  refine Eq.trans (b := ∑ q : ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ×
      ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)),
    (∑ ℓ' : T.LocalConfig Γ v,
      (∑ y', ∑ y, if stateConfig Γ b.1 v y' = ℓ'' ∧ stateConfig Γ b.1 v y = ℓ' then
        N (y', q.1.1) (y, q.1.2) else 0) *
      (∑ y', ∑ y, if stateConfig Γ b.1 v y' = ℓ' ∧ stateConfig Γ b.1 v y = ℓ then
        N' (y', q.2.1) (y, q.2.2) else 0)) *
      Φ fun d => (passBond a z q.1.1 q.1.2 d.1, passBond a' z' q.2.1 q.2.2 d.1)) ?_ ?_
  · simp only [Finset.sum_mul (s := (Finset.univ : Finset (T.LocalConfig Γ v)))]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ' _ => ?_
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine Finset.sum_congr rfl fun jj _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun kk _ => (mul_assoc _ _ _).symm
  · simp only [sum_stateConfig_mul_stateConfig hΓ]
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y'' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h
    · simp only [Fintype.sum_prod_type, mul_assoc]
    · exact Finset.sum_const_zero

/-- A non-zero tensor of a string at a vertex has junctions at the entry and the exit alone. -/
theorem exists_of_passTensor_ne_zero {ℓ' ℓ : T.LocalConfig Γ v}
    {g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)} (h : passTensor b N a z v ℓ' ℓ g ≠ 0) :
    ∃ y' y j' j, stateConfig Γ b.1 v y' = ℓ' ∧ stateConfig Γ b.1 v y = ℓ ∧
      (∀ d, g d = passBond a z j' j d.1) ∧ N (y', j') (y, j) ≠ 0 := by
  rw [passTensor] at h
  obtain ⟨y', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨y, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨j', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨j, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hc, h⟩ := ite_ne_right_iff.1 h
  exact ⟨y', y, j', j, hc.1, hc.2.1, hc.2.2, h⟩

variable [DecidableEq E]

/-- **If two strings exchange at a vertex, so do their tensors.** -/
theorem mulTensor_passTensor_eq_exchange (hΓ : Γ.IsTrivalent) {S : Finset E}
    {X : D → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ}
    (ha : Γ.vert a = v) (hz : Γ.vert z = v) (haz : z ≠ a)
    (ha' : Γ.vert a' = v) (hz' : Γ.vert z' = v) (haz' : z' ≠ a')
    (hex : ∀ y'' y j' j k' k : Σ a b c, T.V a b c,
      ∑ y', N (y'', j') (y', j) * N' (y', k') (y, k) =
        ∑ k₁', ∑ k₁, ∑ j₁', ∑ j₁, (∑ y', N' (y'', k₁') (y', k₁) * N (y', j₁') (y, j₁)) *
          ∏ d : {d // Γ.vert d = v}, exchangeSlot Γ S X d.1
            (passBond a' z' k₁' k₁ d.1, passBond a z j₁' j₁ d.1)
            (passBond a z j' j d.1, passBond a' z' k' k d.1))
    (ℓ'' ℓ : T.LocalConfig Γ v)
    (Z : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) :
    mulTensor Γ (passTensor b N a z) (passTensor b N' a' z') v ℓ'' ℓ Z =
      ∑ Y, mulTensor Γ (passTensor b N' a' z') (passTensor b N a z) v ℓ'' ℓ Y *
        ∏ d, exchangeSlot Γ S X d.1 (Y d) (Z d) := by
  rw [sum_mulTensor_passTensor_mul hΓ]
  by_cases hpat : ∃ j' j k' k, ∀ d, Z d = (passBond a z j' j d.1, passBond a' z' k' k d.1)
  · obtain ⟨j', j, k', k, hZ⟩ := hpat
    have hA : mulTensor Γ (passTensor b N a z) (passTensor b N' a' z') v ℓ'' ℓ Z =
        ∑ y'', ∑ y, if stateConfig Γ b.1 v y'' = ℓ'' ∧ stateConfig Γ b.1 v y = ℓ then
          ∑ y', N (y'', j') (y', j) * N' (y', k') (y, k) else 0 := by
      rw [mulTensor]
      refine Eq.trans (Finset.sum_congr rfl fun ℓ' _ => ?_)
        (sum_stateConfig_mul_stateConfig hΓ _ _ ℓ'' ℓ)
      exact congrArg₂ (· * ·) (passTensor_apply ha hz haz _ _ fun d => by rw [hZ d])
        (passTensor_apply ha' hz' haz' _ _ fun d => by rw [hZ d])
    rw [hA]
    refine Finset.sum_congr rfl fun y'' _ => Finset.sum_congr rfl fun y _ =>
      if_congr Iff.rfl ((hex y'' y j' j k' k).trans ?_) rfl
    refine Finset.sum_congr rfl fun k₁' _ => Finset.sum_congr rfl fun k₁ _ =>
      Finset.sum_congr rfl fun j₁' _ => Finset.sum_congr rfl fun j₁ _ => ?_
    exact congrArg _ (Finset.prod_congr rfl fun d _ => by rw [hZ d])
  · rw [show mulTensor Γ (passTensor b N a z) (passTensor b N' a' z') v ℓ'' ℓ Z = 0 from ?_]
    · refine (Finset.sum_eq_zero fun y'' _ => Finset.sum_eq_zero fun y _ => ite_eq_right_iff.2
        fun _ => Finset.sum_eq_zero fun k₁' _ => Finset.sum_eq_zero fun k₁ _ =>
          Finset.sum_eq_zero fun j₁' _ => Finset.sum_eq_zero fun j₁ _ => ?_).symm
      refine by_contra fun hne => hpat ?_
      have hN : ∀ d : {d // Γ.vert d = v}, (Z d).1.isSome = (passBond a z j₁' j₁ d.1).isSome ∧
          (Z d).2.isSome = (passBond a' z' k₁' k₁ d.1).isSome := fun d =>
        isSome_of_exchangeSlot_ne_zero
          (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hne) d (Finset.mem_univ d))
      have hget : ∀ {a z : D}, Γ.vert a = v → Γ.vert z = v → z ≠ a →
          ∀ (g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)) (i' i : Σ a b c, T.V a b c),
          (∀ d, (g d).isSome = (passBond a z i' i d.1).isSome) →
          ∃ k' k, ∀ d, g d = passBond a z k' k d.1 := by
        intro a z ha hz haz g i' i hg
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1
          (show (g ⟨a, ha⟩).isSome by rw [hg]; simp [passBond])
        obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1
          (show (g ⟨z, hz⟩).isSome by rw [hg]; simp [passBond, haz])
        refine ⟨k', k, fun d => ?_⟩
        have h := hg d
        unfold passBond at h ⊢
        split_ifs at h ⊢ with ha hb
        · rw [← hk]
          exact congrArg g (Subtype.ext ha)
        · rw [← hk']
          exact congrArg g (Subtype.ext hb)
        · simpa using h
      obtain ⟨j', j, h1⟩ := hget ha hz haz _ j₁' j₁ fun d => (hN d).1
      obtain ⟨k', k, h2⟩ := hget ha' hz' haz' _ k₁' k₁ fun d => (hN d).2
      exact ⟨j', j, k', k, fun d => Prod.ext (h1 d) (h2 d)⟩
    · by_contra hne
      rw [mulTensor] at hne
      obtain ⟨ℓ', -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨-, -, j', j, -, -, h1, -⟩ := exists_of_passTensor_ne_zero (left_ne_zero_of_mul hne)
      obtain ⟨-, -, k', k, -, -, h2, -⟩ := exists_of_passTensor_ne_zero (right_ne_zero_of_mul hne)
      exact hpat ⟨j', j, k', k, fun d => Prod.ext (h1 d) (h2 d)⟩

end FurtherTheorems.WalkerWang
