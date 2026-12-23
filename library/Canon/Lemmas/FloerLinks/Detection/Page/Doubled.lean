/-
Freeness makes the doubled first page of a cube model acyclic.
-/
import Canon.Lemmas.FloerLinks.Detection.Degeneration.Decalage
import Canon.Lemmas.FloerLinks.Detection.Page.FieldChange

/-!
# The doubled first page of a cube model

Modulo one variable the first page of a cube model for the filtration by the height is the
Khovanov complex reduced at the arc of that variable, and another variable acts on it as the
action of its arc.  So when the Khovanov module of the two arcs over the field of two elements is
free, the doubled first page is acyclic at every transcendental parameter.

## Main results

* `FloerLinks.Detection.isDoubledPageAcyclic_of_free`: the acyclicity.
-/

namespace FloerLinks.Detection

open MvPolynomial KhovanovB Diagram Matrix Dowlin Function

variable {D : PD} {ι σ : Type} [Fintype ι] [Fintype σ] (M : CubeModel D ι σ)
  {R : Type} [CommRing R] (φ : MvPolynomial ι ℚ →+* R)

/-- A state below another has smaller height, unless they are equal. -/
theorem stateHeight_le_of_le {s t : D.State} (h : s ≤ t) :
    stateHeight s ≤ stateHeight t ∧ (stateHeight t = stateHeight s → s = t) ∧
      (stateHeight t = stateHeight s + 1 → ∃ k, s k = false ∧ t = update s k true) := by
  obtain ⟨h₁, h₂⟩ := CubeModel.eq_or_update_of_le h
  simp only [stateHeight]
  refine ⟨?_, fun he => h₁ (by exact_mod_cast he), fun he => h₂ (by exact_mod_cast he)⟩
  exact_mod_cast Finset.card_le_card fun k hk => Finset.mem_filter.2
    ⟨Finset.mem_univ k, h k (Finset.mem_filter.1 hk).2⟩

/-- The components over a state of an image come from the blocks. -/
theorem vecMul_map_comp_val (v : σ → R) (t : D.State) :
    (fun y : {x // M.vertex x = t} => (v ᵥ* M.matrix.map φ) y.1) =
      ∑ s, (fun y : {x // M.vertex x = s} => v y.1) ᵥ* (M.block s t).map φ := by
  funext y
  rw [Finset.sum_apply]
  show ∑ x, v x * _ = _
  rw [← Fintype.sum_fiberwise M.vertex]
  rfl

/-- The block between states that are not comparable kills everything. -/
theorem vecMul_map_block_eq_zero {s t : D.State} (h : ¬ s ≤ t)
    (v : {x // M.vertex x = s} → R) : v ᵥ* (M.block s t).map φ = 0 :=
  funext fun y => Finset.sum_eq_zero fun x _ => by
    have h0 : M.block s t x y = 0 := by
      by_contra hxy
      exact h (x.2 ▸ y.2 ▸ M.vertex_le' hxy)
    show v x * φ (M.block s t x y) = 0
    rw [h0, map_zero, mul_zero]

variable {H : ℤ → Submodule R (σ → R)}
  (hH : ∀ n v, v ∈ H n ↔ ∀ x, stateHeight (M.vertex x) < n → v x = 0)

include hH in
/-- A step vanishes over the states below it. -/
theorem comp_val_eq_zero {n : ℤ} {v : σ → R} (hv : v ∈ H n) {s : D.State}
    (hs : stateHeight s < n) : (fun y : {x // M.vertex x = s} => v y.1) = 0 :=
  funext fun y => (hH n v).1 hv y.1 (by rw [y.2]; exact hs)

include hH in
/-- Over a state of the height of the step an image comes from that state alone. -/
theorem vecMul_map_comp_val_of_mem {n : ℤ} {v : σ → R} (hv : v ∈ H n) {t : D.State}
    (ht : stateHeight t ≤ n) :
    (fun y : {x // M.vertex x = t} => (v ᵥ* M.matrix.map φ) y.1) =
      (fun y : {x // M.vertex x = t} => v y.1) ᵥ* (M.block t t).map φ := by
  rw [vecMul_map_comp_val]
  refine Fintype.sum_eq_single t fun s hs => ?_
  by_cases hle : s ≤ t
  · obtain ⟨h₁, h₂, -⟩ := stateHeight_le_of_le hle
    rw [comp_val_eq_zero M hH hv, zero_vecMul]
    rcases h₁.lt_or_eq with h | h
    · omega
    · exact absurd (h₂ h.symm) hs
  · exact vecMul_map_block_eq_zero M φ hle _

include hH in
/-- The matrix keeps the filtration. -/
theorem vecMul_map_mem {n : ℤ} {v : σ → R} (hv : v ∈ H n) : v ᵥ* M.matrix.map φ ∈ H n := by
  refine (hH _ _).2 fun y hy => ?_
  have h := congrFun (vecMul_map_comp_val_of_mem M φ hH hv hy.le) ⟨y, rfl⟩
  rw [comp_val_eq_zero M hH hv hy, zero_vecMul] at h
  exact h

include hH in
/-- The elements of a shifted step are cycles over the states of its height. -/
theorem vecMul_block_of_mem_decStep {n : ℤ} {v : σ → R}
    (hv : v ∈ decStep H (M.matrix.map φ).vecMulLinear n) {s : D.State} (hs : stateHeight s = n) :
    (fun y : {x // M.vertex x = s} => v y.1) ᵥ* (M.block s s).map φ = 0 := by
  have h := vecMul_map_comp_val_of_mem M φ hH hv.1 hs.le
  rw [← h]
  exact comp_val_eq_zero M hH hv.2 (by omega)

variable {K : Type} [Field K] [CharZero K] {c : ι}

/-- **Acyclicity of the doubled first page.**  For a cube model, an arc `a` of the variable `c`
and an arc `b` of another variable with a sign, freeness of the Khovanov module of `a` and `b`
over the field of two elements makes the doubled page of the model, without `X c`, filtered by
the height, acyclic at every transcendental parameter. -/
theorem isDoubledPageAcyclic_of_free {j : ι} (hj : j ≠ c) {a b : D.Edge}
    (ha : ∃ u : ℚ, u ≠ 0 ∧ M.arcs (X c) = MvPolynomial.C u * X a)
    (hb : ∃ u : ℚ, u * u = 1 ∧ M.arcs (X j) = MvPolynomial.C u * X b)
    (hfree : letI := basepointModule (ZMod 2) D ![a, b]
      Module.Free (BasepointAlgebra (ZMod 2) (Fin 2)) (TotalHomology (ZMod 2) D))
    {φ : MvPolynomial ι ℚ →+* MvPolynomial {l // l ≠ c} K}
    (hC : ∀ q, φ (MvPolynomial.C q) = MvPolynomial.C (algebraMap ℚ K q))
    (hc : φ (X c) = 0) (hX : ∀ l : {l // l ≠ c}, φ (X l.1) = X l)
    {H : ℤ → Submodule (MvPolynomial {l // l ≠ c} K) (σ → MvPolynomial {l // l ≠ c} K)}
    (hH : ∀ n v, v ∈ H n ↔ ∀ x, stateHeight (M.vertex x) < n → v x = 0)
    {γ : K} (hγ : Transcendental ℤ γ) :
    IsDoubledPageAcyclic H (M.matrix.map φ).vecMulLinear (X ⟨j, hj⟩) (MvPolynomial.C γ) := by
  classical
  obtain ⟨e, he, hb⟩ := hb
  have hφ : φ = (MvPolynomial.map (algebraMap ℚ K)).comp (dropVar c).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun q => ?_) fun i => ?_
    · rw [hC]
      exact ((congrArg (MvPolynomial.map _) ((dropVar c).commutes q)).trans (map_C _ _)).symm
    · show _ = MvPolynomial.map _ (dropVar c (X i))
      rcases eq_or_ne i c with rfl | hi
      · rw [hc, dropVar_X_self, map_zero]
      · rw [dropVar_X_of_ne hi, map_X, ← hX ⟨i, hi⟩]
  obtain ⟨Φ, hsupp, hsurj, hkill, hker, hedge, hpoint⟩ :=
    exists_vertexPage_field M hj ha hb hφ
  let l : K := algebraMap ℚ K e
  have hl : l * l = 1 := by rw [← map_mul, he, map_one]
  let d := (M.matrix.map φ).vecMulLinear
  have hanti : ∀ n, H (n + 1) ≤ H n := fun n v hv =>
    (hH _ _).2 fun x hx => (hH _ _).1 hv x (by omega)
  have hsq : ∀ v, d (d v) = 0 := fun v => by
    show v ᵥ* M.matrix.map φ ᵥ* M.matrix.map φ = 0
    rw [vecMul_vecMul, ← Matrix.map_mul, M.matrix_mul_self,
      Matrix.map_zero _ (map_zero φ), vecMul_zero]
  -- vectors over one state and the chain of a sequence
  let part : ∀ s : D.State, (σ → MvPolynomial {l // l ≠ c} K) →ₗ[MvPolynomial {l // l ≠ c} K]
      ({x // M.vertex x = s} → MvPolynomial {l // l ≠ c} K) :=
    fun s => LinearMap.funLeft _ _ Subtype.val
  let Θ : (ℤ → σ → MvPolynomial {l // l ≠ c} K) → ReducedState D a → K := fun x z =>
    Φ z.1.state (part z.1.state (x (stateHeight z.1.state))) z
  have hΘ : ∀ x, Θ x = ∑ s, Φ s (part s (x (stateHeight s))) := fun x => funext fun z => by
    rw [Finset.sum_apply, Fintype.sum_eq_single z.1.state fun s hs => hsupp _ _ _ (Ne.symm hs)]
  have hcy : ∀ {x : ℤ → σ → MvPolynomial {l // l ≠ c} K}, (∀ n, x n ∈ decStep H d n) → ∀ s,
      part s (x (stateHeight s)) ᵥ* (M.block s s).map φ = 0 := fun {x} hx s =>
    vecMul_block_of_mem_decStep M φ hH (hx _) rfl
  have hd : ∀ {x : ℤ → σ → MvPolynomial {l // l ≠ c} K}, (∀ n, x n ∈ decStep H d n) → ∀ z,
      Φ z.1.state (part z.1.state (d (x (stateHeight z.1.state - 1)))) z =
        (Θ x ᵥ* reducedMatrix K a) z := fun {x} hx z => by
    rw [show part z.1.state (d (x (stateHeight z.1.state - 1))) = _ from
      vecMul_map_comp_val M φ (x (stateHeight z.1.state - 1)) z.1.state, map_sum, hΘ, sum_vecMul,
      Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hedge s _ (hcy hx s), Finset.sum_apply]
    by_cases hk : ∃ k, s k = false ∧ update s k true = z.1.state
    · obtain ⟨k, hk, hu⟩ := hk
      have hn : stateHeight z.1.state = stateHeight s + 1 := hu ▸ stateHeight_update hk
      rw [Fintype.sum_eq_single k fun k' hk' => ?_, if_pos hk, hu, hn, add_sub_cancel_right]
      · rfl
      · split_ifs with h
        · refine hsupp _ _ _ fun h' => hk' ?_
          by_contra hne
          have := congrFun (h'.symm.trans hu.symm) k'
          rw [update_self, update_of_ne hne, h] at this
          exact Bool.noConfusion this
        · rfl
    · push Not at hk
      rw [Finset.sum_eq_zero fun k _ => ?_]
      · rcases eq_or_ne s z.1.state with hs | hs
        · subst hs
          exact congrFun (hkill _ _) z
        · by_cases hle : s ≤ z.1.state
          · obtain ⟨h₁, h₂, h₃⟩ := stateHeight_le_of_le hle
            have hlt : stateHeight s < stateHeight z.1.state :=
              h₁.lt_of_ne fun h => hs (h₂ h.symm)
            rw [comp_val_eq_zero M hH (hx _).1 (s := s), zero_vecMul, map_zero, Pi.zero_apply]
            by_contra hnot
            obtain ⟨k, hk₁, hk₂⟩ := h₃ (by omega)
            exact hk k hk₁ hk₂.symm
          · rw [vecMul_map_block_eq_zero M φ hle, map_zero, Pi.zero_apply]
      · split_ifs with h
        · exact hsupp _ _ _ (hk k h).symm
        · rfl
  have hu : ∀ {y : ℤ → σ → MvPolynomial {l // l ≠ c} K}, (∀ n, y n ∈ decStep H d n) → ∀ z,
      Φ z.1.state (part z.1.state
          ((X ⟨j, hj⟩ : MvPolynomial {l // l ≠ c} K) • y (stateHeight z.1.state))) z =
        l * (Θ y ᵥ* pointMatrix K a b) z := fun {y} hy z => by
    rw [map_smul, hpoint _ _ (hcy hy _), Pi.smul_apply, smul_eq_mul]
    refine congrArg (l * ·) (Finset.sum_congr rfl fun w _ => ?_)
    by_cases hw : w.1.state = z.1.state
    · show _ = Φ w.1.state (part w.1.state (y (stateHeight w.1.state))) w * _
      rw [hw]
    · simp only [pointMatrix, Matrix.of_apply]
      rw [if_neg ?_, mul_zero, mul_zero]
      exact fun h => hw ((congrArg EnhancedState.state h.2 :))
  have hγs : ∀ s v, Φ s (part s ((MvPolynomial.C γ : MvPolynomial {l // l ≠ c} K) • v)) =
      γ • Φ s (part s v) := fun s v => by
    rw [← map_smul (Φ s)]
    congr 1
    funext y
    exact (MvPolynomial.C_mul').trans rfl
  have hzero : ∀ {w : σ → MvPolynomial {l // l ≠ c} K} {n}, w ∈ pageKernel H d n →
      ∀ s, stateHeight s = n → Φ s (part s w) = 0 := fun {w n} hw s hs => by
    obtain ⟨u, hu, _, ⟨g, hg, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
    rw [map_add, show part s u = 0 from comp_val_eq_zero M hH hu (by omega), zero_add,
      show part s (d g) = _ from vecMul_map_comp_val_of_mem M φ hH hg hs.le]
    exact hkill _ _
  have hmem : ∀ {w : σ → MvPolynomial {l // l ≠ c} K} {n}, w ∈ decStep H d n →
      (∀ s, stateHeight s = n → Φ s (part s w) = 0) → w ∈ pageKernel H d n :=
      fun {w n} hw h => by
    have h' : ∀ s, ∃ v, stateHeight s = n → part s w = v ᵥ* (M.block s s).map φ := fun s => by
      by_cases hs : stateHeight s = n
      · obtain ⟨v, hv⟩ := hker s _ (vecMul_block_of_mem_decStep M φ hH hw hs) (h s hs)
        exact ⟨v, fun _ => hv⟩
      · exact ⟨0, fun h0 => absurd h0 hs⟩
    choose v hv using h'
    let g : σ → MvPolynomial {l // l ≠ c} K := fun y =>
      if stateHeight (M.vertex y) = n then v (M.vertex y) ⟨y, rfl⟩ else 0
    have hg : g ∈ H n := (hH _ _).2 fun y hy => if_neg hy.ne
    have hpart : ∀ s, stateHeight s = n → part s g = v s := fun s hs => funext fun ⟨y, hy⟩ => by
      subst hy
      exact if_pos hs
    refine Submodule.mem_sup.2
      ⟨w - d g, (hH _ _).2 fun y hy => ?_, d g, ⟨g, hg, rfl⟩, sub_add_cancel _ _⟩
    rcases (show stateHeight (M.vertex y) ≤ n by omega).lt_or_eq with h | h
    · show w y - (g ᵥ* M.matrix.map φ) y = 0
      rw [(hH _ _).1 hw.1 y h, (hH _ _).1 (vecMul_map_mem M φ hH hg) y h, sub_zero]
    · have e₁ := congrFun (hv _ h) ⟨y, rfl⟩
      have e₂ := congrFun (vecMul_map_comp_val_of_mem M φ hH hg h.le) ⟨y, rfl⟩
      have e₃ : (fun x : {x // M.vertex x = M.vertex y} => g x.1) = v (M.vertex y) := hpart _ h
      rw [e₃] at e₂
      rw [Pi.sub_apply, sub_eq_zero]
      exact e₁.trans e₂.symm
  -- the cycle of the doubled reduced complex
  intro x y hx hy hxy hyx
  have h₁ : Θ x ᵥ* reducedMatrix K a + (l • Θ y) ᵥ* pointMatrix K a b = 0 := funext fun z => by
    have := congrFun (hzero (hxy _) z.1.state rfl) z
    rw [map_add, map_add, Pi.add_apply, hd hx, hu hy] at this
    rw [smul_vecMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact this
  have h₂ : γ • (Θ x ᵥ* pointMatrix K a b) - (l • Θ y) ᵥ* reducedMatrix K a = 0 :=
    funext fun z => by
      have := congrFun (hzero (hyx _) z.1.state rfl) z
      rw [map_sub, map_sub, Pi.sub_apply, hd hy, hγs, Pi.smul_apply, hu hx, smul_eq_mul,
        Pi.zero_apply] at this
      simp only [smul_vecMul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination l * this + (-γ * (Θ x ᵥ* pointMatrix K a b) z) * hl
  obtain ⟨p, q, hp, hq⟩ := exact_doubled_of_free D.isPlanar hfree hγ (Θ x) (l • Θ y) h₁ h₂
  -- lifting a chain to a sequence
  have lift : ∀ f : ReducedState D a → K, ∃ a' : ℤ → σ → MvPolynomial {l // l ≠ c} K,
      (∀ n, a' n ∈ decStep H d n) ∧ Θ a' = f := fun f => by
    choose α hα hαf using fun s => hsurj s (fun z => if z.1.state = s then f z else 0) fun z hz => by
      by_contra hzs
      exact hz (if_neg hzs)
    let a' : ℤ → σ → MvPolynomial {l // l ≠ c} K := fun n y =>
      if stateHeight (M.vertex y) = n then α (M.vertex y) ⟨y, rfl⟩ else 0
    have hpart : ∀ s, part s (a' (stateHeight s)) = α s := fun s => funext fun ⟨y, hy⟩ => by
      subst hy
      exact if_pos rfl
    have hin : ∀ n, a' n ∈ H n := fun n => (hH _ _).2 fun y hy => if_neg hy.ne
    refine ⟨a', fun n => ⟨hin n, (hH _ _).2 fun y hy => ?_⟩, funext fun z => ?_⟩
    · rcases (show stateHeight (M.vertex y) ≤ n by omega).lt_or_eq with h | h
      · exact (hH _ _).1 (vecMul_map_mem M φ hH (hin n)) y h
      · have e₂ := congrFun (vecMul_map_comp_val_of_mem M φ hH (hin n) h.le) ⟨y, rfl⟩
        rw [← h] at e₂ ⊢
        refine e₂.trans ?_
        rw [show (fun x : {x // M.vertex x = M.vertex y} =>
          a' (stateHeight (M.vertex y)) x.1) = α (M.vertex y) from hpart _, hα]
        rfl
    · show Φ _ (part _ (a' _)) z = f z
      rw [hpart, hαf]
      exact if_pos rfl
  obtain ⟨A, hA, hAp⟩ := lift p
  obtain ⟨B, hB, hBq⟩ := lift (l • q)
  have hstep : ∀ {v : ℤ → σ → MvPolynomial {l // l ≠ c} K}, (∀ n, v n ∈ decStep H d n) → ∀ n,
      d (v (n - 1)) ∈ decStep H d n := fun {v} hv n => by
    simpa using apply_mem_decStep hsq (hv (n - 1))
  refine ⟨A, B, hA, hB, fun n => hmem (Submodule.sub_mem _ (hx n) (Submodule.add_mem _ (hstep hA n)
      (Submodule.smul_mem _ _ (hB n)))) fun s hs => funext fun z => ?_,
    fun n => hmem (Submodule.sub_mem _ (hy n) (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hA n))) (hstep hB n))) fun s hs =>
        funext fun z => ?_⟩
  · by_cases hz : z.1.state = s
    · subst hz hs
      have e₁ := congrFun hp z
      simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply]
      rw [hd hA, hu hB, hAp, hBq, smul_vecMul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hl,
        one_mul]
      exact sub_eq_zero.2 e₁
    · exact hsupp _ _ _ hz
  · by_cases hz : z.1.state = s
    · subst hz hs
      have e₂ := congrFun hq z
      simp only [map_sub, Pi.sub_apply]
      rw [hγs, Pi.smul_apply, hd hB, hu hA, hAp, hBq, smul_vecMul, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e₂
      show Θ y z - _ = 0
      linear_combination l * e₂ - (Θ y z) * hl
    · exact hsupp _ _ _ hz

end FloerLinks.Detection
