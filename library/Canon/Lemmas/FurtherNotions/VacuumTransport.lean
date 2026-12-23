/-
Parallel transport of vacua along curves of markings.
-/
import Canon.Lemmas.FurtherProofs.LaszloRoute.VacuumFrames

/-!
# Parallel transport of vacua

Along a path of curves whose vacua have local frames that the connection of Tsuchiya, Ueno and
Yamada moves by one number, all vacua are transported by linear isomorphisms: local parametrisations
of the vacua by one vector space are glued along the line of times.  The horizontal curves are the
multiples of the transported vacua.  The smooth paths of Teichmüller space have such frames.

## Main definitions

* `FurtherNotions.IsParallelAt`: the parametrisations.

## Main results

* `FurtherNotions.HasLocalTransport.exists_isParallelAt`: the parametrisations are glued.
* `FurtherNotions.isWZWHorizontal_iff_exists_smul`: the horizontal curves.
* `FurtherNotions.exists_parallelTransport`: the transport along the smooth paths of Teichmüller space.
* `FurtherNotions.exists_parallelTransport_mirrorMarking`: the same for the conjugate curves.
-/

noncomputable section

open BordismB CFT FarTopology.ConformalBlocks FlatConnection Filter LaszloRoute QuantumRep.SUn Set
open scoped ContDiff MatrixGroups Topology

namespace FurtherNotions

variable {g N : ℕ} {hN : 2 ≤ N} {K : ℕ} {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
  {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {P Q R : ℝ → W →ₗ[ℂ] Module.Dual ℂ (vacuumModule hN K)} {t : ℝ}

/-- At the time `t` the map `P t` identifies the space `W` with the vacua, and the connection of
Tsuchiya, Ueno and Yamada moves all the values of `P` by one number. -/
structure IsParallelAt (hN : 2 ≤ N) (K : ℕ) (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ))
    (P : ℝ → W →ₗ[ℂ] Module.Dual ℂ (vacuumModule hN K)) (t : ℝ) : Prop where
  injective : Function.Injective (P t)
  range_eq : LinearMap.range (P t) = vacuaFibre hN K (c t)
  exists_lift : ∃ (v : ℂ → ℂ) (ℓ : LaurentSeries ℂ), IsVectorFieldLift c t v ∧
    ℓ.IsExpansionAtZero fun s => v (Complex.I + s)
  hasDerivAt : ∀ (v : ℂ → ℂ) (ℓ : LaurentSeries ℂ), IsVectorFieldLift c t v →
    ℓ.IsExpansionAtZero (fun s => v (Complex.I + s)) → ∃ a : ℂ, ∀ w u,
      HasDerivAt (fun τ => P τ w u) (P t w (vectorFieldOperator hN K ℓ u) + a * P t w u) t

/-- The values are horizontal curves. -/
theorem IsParallelAt.isHorizontalAt (h : IsParallelAt hN K c P t) {w : W} (hw : w ≠ 0) :
    IsHorizontalAt hN K c (fun τ => P τ w) t :=
  ⟨⟨h.range_eq ▸ ⟨w, rfl⟩, fun h0 => hw (h.injective (h0.trans (map_zero _).symm))⟩, h.exists_lift,
    fun v ℓ hv hℓ => (h.hasDerivAt v ℓ hv hℓ).imp fun _ ha => ha w⟩

/-- The values have derivatives. -/
theorem IsParallelAt.differentiableAt (h : IsParallelAt hN K c P t) (w : W)
    (u : vacuumModule hN K) : DifferentiableAt ℝ (fun τ => P τ w u) t := by
  obtain ⟨v, ℓ, hv, hℓ⟩ := h.exists_lift
  obtain ⟨a, ha⟩ := h.hasDerivAt v ℓ hv hℓ
  exact (ha w u).differentiableAt

/-- The condition depends on the parametrisations near the time. -/
theorem IsParallelAt.congr (h : IsParallelAt hN K c P t) (hPQ : Q =ᶠ[𝓝 t] P) :
    IsParallelAt hN K c Q t := by
  have h0 := hPQ.self_of_nhds
  refine ⟨h0 ▸ h.injective, h0 ▸ h.range_eq, h.exists_lift, fun v ℓ hv hℓ => ?_⟩
  obtain ⟨a, ha⟩ := h.hasDerivAt v ℓ hv hℓ
  refine ⟨a, fun w u => h0 ▸ (ha w u).congr_of_eventuallyEq (hPQ.mono fun τ hτ => ?_)⟩
  simp only [hτ]

/-- Another parametrising space, and multiples by differentiable numbers. -/
theorem IsParallelAt.smul_comp (h : IsParallelAt hN K c P t) (E : W' ≃ₗ[ℂ] W) {b : ℝ → ℂ}
    (hb : DifferentiableAt ℝ b t) (hb₀ : b t ≠ 0) :
    IsParallelAt hN K c (fun τ => b τ • P τ ∘ₗ E.toLinearMap) t := by
  refine ⟨fun x y hxy => E.injective (h.injective (smul_right_injective _ hb₀ hxy)), ?_,
    h.exists_lift, fun v ℓ hv hℓ => ?_⟩
  · rw [LinearMap.range_smul _ _ hb₀, LinearMap.range_comp_of_range_eq_top _ E.range, h.range_eq]
  · obtain ⟨a, ha⟩ := h.hasDerivAt v ℓ hv hℓ
    refine ⟨a + deriv b t / b t, fun w u => (hb.hasDerivAt.mul (ha (E w) u)).congr_deriv ?_⟩
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, smul_eq_mul]
    field_simp
    ring

/-- Parametrisations that follow `P` before the time `t` and `Q` after it, when the two have the
same values and the same derivatives there. -/
theorem IsParallelAt.glue (h : IsParallelAt hN K c P t) (h' : IsParallelAt hN K c Q t)
    (heq : P t = Q t) (hd : ∀ w u, deriv (fun τ => P τ w u) t = deriv (fun τ => Q τ w u) t)
    (hle : R =ᶠ[𝓝[≤] t] P) (hge : R =ᶠ[𝓝[≥] t] Q) : IsParallelAt hN K c R t := by
  have h₀ : R t = P t := hle.eq_of_nhdsWithin self_mem_Iic
  refine ⟨h₀ ▸ h.injective, h₀ ▸ h.range_eq, h.exists_lift, fun v ℓ hv hℓ => ?_⟩
  obtain ⟨a, ha⟩ := h.hasDerivAt v ℓ hv hℓ
  refine ⟨a, fun w u => ?_⟩
  rw [h₀, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := t)]
  refine HasDerivWithinAt.union ((ha w u).hasDerivWithinAt.congr_of_eventuallyEq
    (hle.mono fun τ hτ => by simp only [hτ]) (by rw [h₀])) ?_
  have h₁ := (h'.differentiableAt w u).hasDerivAt
  rw [← hd, (ha w u).deriv] at h₁
  exact h₁.hasDerivWithinAt.congr_of_eventuallyEq (hge.mono fun τ hτ => by simp only [hτ])
    (by rw [h₀, heq])

/-- Parametrisations on two intervals are joined. -/
theorem IsParallelAt.exists_join {y : ℝ} {Q : ℝ → W' →ₗ[ℂ] Module.Dual ℂ (vacuumModule hN K)}
    (h : IsParallelAt hN K c P y) (h' : IsParallelAt hN K c Q y) :
    ∃ R : ℝ → W →ₗ[ℂ] Module.Dual ℂ (vacuumModule hN K), (∀ t ≤ y, R t = P t) ∧
      IsParallelAt hN K c R y ∧ ∀ t > y, IsParallelAt hN K c Q t → IsParallelAt hN K c R t := by
  let E : W ≃ₗ[ℂ] W' := LinearEquiv.ofInjective (P y) h.injective ≪≫ₗ
    LinearEquiv.ofEq _ _ (h.range_eq.trans h'.range_eq.symm) ≪≫ₗ
      (LinearEquiv.ofInjective (Q y) h'.injective).symm
  have hE (w : W) : Q y (E w) = P y w :=
    congrArg Subtype.val ((LinearEquiv.ofInjective (Q y) h'.injective).apply_symm_apply _)
  obtain ⟨v, ℓ, hv, hℓ⟩ := h.exists_lift
  obtain ⟨a, ha⟩ := h.hasDerivAt v ℓ hv hℓ
  obtain ⟨a', ha'⟩ := h'.hasDerivAt v ℓ hv hℓ
  let b (τ : ℝ) : ℂ := Complex.exp ((a - a') * (τ - y))
  have hb (t : ℝ) : HasDerivAt b (b t * (a - a')) t := by
    have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    simpa using ((h1.sub_const (y : ℂ)).const_mul (a - a')).cexp
  have hb₀ : b y = 1 := by simp [b]
  have h₁ := h'.smul_comp E (hb y).differentiableAt (Complex.exp_ne_zero _)
  refine ⟨fun τ => if τ ≤ y then P τ else b τ • Q τ ∘ₗ E.toLinearMap, fun t ht => if_pos ht,
    h.glue h₁ (LinearMap.ext fun w => ?_) (fun w u => ?_) ?_ ?_, fun t ht h₂ => ?_⟩
  · simp [hb₀, hE]
  · rw [(ha w u).deriv]
    refine (((hb y).mul (ha' (E w) u)).deriv.trans ?_).symm
    rw [hb₀, hE]
    ring
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact if_pos (mem_Iic.1 hτ)
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    rcases eq_or_lt_of_le (mem_Ici.1 hτ) with rfl | hτ
    · simp only [le_refl, if_true]
      exact LinearMap.ext fun w => by simp [hb₀, hE]
    · exact if_neg hτ.not_ge
  · refine (h₂.smul_comp E (hb t).differentiableAt (Complex.exp_ne_zero _)).congr ?_
    filter_upwards [eventually_gt_nhds ht] with τ hτ
    exact if_neg hτ.not_ge

/-- The parametrisations near each time. -/
def HasLocalTransport (hN : 2 ≤ N) (K : ℕ) (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) : Prop :=
  ∀ t₀, ∃ (U : Set ℝ) (d : ℕ) (P : ℝ → (Fin d → ℂ) →ₗ[ℂ] Module.Dual ℂ (vacuumModule hN K)),
    IsOpen U ∧ t₀ ∈ U ∧ ∀ t ∈ U, IsParallelAt hN K c P t

/-- Parametrisations over an interval have continuations. -/
theorem HasLocalTransport.exists_continuation (hc : HasLocalTransport hN K c) {x y z : ℝ}
    (hxy : x ≤ y) (hyz : y ≤ z) (hP : ∀ t ∈ Icc x y, IsParallelAt hN K c P t) :
    ∃ R : ℝ → W →ₗ[ℂ] Module.Dual ℂ (vacuumModule hN K), (∀ t ≤ y, R t = P t) ∧
      ∀ t ∈ Icc x z, IsParallelAt hN K c R t := by
  choose U d F hU ht₀ hF using hc
  obtain ⟨s, hs₀, hs, ⟨m, hm⟩, hsU⟩ := exists_monotone_Icc_subset_open_cover_Icc hyz
    (c := fun t₀ => Subtype.val ⁻¹' U t₀) (fun t₀ => (hU t₀).preimage continuous_subtype_val)
    fun t _ => mem_iUnion.2 ⟨t, ht₀ t⟩
  have key (n : ℕ) : ∃ R : ℝ → W →ₗ[ℂ] Module.Dual ℂ (vacuumModule hN K), (∀ t ≤ y, R t = P t) ∧
      ∀ t ∈ Icc x (s n), IsParallelAt hN K c R t := by
    induction n with
    | zero => exact ⟨P, fun _ _ => rfl, by simpa [hs₀] using hP⟩
    | succ n ih =>
      obtain ⟨R, h₁, h₁'⟩ := ih
      obtain ⟨i, hi⟩ := hsU n
      have hn : y ≤ s n := (s n).2.1
      have hmem : ∀ t ∈ Icc (s n : ℝ) (s (n + 1)), t ∈ U i := fun t ht =>
        hi (a := ⟨t, (s n).2.1.trans ht.1, ht.2.trans (s (n + 1)).2.2⟩) ht
      obtain ⟨R', h₂, h₃, h₄⟩ := (h₁' (s n) ⟨hxy.trans hn, le_rfl⟩).exists_join
        (hF i _ (hmem _ ⟨le_rfl, hs n.le_succ⟩))
      refine ⟨R', fun t ht => (h₂ t (ht.trans hn)).trans (h₁ t ht), fun t ht => ?_⟩
      rcases lt_trichotomy t (s n) with hty | rfl | hty
      · refine (h₁' t ⟨ht.1, hty.le⟩).congr ?_
        filter_upwards [eventually_lt_nhds hty] with τ hτ
        exact h₂ τ hτ.le
      · exact h₃
      · exact h₄ t hty (hF i t (hmem t ⟨hty.le, ht.2⟩))
  simpa [hm m le_rfl] using key m

/-- There are parametrisations from every time onwards. -/
theorem HasLocalTransport.exists_onwards (hc : HasLocalTransport hN K c) (x : ℝ) :
    ∃ (d : ℕ) (P : ℝ → (Fin d → ℂ) →ₗ[ℂ] Module.Dual ℂ (vacuumModule hN K)),
      ∀ t, x ≤ t → IsParallelAt hN K c P t := by
  obtain ⟨U, d, P₀, -, hx, hU⟩ := hc x
  let B (n : ℕ) := {P : ℝ → (Fin d → ℂ) →ₗ[ℂ] Module.Dual ℂ (vacuumModule hN K) //
    ∀ t ∈ Icc x (x + n), IsParallelAt hN K c P t}
  have hstep (n : ℕ) (P : B n) : ∃ P' : B (n + 1), ∀ t ≤ x + n, P'.1 t = P.1 t := by
    obtain ⟨R, h₁, h₂⟩ := hc.exists_continuation (z := x + (n + 1 : ℕ)) (by simp)
      (by push_cast; linarith) P.2
    exact ⟨⟨R, h₂⟩, h₁⟩
  choose f hf using hstep
  let P : ∀ n, B n := Nat.rec ⟨P₀, fun t ht => by
    obtain rfl : t = x := le_antisymm (by simpa using ht.2) ht.1
    exact hU t hx⟩ f
  have hP : ∀ n m : ℕ, n ≤ m → ∀ t ≤ x + n, (P m).1 t = (P n).1 t := fun n m hnm t ht => by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [← ih]
      exact hf m (P m) t (ht.trans (by gcongr))
  refine ⟨d, fun t => (P ⌈t - x⌉₊).1 t, fun t ht => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (t - x)
  refine ((P n).2 t ⟨ht, by linarith⟩).congr ?_
  filter_upwards [eventually_lt_nhds (show t < x + n by linarith)] with τ hτ
  exact (hP _ _ (Nat.ceil_le.2 (by linarith)) τ (by linarith [Nat.le_ceil (τ - x)])).symm

/-- The operator of the opposite vector field. -/
theorem vectorFieldOperator_neg (ℓ : LaurentSeries ℂ) :
    vectorFieldOperator hN K (-ℓ) = -vectorFieldOperator hN K ℓ := by
  simp only [vectorFieldOperator, mul_neg (HahnSeries.single (-1) (1 : ℂ)), map_neg]

/-- A path run backwards is moved by the opposite vector field. -/
theorem isVectorFieldLift_comp_neg {v : ℂ → ℂ} (h : IsVectorFieldLift c (-t) v) :
    IsVectorFieldLift (fun τ => c (-τ)) t fun z => -v z := by
  refine ⟨h.1.neg, fun x z hz => ((h.2 x z hz).scomp t (hasDerivAt_neg t)).congr_deriv ?_⟩
  simp
  ring

/-- The expansion of the opposite function. -/
theorem isExpansionAtZero_neg {f : ℂ → ℂ} {ℓ : LaurentSeries ℂ} (h : ℓ.IsExpansionAtZero f) :
    (-ℓ).IsExpansionAtZero fun s => -f s :=
  h.mono fun s hs => by simpa using hs.neg

/-- **A parallel parametrisation run backwards is parallel.** -/
theorem IsParallelAt.comp_neg (h : IsParallelAt hN K c P (-t)) :
    IsParallelAt hN K (fun τ => c (-τ)) (fun τ => P (-τ)) t := by
  refine ⟨h.injective, h.range_eq, ?_, fun v ℓ hv hℓ => ?_⟩
  · obtain ⟨v, ℓ, hv, hℓ⟩ := h.exists_lift
    exact ⟨_, _, isVectorFieldLift_comp_neg hv, isExpansionAtZero_neg hℓ⟩
  · rw [← neg_neg t] at hv
    have h₁ := isVectorFieldLift_comp_neg hv
    simp only [neg_neg] at h₁
    obtain ⟨a, ha⟩ := h.hasDerivAt _ _ h₁ (isExpansionAtZero_neg hℓ)
    refine ⟨-a, fun w u => ((ha w u).scomp t (hasDerivAt_neg t)).congr_deriv ?_⟩
    simp [vectorFieldOperator_neg]

/-- **Parallel transport**: parametrisations near each time are glued along the whole path. -/
theorem HasLocalTransport.exists_isParallelAt (hc : HasLocalTransport hN K c) (x : ℝ) :
    ∃ P : ℝ → vacuaFibre hN K (c x) →ₗ[ℂ] Module.Dual ℂ (vacuumModule hN K),
      P x = (vacuaFibre hN K (c x)).subtype ∧ ∀ t, IsParallelAt hN K c P t := by
  have hc' : HasLocalTransport hN K fun τ => c (-τ) := fun t₀ => by
    obtain ⟨U, d, P, hU, ht, h⟩ := hc (-t₀)
    exact ⟨Neg.neg ⁻¹' U, d, fun τ => P (-τ), hU.preimage continuous_neg, ht,
      fun t ht => (h _ ht).comp_neg⟩
  obtain ⟨d, Q, hQ⟩ := hc.exists_onwards x
  obtain ⟨d', Q', hQ'⟩ := hc'.exists_onwards (-x)
  have hQ₁ : ∀ t ≤ x, IsParallelAt hN K c (fun τ => Q' (-τ)) t := fun t ht => by
    simpa using (hQ' (-t) (by linarith)).comp_neg
  obtain ⟨R, h₁, h₂, h₃⟩ := (hQ₁ x le_rfl).exists_join (hQ x le_rfl)
  have hR (t : ℝ) : IsParallelAt hN K c R t := by
    rcases lt_trichotomy t x with ht | rfl | ht
    · refine (hQ₁ t ht.le).congr ?_
      filter_upwards [eventually_lt_nhds ht] with τ hτ
      exact h₁ τ hτ.le
    · exact h₂
    · exact h₃ t ht (hQ t ht.le)
  let E := LinearEquiv.ofInjective (R x) h₂.injective ≪≫ₗ LinearEquiv.ofEq _ _ h₂.range_eq
  refine ⟨fun τ => (1 : ℂ) • R τ ∘ₗ E.symm.toLinearMap, LinearMap.ext fun φ => ?_,
    fun t => (hR t).smul_comp E.symm (b := fun _ => 1) (by fun_prop) one_ne_zero⟩
  exact (one_smul ℂ _).trans (congrArg Subtype.val (E.apply_symm_apply φ))

/-- **The horizontal curves** are the multiples of the transported vacua. -/
theorem isWZWHorizontal_iff_exists_smul
    (hF : ∀ t₀, ∃ (d : ℕ) (F : Fin d → ℝ → Module.Dual ℂ (vacuumModule hN K)),
      ∀ᶠ t in 𝓝 t₀, IsFrameAt hN K c F t) (hP : ∀ t, IsParallelAt hN K c P t)
    {Φ : ℝ → Module.Dual ℂ (vacuumModule hN K)} :
    IsWZWHorizontal hN K c Φ ↔ ∃ (w : W) (b : ℝ → ℂ), w ≠ 0 ∧ Differentiable ℝ b ∧
      (∀ t, b t ≠ 0) ∧ ∀ t, Φ t = b t • P t w := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ : Φ 0 ∈ LinearMap.range (P 0) := (hP 0).range_eq ▸ (h.1 0).1
    have hw₀ : w ≠ 0 := fun h₀ => (h.1 0).2 (by rw [← hw, h₀, map_zero])
    have h' : IsWZWHorizontal hN K c fun t => P t w :=
      isWZWHorizontal_iff.2 fun t => (hP t).isHorizontalAt hw₀
    choose b hb hΦ using exists_eq_smul hF h h' (t₀ := 0) ⟨1, by rw [hw, one_smul]⟩
    refine ⟨w, b, hw₀, fun t => ?_, hb, hΦ⟩
    obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 (h'.1 t).2
    have h₁ := ((hP t).differentiableAt w u)
    refine (((isWZWHorizontal_iff.1 h t).differentiableAt u).fun_div h₁ hu).congr_of_eventuallyEq ?_
    filter_upwards [h₁.continuousAt.eventually_ne hu] with τ hτ
    rw [hΦ τ, LinearMap.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hτ]
  · rintro ⟨w, b, hw, hb, hb₀, h⟩
    rw [funext h]
    exact isWZWHorizontal_iff.2 fun t => ((hP t).isHorizontalAt hw).smul (hb t) (hb₀ t)

section Frames

variable {d : ℕ} {U : Set ℝ} {F : Fin d → ℝ → Module.Dual ℂ (vacuumModule hN K)}

/-- A frame is a parametrisation. -/
theorem isParallelAt_of_isVacuumFrame (hF : IsVacuumFrame hN K U c F) (ht : t ∈ U) :
    IsParallelAt hN K c (fun τ => Fintype.linearCombination ℂ fun i => F i τ) t := by
  refine ⟨hF.linearIndependent t ht |>.fintypeLinearCombination_injective, ?_,
    hF.exists_isVectorFieldLift ht, fun v ℓ hv hℓ => ?_⟩
  · rw [Fintype.range_linearCombination, hF.span_eq t ht]
  · obtain ⟨a, ha⟩ := hF.hasDerivAt id contDiff_id t ht v ℓ hv hℓ
    refine ⟨a, fun y u => ?_⟩
    have h1 := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (ha i u).const_mul (y i)
    simpa only [Fintype.linearCombination_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, mul_add, id, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm a] using h1

end Frames

/-- **The vacua of a moving point of Teichmüller space have smooth frames** which their connection
moves by one number. -/
theorem exists_isVacuumFrame {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] (hg : 2 ≤ g) (hN : 2 ≤ N) (K : ℕ)
    {c : T → SurfaceGroupExtension g →* SL(2, ℝ)} {t₀ : T}
    (hc : ∀ᶠ t in 𝓝 t₀, IsTeichmullerPoint (c t))
    (hcs : ∀ᶠ t in 𝓝 t₀, ∀ x i j, ContDiffAt ℝ ∞ (fun s => (markedGenerator (c s) x).1 i j) t) :
    ∃ (U : Set T) (d : ℕ) (F : Fin d → T → Module.Dual ℂ (vacuumModule hN K)), t₀ ∈ U ∧
      IsVacuumFrame hN K U c F := by
  obtain ⟨U, w, hw, hU⟩ := exists_isHalfPlaneFamily hg hc hcs
  obtain ⟨S, P, hP⟩ := exists_smoothUniformisation_range hg (hU t₀ hw.mem)
  obtain ⟨L, hL⟩ := CurveGlueing.exists_isCupLagrangian S
  let M : MarkedSurface := ⟨S, ∅, fun p => (Finset.notMem_empty _ p.2).elim, L, hL⟩
  have : IsEmpty M.points := ⟨fun p => Finset.notMem_empty _ p.2⟩
  obtain ⟨U', v, V, σ, C, hU', hC, hCs⟩ := hw.exists_isCurveFamily (M := M) hP
  obtain ⟨U'', d, F, ht₀, -, hF⟩ := hC.exists_isVacuumFrame hCs (fun t ht => (hU t (hU' ht)).1) hN K
  exact ⟨U'', d, F, ht₀, hF⟩

/-- **Parallel transport of the vacua** along a path of curves whose vacua have local frames: the
horizontal curves are the multiples of the transported vacua. -/
theorem exists_parallelTransport_of_isVacuumFrame
    (hF : ∀ t₀, ∃ (U : Set ℝ) (d : ℕ) (F : Fin d → ℝ → Module.Dual ℂ (vacuumModule hN K)),
      t₀ ∈ U ∧ IsVacuumFrame hN K U c F) (x : ℝ) :
    ∃ P : ∀ t, vacua hN K (c x) ≃ₗ[ℂ] vacua hN K (c t), P x = LinearEquiv.refl ℂ _ ∧
      ∀ Φ : ℝ → Module.Dual ℂ (vacuumModule hN K), IsWZWHorizontal hN K c Φ ↔
        ∃ (φ : vacua hN K (c x)) (b : ℝ → ℂ), φ ≠ 0 ∧ Differentiable ℝ b ∧ (∀ t, b t ≠ 0) ∧
          ∀ t, Φ t = b t • vacuaForm hN K (c t) (P t φ) := by
  have hl : HasLocalTransport hN K c := fun t₀ => by
    obtain ⟨U, d, F, ht₀, hF⟩ := hF t₀
    exact ⟨U, d, _, hF.isOpen, ht₀, fun t ht => isParallelAt_of_isVacuumFrame hF ht⟩
  obtain ⟨P, hP₀, hP⟩ := hl.exists_isParallelAt x
  refine ⟨fun t => LinearEquiv.ofInjective (P t) (hP t).injective ≪≫ₗ
    LinearEquiv.ofEq _ _ (hP t).range_eq, LinearEquiv.ext fun φ => Subtype.ext ?_, fun Φ => ?_⟩
  · exact DFunLike.congr_fun hP₀ φ
  · refine isWZWHorizontal_iff_exists_smul (fun t₀ => ?_) hP
    obtain ⟨U, d, F, ht₀, hF⟩ := hF t₀
    exact ⟨d, F, mem_of_superset (hF.isOpen.mem_nhds ht₀) fun t ht => hF.isFrameAt ht⟩

/-- **Parallel transport of the vacua** along a smooth curve in Teichmüller space: the horizontal
curves are the multiples of the transported vacua. -/
theorem exists_parallelTransport (hg : 2 ≤ g) (hN : 2 ≤ N) (K : ℕ)
    (hc : IsSmoothMarkingCurve c) (x : ℝ) :
    ∃ P : ∀ t, vacua hN K (c x) ≃ₗ[ℂ] vacua hN K (c t), P x = LinearEquiv.refl ℂ _ ∧
      ∀ Φ : ℝ → Module.Dual ℂ (vacuumModule hN K), IsWZWHorizontal hN K c Φ ↔
        ∃ (φ : vacua hN K (c x)) (b : ℝ → ℂ), φ ≠ 0 ∧ Differentiable ℝ b ∧ (∀ t, b t ≠ 0) ∧
          ∀ t, Φ t = b t • vacuaForm hN K (c t) (P t φ) :=
  exists_parallelTransport_of_isVacuumFrame (fun _ => exists_isVacuumFrame hg hN K
    (.of_forall hc.1) (.of_forall fun _ x i j => (hc.2 x i j).contDiffAt)) x

/-- Parallel transport of the vacua of the conjugate curves along a smooth curve in Teichmüller
space. -/
theorem exists_parallelTransport_mirrorMarking (hg : 2 ≤ g) (hN : 2 ≤ N) (K : ℕ)
    (hc : IsSmoothMarkingCurve c) (x : ℝ) :
    ∃ P : ∀ t, vacua hN K (mirrorMarking (c x)) ≃ₗ[ℂ] vacua hN K (mirrorMarking (c t)),
      P x = LinearEquiv.refl ℂ _ ∧ ∀ Φ : ℝ → Module.Dual ℂ (vacuumModule hN K),
        IsWZWHorizontal hN K (fun t => mirrorMarking (c t)) Φ ↔
        ∃ (φ : vacua hN K (mirrorMarking (c x))) (b : ℝ → ℂ), φ ≠ 0 ∧ Differentiable ℝ b ∧
          (∀ t, b t ≠ 0) ∧ ∀ t, Φ t = b t • vacuaForm hN K (mirrorMarking (c t)) (P t φ) :=
  exists_parallelTransport_of_isVacuumFrame (fun _ => LaszloRoute.exists_isVacuumFrame hg hN K
    (.of_forall hc.1) (.of_forall fun _ x i j => (hc.2 x i j).contDiffAt)) x

end FurtherNotions
