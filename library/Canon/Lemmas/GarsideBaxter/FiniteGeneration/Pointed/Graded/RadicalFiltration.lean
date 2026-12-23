/-
The radical filtration of the dual of a pointed bialgebra.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Radical.Square
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Graded.AdaptedBasis
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Graded.Bialgebra

/-!
# The radical filtration of the dual of a pointed bialgebra

For a maximal skew primitive family over all group-like elements of a pointed bialgebra `H`, the
dual bialgebra is filtered by the powers of the forms vanishing on the group, and the forms dual
to the group and to its translates of the members span it modulo the second step.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.radicalFiltration`: the filtration.
* `GarsideBaxter.FiniteGeneration.Pointed.SkewFamily.frame`: the group and its translates.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.SkewFamily.IsMaximal.exists_filteredBasis`: a filtered
  basis of the dual for the filtration.
-/

noncomputable section

open TensorProduct Coalgebra Hopf

namespace GarsideBaxter.FiniteGeneration.Pointed

section filtration

variable (k C : Type*) [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- The powers of the radical, from the whole algebra in degree zero. -/
def radicalFiltration : ℕ → Submodule k (Dual k C)
  | 0 => ⊤
  | n + 1 => vanishing k C ^ (n + 1)

variable {k C}

/-- The first step of the radical filtration. -/
theorem radicalFiltration_one : radicalFiltration k C 1 = vanishing k C := by
  rw [radicalFiltration, Submodule.pow_one]

/-- The forms vanishing on the group absorb products on the left. -/
theorem mul_vanishing_le (S : Submodule k (Dual k C)) : S * vanishing k C ≤ vanishing k C :=
  Submodule.mul_le.2 fun _ _ _ hb => mul_mem_vanishing_left hb _

/-- The forms vanishing on the group absorb products on the right. -/
theorem vanishing_mul_le (S : Submodule k (Dual k C)) : vanishing k C * S ≤ vanishing k C :=
  Submodule.mul_le.2 fun _ ha _ _ => mul_mem_vanishing_right ha _

/-- The radical filtration is multiplicative. -/
theorem radicalFiltration_mul_le (m n : ℕ) :
    radicalFiltration k C m * radicalFiltration k C n ≤ radicalFiltration k C (m + n) := by
  have hl : ∀ S : Submodule k (Dual k C), ∀ n,
      S * vanishing k C ^ (n + 1) ≤ vanishing k C ^ (n + 1) := fun S n => by
    rw [pow_succ' (vanishing k C), ← mul_assoc]
    exact mul_le_mul' (mul_vanishing_le S) le_rfl
  have hr : ∀ S : Submodule k (Dual k C), ∀ n,
      vanishing k C ^ (n + 1) * S ≤ vanishing k C ^ (n + 1) := fun S n => by
    rw [pow_succ (vanishing k C), mul_assoc]
    exact mul_le_mul' le_rfl (vanishing_mul_le S)
  match m, n with
  | 0, 0 => exact le_top
  | 0, n + 1 => rw [Nat.zero_add]; exact hl _ n
  | m + 1, 0 => exact hr _ m
  | m + 1, n + 1 => exact le_of_eq (pow_add (vanishing k C) (m + 1) (n + 1)).symm

/-- The radical filtration decreases. -/
theorem radicalFiltration_antitone : Antitone (radicalFiltration k C) :=
  antitone_nat_of_succ_le fun n => by
    cases n with
    | zero => exact le_top
    | succ n =>
      change vanishing k C ^ (n + 1 + 1) ≤ vanishing k C ^ (n + 1)
      rw [pow_succ' (vanishing k C) (n + 1)]
      calc vanishing k C * vanishing k C ^ (n + 1)
          ≤ radicalFiltration k C 0 * radicalFiltration k C (n + 1) :=
            mul_le_mul' le_top le_rfl
        _ ≤ _ := (radicalFiltration_mul_le 0 (n + 1)).trans (by rw [Nat.zero_add]; rfl)

end filtration

variable {k H Γ ι : Type*} [Field k] [Ring H] [Bialgebra k H] [CommGroup Γ]
  (F : SkewFamily k H Γ ι)

/-- The group and its translates of the members. -/
def SkewFamily.frame : Γ ⊕ Γ × ι → H :=
  Sum.elim F.group fun p => F.group p.1 * F.x p.2

/-- Forms dual to the frame. -/
theorem SkewFamily.exists_dual_frame : ∃ d : Γ ⊕ Γ × ι → Dual k H,
    (∀ s, d s (F.frame s) = 1) ∧ ∀ s t, t ≠ s → d s (F.frame t) = 0 := by
  have hli : LinearIndependent k F.frame := F.linearIndependent
  have hex : ∀ s, ∃ φ : Dual k H, φ (F.frame s) = 1 ∧ ∀ t, t ≠ s → φ (F.frame t) = 0 := fun s => by
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (Finsupp.lapply s ∘ₗ hli.repr)
    have key : ∀ t, φ (F.frame t) = Finsupp.single t (1 : k) s := fun t => by
      have h := LinearMap.congr_fun hφ ⟨F.frame t, Submodule.subset_span ⟨t, rfl⟩⟩
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        hli.repr_eq_single t ⟨F.frame t, _⟩ rfl] at h
      simpa using h
    exact ⟨(Hopf.Dual.linearEquiv k H).symm φ, (key s).trans (Finsupp.single_eq_same ..),
      fun t ht => (key t).trans (Finsupp.single_eq_of_ne' ht)⟩
  choose d hd hd' using hex
  exact ⟨d, hd, hd'⟩

/-- The value of a product of two forms at a translate of a member. -/
theorem SkewFamily.mul_apply_group_mul_x (φ ψ : Dual k H) (a : Γ) (i : ι) :
    (φ * ψ) (F.group a * F.x i) =
      φ (F.group a * F.x i) * ψ (F.group a) + φ (F.group (a * F.g i)) * ψ (F.group a * F.x i) := by
  rw [Hopf.Dual.mul_apply_eq_dualDistrib, comul_group_mul F.isGroupLikeElem (F.comul_x i),
    map_add, Hopf.Dual.dualDistrib_tmul, Hopf.Dual.dualDistrib_tmul]

/-- The second step vanishes on the frame. -/
theorem SkewFamily.apply_frame_eq_zero {φ : Dual k H} (hφ : φ ∈ radicalFiltration k H 2)
    (s : Γ ⊕ Γ × ι) : φ (F.frame s) = 0 := by
  have hφ' : φ ∈ vanishing k H ^ 2 := hφ
  rw [pow_two] at hφ'
  induction hφ' using Submodule.mul_induction_on' with
  | mem_mul_mem a ha b hb =>
    rcases s with c | ⟨c, i⟩
    · exact mul_mem_vanishing_right ha b _ (F.isGroupLikeElem c)
    · change (a * b) (F.group c * F.x i) = 0
      rw [F.mul_apply_group_mul_x, hb _ (F.isGroupLikeElem c), ha _ (F.isGroupLikeElem _)]
      ring
  | add a ha b hb h h' =>
    rw [Hopf.Dual.add_apply, h (by rw [radicalFiltration, pow_two]; exact ha),
      h' (by rw [radicalFiltration, pow_two]; exact hb), add_zero]

variable [FiniteDimensional k H] [Fintype Γ] [Fintype ι] {F}
  {d : Γ ⊕ Γ × ι → Dual k H}

/-- Modulo the second step a form is the combination of the dual forms with its values on the
frame. -/
theorem SkewFamily.IsMaximal.sub_sum_mem (hF : F.IsMaximal)
    (hG : ∀ g, IsGroupLikeElem k g → g ∈ Set.range F.group) (hd : ∀ s, d s (F.frame s) = 1)
    (hd' : ∀ s t, t ≠ s → d s (F.frame t) = 0) (φ : Dual k H) :
    φ - ∑ s, φ (F.frame s) • d s ∈ radicalFiltration k H 2 := by
  classical
  have hzero : ∀ t, (φ - ∑ s, φ (F.frame s) • d s) (F.frame t) = 0 := fun t => by
    rw [← Hopf.Dual.linearEquiv_apply]
    simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, Hopf.Dual.linearEquiv_apply, smul_eq_mul]
    rw [Finset.sum_eq_single t (fun s _ hs => by rw [hd' s t (Ne.symm hs), mul_zero])
      (fun h => absurd (Finset.mem_univ t) h), hd, mul_one, sub_self]
  exact hF.mem_vanishing_sq hG (fun a => hzero (Sum.inl a)) fun a i => hzero (Sum.inr (a, i))

variable {σ : Type*} {B : WeightedBasis k (Dual k H) σ}

/-- A tensor is in the second step when it pairs to zero with pairs of frame vectors other than
two translates, and in the first when it pairs to zero with pairs of group-like elements. -/
theorem SkewFamily.IsMaximal.mem_above_tensor (hF : F.IsMaximal)
    (hG : ∀ g, IsGroupLikeElem k g → g ∈ Set.range F.group) (hd : ∀ s, d s (F.frame s) = 1)
    (hd' : ∀ s t, t ≠ s → d s (F.frame t) = 0)
    (hB : ∀ n, B.above n = radicalFiltration k H n) {t : Dual k H ⊗[k] Dual k H}
    (h0 : ∀ a b, Hopf.Dual.dualDistrib k H t (F.group a ⊗ₜ F.group b) = 0) :
    t ∈ (B.tensor B).above 1 ∧
      ((∀ a b i, Hopf.Dual.dualDistrib k H t (F.group a ⊗ₜ (F.group b * F.x i)) = 0 ∧
          Hopf.Dual.dualDistrib k H t ((F.group b * F.x i) ⊗ₜ F.group a) = 0) →
        t ∈ (B.tensor B).above 2) := by
  classical
  have key : ∀ u : Dual k H ⊗[k] Dual k H, u - ∑ s, ∑ s',
      Hopf.Dual.dualDistrib k H u (F.frame s ⊗ₜ F.frame s') • (d s ⊗ₜ d s') ∈
        (B.tensor B).above 2 := by
    intro u
    induction u with
    | zero => simp
    | add u v hu hv =>
      convert add_mem hu hv using 1
      simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
      abel
    | tmul φ ψ =>
      have e : ∑ s, ∑ s', Hopf.Dual.dualDistrib k H (φ ⊗ₜ ψ) (F.frame s ⊗ₜ F.frame s') •
          (d s ⊗ₜ[k] d s') =
            (∑ s, φ (F.frame s) • d s) ⊗ₜ (∑ s', ψ (F.frame s') • d s') := by
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [TensorProduct.tmul_sum]
        exact Finset.sum_congr rfl fun s' _ => by
          rw [Hopf.Dual.dualDistrib_tmul, TensorProduct.smul_tmul_smul]
      rw [e, ← sub_add_sub_cancel _ ((∑ s, φ (F.frame s) • d s) ⊗ₜ[k] ψ), ← TensorProduct.sub_tmul,
        ← TensorProduct.tmul_sub]
      exact add_mem
        (WeightedBasis.tmul_mem_above (m := 2) (n := 0)
          (hB 2 ▸ hF.sub_sum_mem hG hd hd' φ) (B.above_zero ▸ Submodule.mem_top))
        (WeightedBasis.tmul_mem_above (m := 0) (n := 2) (B.above_zero ▸ Submodule.mem_top)
          (hB 2 ▸ hF.sub_sum_mem hG hd hd' ψ))
  have hone : ∀ p : Γ × ι, d (Sum.inr p) ∈ B.above 1 := fun p => by
    rw [hB, radicalFiltration_one]
    intro g hg
    obtain ⟨a, rfl⟩ := hG g hg
    exact hd' _ (Sum.inl a) Sum.inl_ne_inr
  have htop : ∀ φ : Dual k H, φ ∈ B.above 0 := fun φ => B.above_zero ▸ Submodule.mem_top
  have split : ∀ n, ∀ u v : Dual k H ⊗[k] Dual k H, u - v ∈ (B.tensor B).above n →
      v ∈ (B.tensor B).above n → u ∈ (B.tensor B).above n :=
    fun n u v hu hv => sub_add_cancel u v ▸ add_mem hu hv
  constructor
  · refine split _ _ _ ((B.tensor B).above_antitone one_le_two (key t))
      (Submodule.sum_mem _ fun s _ => Submodule.sum_mem _ fun s' _ => ?_)
    rcases s with a | p
    · rcases s' with b | p'
      · simp [frame, h0 a b]
      · exact Submodule.smul_mem _ _
          (WeightedBasis.tmul_mem_above (m := 0) (n := 1) (htop _) (hone p'))
    · exact Submodule.smul_mem _ _
        (WeightedBasis.tmul_mem_above (m := 1) (n := 0) (hone p) (htop _))
  · intro h1
    refine split _ _ _ (key t) (Submodule.sum_mem _ fun s _ => Submodule.sum_mem _ fun s' _ => ?_)
    rcases s with a | ⟨a, i⟩ <;> rcases s' with b | ⟨b, i'⟩
    · simp [frame, h0 a b]
    · simp [frame, (h1 a b i').1]
    · simp [frame, (h1 b a i).2]
    · exact Submodule.smul_mem _ _
        (WeightedBasis.tmul_mem_above (m := 1) (n := 1) (hone _) (hone _))

/-- **A filtered basis of the dual for the radical filtration.** -/
theorem SkewFamily.IsMaximal.exists_filteredBasis (hH : Coalgebra.IsPointed k H)
    (hF : F.IsMaximal) (hG : ∀ g, IsGroupLikeElem k g → g ∈ Set.range F.group) :
    ∃ (s : Set (Dual k H)) (D : FilteredBasis k (Dual k H) s),
      ∀ n, D.above n = radicalFiltration k H n := by
  obtain ⟨N, hN⟩ := exists_vanishing_pow_eq_bot hH
  have hN' : radicalFiltration k H (N + 1) = ⊥ := by
    change vanishing k H ^ (N + 1) = ⊥
    rw [pow_succ (vanishing k H), hN, Submodule.bot_mul]
  obtain ⟨s, B, hB⟩ :=
    exists_weightedBasis_above_eq (radicalFiltration k H) radicalFiltration_antitone rfl hN'
  obtain ⟨d, hd, hd'⟩ := F.exists_dual_frame
  refine ⟨s, { B with mul_mem := fun i j => ?_, comul_mem := fun i => ?_, counit_eq_zero := ?_ },
    hB⟩
  · rw [hB]
    exact radicalFiltration_mul_le _ _ (Submodule.mul_mem_mul (hB _ ▸ B.basis_mem_above le_rfl)
      (hB _ ▸ B.basis_mem_above le_rfl))
  · suffices ∀ n, ∀ φ ∈ radicalFiltration k H n, comul (R := k) φ ∈ (B.tensor B).above n from
      this _ _ (hB _ ▸ B.basis_mem_above le_rfl)
    have hmul : ∀ m n, (B.tensor B).above m * (B.tensor B).above n ≤ (B.tensor B).above (m + n) :=
      fun m n => by
      rw [WeightedBasis.above, WeightedBasis.above, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨⟨p, p'⟩, hp, rfl⟩, _, ⟨⟨r, r'⟩, hr, rfl⟩, rfl⟩
      simp only [WeightedBasis.tensor_basis, Algebra.TensorProduct.tmul_mul_tmul]
      refine (B.tensor B).above_antitone ?_ (WeightedBasis.tmul_mem_above
        (m := B.weight p + B.weight r) (n := B.weight p' + B.weight r') ?_ ?_)
      · simp only [WeightedBasis.tensor, Set.mem_ofPred_eq] at hp hr
        omega
      all_goals
        rw [hB]
        exact radicalFiltration_mul_le _ _ (Submodule.mul_mem_mul
          (hB _ ▸ B.basis_mem_above le_rfl) (hB _ ▸ B.basis_mem_above le_rfl))
    have hone : ∀ φ ∈ vanishing k H, comul (R := k) φ ∈ (B.tensor B).above 1 := fun φ hφ =>
      (hF.mem_above_tensor hG hd hd' hB fun a b => by
        change Hopf.Dual.dualDistrib k H (Hopf.Dual.comul k H φ) _ = 0
        rw [Hopf.Dual.dualDistrib_comul_tmul, ← map_mul]
        exact hφ _ (F.isGroupLikeElem _)).1
    intro n
    induction n with
    | zero => exact fun φ _ => (B.tensor B).above_zero ▸ Submodule.mem_top
    | succ n ih =>
      intro φ hφ
      cases n with
      | zero => exact hone φ (radicalFiltration_one (k := k) (C := H) ▸ hφ)
      | succ n =>
        have hφ' : φ ∈ vanishing k H ^ (n + 1) * vanishing k H := by
          rw [← pow_succ (vanishing k H)]; exact hφ
        induction hφ' using Submodule.mul_induction_on' with
        | mem_mul_mem a ha b hb =>
          rw [Bialgebra.comul_mul]
          exact hmul _ 1 (Submodule.mul_mem_mul (ih a ha) (hone b hb))
        | add a ha b hb h h' =>
          rw [map_add]
          exact add_mem (h (by rw [radicalFiltration, pow_succ]; exact ha))
            (h' (by rw [radicalFiltration, pow_succ]; exact hb))
  · intro i hi
    have h : B.basis i ∈ vanishing k H := radicalFiltration_one (k := k) (C := H) ▸
      hB 1 ▸ B.basis_mem_above hi
    exact h 1 (map_one F.group ▸ F.isGroupLikeElem 1)

end GarsideBaxter.FiniteGeneration.Pointed
