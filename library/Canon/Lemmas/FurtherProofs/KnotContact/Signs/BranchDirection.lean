/-
The direction in which the necks of a branch get longer.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.BranchCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.BranchRows
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.RowNecks

/-!
# The direction of a branch

Near a branch whose discs form a row of discs with signs, curves of discs cross the directions of a
family of discs.  The signs of the discs determine on which side the necks get longer.

## Main results

* `KnotContact.IsSignedRow.isBranchDirection`: the direction of the necks of a branch.
-/

open Set Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact

open Compactness Gluing

variable {ν : Type} {m K : ℕ} {W : Fin (m + 1 + 1) → RowDisc ν} {p₀ : Fin (W 0).arity}
  {p : Fin m → Fin (W 1).arity} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ν}
  {N : Phase → Phase} {T : Target} {F : FramedTarget} {S : Subgroup ℝˣ} {r : Fin (m + 1 + 1) → Vec}
  {r' : ∀ i, Fin (W i).arity → Vec} {C₀ : Fin (m + 1 + 1) → EndOperator}
  {C : ∀ i, Fin (W i).arity → EndOperator} {τ : Fin (m + 1 + 1) → ℤˣ} {σ : ℤˣ} {A : Set HalfMap}
  {κ : HalfMap → (ℍ → Phase) → ℤ}

/-- **The direction of the necks of a branch.** -/
theorem IsSignedRow.isBranchDirection (hW : IsSignedRow 𝒯 L R V N W r r' C₀ C τ)
    (h : IsBranch 𝒯 L R V N (W 0).disc (W 1).disc (fun i : Fin m => (W i.succ.succ).disc) p₀ p
      (W 0).top (W 0).ends (W 1).ends (fun i => (W i.succ.succ).ends) (σ : ℤ) T)
    (h0 : (W 0).dim = 2 ∧ S = ⊥ ∨ (W 0).dim = 3) (h1 : (W 1).dim = 3)
    (h2 : ∀ i : Fin m, (W i.succ.succ).dim = 2) (hF : F.IsTame L ∧ F.SpansVelocities L)
    (hT : EqOn T.acs F.acs punctured) (hS : S = ⊥ ∨ ∀ s : ℝ, 0 < s → (T.scale s).IsSame T)
    (J : Fin K ≃ BranchIndex p₀ p (fun i => (W i.succ.succ).arity))
    (hJ : ∀ x y, x < y → branchLevel p₀ p _ (J x) < branchLevel p₀ p _ (J y) ∨
      branchLevel p₀ p _ (J x) = branchLevel p₀ p _ (J y) ∧
        branchPoint (W 0).disc (W 1).disc (fun i : Fin m => (W i.succ.succ).disc) p₀ p (J x) <
          branchPoint (W 0).disc (W 1).disc (fun i : Fin m => (W i.succ.succ).disc) p₀ p (J y))
    (hm : ∀ i ≠ 1, ∀ s > 0, (S = ⊥ → s = 1) → ∀ y : Phase, y.2 ≠ 0 → F.MatchesAt L (W i).target s y)
    (hm' : (∀ s > 0, ∀ y : Phase, y.2 ≠ 0 → F.MatchesAt L (W 1).target s y) ∨
      S = ⊥ ∧ ((σ : ℤ) : ℝ) = 1 ∧ (∀ j ∉ range p, 0 < V.action ((W 1).ends j)) ∧
        ∃ M > 0, ∀ s > 0, ∀ y : Phase, y.2 ≠ 0 → ‖y.2‖ < M → F.MatchesAt L (W 1).target s y)
    (hA : HasSlices S A) (hκ : IsDirection S A κ)
    (hdir : F.Directs S A (fun x u => IsEndDisc T L R V x (W 0).top (fun a =>
      (W (branchSource p₀ p (J a)).1).ends (branchSource p₀ p (J a)).2) u) (r 0) (W 0).dim (C₀ 0)
      (fun a => C (branchSource p₀ p (J a)).1 (branchSource p₀ p (J a)).2) κ) :
    IsBranchDirection N (W 0).disc (W 1).disc (fun i : Fin m => (W i.succ.succ).disc) p₀ p S
      (σ : ℤ) A κ ((-σ) ^ m * ((-1) ^ (∑ j with j ≠ p₀, (C 0 j).index) * ∏ i, τ i) : ℤˣ) := by
  obtain ⟨ρ₀, hρ₀, M₀, hM₀⟩ := MarkedDisc.exists_norm_le_mul hW.isSetting.isFamily hW.isRetraction
    (hW.isEndDisc 0).1 fun z hz => hW.snd_map_ne_zero hz
  obtain ⟨ρ₁, hρ₁, M₁, hM₁⟩ := MarkedDisc.exists_norm_le_mul hW.isSetting.isFamily hW.isRetraction
    (hW.isEndDisc 1).1 fun z hz => hW.snd_map_ne_zero hz
  refine isBranchDirection_of_affine (hW.isSpread 0).1 (hW.isSpread 1).1
    (fun i => (hW.isSpread _).1) hA hκ ?_
  filter_upwards [Ioo_mem_nhdsGT hρ₀, Ioo_mem_nhdsGT hρ₁] with ρ hρ hρ'
  by_contra hcon
  obtain ⟨ε, hε, hcon⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  push Not at hcon
  choose γ t R' c a₁ b₁ a' b' r χ α₀ β₀ α₁ β₁ hγ hγA hcr hn hχ ht₀ ht₁ hcon using hcon
  choose x u U τ' hx hu huU hind hends hsym hsol hsgn hτ' using fun l =>
    hdir (γ l) (t l) (hγ l) (hγA l) (hcr l)
  obtain ⟨b, hrow⟩ := h.exists_isNearRow J hJ hW.isSetting hT hS hx hu (fun n z => (huU n z).1) hε
    hn hm hm'
  choose v₀ hv₀ hv₀' using fun l =>
    (ht₀ l).exists_levelForm_eq_zero (hW.isSpread 0).1 (hγ l) (huU l) F (W 0).target (x l)
  choose v₁ hv₁ hv₁' using fun l =>
    (ht₁ l).exists_levelForm_eq_zero (hW.isSpread 1).1 (hγ l) (huU l) F (W 1).target (x l)
  simp only [Real.exp_zero, Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_add, mul_zero,
    sub_zero] at hv₀ hv₀'
  have hlim (M : ℝ) {f : ℕ → Vec} {g : ℕ → Phase} {y : Phase} (hf : ∀ l, ‖f l‖ ≤ M * ‖g l - y‖)
      (hg : Tendsto g atTop (𝓝 y)) : Tendsto f atTop (𝓝 0) :=
    squeeze_zero_norm hf (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hg).const_mul M)
  have hv : ∀ i, ∀ z ∈ (W i).disc.readPoints, Tendsto (fun l =>
      branchRow (Equiv.refl (Fin m)) (v₀ l) (v₁ l) (fun _ => 0) i z) atTop (𝓝 0) := by
    refine Fin.cases (fun z hz => ?_) (Fin.cases (fun z hz => ?_) fun i z _ => tendsto_const_nhds)
    · refine hlim M₀ (fun l => (hM₀ z hz _ ((hv₀ l z hz).1.trans hρ.2.le)).trans_eq ?_)
        (hW.tendsto_apply hrow hz).2
      rw [(hv₀ l z hz).2]
      simp [branchRow]
    · refine hlim M₁ (fun l => (hM₁ z hz _ ((hv₁ l z hz).1.trans hρ'.2.le)).trans_eq ?_)
        (hW.tendsto_apply hrow hz).2
      rw [(hv₁ l z hz).2]
      simp [branchRow]
  have hframe (i) := (eventually_all_finset (W i).disc.readPoints).2 fun z hz =>
    (hrow.level i).eventually_frame_field hF.1.toIsComplex (hW.isTame i).1.toIsComplex
      (hW.im_pos hz) (hW.tendsto_apply hrow hz).1 (hW.snd_map_ne_zero hz)
  obtain ⟨z, hz, hjoint⟩ := h.exists_joints
  have htop (j : Fin (m + 1)) : (W j.succ).top =
      branchJoint (Equiv.refl (Fin m)) p₀ p (W 0).ends (W 1).ends j := by
    rw [hjoint fun i => (W i).ends]
    exact (hW.link j _ (hz j)).2.2.symm
  have hω : ∀ j, 0 < (((Fin.cons σ fun _ => -σ : Fin (m + 1) → ℤˣ) j : ℤ) : ℝ) *
      V.action (W j.succ).top := by
    intro j
    rw [htop]
    induction j using Fin.cases with
    | zero => exact h.action_pos.2.1
    | succ i =>
      have h3 := h.action_pos.2.2 i
      simp only [Fin.cons_succ, branchJoint]
      push_cast
      rw [neg_mul]
      exact neg_pos.2 h3
  have key := hW.eventually_pos (h0.imp_left And.left) h1 h2 hF h.mem.1 hrow
    (h.branchSource_lt J hJ) (h.range_branchSource J) hv hω
  obtain ⟨l, ⟨h3, h4⟩, hl⟩ := (((hframe 0).and (hframe 1)).and key).exists
  have h5 := hv₀' l fun z hz X => by simpa [branchRow] using h3 z hz X
  have h6 := hv₁' l h4
  have h7 := hl _ (τ' l) (α₀ l) (β₀ l) (α₁ l) _ (χ l) (σ * r l) (fun h7 => hχ l ?_) ?_ h6 (hsgn l)
    (hind l) (hends l) (hsym l) (hsol l)
  · have h8 : ∑ a with (branchSource p₀ p (J a)).1 = 0,
        (C (branchSource p₀ p (J a)).1 (branchSource p₀ p (J a)).2).index =
          ∑ j with j ≠ p₀, (C 0 j).index := by
      classical
      rw [Finset.sum_filter, J.sum_comp fun y => if (branchSource p₀ p y).1 = 0 then
        (C (branchSource p₀ p y).1 (branchSource p₀ p y).2).index else 0, Fintype.sum_sum_type,
        Fintype.sum_sum_type]
      simpa [branchSource] using
        (Finset.sum_subtype {j | j ≠ p₀} (by simp) fun j => (C 0 j).index).symm
    have h9 := hcon l
    rw [hτ' l] at h9
    simp only [h8, Fin.prod_univ_succ (n := m), Fin.cons_zero, Fin.cons_succ, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at h7
    refine h9.not_gt (h7.trans_eq ?_)
    have h10 : ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    push_cast
    linear_combination (((-1) ^ ∑ j with j ≠ p₀, (C 0 j).index) * (∏ i, ((τ i : ℤ) : ℝ)) *
      (-(σ : ℤ)) ^ m * (τ' l : ℤ) * r l) * h10
  · exact (h0.resolve_right (by simp [h7])).2
  · exact h5

end KnotContact

end
