/-
Discs that converge to a building with a middle disc, seen in the coordinates of its discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BranchLimits

/-!
# The levels of a branch

Discs that converge to a branch on compact sets are near each of its discs at all points, up to half
circles between the discs, whose radii may be changed by a factor.

## Main definitions

* `KnotContact.Gluing.TendstoLevels`: discs that converge to each disc of a branch.

## Main results

* `KnotContact.Gluing.IsBranch.exists_tendstoLevels`: discs that converge on compact sets do so.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting IsEndDisc TendstoDisc chainRadius)

/-- Convergence to a disc whose punctures are listed in another way. -/
theorem _root_.KnotContact.Compactness.TendstoDisc.comp_equiv {κ κ' : Type*} {D : ℕ → Set ℂ}
    {a : ℕ → κ → ℝ} {u : ℕ → ℂ → Phase} {b : κ → ℝ} {w : ℂ → Phase} (h : TendstoDisc D a u b w)
    (ψ : κ' ≃ κ) {a' : ℕ → κ' → ℝ} {b' : κ' → ℝ} (ha : ∀ n i, a n (ψ i) = a' n i)
    (hb : ∀ i, b (ψ i) = b' i) : TendstoDisc D a' u b' w where
  tendsto_point i := by simpa only [ha, hb] using h.tendsto_point (ψ i)
  near t ht ε hε := (h.near t ht ε hε).mono fun n hn z hz hzb =>
    hn z hz fun i => by simpa only [← hb, ψ.apply_symm_apply] using hzb (ψ.symm i)
  near_point := by
    obtain ⟨t, ht, h1⟩ := h.near_point
    refine ⟨t, ht, fun ε hε => (h1 ε hε).mono fun n hn i z hz hzt => ?_⟩
    simpa only [ha, hb] using hn (ψ i) z hz (by rwa [ha])

variable {ι ν : Type} {k₀ k₁ n₀ n₁ : ℕ} {k' n' : ι → ℕ}

/-- The discs `u m` with the punctures `y m` converge at all points to the discs of a branch.  The
middle disc is seen in the coordinate `(z - x m) / t m`, with the covectors multiplied by
`exp (σ * s m)`, and the disc `E i` in the coordinate `(z - x' m i) / t' m i`.  The punctures of the
three discs come from the points `q₀ m`, `q₁ m` and `q' i m` in their coordinates. -/
structure TendstoLevels (D₀ : MarkedDisc k₀ n₀) (D₁ : MarkedDisc k₁ n₁)
    (E : ∀ i, MarkedDisc (k' i) (n' i)) (p₀ : Fin k₀) (p : ι → Fin k₁) (σ : ℝ) (s : ℕ → ℝ)
    (y : ℕ → BranchIndex p₀ p k' → ℝ) (u : ℕ → ℂ → Phase) (x t : ℕ → ℝ) (x' t' : ℕ → ι → ℝ)
    (q₀ : ℕ → Fin k₀ → ℝ) (q₁ : ℕ → Fin k₁ → ℝ) (q' : ∀ i, ℕ → Fin (k' i) → ℝ) : Prop where
  pos : ∀ m, 0 < t m ∧ ∀ i, 0 < t' m i
  tendsto_unit : Tendsto t atTop (𝓝 0) ∧ ∀ i, Tendsto (fun m => t' m i / t m) atTop (𝓝 0)
  joint : ∀ m, q₀ m p₀ = x m ∧ ∀ i, x m + t m * q₁ m (p i) = x' m i
  point : ∀ m, (∀ j : {j // j ≠ p₀}, q₀ m j = y m (.inl j)) ∧
    (∀ j : {j // j ∉ range p}, x m + t m * q₁ m j = y m (.inr (.inl j))) ∧
    ∀ i l, x' m i + t' m i * q' i m l = y m (.inr (.inr ⟨i, l⟩))
  first : ∀ Λ ≥ 1, TendstoDisc (fun m => {z | z ∈ upperHalf ∧ (∀ j, z ≠ y m j) ∧
    √(t m) ≤ Λ * ‖z - x m‖}) q₀ u D₀.point D₀.map
  middle : ∀ Λ ≥ 1, TendstoDisc (fun m => {z | z ∈ upperHalf ∧
    (∀ j, (x m + t m * z : ℂ) ≠ y m j) ∧ √(t m) * ‖z‖ ≤ Λ ∧
      ∀ i, √(t' m i / t m) ≤ Λ * ‖z - q₁ m (p i)‖}) q₁
    (fun m z => scaleFibre (Real.exp (σ * s m)) (u m (x m + t m * z))) D₁.point D₁.map
  last : ∀ Λ ≥ 1, ∀ i, TendstoDisc (fun m => {z | z ∈ upperHalf ∧
    (∀ j, (x' m i + t' m i * z : ℂ) ≠ y m j) ∧ √(t' m i / t m) * ‖z‖ ≤ Λ}) (q' i)
    (fun m z => u m (x' m i + t' m i * z)) (E i).point (E i).map

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ν} {N : Phase → Phase}
  {D₀ : MarkedDisc k₀ n₀} {D₁ : MarkedDisc k₁ n₁} {E : ∀ i, MarkedDisc (k' i) (n' i)} {p₀ : Fin k₀}
  {p : ι → Fin k₁} {c : ν} {e₀ : Fin k₀ → ν} {e₁ : Fin k₁ → ν} {e' : ∀ i, Fin (k' i) → ν} {σ : ℝ}
  {T : Target}

/-- At most one disc hangs at the middle disc. -/
theorem IsBranch.subsingleton (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T) :
    Subsingleton ι :=
  ⟨fun i j => h.injective ((h.last.2 j _).antisymm (h.last.2 i _))⟩

/-- **Discs that converge to a branch** on compact sets, seen in the coordinates of its discs,
converge to each of them at all points. -/
theorem IsBranch.exists_tendstoLevels (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T)
    (hV : IsSetting 𝒯 L R V) {y : ℕ → BranchIndex p₀ p k' → ℝ} {u : ℕ → ℂ → Phase}
    (hu : ∀ m, IsEndDisc T L R V (y m) c (branchEnds p₀ p e₀ e₁ e') (u m))
    (hy : ∀ m j l, (branchLevel p₀ p k' j < branchLevel p₀ p k' l ∨
      branchLevel p₀ p k' j = branchLevel p₀ p k' l ∧
        branchPoint D₀ D₁ E p₀ p j < branchPoint D₀ D₁ E p₀ p l) → y m j < y m l)
    {s a₁ b₁ : ℕ → ℝ} {a' b' : ℕ → ι → ℝ} (hs : Tendsto s atTop atTop)
    (hD₀ : TendstoLocallyUniformlyOn u D₀.map atTop {z | 0 < z.im})
    (hD₁ : TendstoLocallyUniformlyOn (fun m z => scaleFibre (Real.exp (σ * s m))
      (u m (b₁ m + Real.exp (a₁ m) * z))) D₁.map atTop {z | 0 < z.im})
    (hE : ∀ i, TendstoLocallyUniformlyOn (fun m z => u m (b' m i + Real.exp (a' m i) * z)) (E i).map
      atTop {z | 0 < z.im})
    (ha : Tendsto a₁ atTop atBot) (hb : Tendsto b₁ atTop (𝓝 (D₀.point p₀)))
    (hab : ∀ i, Tendsto (fun m => a' m i - a₁ m) atTop atBot ∧
      Tendsto (fun m => Real.exp (-a₁ m) * (b' m i - b₁ m)) atTop (𝓝 (D₁.point (p i)))) :
    ∃ q₀ q₁ q', TendstoLevels D₀ D₁ E p₀ p σ s y u b₁ (fun m => Real.exp (a₁ m)) b'
      (fun m i => Real.exp (a' m i)) q₀ q₁ q' := by
  classical
  obtain ⟨n, hn, ⟨τ⟩⟩ := h.exists_equiv
  have := Finite.of_equiv _ τ
  have hone (y : Phase) : scaleFibre 1 y = y := by simp [scaleFibre]
  have hchain := h.isDiscChain hn τ (Equiv.refl _) (fun _ => rfl) hu hy hs (c' := 0) (a₀ := 0)
    (b₀ := 0) (.inl fun _ => rfl) (by simpa [hone] using hD₀) (by simpa using hD₁)
    (by simpa [hone] using hE) (by simpa using ha) (by simpa using hb) hab
  let q₀ (m : ℕ) (j : Fin k₀) : ℝ := if hj : j = p₀ then b₁ m else y m (.inl ⟨j, hj⟩)
  let q₁ (m : ℕ) (j : Fin k₁) : ℝ := ((if hj : j ∈ range p then b' m hj.choose else
    y m (.inr (.inl ⟨j, hj⟩))) - b₁ m) / Real.exp (a₁ m)
  let q' (i : ι) (m : ℕ) (l : Fin (k' i)) : ℝ :=
    (y m (.inr (.inr ⟨i, l⟩)) - b' m i) / Real.exp (a' m i)
  have hq₁ m i : q₁ m (p i) = (b' m i - b₁ m) / Real.exp (a₁ m) := by
    have h1 : p i ∈ range p := ⟨i, rfl⟩
    have h2 : h1.choose = i := h.injective h1.choose_spec
    simp only [q₁, dif_pos h1, h2]
  have hrow {α : Type} (x₀ x₁ : α) (x : ι → α) : branchRow τ x₀ x₁ x 1 = x₁ := rfl
  have hexp (a : ℝ) := (Real.exp_pos a).ne'
  have hsqrt (a b : ℝ) : Real.exp a * √(Real.exp b / Real.exp a) = √(Real.exp a * Real.exp b) := by
    rw [← Real.sqrt_mul_self (Real.exp_pos a).le, ← Real.sqrt_mul (by positivity),
      Real.sqrt_mul_self (Real.exp_pos a).le]
    field_simp
  have hsqrt' (a b : ℝ) : √(Real.exp a * Real.exp b) * √(Real.exp b / Real.exp a) = Real.exp b := by
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos b)]
    field_simp
  have hrad (m : ℕ) (l : Fin n) : chainRadius (fun m => branchRow τ (Real.exp ((0 : ℕ → ℝ) m))
      (Real.exp (a₁ m)) fun i => Real.exp (a' m i)) m l.succ =
        √(Real.exp (a₁ m) * Real.exp (a' m (τ l))) := by
    have h1 : l.succ.castSucc = 1 := by
      ext
      simp
      lia
    simp only [chainRadius, h1, hrow]
    rfl
  have hmul (a b z : ℝ) : a + Real.exp b * ((z - a) / Real.exp b) = z := by
    rw [mul_div_cancel₀ _ (hexp b), add_sub_cancel]
  refine ⟨q₀, q₁, q', fun m => ⟨Real.exp_pos _, fun i => Real.exp_pos _⟩,
    ⟨Real.tendsto_exp_atBot.comp ha, fun i => ?_⟩, fun m => ⟨by simp [q₀], fun i => ?_⟩,
    fun m => ⟨fun j => by simp [q₀, j.2], fun j => ?_, fun i l => ?_⟩, fun Λ hΛ => ?_,
    fun Λ hΛ => ?_, fun Λ hΛ i => ?_⟩
  · exact (Real.tendsto_exp_atBot.comp (hab i).1).congr fun m => Real.exp_sub _ _
  · rw [hq₁, hmul]
  · simp only [q₁, dif_neg j.2, hmul]
  · simp only [q', hmul]
  · obtain ⟨ψ, hψ⟩ := exists_ends_first (τ := τ) (Equiv.refl (BranchIndex p₀ p k'))
    have h1 m := hψ (fun j => (y m j - 0) / Real.exp 0)
      (fun i => (branchRow τ 0 (b₁ m) (b' m) i.succ - 0) / Real.exp 0) (q₀ m)
      (by simp [q₀, branchRow]) fun i => by simp [q₀, i.2]
    have h2 := ((hchain.tendstoDisc hV 0 hΛ).comp_equiv ψ h1
      (hψ (branchPoint D₀ D₁ E p₀ p) (branchJoint τ p₀ p D₀.point D₁.point) D₀.point rfl
        fun i => by simp [branchPoint])).mono (D' := fun m => {z | z ∈ upperHalf ∧
          (∀ j, z ≠ y m j) ∧ √(Real.exp (a₁ m)) ≤ Λ * ‖z - b₁ m‖}) ?_
    · simpa [branchRow, hone] using h2
    · rintro m z ⟨hz, hzy, hzx⟩
      refine ⟨hz, by simpa [branchRow] using hzy, fun i hi => (Fin.succ_ne_zero i hi).elim,
        fun i hi => ?_⟩
      obtain rfl : i = 0 := Fin.castSucc_injective _ hi
      simpa [branchRow, chainRadius] using hzx
  · obtain ⟨ψ, hψ⟩ := exists_ends_middle (τ := τ) (Equiv.refl (BranchIndex p₀ p k')) h.injective hn
    have h1 m := hψ (fun j => (y m j - b₁ m) / Real.exp (a₁ m))
      (fun i => (branchRow τ 0 (b₁ m) (b' m) i.succ - b₁ m) / Real.exp (a₁ m)) (q₁ m)
      (fun i => by simp [hq₁, branchRow]) fun i => by simp only [q₁, dif_neg i.2]; rfl
    have h2 := ((hchain.tendstoDisc hV 1 hΛ).comp_equiv ψ h1
      (hψ (branchPoint D₀ D₁ E p₀ p) (branchJoint τ p₀ p D₀.point D₁.point) D₁.point
        (fun _ => rfl) fun i => by simp [branchPoint])).mono (D' := fun m => {z | z ∈ upperHalf ∧
          (∀ j, (b₁ m + Real.exp (a₁ m) * z : ℂ) ≠ y m j) ∧ √(Real.exp (a₁ m)) * ‖z‖ ≤ Λ ∧
            ∀ i, √(Real.exp (a' m i) / Real.exp (a₁ m)) ≤ Λ * ‖z - q₁ m (p i)‖}) ?_
    · simpa [hrow] using h2
    · rintro m z ⟨hz, hzy, hz1, hz2⟩
      refine ⟨hz, by simpa only [hrow] using hzy, fun i hi => ?_, fun i hi => ?_⟩
      · obtain rfl : i = 0 := Fin.succ_injective _ hi
        have h3 := mul_le_mul_of_nonneg_left hz1 (Real.sqrt_nonneg (Real.exp (a₁ m)))
        rw [← mul_assoc, Real.mul_self_sqrt (Real.exp_pos _).le, mul_comm _ Λ] at h3
        simpa [hrow, chainRadius, branchRow] using h3
      · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 fun h0 : i = 0 => by simp [h0] at hi
        have h3 : (b₁ m + Real.exp (a₁ m) * z - b' m (τ l) : ℂ) =
            Real.exp (a₁ m) * (z - q₁ m (p (τ l))) := by
          rw [hq₁]
          have := Complex.ofReal_ne_zero.2 (hexp (a₁ m))
          push_cast at this ⊢
          field_simp
          ring
        have h4 := mul_le_mul_of_nonneg_left (hz2 (τ l)) (Real.exp_pos (a₁ m)).le
        rw [hsqrt] at h4
        refine (hrad m l).trans_le (h4.trans_eq ?_)
        rw [mul_left_comm]
        refine congrArg (Λ * ·) ((congrArg norm h3).trans ?_).symm
        rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  · obtain ⟨l, rfl⟩ := τ.surjective i
    obtain ⟨ψ, hψ⟩ := exists_ends_last (τ := τ) (Equiv.refl (BranchIndex p₀ p k')) hn l
    have h1 m := hψ (fun j => (y m j - b' m (τ l)) / Real.exp (a' m (τ l)))
      (fun i => (branchRow τ 0 (b₁ m) (b' m) i.succ - b' m (τ l)) / Real.exp (a' m (τ l)))
      (q' (τ l) m) fun i => by simp [q']
    have h2 := ((hchain.tendstoDisc hV l.succ.succ hΛ).comp_equiv ψ h1
      (hψ (branchPoint D₀ D₁ E p₀ p) (branchJoint τ p₀ p D₀.point D₁.point) (E (τ l)).point
        fun i => by simp [branchPoint])).mono (D' := fun m => {z | z ∈ upperHalf ∧
          (∀ j, (b' m (τ l) + Real.exp (a' m (τ l)) * z : ℂ) ≠ y m j) ∧
            √(Real.exp (a' m (τ l)) / Real.exp (a₁ m)) * ‖z‖ ≤ Λ}) ?_
    · simpa [branchRow, hone] using h2
    · rintro m z ⟨hz, hzy, hzx⟩
      refine ⟨hz, by simpa [branchRow] using hzy, fun i hi => ?_, fun i hi => ?_⟩
      · obtain rfl : i = l.succ := Fin.succ_injective _ hi
        have h3 := mul_le_mul_of_nonneg_left hzx (Real.sqrt_nonneg (Real.exp (a₁ m) *
          Real.exp (a' m (τ l))))
        rw [← mul_assoc, hsqrt', mul_comm _ Λ, ← hrad] at h3
        exact h3
      · have h3 := congrArg Fin.val hi
        simp at h3
        lia

end KnotContact.Gluing

end
