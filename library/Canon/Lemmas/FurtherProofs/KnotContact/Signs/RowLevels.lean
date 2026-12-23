/-
Discs that converge to a chain of discs are near its row.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BranchLevels
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Row

/-!
# The levels of a row

Discs that converge to a chain of discs on compact sets are near each disc of the chain, with room
on both sides of the half circles between them.  So they are near the row of these discs, if the
targets match about each of them.

## Main results

* `KnotContact.Compactness.IsDiscChain.exists_isNearRow`: discs that converge to a chain are near
  the row of its discs.
-/

open Set Filter Topology Metric

noncomputable section

namespace KnotContact

open Compactness

variable {m K : ℕ}

section

variable {k : Fin (m + 1) → ℕ} {s : Fin K → Σ i, Fin (k i)}

/-- The punctures of the discs of a row are those that remain and those where the next disc
hangs. -/
theorem exists_rowEquiv
    (hs : ∀ l l', l < l' → (s l).1 < (s l').1 ∨ (s l).1 = (s l').1 ∧ ((s l).2 : ℕ) < (s l').2)
    (hs' : range s = {x | x.1 = Fin.last m ∨ (x.2 : ℕ) + 1 < k x.1})
    {z : ∀ i : Fin m, Fin (k i.castSucc)} (hz : ∀ i, (z i : ℕ) + 1 = k i.castSucc) :
    ∃ φ : Fin K ⊕ Fin m ≃ Σ i, Fin (k i),
      (∀ l, φ (.inl l) = s l) ∧ ∀ i, φ (.inr i) = ⟨i.castSucc, z i⟩ := by
  have hinj : Function.Injective s := by
    intro l l' h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1 <;> have h2 := hs _ _ h1 <;> rw [h] at h2 <;>
      exact h2.elim (lt_irrefl _) fun h => lt_irrefl _ h.2
  have hne (l i) : s l ≠ ⟨i.castSucc, z i⟩ := fun h => by
    have h1 := hs'.le ⟨l, h⟩
    simp [hz, (Fin.castSucc_lt_last i).ne] at h1
  refine ⟨.ofBijective (Sum.elim s fun i => ⟨i.castSucc, z i⟩) ⟨?_, fun x => ?_⟩,
    fun l => rfl, fun i => rfl⟩
  · refine hinj.sumElim (fun i i' h => ?_) hne
    exact Fin.castSucc_injective _ (congrArg Sigma.fst h)
  · by_cases hx : x ∈ range s
    · obtain ⟨l, rfl⟩ := hx
      exact ⟨.inl l, rfl⟩
    · rw [hs'] at hx
      obtain ⟨i, a⟩ := x
      simp only [mem_ofPred_eq, not_or, not_lt] at hx
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hx.1
      refine ⟨.inr i, congrArg (Sigma.mk i.castSucc) (Fin.ext ?_)⟩
      have := hz i
      have := a.isLt
      lia

/-- The punctures of one disc. -/
theorem exists_rowEquiv_fibre (φ : Fin K ⊕ Fin m ≃ Σ i, Fin (k i))
    {z : ∀ i : Fin m, Fin (k i.castSucc)} (hφ : ∀ l, φ (.inl l) = s l)
    (hφ' : ∀ i, φ (.inr i) = ⟨i.castSucc, z i⟩) (i : Fin (m + 1)) :
    ∃ ψ : Fin (k i) ≃ {j // (s j).1 = i} ⊕ {l : Fin m // l.castSucc = i},
      ∀ a, φ (Sum.map Subtype.val Subtype.val (ψ a)) = ⟨i, a⟩ := by
  let g (y : {j // (s j).1 = i} ⊕ {l : Fin m // l.castSucc = i}) :=
    φ (Sum.map Subtype.val Subtype.val y)
  have hg : Function.Injective g :=
    φ.injective.comp (Subtype.val_injective.sumMap Subtype.val_injective)
  have hr : range (Sigma.mk (β := fun i => Fin (k i)) i) = range g := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨l | l, hl⟩ := φ.surjective ⟨i, a⟩
      · exact ⟨.inl ⟨l, by rw [← hφ, hl]⟩, hl⟩
      · refine ⟨.inr ⟨l, ?_⟩, hl⟩
        rw [hφ'] at hl
        exact congrArg Sigma.fst hl
    · rintro ⟨⟨l, rfl⟩ | ⟨l, rfl⟩, rfl⟩
      · exact ⟨(s l).2, (hφ l).symm⟩
      · exact ⟨z l, (hφ' l).symm⟩
  exact ⟨(Equiv.ofInjective _ (sigma_mk_injective (β := fun i => Fin (k i)))).trans
    ((Equiv.setCongr hr).trans (Equiv.ofInjective g hg).symm), fun a =>
      Equiv.apply_ofInjective_symm hg _⟩

end

variable {ν : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ν} {T : Target}
  {F : FramedTarget} {W : Fin (m + 1) → RowDisc ν} {s : Fin K → Σ i, Fin (W i).arity}
  {x : ℕ → Fin K → ℝ} {u : ℕ → ℂ → Phase} {c y t : ℕ → Fin (m + 1) → ℝ}

/-- **Discs that converge to a chain are near its row**, if the targets match about its discs. -/
theorem Compactness.IsDiscChain.exists_isNearRow {z : ∀ i : Fin m, Fin (W i.castSucc).arity}
    (hc : IsDiscChain 𝒯 L R V (fun a => (s a).1) (fun _ => T) x u (W 0).top
      (fun a => (W (s a).1).ends (s a).2) (fun i => (W i).disc.target)
      (fun a => (W (s a).1).disc.point (s a).2) (fun i => (W i.castSucc).disc.point (z i))
      (fun i => (W i.castSucc).ends (z i)) (fun i => (W i).disc.map) y t c) (hV : IsSetting 𝒯 L R V)
    (hs : ∀ l l', l < l' → (s l).1 < (s l').1 ∨ (s l).1 = (s l').1 ∧ ((s l).2 : ℕ) < (s l').2)
    (hs' : range s = {x | x.1 = Fin.last m ∨ (x.2 : ℕ) + 1 < (W x.1).arity})
    (hz : ∀ i, (z i : ℕ) + 1 = (W i.castSucc).arity) (hT : EqOn T.acs F.acs punctured)
    (hx : ∀ n, StrictMono (x n))
    (h0 : ∀ n, y n 0 = 0 ∧ t n 0 = 1)
    (hm : ∀ i, ∀ᶠ n in atTop, ∀ ζ ∈ upperHalf, (∀ a, ζ ≠ x n a) →
      (∀ j, Fin.succ j = i → ‖ζ - y n i‖ ≤ 2 * chainRadius t n j) →
        (∀ j : Fin m, j.castSucc = i → chainRadius t n j ≤ 2 * ‖ζ - y n j.succ‖) →
          F.MatchesAt L (W i).target (c n i) (u n ζ)) :
    ∃ b, IsNearRow T L R V W s F x u c y t (chainRadius t) b := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_rowEquiv hs hs' hz
  let b (n) (i) (a : Fin (W i).arity) : ℝ := Sum.elim (x n) (fun i => y n i.succ) (φ.symm ⟨i, a⟩)
  have hb (n a) : b n (s a).1 (s a).2 = x n a := by
    change Sum.elim (x n) (fun i => y n i.succ) (φ.symm (s a)) = x n a
    rw [← hφ, φ.symm_apply_apply]
    rfl
  have hb' (n i) : b n i.castSucc (z i) = y n i.succ := by
    simp only [b]
    rw [← hφ', φ.symm_apply_apply]
    rfl
  refine ⟨b, hT, hx, hc.isEndDisc, h0, hc.radius_pos, fun i => ⟨?_, (hc.tendsto_radius i).1⟩,
    hb, fun n i a ha => ?_, fun i => ?_⟩
  · exact (hc.tendsto_radius i).2.inv_tendsto_atTop.congr fun n => inv_div _ _
  · obtain rfl : a = z i := Fin.ext (Nat.succ_injective (ha.trans (hz i).symm))
    exact hb' n i
  obtain ⟨ψ, hψ⟩ := exists_rowEquiv_fibre φ hφ hφ' i
  have ht l := hc.unit_pos l i
  have h0 := ((hc.tendstoDisc hV i one_le_two).comp_equiv ψ
    (a' := fun l a => (b l i a - y l i) / t l i) (b' := (W i).disc.point)
    (fun l a => ?_) fun a => ?_)
  · have h1 : ∀ᶠ l in atTop, ∀ j a, Fin.succ j ≤ (s a).1 →
        2 * |x l a - y l j.succ| < chainRadius t l j :=
      eventually_all.2 fun j => eventually_all.2 fun a => eventually_all.2 fun hj =>
        hc.eventually_later_puncture hV hj zero_le_two
    have h2 : ∀ᶠ l in atTop, ∀ j a, (s a).1 ≤ Fin.castSucc j →
        2 * chainRadius t l j < |x l a - y l j.succ| :=
      eventually_all.2 fun j => eventually_all.2 fun a => eventually_all.2 fun hj =>
        hc.eventually_earlier_puncture hV hj 2
    have h3 : ∀ᶠ l in atTop, ∀ j, Fin.succ j = i → t l i ≤ chainRadius t l j :=
      eventually_all.2 fun j => eventually_all.2 fun hj =>
        (hc.eventually_radius j 1).mono fun l hl => by simpa [← hj] using hl.1.le
    refine ⟨fun l => ⟨ht l, hc.factor_pos l i⟩, _, h0, 1 / 2, by norm_num, ?_⟩
    filter_upwards [hm i, h1, h2, h3] with l hm hl he h4 ζ hζ ρ hρ hρ1 hρ' w hw
    have h5 : ‖w‖ ≤ 3 / 2 * ‖ζ‖ + 1 / 2 := by
      linarith [norm_sub_norm_le w ζ, mem_ball_iff_norm.1 hw.1]
    have h6 j (hj : Fin.succ j = i) : t l i * ‖w‖ ≤ 2 * chainRadius t l j := by
      have h7 := mul_le_mul_of_nonneg_left h5 (ht l).le
      linarith [hζ.1.1 j hj, h4 j hj]
    have h7 a : ρ / 2 ≤ ‖w - ((b l i a - y l i) / t l i : ℝ)‖ ∧
        ‖ζ - ((b l i a - y l i) / t l i : ℝ)‖ ≤ 2 * ‖w - ((b l i a - y l i) / t l i : ℝ)‖ := by
      have h8 := norm_sub_le_norm_sub_add_norm_sub ζ w ((b l i a - y l i) / t l i : ℝ)
      have h9 := mem_ball_iff_norm'.1 hw.1
      constructor <;> linarith [hρ' a]
    have h8 j (hj : Fin.castSucc j = i) :
        chainRadius t l j ≤ 2 * ‖y l i + t l i * w - y l j.succ‖ := by
      subst hj
      have h8 := (h7 (z j)).2
      have h9 := hζ.1.2 j rfl
      rw [hb'] at h8
      rw [IsDiscChain.norm_affine_sub (ht l)] at h9 ⊢
      nlinarith [ht l]
    have h9 a : y l i + t l i * w ≠ x l a := by
      rcases lt_trichotomy (s a).1 i with hi | rfl | hi
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hi)
        intro h9
        have h10 := h6 j rfl
        have h11 := he j a (Fin.le_castSucc_iff.2 hi)
        rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, ← h9, add_sub_cancel_left,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (ht l).le] at h11
        exact h11.not_ge h10
      · have h9 := (h7 (s a).2).1
        rw [hb] at h9
        refine (IsTwoLevel.affine_ne_iff (ht l)).2 (sub_ne_zero.1 (norm_pos_iff.1 ?_))
        linarith
      · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (hi.trans_le (Fin.le_last _)).ne
        intro h9
        have h10 := h8 j rfl
        have h11 := hl j a (Fin.castSucc_lt_iff_succ_le.1 hi)
        rw [h9, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h10
        exact h11.not_ge h10
    have h10 : y l i + t l i * w ∈ upperHalf := by
      simpa [upperHalf] using mul_nonneg (ht l).le hw.2
    refine ⟨⟨hw.2, h9, h6, h8⟩, h9, hm _ h10 h9 (fun j hj => ?_) h8⟩
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ht l).le]
    exact h6 j hj
  · have h1 : b l i a =
        Sum.elim (x l) (fun i => y l i.succ) (Sum.map Subtype.val Subtype.val (ψ a)) :=
      congrArg _ (φ.symm_apply_eq.2 (hψ a).symm)
    rw [h1]
    rcases ψ a with j | j <;> rfl
  · refine .trans ?_ (congrArg (fun z : Σ i, Fin (W i).arity => (W z.1).disc.point z.2) (hψ a))
    rcases ψ a with j | j
    · exact (congrArg (fun z : Σ i, Fin (W i).arity => (W z.1).disc.point z.2) (hφ j)).symm
    · exact (congrArg (fun z : Σ i, Fin (W i).arity => (W z.1).disc.point z.2) (hφ' j)).symm

end KnotContact

end
