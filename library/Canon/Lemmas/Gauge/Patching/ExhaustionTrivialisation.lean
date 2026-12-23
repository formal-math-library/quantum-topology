/-
A cocycle on a punctured ball that is trivial on every annulus is trivial.
-/
import Canon.Lemmas.Gauge.Patching.PuncturedExtension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Trivialisations of a cocycle along an exhaustion of a punctured ball

Let a cocycle `g` with values in a group of invertible elements be given on a cover of the
punctured ball `0 < ‖x‖ < R`.  If it is trivial on every annulus `r < ‖x‖ < R`, it is trivial on
the punctured ball: two trivialisations on nested annuli differ by a function, which extends
inwards along the rays, so they can be made to agree away from the inner end.  In Uhlenbeck's
compactness theorem this gives one gauge around each bubble point for the limit bundle.

## Main definitions

* `GaugePatching.IsTrivialisation`: functions splitting a cocycle on a set.

## Main results

* `GaugePatching.exists_isTrivialisation_punctured`: the trivialisation on the punctured ball.
-/

open Set
open scoped ContDiff Topology Ring

namespace GaugePatching

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {κ : Type*}

/-- The functions `τ` trivialise the cocycle `g` of the cover `U` on the set `W`: they are smooth
there, have values in `G`, and `τ a * g a b = τ b` on overlaps. -/
structure IsTrivialisation (G : Submonoid 𝔸) (U : κ → Set E) (g : κ → κ → E → 𝔸) (W : Set E)
    (τ : κ → E → 𝔸) : Prop where
  contDiffOn : ∀ a, ContDiffOn ℝ ∞ (τ a) (W ∩ U a)
  mem : ∀ a, ∀ x ∈ W ∩ U a, τ a x ∈ G
  mul_eq : ∀ a b, ∀ x ∈ W ∩ (U a ∩ U b), τ a x * g a b x = τ b x

variable {U : κ → Set E} {g : κ → κ → E → 𝔸}

/-- A trivialisation on a set is one on every smaller set. -/
theorem IsTrivialisation.mono {W W' : Set E} {τ : κ → E → 𝔸}
    (h : IsTrivialisation G U g W τ) (hW : W' ⊆ W) : IsTrivialisation G U g W' τ :=
  ⟨fun a => (h.contDiffOn a).mono (inter_subset_inter_left _ hW),
    fun a x hx => h.mem a x ⟨hW hx.1, hx.2⟩,
    fun a b x hx => h.mul_eq a b x ⟨hW hx.1, hx.2⟩⟩


/-- Two trivialisations on a set covered by the `U a` differ by one function, smooth there and
with values in the group. -/
theorem exists_eq_mul_of_isTrivialisation [CompleteSpace 𝔸] (hG : ∀ a ∈ G, IsUnit a ∧ a⁻¹ʳ ∈ G)
    (hU : ∀ a, IsOpen (U a)) {W : Set E} (hW : IsOpen W) (hcov : W ⊆ ⋃ a, U a)
    {τ σ : κ → E → 𝔸} (hτ : IsTrivialisation G U g W τ) (hσ : IsTrivialisation G U g W σ) :
    ∃ w : E → 𝔸, ContDiffOn ℝ ∞ w W ∧ (∀ x ∈ W, w x ∈ G) ∧
      ∀ a, ∀ x ∈ W ∩ U a, τ a x = w x * σ a x := by
  classical
  let w : E → 𝔸 := fun x =>
    if hx : ∃ a, x ∈ U a then τ hx.choose x * (σ hx.choose x)⁻¹ʳ else 1
  have key : ∀ a, ∀ x ∈ W ∩ U a, w x = τ a x * (σ a x)⁻¹ʳ := by
    intro a x hx
    have hex : ∃ a, x ∈ U a := ⟨a, hx.2⟩
    simp only [w, dif_pos hex]
    set b := hex.choose
    have hb : x ∈ U b := hex.choose_spec
    have hσb := (hG _ (hσ.mem b x ⟨hx.1, hb⟩)).1
    have hσa := (hG _ (hσ.mem a x hx)).1
    refine hσb.mul_right_cancel ?_
    rw [Ring.inverse_mul_cancel_right _ _ hσb, ← hσ.mul_eq a b x ⟨hx.1, hx.2, hb⟩,
      ← mul_assoc, Ring.inverse_mul_cancel_right _ _ hσa, hτ.mul_eq a b x ⟨hx.1, hx.2, hb⟩]
  refine ⟨w, fun x hx => ?_, fun x hx => ?_, fun a x hx => ?_⟩
  · obtain ⟨a, ha⟩ := mem_iUnion.1 (hcov hx)
    have hn : W ∩ U a ∈ 𝓝 x := (hW.inter (hU a)).mem_nhds ⟨hx, ha⟩
    obtain ⟨u, hu⟩ := (hG _ (hσ.mem a x ⟨hx, ha⟩)).1
    have hi : ContDiffAt ℝ ∞ Ring.inverse (σ a x) := hu ▸ contDiffAt_ringInverse ℝ u
    have h1 := ((hτ.contDiffOn a).contDiffAt hn).mul
      (hi.comp x ((hσ.contDiffOn a).contDiffAt hn))
    exact (h1.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hn fun y hy => key a y hy)).contDiffWithinAt
  · obtain ⟨a, ha⟩ := mem_iUnion.1 (hcov hx)
    rw [key a x ⟨hx, ha⟩]
    exact G.mul_mem (hτ.mem a x ⟨hx, ha⟩) (hG _ (hσ.mem a x ⟨hx, ha⟩)).2
  · rw [key a x hx, Ring.inverse_mul_cancel_right _ _ (hG _ (hσ.mem a x hx)).1]

/-- A trivialisation multiplied on the left by a smooth function with values in the group is a
trivialisation. -/
theorem IsTrivialisation.mul_left {W : Set E} {σ : κ → E → 𝔸}
    (hσ : IsTrivialisation G U g W σ) {v : E → 𝔸} (hv : ContDiffOn ℝ ∞ v W)
    (hvG : ∀ x ∈ W, v x ∈ G) : IsTrivialisation G U g W fun a x => v x * σ a x :=
  ⟨fun a => (hv.mono inter_subset_left).mul (hσ.contDiffOn a),
    fun a x hx => G.mul_mem (hvG x hx.1) (hσ.mem a x hx),
    fun a b x hx => by rw [mul_assoc, hσ.mul_eq a b x hx]⟩

/-- **Exhaustion.**  A cocycle on the punctured ball that is trivial on every annulus is trivial
on the punctured ball. -/
theorem exists_isTrivialisation_punctured [CompleteSpace 𝔸] (hG : ∀ a ∈ G, IsUnit a ∧ a⁻¹ʳ ∈ G)
    (hU : ∀ a, IsOpen (U a)) {R : ℝ} (hR : 0 < R)
    (hcov : {x : E | x ≠ 0 ∧ ‖x‖ < R} ⊆ ⋃ a, U a)
    (htriv : ∀ r, 0 < r → r < R →
      ∃ τ, IsTrivialisation G U g {x : E | r < ‖x‖ ∧ ‖x‖ < R} τ) :
    ∃ τ, IsTrivialisation G U g {x : E | x ≠ 0 ∧ ‖x‖ < R} τ := by
  classical
  set r : ℕ → ℝ := fun m => R / (m + 2) with hr
  have hrpos : ∀ m, 0 < r m := fun m => by simp only [hr]; positivity
  have hrR : ∀ m, r m < R := fun m => by
    simp only [hr]
    rw [div_lt_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hstep : ∀ m k : ℕ, m < k → r k < r m := fun m k h => by
    simp only [hr]
    have : (m : ℝ) < k := by exact_mod_cast h
    gcongr
  let W : ℕ → Set E := fun m => {x | r m < ‖x‖ ∧ ‖x‖ < R}
  have hWo : ∀ m, IsOpen (W m) := fun m =>
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hWcov : ∀ m, W m ⊆ {x | x ≠ 0 ∧ ‖x‖ < R} := fun m x hx =>
    ⟨fun h => by have := hx.1; rw [h, norm_zero] at this; linarith [hrpos m], hx.2⟩
  have hnext : ∀ m (τ : κ → E → 𝔸), IsTrivialisation G U g (W (m + 1)) τ →
      ∃ τ', IsTrivialisation G U g (W (m + 2)) τ' ∧
        ∀ a x, r m ≤ ‖x‖ → x ∈ W (m + 1) → x ∈ U a → τ' a x = τ a x := by
    intro m τ hτ
    obtain ⟨σ, hσ⟩ := htriv _ (hrpos (m + 2)) (hrR (m + 2))
    obtain ⟨w, hw, hwG, hτw⟩ := exists_eq_mul_of_isTrivialisation hG hU (hWo (m + 1))
      ((hWcov (m + 1)).trans hcov) hτ
      (hσ.mono fun x hx => ⟨(hstep _ _ (lt_add_one (m + 1))).trans hx.1, hx.2⟩)
    obtain ⟨v, hv, hvG, hvw⟩ := exists_extension_punctured (hrpos (m + 1)).le
      (hstep _ _ (lt_add_one m)) (hrR m) hw (S := (G : Set 𝔸))
      fun x h1 h2 => hwG x ⟨h1, h2⟩
    exact ⟨_, hσ.mul_left (hv.mono (hWcov (m + 2)))
      fun x hx => hvG x (hWcov (m + 2) hx).1 hx.2,
      fun a x hx hxW hxa => by rw [hvw x hx, hτw a x ⟨hxW, hxa⟩]⟩
  choose next hnext₁ hnext₂ using hnext
  obtain ⟨τ₀, hτ₀⟩ := htriv _ (hrpos 1) (hrR 1)
  let seq : (m : ℕ) → {τ : κ → E → 𝔸 // IsTrivialisation G U g (W (m + 1)) τ} :=
    fun m => Nat.rec ⟨τ₀, hτ₀⟩ (fun k p => ⟨next k p.1 p.2, hnext₁ k p.1 p.2⟩) m
  have hseq : ∀ a x, x ∈ U a → ‖x‖ < R → ∀ m, r m ≤ ‖x‖ → ∀ k, m ≤ k →
      (seq k).1 a x = (seq m).1 a x := by
    intro a x hxa hxR m hm k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [← ih]
      have hkm : r k ≤ ‖x‖ :=
        (hk.lt_or_eq.elim (fun h => (hstep m k h).le) (fun h => h ▸ le_rfl)).trans hm
      exact hnext₂ k _ (seq k).2 a x hkm ⟨(hstep _ _ (lt_add_one k)).trans_le hkm, hxR⟩ hxa
  have hex : ∀ x : E, x ≠ 0 → ∃ m, r m < ‖x‖ := fun x hx => by
    obtain ⟨m, hm⟩ := exists_nat_gt (R / ‖x‖)
    refine ⟨m, ?_⟩
    have hxp := norm_pos_iff.2 hx
    simp only [hr]
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hxp] at hm
    nlinarith
  let N : E → ℕ := fun x => if hx : x ≠ 0 then Nat.find (hex x hx) else 0
  have hval : ∀ a x, x ∈ U a → ‖x‖ < R → x ≠ 0 → ∀ m, r m < ‖x‖ →
      (seq (N x)).1 a x = (seq m).1 a x := by
    intro a x hxa hxR hx m hm
    have hN : r (N x) < ‖x‖ := by
      simp only [N, dif_pos hx]
      exact Nat.find_spec (hex x hx)
    have hle : N x ≤ m := by
      simp only [N, dif_pos hx]
      exact Nat.find_le hm
    exact (hseq a x hxa hxR _ hN.le m hle).symm
  refine ⟨fun a x => (seq (N x)).1 a x, fun a x hx => ?_, fun a x hx => ?_, fun a b x hx => ?_⟩
  · obtain ⟨m, hm⟩ := hex x hx.1.1
    have hO : IsOpen (W m ∩ U a) := (hWo m).inter (hU a)
    have hsub : W m ∩ U a ⊆ W (m + 1) ∩ U a :=
      fun y hy => ⟨⟨(hstep _ _ (lt_add_one m)).trans hy.1.1, hy.1.2⟩, hy.2⟩
    have h1 := (((seq m).2.contDiffOn a).mono hsub).contDiffAt (hO.mem_nhds ⟨⟨hm, hx.1.2⟩, hx.2⟩)
    exact (h1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (hO.mem_nhds ⟨⟨hm, hx.1.2⟩, hx.2⟩)
      fun y hy => hval a y hy.2 hy.1.2 (hWcov m hy.1).1 m hy.1.1)).contDiffWithinAt
  · obtain ⟨m, hm⟩ := hex x hx.1.1
    rw [hval a x hx.2 hx.1.2 hx.1.1 m hm]
    exact (seq m).2.mem a x ⟨⟨(hstep _ _ (lt_add_one m)).trans hm, hx.1.2⟩, hx.2⟩
  · obtain ⟨m, hm⟩ := hex x hx.1.1
    rw [hval a x hx.2.1 hx.1.2 hx.1.1 m hm, hval b x hx.2.2 hx.1.2 hx.1.1 m hm]
    exact (seq m).2.mul_eq a b x ⟨⟨(hstep _ _ (lt_add_one m)).trans hm, hx.1.2⟩, hx.2⟩

end GaugePatching
