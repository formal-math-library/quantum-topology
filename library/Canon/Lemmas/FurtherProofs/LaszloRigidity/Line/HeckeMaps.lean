/-
Maps from flat unitary bundles to modifications of induced bundles at one point.
-/
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Line.Minors
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Line.VectorFunctions
import Mathlib.Data.ZMod.Basic

/-!
# Maps to modifications of induced bundles

A cyclic covering of a closed surface with `N` sheets and a flat line bundle on it give a flat
bundle of rank `N` on the surface.  It is modified at one point, along two of the sheets.  A map
from a flat unitary bundle to the modified bundle is a matrix of functions on the half-plane, with
one row for every sheet.

## Main definitions

* `LaszloRigidity.IsHeckeMap`: maps to the modified bundle.

## Main results

* `LaszloRigidity.IsHeckeMap.sum_norm_minors_moebius`: a transformation moves the minors of the
  sheets.
* `LaszloRigidity.IsHeckeMap.order_minors_nonneg`,
  `LaszloRigidity.IsHeckeMap.neg_one_le_order_minors`: the poles of the minors.
-/

open Complex Set Filter Topology Matrix
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge FurtherTheory.Faithful
open scoped MatrixGroups

noncomputable section

namespace LaszloRigidity

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Minors of matrices of functions -/

section Minors

variable {κ : Type*} {V : ℂ → Matrix α κ ℂ} {z : ℂ}

/-- The minors of meromorphic matrices are meromorphic. -/
theorem meromorphicAt_minors (h : ∀ a l, MeromorphicAt (fun w => V w a l) z) (φ : α → κ) :
    MeromorphicAt (fun w => minors (V w) φ) z := by
  simp only [minors, det_apply]
  refine MeromorphicAt.fun_sum fun s _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact (MeromorphicAt.const _ _).fun_mul (MeromorphicAt.fun_prod fun a _ => h _ _)

/-- The minors of matrices without poles have no poles. -/
theorem meromorphicOrderAt_minors_nonneg (h : ∀ a l, MeromorphicAt (fun w => V w a l) z)
    (h0 : ∀ a l, 0 ≤ meromorphicOrderAt (fun w => V w a l) z) (φ : α → κ) :
    0 ≤ meromorphicOrderAt (fun w => minors (V w) φ) z := by
  choose c hc using fun a l => (tendsto_nhds_iff_meromorphicOrderAt_nonneg (h a l)).2 (h0 a l)
  refine (tendsto_nhds_iff_meromorphicOrderAt_nonneg (meromorphicAt_minors h φ)).1
    ⟨minors (Matrix.of c) φ, ?_⟩
  exact ((continuous_id.matrix_det).tendsto _).comp
    (tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => hc a (φ b))

end Minors

variable {Γ : Type*} [Group Γ] {N : ℕ}

/-- A map from the flat bundle with the multipliers `τ` to the modification at the point `p` of an
induced bundle: the transformation `γ` moves the sheets of the covering by `ε γ`, and acts on the
sheet `j` by the number `u γ j`.  The row of the sheet `0` may have a simple pole at `p`, with the
residue `b` times the row of the sheet `k`. -/
structure IsHeckeMap (ι : Γ →* SL(2, ℝ)) (ε : Γ →* Multiplicative (ZMod N)) (u : Γ → ZMod N → ℂ)
    (τ : Γ → Matrix (Fin N) (Fin N) ℂ) (k : ZMod N) (p b : ℂ)
    (ψ : ℂ → Matrix (ZMod N) (Fin N) ℂ) : Prop where
  meromorphicOn : ∀ j l, MeromorphicOn (fun w => ψ w j l) upperHalfPlaneSet
  apply_moebius : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, ∀ j l,
    (ψ (moebius (ι γ) w) * τ γ) j l = u γ j * ψ w (j + (ε γ).toAdd) l
  order_nonneg : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) p ≠ z) → ∀ j l,
    0 ≤ meromorphicOrderAt (fun w => ψ w j l) z
  order_nonneg_of_ne_zero : ∀ j ≠ 0, ∀ l, 0 ≤ meromorphicOrderAt (fun w => ψ w j l) p
  order_sub_nonneg : ∀ l, 0 ≤ meromorphicOrderAt (fun w => ψ w 0 l - b / (w - p) * ψ w k l) p

namespace IsHeckeMap

variable {ι : Γ →* SL(2, ℝ)} {ε : Γ →* Multiplicative (ZMod N)} {u : Γ → ZMod N → ℂ}
  {τ : Γ → Matrix (Fin N) (Fin N) ℂ} {k : ZMod N} {p b z : ℂ} {ψ : ℂ → Matrix (ZMod N) (Fin N) ℂ}

/-- The minors of some sheets are meromorphic. -/
theorem meromorphicAt_minors (h : IsHeckeMap ι ε u τ k p b ψ) (hz : z ∈ upperHalfPlaneSet)
    (s : α → ZMod N) (φ : α → Fin N) :
    MeromorphicAt (fun w => minors ((ψ w).submatrix s id) φ) z :=
  LaszloRigidity.meromorphicAt_minors (fun _ l => h.meromorphicOn _ l z hz) φ

/-- A transformation moves the sheets. -/
theorem submatrix_moebius (h : IsHeckeMap ι ε u τ k p b ψ)
    (hτ : ∀ γ, τ γ ∈ unitaryGroup (Fin N) ℂ) (γ : Γ) (hz : z ∈ upperHalfPlaneSet)
    (s : α → ZMod N) : ∀ᶠ w in 𝓝[≠] z, (ψ (moebius (ι γ) w)).submatrix s id =
      diagonal (fun a => u γ (s a)) *
        ((ψ w).submatrix (fun a => s a + (ε γ).toAdd) id * star (τ γ)) := by
  filter_upwards [h.apply_moebius γ z hz] with w hw
  have h1 : (ψ (moebius (ι γ) w)).submatrix s id * τ γ = diagonal (fun a => u γ (s a)) *
      (ψ w).submatrix (fun a => s a + (ε γ).toAdd) id := by
    ext a l
    rw [diagonal_mul]
    exact hw (s a) l
  rw [← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, mem_unitaryGroup_iff.1 (hτ γ), Matrix.mul_one]

/-- A transformation moves the lengths of the minors. -/
theorem sum_norm_minors_moebius (h : IsHeckeMap ι ε u τ k p b ψ) (hu : ∀ γ j, ‖u γ j‖ = 1)
    (hτ : ∀ γ, τ γ ∈ unitaryGroup (Fin N) ℂ) (γ : Γ) (hz : z ∈ upperHalfPlaneSet)
    (s : α → ZMod N) : ∀ᶠ w in 𝓝[≠] z,
      ∑ φ, ‖minors ((ψ (moebius (ι γ) w)).submatrix s id) φ‖ ^ 2 =
        ∑ φ, ‖minors ((ψ w).submatrix (fun a => s a + (ε γ).toAdd) id) φ‖ ^ 2 := by
  filter_upwards [h.submatrix_moebius hτ γ hz s] with w hw
  simp only [hw, minors_diagonal_mul, norm_mul, norm_prod, hu, Finset.prod_const_one, one_mul]
  exact sum_norm_minors_mul _ (Unitary.star_mem (hτ γ))

/-- The minors have no pole at the point if the sheet `k` is used with the sheet `0`. -/
theorem order_minors_nonneg (h : IsHeckeMap ι ε u τ k p b ψ) (hp : p ∈ upperHalfPlaneSet)
    (hk : k ≠ 0) {s : α → ZMod N} (hs : Function.Injective s)
    (h0 : ∀ a, s a = 0 → ∃ a', s a' = k) (φ : α → Fin N) :
    0 ≤ meromorphicOrderAt (fun w => minors ((ψ w).submatrix s id) φ) p := by
  by_cases h0' : ∃ a, s a = 0
  · obtain ⟨a, ha⟩ := h0'
    obtain ⟨a', ha'⟩ := h0 a ha
    have haa : a ≠ a' := fun h1 => hk (by rw [← ha', ← h1, ha])
    have h1 : ∀ w, minors ((ψ w).submatrix s id) φ = minors (((ψ w).submatrix s id).updateRow a
        ((ψ w).submatrix s id a + (-(b / (w - p))) • (ψ w).submatrix s id a')) φ := fun w =>
      (minors_updateRow_add_smul _ haa _ φ).symm
    have h2 : ∀ l, (fun w => ((ψ w).submatrix s id a +
        (-(b / (w - p))) • (ψ w).submatrix s id a') l) =
          fun w => ψ w 0 l - b / (w - p) * ψ w k l := fun l => funext fun w => by
      rw [Pi.add_apply, Pi.smul_apply, submatrix_apply, submatrix_apply, ha, ha', smul_eq_mul,
        neg_mul, ← sub_eq_add_neg, id]
    have hmer : MeromorphicAt (fun w => b / (w - p)) p := by fun_prop
    simp only [h1]
    refine meromorphicOrderAt_minors_nonneg (fun i l => ?_) (fun i l => ?_) φ
    · by_cases hi : i = a
      · subst hi
        simp only [updateRow_self, h2]
        exact (h.meromorphicOn _ l p hp).fun_sub (hmer.fun_mul (h.meromorphicOn _ l p hp))
      · simp only [updateRow_ne hi]
        exact h.meromorphicOn _ l p hp
    · by_cases hi : i = a
      · subst hi
        simp only [updateRow_self, h2]
        exact h.order_sub_nonneg l
      · simp only [updateRow_ne hi]
        exact h.order_nonneg_of_ne_zero _ (fun h3 => hi (hs (h3.trans ha.symm))) l
  · push Not at h0'
    exact meromorphicOrderAt_minors_nonneg (fun a l => h.meromorphicOn _ l p hp)
      (fun a l => h.order_nonneg_of_ne_zero _ (h0' a) l) φ

/-- The minors have at most a simple pole at the point. -/
theorem neg_one_le_order_minors (h : IsHeckeMap ι ε u τ k p b ψ) (hp : p ∈ upperHalfPlaneSet)
    (hk : k ≠ 0) {s : α → ZMod N} (hs : Function.Injective s) (φ : α → Fin N) :
    ((-1 : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun w => minors ((ψ w).submatrix s id) φ) p := by
  by_cases h0 : ∀ a, s a = 0 → ∃ a', s a' = k
  · exact le_trans (by exact_mod_cast (by norm_num : (-1 : ℤ) ≤ 0))
      (h.order_minors_nonneg hp hk hs h0 φ)
  push Not at h0
  obtain ⟨a, ha, -⟩ := h0
  have h1 : ∀ w, (w - p) * minors ((ψ w).submatrix s id) φ =
      minors (((ψ w).submatrix s id).updateRow a ((w - p) • (ψ w).submatrix s id a)) φ := fun w =>
    (minors_updateRow_smul _ a _ φ).symm
  have h2 : ∀ l, (fun w => ((w - p) • (ψ w).submatrix s id a) l) = fun w => (w - p) * ψ w 0 l :=
    fun l => funext fun w => by rw [Pi.smul_apply, submatrix_apply, smul_eq_mul, ha, id]
  have hmer : MeromorphicAt (fun w => w - p) p := by fun_prop
  have hmer' : MeromorphicAt (fun w => b / (w - p)) p := by fun_prop
  have h3 : 0 ≤ meromorphicOrderAt (fun w => (w - p) * minors ((ψ w).submatrix s id) φ) p := by
    simp only [h1]
    refine meromorphicOrderAt_minors_nonneg (fun i l => ?_) (fun i l => ?_) φ
    · by_cases hi : i = a
      · subst hi
        simp only [updateRow_self, h2]
        exact hmer.fun_mul (h.meromorphicOn _ l p hp)
      · simp only [updateRow_ne hi]
        exact h.meromorphicOn _ l p hp
    · by_cases hi : i = a
      · subst hi
        simp only [updateRow_self, h2]
        obtain ⟨c, hc⟩ := (tendsto_nhds_iff_meromorphicOrderAt_nonneg
          ((h.meromorphicOn 0 l p hp).fun_sub (hmer'.fun_mul (h.meromorphicOn k l p hp)))).2
          (h.order_sub_nonneg l)
        obtain ⟨c', hc'⟩ := (tendsto_nhds_iff_meromorphicOrderAt_nonneg
          (h.meromorphicOn k l p hp)).2 (h.order_nonneg_of_ne_zero _ hk l)
        have h4 : Tendsto (fun w => w - p) (𝓝[≠] p) (𝓝 0) := by
          have : Tendsto (fun w => w - p) (𝓝 p) (𝓝 (p - p)) := tendsto_id.sub_const p
          rw [sub_self] at this
          exact this.mono_left nhdsWithin_le_nhds
        refine (tendsto_nhds_iff_meromorphicOrderAt_nonneg
          (hmer.fun_mul (h.meromorphicOn 0 l p hp))).1
          ⟨0 * c + b * c', ((h4.mul hc).add (hc'.const_mul b)).congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with w hw
        have := sub_ne_zero.2 hw
        field_simp
        ring
      · simp only [updateRow_ne hi]
        exact h.order_nonneg_of_ne_zero _ (fun h3 => hi (hs (h3.trans ha.symm))) l
  rw [fun_meromorphicOrderAt_mul hmer (h.meromorphicAt_minors hp s φ),
    show meromorphicOrderAt (fun w => w - p) p = 1 from meromorphicOrderAt_id_sub_const] at h3
  generalize meromorphicOrderAt (fun w => minors ((ψ w).submatrix s id) φ) p = n at h3 ⊢
  induction n with
  | top => exact le_top
  | coe n =>
    have h4 : (0 : ℤ) ≤ 1 + n := by exact_mod_cast h3
    exact_mod_cast (by omega : -1 ≤ n)

end IsHeckeMap

end LaszloRigidity

end
