/-
Strings in the bulk whose label is not transparent.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.BulkStrings

/-!
# Strings whose label is not transparent

In a modular category all strings with a label other than the unit violate the two-cells that they
thread. In every braided category this holds for the strings whose label is not transparent: some
loop round such a string has another value than without it, so the sum of all loops round it,
weighted with their dimensions, vanishes.

## Main results

* `FurtherTheorems.WalkerWang.sum_qdim_mul_hopfChar_eq_zero`
* `FurtherTheorems.WalkerWang.BulkPath.plaquetteOp_mul_op_mul_plaquetteOp_of_not_isTransparent`
* `FurtherTheorems.WalkerWang.BulkPath.plaquetteOp_op_eq_zero_of_not_isTransparent`
-/

open LatticeConjectures LatticeConjectures.RegularModel FurtherNotions.BoundaryStrings

universe u

namespace FurtherTheorems.WalkerWang

section Killing

variable {M : Type*} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding} {x : M}

open ComplexOrder in
/-- If the loops with all labels round a string have the values that they have without it, then the
label of the string is transparent. -/
theorem isTransparent_of_forall_hopfChar_eq (h : ∀ a, hopfChar B x a = T.qdim a) :
    IsTransparent B x := by
  intro a c
  have hn c : ‖monodromyPhase B x a c‖ = 1 := by simp [monodromyPhase, B.norm_topologicalSpin]
  have hre c : (Fintype.card (T.V x a c) * T.qdim c * monodromyPhase B x a c : ℂ).re =
      Fintype.card (T.V x a c) * T.qdim c * (monodromyPhase B x a c).re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  have h₁ := congrArg Complex.re ((inv_mul_eq_iff_eq_mul₀
    (Complex.ofReal_ne_zero.2 (T.qdim_pos x).ne')).1 (h a))
  simp only [← Complex.ofReal_mul, ← T.sum_card_V_mul_qdim, Complex.ofReal_re, Complex.re_sum,
    hre] at h₁
  have h₂ := (Finset.sum_eq_sum_iff_of_le fun c _ => mul_le_of_le_one_right
    (mul_nonneg (Nat.cast_nonneg _) (T.qdim_pos c).le)
    ((Complex.re_le_norm _).trans_eq (hn c))).1 h₁ c (Finset.mem_univ c)
  rw [B.R_mul_R]
  cases isEmpty_or_nonempty (T.V x a c) with
  | inl => exact Subsingleton.elim _ _
  | inr =>
    have h₃ := (mul_eq_left₀ (mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (T.qdim_pos c).ne')).1 h₂
    have h₄ := Complex.eq_coe_norm_of_nonneg (Complex.re_eq_norm.1 (h₃.trans (hn c).symm))
    rw [hn, Complex.ofReal_one] at h₄
    exact (congrArg (· • 1) h₄).trans (one_smul _ _)

/-- **The killing property.** The loops round a string whose label is not transparent, weighted with
their dimensions, cancel. -/
theorem sum_qdim_mul_hopfChar_eq_zero (hx : ¬ IsTransparent B x) :
    ∑ a, (T.qdim a : ℂ) * hopfChar B x a = 0 := by
  obtain ⟨b, hb⟩ := not_forall.1 (mt isTransparent_of_forall_hopfChar_eq hx)
  refine (mul_eq_zero.1 ?_).resolve_right (sub_ne_zero.2 hb)
  rw [mul_sub, sub_eq_zero]
  simp only [Finset.sum_mul, mul_assoc, hopfChar_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hs : ∑ a, (T.qdim a : ℂ) * (Fintype.card (T.V a b r) : ℂ) = T.qdim b * T.qdim r := by
    exact_mod_cast Modular.sum_qdim_mul_card_V_first T b r
  simp only [← mul_assoc, ← Finset.sum_mul, hs]
  ring

/-- The values of the small loops round such a string cancel, in both senses. -/
theorem sum_qdim_mul_loopValue_eq_zero (σ : Bool) (hx : ¬ IsTransparent B x) :
    ∑ t, (T.qdim t : ℂ) * loopValue B σ x t = 0 := by
  have h := sum_qdim_mul_hopfChar_eq_zero hx
  cases σ
  · have h' := congrArg star h
    simp only [hopfChar, monodromyPhase] at h'
    simpa [loopValue, FusionTheory.Braiding.monodromy] using h'
  · exact h

end Killing

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {Γ : CombinatorialMapB D V E F} {b : {dir : E → D // Γ.IsBranching dir}}
  {P Q : Type*} {L : PlaquetteCurves Γ P} {K : PlaquetteCurves Γ Q} {i : P → Q}

namespace BulkPath

variable (C : BulkPath L K i) (once : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false →
  y.2.1 = false → Γ.edge x.1 = Γ.edge y.1 → x = y) {s : M} {p : P}
include once

/-- **A string violates the two-cells that it threads** if its label is not transparent. -/
theorem plaquetteOp_mul_op_mul_plaquetteOp_of_not_isTransparent (hs : ¬ IsTransparent B s)
    (hp : p ∈ C.threaded) : L.plaquetteOp T B b p * C.op T B b s * L.plaquetteOp T B b p = 0 := by
  obtain ⟨S, rfl⟩ : ∃ S : Γ.PlaquetteSystem P, ofSystem S = L := ⟨{ L with
    once := fun p m n h₁ h₂ h₃ => once p _ (L.mem_loop_iff_iterate.2 ⟨m, rfl⟩) _
      (L.mem_loop_iff_iterate.2 ⟨n, rfl⟩) h₁ h₂ h₃ }, rfl⟩
  obtain ⟨f, hchord, hjoin, hstart⟩ := C.isSubsystem
  obtain ⟨h₁, h₂, h₃⟩ := (C.mem_threaded p).1 hp
  rw [C.mem_sourceCells] at h₁
  rw [C.mem_targetCells] at h₂
  obtain ⟨n, hn, hc, huniq⟩ := exists_crosses h₃
  obtain ⟨s', σ, hs', h⟩ := StringPath.sum_qdim_loop_mul_op_mul_loop (T := T) (B := B) (b := b)
    hchord hjoin hstart h₁ h₂ (fun x hx => C.isGuided x hx p) hn hc huniq s
  have hs₁ : ¬ IsTransparent B s' := by
    rcases hs' with rfl | rfl
    · exact hs
    · exact fun h => hs (T.dual_dual s ▸ R_dual_mul_R B h)
  simp only [PlaquetteCurves.plaquetteOp, loopOp_ofSystem]
  exact smul_sum_mul_mul_smul_sum_eq_zero _ h (sum_qdim_mul_loopValue_eq_zero σ hs₁)

/-- The operator of a two-cell that such a string threads has the value `0` in the state that the
string makes of a ground state. -/
theorem plaquetteOp_op_eq_zero_of_not_isTransparent (hs : ¬ IsTransparent B s)
    {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hΩ : Ω ∈ L.groundSpace T B b)
    (hp : p ∈ C.threaded) : L.plaquetteOp T B b p (C.op T B b s Ω) = 0 := by
  have h := DFunLike.congr_fun
    (C.plaquetteOp_mul_op_mul_plaquetteOp_of_not_isTransparent once (b := b) hs hp) Ω
  rwa [mul_apply_eq_comp, mul_apply_eq_comp, plaquetteOp_of_mem_groundSpace hΩ] at h

end BulkPath

end FurtherTheorems.WalkerWang
