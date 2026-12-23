/-
Flags spanned by points of a curve and their limits under the powers of a matrix.
-/
import Canon.Lemmas.FurtherNotions.Anosov.HyperconvexLift

/-!
# Clusters of points

Points of a hyperconvex curve span a flag that the powers of a matrix carry to its attracting flag,
if they are in general position to the repelling one; such points exist in any given infinite sets.

## Main results

* `FurtherNotions.Anosov.exists_generic_points`
* `FurtherNotions.Anosov.tendsto_pow_smul`
-/

open Matrix Topology Filter FockGoncharov GarsideBaxter.HigherTeichmuller
open scoped MatrixGroups

namespace FurtherNotions.Anosov

variable {m : ℕ}

/-- **Points in general position.**  If the values of the curve `w` at distinct parameters are
independent, there are parameters in given infinite sets for which the leading minors of the matrix
of their values, in the frame `g`, do not vanish. -/
theorem exists_generic_points {w : ℝ → Fin m → ℝ} {J : Set ℝ}
    (hw : ∀ t : Fin m → ℝ, Function.Injective t → (∀ i, t i ∈ J) → (curveMatrix w t).det ≠ 0)
    (g : GL (Fin m) ℝ) {I : ℕ → Set ℝ} (hI : ∀ j, (I j).Infinite) (hIJ : ∀ j, I j ⊆ J) (n : ℕ)
    (hn : n ≤ m) : ∃ t : ℕ → ℝ, (∀ j, t j ∈ I j) ∧ ∀ k (hk : k ≤ n),
      ((g.val * curveMatrix w fun j : Fin k => t j).submatrix (Fin.castLE (hk.trans hn)) id).det ≠
        0 := by
  induction n with
  | zero =>
    choose t ht using fun j => (hI j).nonempty
    refine ⟨t, ht, fun k hk => ?_⟩
    obtain rfl := Nat.le_zero.1 hk
    simp
  | succ n ih =>
    obtain ⟨t, ht, hk⟩ := ih (Nat.le_of_succ_le hn)
    let N : Fin (n + 1) → ℝ := fun i =>
      ((g.val * curveMatrix w fun j : Fin n => t j).submatrix (Fin.castLE hn ∘ i.succAbove) id).det
    have hdet : ∀ s, ((g.val * curveMatrix w fun j : Fin (n + 1) =>
        Function.update t n s j).submatrix (Fin.castLE hn) id).det =
          ∑ i : Fin (n + 1), (-1) ^ ((i : ℕ) + n) * N i * (g.val *ᵥ w s) (Fin.castLE hn i) := by
      intro s
      rw [det_succ_column _ (Fin.last n)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, mul_assoc, mul_comm (N i)]
      congr 2
      · simp [mul_curveMatrix_apply]
      · simp only [N]
        congr 1
        ext a b
        simp [mul_curveMatrix_apply, Function.update_of_ne b.2.ne]
    have hex : ∃ s ∈ I n, ((g.val * curveMatrix w fun j : Fin (n + 1) =>
        Function.update t n s j).submatrix (Fin.castLE hn) id).det ≠ 0 := by
      by_contra! h
      simp only [hdet] at h
      let σ : Fin m → ℝ := fun i => (hI n).natEmbedding _ i
      let c : Fin m → ℝ := ∑ i, Pi.single (Fin.castLE hn i) ((-1) ^ ((i : ℕ) + n) * N i)
      have hc : c = 0 := by
        refine eq_zero_of_vecMul_eq_zero (M := g.val * curveMatrix w σ) ?_ (funext fun k => ?_)
        · rw [det_mul]
          refine mul_ne_zero (g.isUnit.map detMonoidHom).ne_zero (hw σ (fun i j hij => Fin.ext ?_)
            fun i => hIJ n ((hI n).natEmbedding _ i).2)
          exact ((hI n).natEmbedding _).injective (Subtype.ext hij)
        · have h1 := h (σ k) ((hI n).natEmbedding _ k).2
          simp only [c, sum_vecMul, Finset.sum_apply, single_vecMul]
          exact h1
      have h1 := congrFun hc (Fin.castLE hn (Fin.last n))
      simp only [c, Finset.sum_apply, Pi.single_apply, (Fin.castLE_injective hn).eq_iff,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.zero_apply] at h1
      refine hk n le_rfl ?_
      have h2 : N (Fin.last n) = 0 := (mul_eq_zero.1 h1).resolve_left (by simp)
      simp only [N, Fin.succAbove_last] at h2
      exact h2
    obtain ⟨s, hs, hs0⟩ := hex
    refine ⟨Function.update t n s, fun j => ?_, fun k hkn => ?_⟩
    · rcases eq_or_ne j n with rfl | hj
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hj]
        exact ht j
    · rcases hkn.eq_or_lt with rfl | hkn
      · exact hs0
      · convert hk k (Nat.lt_succ_iff.1 hkn) using 5
        exact funext fun j => Function.update_of_ne (by omega) _ _

/-- **The attracting flag.**  The powers of `A`, diagonal with falling absolute values in the frame
`g`, carry every flag in general position to the attracting one. -/
theorem tendsto_pow_smul {A g B : GL (Fin m) ℝ} {d : Fin m → ℝ}
    (hd : (g * A * g⁻¹).val = diagonal d) (hanti : StrictAnti fun i => |d i|)
    (hB : ∀ k (hk : k ≤ m),
      ((g.val * B.val).submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0) :
    Tendsto (fun n : ℕ => A ^ n • B • plusFlag m) atTop (𝓝 (g⁻¹ • plusFlag m)) := by
  obtain ⟨u, hu, hu1, hgB⟩ := exists_eq_smul_minusFlag (x := revFrame * (g * B)) fun k hk => by
    rw [leadingMinor, Units.val_mul, coe_revFrame_mul]
    simpa [Function.comp_def] using hB k hk
  let L : GL (Fin m) ℝ := revFrame * u * revFrame
  have hL : ∀ i j, L i j = u i.rev j.rev := fun i j => by
    rw [mul_revFrame_apply, revFrame_mul_apply]
  have hgB' : g • B • plusFlag m = L • plusFlag m := by
    rw [coe_eq_smul_plusFlag, minusFlag_eq_smul_plusFlag, mul_smul, mul_smul] at hgB
    have h1 := eq_inv_smul_iff.2 hgB
    rw [h1, revFrame_inv]
    simp only [L, mul_smul]
  let D : GL (Fin m) ℝ := g * A * g⁻¹
  have hDn : ∀ n : ℕ, (D ^ n).val = diagonal (d ^ n) := fun n => by
    rw [Units.val_pow_eq_pow_val, hd, diagonal_pow]
  have hDn' : ∀ n : ℕ, (D ^ n).val.IsDiag := fun n => hDn n ▸ isDiag_diagonal _
  have h1 : ∀ n : ℕ, A ^ n • B • plusFlag m =
      g⁻¹ • ((D ^ n * L * (D ^ n)⁻¹ : GL (Fin m) ℝ) : RealFlag m) := by
    intro n
    have h2 : (D ^ n)⁻¹ • plusFlag m = plusFlag m :=
      inv_smul_eq_iff.2 (smul_plusFlag_of_isDiag (hDn' n)).symm
    rw [coe_eq_smul_plusFlag, mul_smul, h2, mul_smul, ← hgB', conj_pow]
    simp only [mul_smul, inv_smul_smul]
  have h2 : Tendsto (fun n : ℕ => D ^ n * L * (D ^ n)⁻¹) atTop (𝓝 1) := by
    refine isInducing_coe.tendsto_nhds_iff.2 <|
      tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    simp only [Function.comp_apply, conj_apply_of_isDiag (hDn' _), hDn, diagonal_apply_eq,
      Pi.pow_apply, hL, Units.val_one]
    have hd0 : ∀ k, d k ≠ 0 := fun k => by
      have h3 := apply_self_ne_zero_of_isDiag (hDn' 1) k
      rwa [hDn, diagonal_apply_eq, pow_one] at h3
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [one_apply_ne hij.ne]
      refine tendsto_const_nhds.congr fun n => ?_
      have h3 : u i.rev j.rev = 0 := hu (Fin.rev_lt_rev.2 hij)
      rw [h3, mul_zero, zero_div]
    · rw [one_apply_eq]
      refine tendsto_const_nhds.congr fun n => ?_
      rw [hu1, mul_one, div_self (pow_ne_zero n (hd0 i))]
    · rw [one_apply_ne hij.ne']
      have h3 : |d i / d j| < 1 := by
        rw [abs_div, div_lt_one (abs_pos.2 (hd0 j))]
        exact hanti hij
      have h4 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h3).mul_const (u i.rev j.rev)
      rw [zero_mul] at h4
      refine h4.congr fun n => ?_
      rw [div_pow, div_mul_eq_mul_div]
  simp only [h1]
  exact ((QuotientGroup.continuous_mk.tendsto _).comp h2).const_smul _

end FurtherNotions.Anosov
