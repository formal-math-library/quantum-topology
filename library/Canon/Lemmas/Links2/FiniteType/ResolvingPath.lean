/-
Perturbation of singular links of closed curves along one parameter.
-/
import Canon.Lemmas.Vassiliev.Perturbation
import Canon.Lemmas.Vassiliev.Pushoff

/-!
# Opening all double points along one parameter

`Vassiliev.Perturbation.exists_pos_forall_abs_le` treats families of closed curves in which each
double point has a deformation parameter of its own.  Here all double points are opened at once,
along one parameter.  Near the double points the one-parameter family is spread out over as many
parameters as there are double points, by a partition of unity on the parametrising circles.
-/

namespace Published2.FiniteType

open scoped ContDiff Topology
open Real Filter Set Vassiliev.Pushoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c k : ℕ}

/-- The function on the parametrising circles which is `1` at the two parameter points of the
`l`-th double point and vanishes at those of the others. -/
private noncomputable def weight (br : Fin k → Bool → Fin c × ℝ) (r : ℝ) (l : Fin k) (i : Fin c)
    (t : ℝ) : ℝ :=
  ∑ b, if (br l b).1 = i then bump r (br l b).2 t else 0

private theorem contDiff_weight (br : Fin k → Bool → Fin c × ℝ) (r : ℝ) (l : Fin k) (i : Fin c) :
    ContDiff ℝ ∞ (weight br r l i) := by
  refine ContDiff.sum fun b _ => ?_
  split_ifs
  · exact contDiff_bump _ _
  · exact contDiff_const

private theorem weight_add_two_pi (br : Fin k → Bool → Fin c × ℝ) (r : ℝ) (l : Fin k) (i : Fin c)
    (t : ℝ) : weight br r l i (t + 2 * π) = weight br r l i t := by
  have h : ∀ x, bump r x (t + 2 * π) = bump r x t := fun x => by
    simpa using bump_add_int_mul r x t 1
  simp only [weight, h]

private theorem exists_weight (br : Fin k → Bool → Fin c × ℝ)
    (hbr : ∀ l b l' b', ((br l b).1 = (br l' b').1 ∧
      ∃ m : ℤ, (br l b).2 - (br l' b').2 = m * (2 * π)) → l = l' ∧ b = b') :
    ∃ r : ℝ, ∀ l l' b, weight br r l (br l' b).1 (br l' b).2 = if l = l' then 1 else 0 := by
  obtain ⟨r, hr, hsep⟩ := exists_pos_separation (fun x : Fin k × Bool => br x.1 x.2)
    fun x y h => Prod.ext (hbr _ _ _ _ h).1 (hbr _ _ _ _ h).2
  refine ⟨r / 3, fun l l' b => ?_⟩
  have h0 : ∀ b', (l, b') ≠ (l', b) → (if (br l b').1 = (br l' b).1
      then bump (r / 3) (br l b').2 (br l' b).2 else 0) = 0 := by
    intro b' hne
    split_ifs with h
    · refine bump_eq_zero (by positivity) fun m => ?_
      have := hsep (l', b) (l, b') hne.symm h.symm m
      linarith
    · rfl
  unfold weight
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single b]
    · rw [if_pos rfl, bump_center]
    · exact fun b' _ hb => h0 b' fun h => hb (Prod.ext_iff.1 h).2
    · exact fun h => absurd (Finset.mem_univ b) h
  · exact Finset.sum_eq_zero fun b' _ => h0 b' fun h' => h (Prod.ext_iff.1 h').1

/-- **Opening all double points at once.**  Let `Y τ s` be a family of closed curves, smooth in the
parameter `τ` of a deformation, the time `s` and the parameter of the curves.  Suppose that for
`τ ∈ [0, 1]` the curves `Y τ 0` are immersed with the same `k ≥ 1` double points, which open at
non-zero speed, transversally to the two branches.  Then for small times `s > 0` the curves `Y τ s`
are embedded, for all `τ ∈ [0, 1]`. -/
theorem exists_pos_forall_embedded [FiniteDimensional ℝ E] (hk : 0 < k)
    {Y : ℝ → ℝ → Fin c → ℝ → E} {br : Fin k → Bool → Fin c × ℝ}
    (hY : ∀ i, ContDiff ℝ ∞ fun w : ℝ × ℝ × ℝ => Y w.1 w.2.1 i w.2.2)
    (hper : ∀ τ s i t, Y τ s i (t + 2 * π) = Y τ s i t)
    (hbr : ∀ l b l' b', ((br l b).1 = (br l' b').1 ∧
      ∃ m : ℤ, (br l b).2 - (br l' b').2 = m * (2 * π)) → l = l' ∧ b = b')
    (himm : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i t, deriv (Y τ 0 i) t ≠ 0)
    (hcoin : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p q : Fin c × ℝ, Y τ 0 p.1 p.2 = Y τ 0 q.1 q.2 →
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * π)) ∨
        ∃ j b, (p.1 = (br j b).1 ∧ ∃ m : ℤ, p.2 - (br j b).2 = m * (2 * π)) ∧
          q.1 = (br j !b).1 ∧ ∃ m : ℤ, q.2 - (br j !b).2 = m * (2 * π))
    (hwall : ∀ τ j, Y τ 0 (br j true).1 (br j true).2 = Y τ 0 (br j false).1 (br j false).2)
    (hind : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j, LinearIndependent ℝ ![deriv (Y τ 0 (br j true).1) (br j true).2,
      deriv (Y τ 0 (br j false).1) (br j false).2,
      deriv (fun s => Y τ s (br j true).1 (br j true).2) 0 -
        deriv (fun s => Y τ s (br j false).1 (br j false).2) 0]) :
    ∃ δ > 0, ∀ s, 0 < s → s ≤ δ → ∀ τ ∈ Icc (0 : ℝ) 1, (∀ i t, deriv (Y τ s i) t ≠ 0) ∧
      ∀ p q : Fin c × ℝ, Y τ s p.1 p.2 = Y τ s q.1 q.2 →
        p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * π) := by
  classical
  obtain ⟨r, hr⟩ := exists_weight br hbr
  let X : ℝ → (Fin k → ℝ) → Fin c → ℝ → E := fun τ u i t =>
    ∑ l, weight br r l i t • Y τ (u l) i t + (1 - ∑ l, weight br r l i t) • Y τ (u ⟨0, hk⟩) i t
  have hconst : ∀ τ s, X τ (fun _ => s) = Y τ s := by
    intro τ s
    funext i t
    show ∑ l, weight br r l i t • Y τ s i t + (1 - ∑ l, weight br r l i t) • Y τ s i t = _
    rw [← Finset.sum_smul, ← add_smul, add_sub_cancel, one_smul]
  have hzero : ∀ τ, X τ 0 = Y τ 0 := fun τ => hconst τ 0
  have hbranch : ∀ τ u j b, X τ u (br j b).1 (br j b).2 = Y τ (u j) (br j b).1 (br j b).2 := by
    intro τ u j b
    show ∑ l, weight br r l _ _ • Y τ (u l) _ _ + (1 - ∑ l, weight br r l _ _) • _ = _
    simp only [hr]
    simp
  have hsm : ∀ i, ContDiff ℝ 1 fun w : ℝ × (Fin k → ℝ) × ℝ => X w.1 w.2.1 i w.2.2 := by
    intro i
    have h1 : ∀ l, ContDiff ℝ 1 fun w : ℝ × (Fin k → ℝ) × ℝ => Y w.1 (w.2.1 l) i w.2.2 := fun l =>
      ((hY i).of_le (by simp)).comp (contDiff_fst.prodMk
        (((contDiff_apply ℝ ℝ l).comp (contDiff_fst.comp contDiff_snd)).prodMk
          (contDiff_snd.comp contDiff_snd)))
    have h2 : ∀ l, ContDiff ℝ 1 fun w : ℝ × (Fin k → ℝ) × ℝ => weight br r l i w.2.2 := fun l =>
      ((contDiff_weight br r l i).of_le (by simp)).comp (contDiff_snd.comp contDiff_snd)
    exact (ContDiff.sum fun l _ => (h2 l).smul (h1 l)).add
      ((contDiff_const.sub (ContDiff.sum fun l _ => h2 l)).smul (h1 _))
  obtain ⟨δ, hδ, H⟩ := Vassiliev.Perturbation.exists_pos_forall_abs_le (X := X)
    (T := Icc (0 : ℝ) 1) (br := br) hsm
    (fun τ u i t => by simp only [X, weight_add_two_pi, hper]) isCompact_Icc
    (fun τ hτ i t => by
      rw [hzero]
      exact himm τ hτ i t)
    (fun τ hτ p q h => hcoin τ hτ p q (by rwa [hzero] at h))
    (Eventually.of_forall fun u τ _ j hj => by rw [hbranch, hbranch, hj, hwall])
    (fun τ hτ j => by
      simp only [hbranch, Function.update_self, hzero]
      exact hind τ hτ j)
  refine ⟨δ, hδ, fun s hs hsδ τ hτ => ?_⟩
  obtain ⟨h1, h2, -⟩ := H (fun _ => s) (fun _ => by rwa [abs_of_pos hs]) τ hτ
  rw [hconst] at h1 h2
  refine ⟨h1, fun p q h => ((h2 p q).1 h).resolve_right ?_⟩
  rintro ⟨j, b, h0, -⟩
  exact hs.ne' h0

end Published2.FiniteType
