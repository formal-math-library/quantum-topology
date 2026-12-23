/-
The square of the differential modulo two over orbifolds without vertices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.DifferentialSquare
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.RegularCylinder

/-!
# The square of the differential without vertices

If the local groups of a closed three-orbifold have at most two elements, then the dimensions of its
trajectories are differences of degrees of their limits modulo four.  The trajectories that the
differential counts have dimension one, so two of them never lead back to where they start.  With
this the square of the differential modulo two is zero.

## Main results

* `FurtherProofs.Orbifold.ModTwoSlice.exists_degree`: the differential lowers a degree by one.
* `FurtherProofs.Orbifold.ModTwoSlice.differential_mul_self_of_isLocallyDouble`: **the square of
  the differential** is zero if there are no vertices.
-/

open scoped Manifold
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle
open SliceDatum (limits)

/-- **Counted trajectories** have the dimension one. -/
private theorem exists_isSolutionOn {N : SliceDatum (𝓡 3)} [ConnectedSpace N.Slice]
    (hN : N.term.IsRegular) {c : N.CriticalClass → N.CriticalClass → ℝ}
    (h : N.cylinder.HasIndices N.perturbation fun z => c (z (.inl 0)) (z (.inr 0)))
    {n : N.CriticalClass → N.CriticalClass → ZMod 2} (ho : SliceDatum.IsCountModTwo n)
    {s t : N.CriticalClass} {S : SliceTerm N.bundle} (hS : N.IsClock S t) (hst : s ≠ t)
    (hn : n s t ≠ 0) : ∃ B, N.term.IsSolutionOn univ B ∧
      B ∈ N.cylinder.between (fun _ => s) (fun _ => t) ∧
        4 * N.bundle.cylinder.charge B + c s t = 1 := by
  have hN' (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum (𝓡 3)).term.IsRegular := by
    rcases k with k | k <;> exact hN
  have hC (k : Fin 1 ⊕ Fin 1) :
      ConnectedSpace (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum (𝓡 3)).Slice := by
    rcases k with k | k <;> exact inferInstanceAs (ConnectedSpace N.Slice)
  obtain ⟨ρ, hρ⟩ := (ho.outgoing hS.isIndicator).exists
  obtain ⟨-, h1⟩ := hρ ρ ⟨by linarith, by linarith⟩ (ρ + 1) (lt_add_one ρ) s t
  have hst' : s ∈ ({t}ᶜ : Set N.CriticalClass) := hst
  rw [indicator_of_mem hst', indicator_of_notMem (by simp), Pi.one_apply, sub_zero, one_mul] at h1
  rw [← h1] at hn
  set f := fun (_ : Unit) A => N.cylinder.clock (k := .inr 0) S ρ (ρ + 1) A - ρ
  obtain ⟨z, ⟨hz, hzst⟩, L', hL', e, he⟩ : ∃ z ∈ ((N.family Unit).problem f).solutions
      {z | z.2 ∈ N.cylinder.withLimits (limits s t)}, ((N.family Unit).problem f).IsRegular z := by
    by_contra! h0
    exact hn ((congrArg Int.cast (finsum_eq_zero_of_forall_eq_zero fun z =>
      if_neg (h0 _ z.out.2))).trans Int.cast_zero)
  have hf : N.bundle.cylinder.theory.IsCondition f :=
    (N.cylinder.isCondition_clock (k := .inr 0) S (lt_add_one ρ) Unit).comp
      (f := fun p => p.2 - ρ) (contDiff_snd.sub contDiff_const)
  obtain ⟨d, ⟨L, hL, -, hd⟩, hd'⟩ := h.exists_hasDimension (P := N.family Unit) (f := f) hN'
    (N.isAdapted_family Unit) hf (fun _ => .one) hz.isField hz.equation_eq_zero hzst
  have hd0 : d = 0 := by
    rw [← hd, hL.eq hL', ← he]
    exact LinearEquiv.index_eq_zero (e := e.toLinearEquiv)
  refine ⟨z.2, (SliceDatum.equation_family_eq_zero_iff_isSolutionOn hz.isField.1).1
    hz.equation_eq_zero, (SliceDatum.between_eq s t).symm ▸ hzst, ?_⟩
  rw [hd0, Int.cast_zero, finrank_zero_of_subsingleton, finrank_self, Nat.cast_zero, add_zero,
    Nat.cast_one] at hd'
  exact sub_eq_zero.1 hd'.symm

namespace ModTwoSlice

/-- **The differential lowers a degree** modulo four by one if there are no vertices. -/
theorem exists_degree (N : ModTwoSlice) (hM : IsLocallyDouble (𝓡 3) N.datum.Slice) :
    ∃ δ : N.Generator → ZMod 4, ∀ s t, N.differential s t ≠ 0 → δ s - δ t = 1 := by
  have hN (k : Fin 1 ⊕ Fin 1) : (Sum.elim (fun _ => N.datum) (fun _ => N.datum) k :
      SliceDatum (𝓡 3)).term.IsRegular := by
    rcases k with k | k <;> exact N.isRegular
  have hC (k : Fin 1 ⊕ Fin 1) : ConnectedSpace (Sum.elim (fun _ => N.datum) (fun _ => N.datum) k :
      SliceDatum (𝓡 3)).Slice := by
    rcases k with k | k <;> exact N.connectedSpace
  obtain ⟨-, c, -, hc, hca, -⟩ := N.datum.cylinder.exists_hasIndices hN
    (N.datum.isCylindrical_family Unit).isAdapted fun k => SliceDatum.isAdapted_family _ Unit
  obtain ⟨δ, hδ⟩ := SliceDatum.exists_isDegree N.isRegular (hc (.inl 0)) hM.hasIndexStep dvd_rfl
    (hca (.inl 0))
  refine ⟨δ, fun s t hst => ?_⟩
  obtain ⟨S, -, hS⟩ := N.exists_isSmoothTerm_isClock t
  obtain ⟨B, hB, hB', h1⟩ := exists_isSolutionOn N.isRegular (hc (.inl 0)) N.isCount hS
    (fun h => hst (h ▸ N.differential_self s)) hst
  rw [← hδ hB hB' (d := 1) (by rw [h1, Nat.cast_one]), Nat.cast_one]

/-- **The diagonal of the square** of the differential is zero if there are no vertices. -/
theorem differential_mul_self_apply_self (N : ModTwoSlice)
    (hM : IsLocallyDouble (𝓡 3) N.datum.Slice) (s : N.Generator) :
    (N.differential * N.differential) s s = 0 := by
  obtain ⟨δ, hδ⟩ := N.exists_degree hM
  refine Finset.sum_eq_zero fun t _ => ?_
  by_contra h
  have h1 := congrArg₂ (· + ·) (hδ s t (left_ne_zero_of_mul h)) (hδ t s (right_ne_zero_of_mul h))
  rw [sub_add_sub_cancel, sub_self] at h1
  exact absurd h1 (by decide)

/-- **The square of the differential** is zero if there are no vertices and the trajectories of
dimension two are regular. -/
theorem differential_mul_self_of_isLocallyDouble (N : ModTwoSlice)
    (hM : IsLocallyDouble (𝓡 3) N.datum.Slice)
    (h : N.datum.cylinder.IsRegularUpTo N.datum.perturbation 2) :
    N.differential * N.differential = 0 := by
  ext s t
  obtain rfl | hst := eq_or_ne s t
  · exact N.differential_mul_self_apply_self hM s
  · exact N.differential_mul_self_apply h hst

end ModTwoSlice

end FurtherProofs.Orbifold
