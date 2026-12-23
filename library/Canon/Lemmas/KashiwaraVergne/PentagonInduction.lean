import Canon.Lemmas.KashiwaraVergne.PentagonTuple
import Canon.Lemmas.KashiwaraVergne.PentagonDegreeTwo
import Canon.Lemmas.KashiwaraVergne.PentagonClosed
import Canon.Lemmas.KashiwaraVergne.TderCohomology

/-!
# Existence in Theorem 7.1 of Alekseev and Torossian

Let `Ψ = exp ψ` be a tangential automorphism in three variables, with `ψ` in `tder K 3` starting
in degree two, that fixes `x + y + z`, satisfies the pentagon equation and has `π(ψ₂) = 1 / 8`
for the part `ψ₂` of degree two of `ψ`. Then `Ψ` is the pentagon solution
`Φ_F = (F^{12,3})⁻¹ (F^{1,2})⁻¹ F^{2,3} F^{1,23}` of a tangential automorphism `F = exp u` in
two variables with `u = r / 2 + ⋯` (`KV.exists_pentagonSolution_eq`).

The tuple `u` is the limit of a sequence of approximations that starts with `r / 2`. In the step
(`KV.exists_pentagonSolution_step`), `Φ_F = exp φ` agrees with `Ψ` up to degree `n + 1`; the part
of degree `n + 1` of `ψ - φ` is closed for the differential, hence, by the vanishing of the
cohomology of `tder` in degree three, the differential of a homogeneous tuple `v` in two
variables, and the pentagon solution of `exp (u + v)` agrees with `Ψ` up to degree `n + 2`.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

variable {K : Type*} [Field K] [CharZero K]

/-- The induction step of Theorem 7.1: if `Φ_F` agrees with `Ψ = exp ψ` up to degree `n + 1`,
the tuple of `F` can be corrected by a homogeneous tuple of degree `n + 1` so that they agree up
to degree `n + 2`. -/
theorem exists_pentagonSolution_step {ψ : Fin 3 → Ass K (Fin 3)} (hψ : ψ ∈ tder K 3)
    (hsp : tupleDer ψ (gen 0 + gen 1 + gen 2) = 0) (hπ : piTwo (homTuple 2 ψ) = 1 / 8)
    (hpent : tanExp (ins ![some 0, some 0, some 1, some 2] ψ) *
          tanExp (ins ![some 0, some 1, some 2, some 2] ψ) =
        tanExp (ins ![some 0, some 1, some 2, none] ψ) *
          tanExp (ins ![some 0, some 1, some 1, some 2] ψ) *
          tanExp (ins ![none, some 0, some 1, some 2] ψ))
    {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2)
    (h1 : u - (2 : K)⁻¹ • rTuple K ∈ tupleDegGE K 2 2) {n : ℕ} (hn : 1 ≤ n)
    (h : RaisesDegreeBy (n + 1) (pentagonSolution u - tanExp ψ)) :
    ∃ v ∈ tder K 2, v ∈ tupleHom K 2 (n + 1) ∧
      RaisesDegreeBy (n + 2) (pentagonSolution (u + v) - tanExp ψ) := by
  -- the tuple `φ` of `Φ_F`
  have hφ : pentTuple u ∈ tder K 3 := pentTuple_mem_tder hu
  have hφu : tanExp (pentTuple u) = pentagonSolution u := tanExp_pentTuple hu
  obtain ⟨φ, hφdef⟩ : ∃ φ : Fin 3 → Ass K (Fin 3), φ = pentTuple u := ⟨_, rfl⟩
  rw [← hφdef] at hφ hφu
  -- `ψ - φ` starts in degree `n + 1`
  have hdiff : ψ - φ ∈ tupleDegGE K 3 (n + 1) := by
    refine sub_mem_tupleDegGE_of_raisesDegreeBy hψ hφ ?_
    have e : tanExp ψ - tanExp φ = 0 - (pentagonSolution u - tanExp ψ) := by
      rw [hφu]
      abel
    rw [e]
    exact (raisesDegreeBy_zero (n + 1)).sub h
  -- its part of degree `n + 1` is a cocycle, hence a coboundary
  have hsub : ψ - φ ∈ tder K 3 := Submodule.sub_mem _ hψ hφ
  have hϕt : homTuple (n + 1) (ψ - φ) ∈ tder K 3 := homTuple_mem_tder hsub (n + 1)
  have hϕh : homTuple (n + 1) (ψ - φ) ∈ tupleHom K 3 (n + 1) := homTuple_mem_tupleHom _ _
  have hϕd : dThree (homTuple (n + 1) (ψ - φ)) = 0 :=
    dThree_homTuple_sub_eq_zero hu hφ hψ hφu hsp hpent (Nat.le_add_left 1 n) hdiff
  have hϕπ : n + 1 = 2 → piTwo (homTuple (n + 1) (ψ - φ)) = 0 := by
    intro hn2
    rw [hn2, map_sub, map_sub, hπ, piTwo_of_tanExp_eq_pentagonSolution hu h1 hφ hφu, sub_self]
  obtain ⟨v, hv, hvh, hdv⟩ := exists_dTwo_eq (show 2 ≤ n + 1 by omega) hϕt hϕh hϕd hϕπ
  refine ⟨v, hv, hvh, ?_⟩
  have hvd : v ∈ tupleDegGE K 2 (n + 1) := tupleHom_le_tupleDegGE 2 (n + 1) hvh
  have b1 := raisesDegreeBy_pentagonSolution_sub (tder_le_tupleDegGE_one 2 hu)
    (Nat.le_add_left 1 n) hvd
  have b2 := raisesDegreeBy_tanExp_sub (tder_le_tupleDegGE_one 3 hψ)
    (tder_le_tupleDegGE_one 3 hφ) (Nat.le_add_left 1 n) hdiff
  have b3 := raisesDegreeBy_tupleDer (sub_homTuple_mem_tupleDegGE hdiff)
  have e : pentagonSolution (u + v) - tanExp ψ =
      (pentagonSolution (u + v) - pentagonSolution u - tupleDer (dTwo v)) -
        (tanExp ψ - tanExp φ - tupleDer (ψ - φ)) -
        tupleDer (ψ - φ - homTuple (n + 1) (ψ - φ)) := by
    rw [hdv, tupleDer_sub (ψ - φ), hφu]
    abel
  rw [e]
  exact (b1.sub b2).sub b3

/-- Existence in Theorem 7.1. -/
theorem exists_pentagonSolution_eq {ψ : Fin 3 → Ass K (Fin 3)} (hψ : ψ ∈ tder K 3)
    (h2 : ψ ∈ tupleDegGE K 3 2) (hsp : tupleDer ψ (gen 0 + gen 1 + gen 2) = 0)
    (hπ : piTwo (homTuple 2 ψ) = 1 / 8)
    (hpent : tanExp (ins ![some 0, some 0, some 1, some 2] ψ) *
          tanExp (ins ![some 0, some 1, some 2, some 2] ψ) =
        tanExp (ins ![some 0, some 1, some 2, none] ψ) *
          tanExp (ins ![some 0, some 1, some 1, some 2] ψ) *
          tanExp (ins ![none, some 0, some 1, some 2] ψ)) :
    ∃ u ∈ tder K 2, u - (2 : K)⁻¹ • rTuple K ∈ tupleDegGE K 2 2 ∧
      pentagonSolution u = tanExp ψ := by
  -- the invariant of the induction
  let I : ℕ → (Fin 2 → Ass K (Fin 2)) → Prop := fun m u =>
    u ∈ tder K 2 ∧ u - (2 : K)⁻¹ • rTuple K ∈ tupleDegGE K 2 2 ∧
      RaisesDegreeBy (m + 1) (pentagonSolution u - tanExp ψ)
  -- the start: `u = r / 2`
  have hr : (2 : K)⁻¹ • rTuple K ∈ tder K 2 := Submodule.smul_mem _ _ rTuple_mem_tder
  have hbase : I 1 ((2 : K)⁻¹ • rTuple K) := by
    refine ⟨hr, ?_, ?_⟩
    · rw [sub_self]
      exact Submodule.zero_mem _
    · have b1 := raisesDegreeBy_pentagonSolution_sub (u := (0 : Fin 2 → Ass K (Fin 2)))
        (Submodule.zero_mem _) (le_refl 1) (tder_le_tupleDegGE_one 2 hr)
      have b2 := raisesDegreeBy_tanExp_sub_one (by norm_num : 1 ≤ 2) h2
      have e : pentagonSolution ((2 : K)⁻¹ • rTuple K) - tanExp ψ =
          (pentagonSolution (0 + (2 : K)⁻¹ • rTuple K) - pentagonSolution 0 -
            tupleDer (dTwo ((2 : K)⁻¹ • rTuple K))) - (tanExp ψ - 1) := by
        rw [zero_add, pentagonSolution_zero, map_smul, dTwo_rTuple, smul_zero, tupleDer_zero]
        abel
      rw [e]
      exact b1.sub b2
  -- the step
  have hstep : ∀ (m : ℕ) (u : Fin 2 → Ass K (Fin 2)), I (m + 1) u →
      ∃ u', I (m + 2) u' ∧ u' - u ∈ tupleDegGE K 2 (m + 2) := by
    rintro m u ⟨hu, h1, hraise⟩
    obtain ⟨v, hv, hvh, hraise'⟩ := exists_pentagonSolution_step hψ hsp hπ hpent hu h1
      (Nat.succ_le_succ (Nat.zero_le m)) hraise
    have hvd : v ∈ tupleDegGE K 2 (m + 2) := tupleHom_le_tupleDegGE 2 _ hvh
    refine ⟨u + v, ⟨Submodule.add_mem _ hu hv, ?_, hraise'⟩, ?_⟩
    · have e : u + v - (2 : K)⁻¹ • rTuple K = (u - (2 : K)⁻¹ • rTuple K) + v := by abel
      rw [e]
      exact Submodule.add_mem _ h1 (tupleDegGE_antitone 2 (by omega) hvd)
    · rw [add_sub_cancel_left]
      exact hvd
  -- the sequence of approximations
  choose! f hf using hstep
  let s : ℕ → Fin 2 → Ass K (Fin 2) := fun j =>
    Nat.rec ((2 : K)⁻¹ • rTuple K) (fun j u => f j u) j
  have hs : ∀ j, I (j + 1) (s j) := by
    intro j
    induction j with
    | zero => exact hbase
    | succ j ih => exact (hf j _ ih).1
  have hs' : ∀ j, s (j + 1) - s j ∈ tupleDegGE K 2 (j + 1) := fun j =>
    tupleDegGE_antitone 2 (by omega) (hf j _ (hs j)).2
  -- the limit
  obtain ⟨u, hu⟩ := exists_tuple_limit s hs'
  have hut : u ∈ tder K 2 := mem_tder_of_forall_sub_mem s (fun j => (hs j).1) hu
  refine ⟨u, hut, ?_, ?_⟩
  · have e : u - (2 : K)⁻¹ • rTuple K = (u - s 1) + (s 1 - (2 : K)⁻¹ • rTuple K) := by
      abel
    rw [e]
    exact Submodule.add_mem _ (hu 1) (hs 1).2.1
  · rw [← sub_eq_zero]
    refine eq_zero_of_forall_raisesDegreeBy fun d => ?_
    have hw : u - s d ∈ tupleDegGE K 2 (d + 1) := hu d
    have b1 := raisesDegreeBy_pentagonSolution_sub (tder_le_tupleDegGE_one 2 (hs d).1)
      (Nat.succ_le_succ (Nat.zero_le d)) hw
    rw [add_sub_cancel] at b1
    have hdw : dTwo (u - s d) ∈ tupleDegGE K 3 (d + 1) := by
      rw [dTwo_apply]
      exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
        (ins_mem_tupleDegGE _ hw) (ins_mem_tupleDegGE _ hw)) (ins_mem_tupleDegGE _ hw))
        (ins_mem_tupleDegGE _ hw)
    have b2 := raisesDegreeBy_tupleDer hdw
    have b3 := (hs d).2.2
    have e : pentagonSolution u - tanExp ψ =
        (pentagonSolution u - pentagonSolution (s d) - tupleDer (dTwo (u - s d))) +
          tupleDer (dTwo (u - s d)) + (pentagonSolution (s d) - tanExp ψ) := by abel
    rw [e]
    exact ((b1.mono (by omega)).add (b2.mono (by omega))).add (b3.mono (by omega))

end KV
