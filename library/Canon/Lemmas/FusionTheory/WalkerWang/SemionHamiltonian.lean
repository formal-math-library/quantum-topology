/-
The Walker–Wang Hamiltonian of the semions on the theta graph.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.SemionTheta

/-!
# The Hamiltonian of the semions on the theta graph

With the wound loop as its one plaquette the Hamiltonian of the semions has the energy
`-5 / 2` at the vacuum, both vertices and half of the plaquette operator, moves the vacuum to
the loop with the coefficient `I / 2` and vanishes on a configuration whose labels do not fuse.
-/

namespace FusionTheory

namespace WalkerWangTest

open CombinatorialMapB CombinatorialMapB.ThetaSphere Matrix

set_option synthInstance.maxSize 2000

/-- The vacuum slides round every corner without a phase. -/
theorem slide_vacuum (d : Fin 6) : IsCol (semion.slideMatrix thetaSphere thetaBranching 1 d)
    (st 1 1, st 1 1) (st 1 1, st 1 1) 1 := by
  intro Z
  rw [slideMatrix]
  fin_cases d <;>
    simp +decide [Matrix.sum_apply, Fintype.sum_sigma, Fintype.sum_prod_type, sum_V_semion,
      UnitsInt.univ, st, Finset.sum_insert, semion_F, semionCocycle, qdim_semion,
      Matrix.single_apply, eq_comm (a := Z)] <;> rfl

/-- The vacuum swings across every leg without a phase. -/
theorem cross_vacuum (d : Fin 6) (top back : Bool) :
    IsCol (semion.crossMatrix semionBraiding thetaSphere thetaBranching 1 d top back)
      (st 1 1) (st 1 1) 1 := by
  intro Z
  rw [crossMatrix]
  simp only [topologicalSpin_semionBraiding]
  fin_cases d <;> cases top <;> cases back <;>
    simp +decide [Matrix.sum_apply, sum_V_semion, UnitsInt.univ, st, Finset.sum_insert,
      semionBraiding, semionPhase, Matrix.single_apply,
      eq_comm (a := Z)] <;> rfl

/-- Half of the plaquette operator of the wound loop keeps the vacuum. -/
theorem curlSystem_diagonal :
    (semion.walkerWangPlaquette semionBraiding thetaSphere thetaBranching curlSystem 0
      (EuclideanSpace.single (config ![1, 1, 1]) 1)).ofLp (config ![1, 1, 1]) = 1 / 2 := by
  obtain ⟨-, hv, -⟩ := curl_loop
  have hcol : ∀ l, IsCol ((List.map (semion.stepMatrix semionBraiding thetaSphere thetaBranching
      curlSystem 0 1) l).reverse.prod)
      (onLoop semion thetaSphere curlSystem 0 (fun _ => st 1 1) (st 1 1))
      (onLoop semion thetaSphere curlSystem 0 (fun _ => st 1 1) (st 1 1)) 1 := by
    intro l
    induction l with
    | nil => exact isCol_nil _ _
    | cons a l ih =>
      have ha : IsCol (semion.stepMatrix semionBraiding thetaSphere thetaBranching curlSystem 0 1 a)
          (onLoop semion thetaSphere curlSystem 0 (fun _ => st 1 1) (st 1 1))
          (onLoop semion thetaSphere curlSystem 0 (fun _ => st 1 1) (st 1 1)) 1 := by
        rcases a with d | ⟨d, top, back⟩
        · exact isCol_inl semion semionBraiding thetaSphere thetaBranching curlSystem 0 rfl hv
            (fun _ _ => rfl) (slide_vacuum d)
        · exact isCol_inr semion semionBraiding thetaSphere thetaBranching curlSystem 0
            (cross_vacuum d top back)
      simpa using isCol_steps _ ha ih
  have hs : states ![1, 1, 1] = fun _ : Fin 2 => st 1 1 := rfl
  rw [walkerWangPlaquette, qdim_sum_semion]
  simp only [UnitsInt.univ, _root_.smul_apply, _root_.add_apply,
    Finset.sum_insert (by decide : (1 : ℤˣ) ∉ ({-1} : Finset ℤˣ)), Finset.sum_singleton,
    qdim_semion, Complex.ofReal_one, one_smul, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, loopOp_entry curlSystem 0 ![1, 1, 1] ![1, 1, 1] (by decide)
      (by decide) (fun _ _ => rfl) rfl]
  have h1 : (1 : ℤˣ) * (![1, 1, 1] : Fin 3 → ℤˣ) 0 = (![1, 1, 1] : Fin 3 → ℤˣ) 0 := one_mul _
  have h2 : ¬ (-1 : ℤˣ) * (![1, 1, 1] : Fin 3 → ℤˣ) 0 = (![1, 1, 1] : Fin 3 → ℤˣ) 0 := by decide
  simp only [sum_V_semion, dif_pos h1, dif_neg h2, add_zero]
  have e : (⟨1, (![1, 1, 1] : Fin 3 → ℤˣ) 0, (![1, 1, 1] : Fin 3 → ℤˣ) 0, ⟨h1⟩⟩ :
      Σ a b c, semion.V a b c) = st 1 1 := semion_state_ext rfl rfl
  rw [e, transferMatrix, hs, hcol _, if_pos rfl]
  push_cast
  ring

/-- The wound loop kills a configuration whose labels do not fuse. -/
theorem curlSystem_not_fusing (l : Fin 3 → ℤˣ) (hl : ¬ l 1 * l 0 = l 2) :
    semion.walkerWangPlaquette semionBraiding thetaSphere thetaBranching curlSystem 0
      (EuclideanSpace.single (config l) 1) = 0 := by
  obtain ⟨-, hv, -⟩ := curl_loop
  have h0 : ∀ s, semion.walkerWangLoopOp semionBraiding thetaSphere thetaBranching curlSystem 0 s
      (EuclideanSpace.single (config l) 1) = 0 := by
    intro s
    refine PiLp.ext fun c' => ?_
    rw [walkerWangLoopOp, toEuclideanCLM_single]
    simp only [Matrix.of_apply]
    split_ifs
    · refine Finset.sum_eq_zero fun X' _ => Finset.sum_eq_zero fun X _ =>
        Finset.sum_eq_zero fun ψ _ => if_neg fun hX => hl ?_
      refine (isAdmissibleAt_config_iff l 0).1 fun r hr hroot => ⟨X ⟨0, hv 0⟩, ?_⟩
      have hroot' : thetaSphere.IsRoot thetaBranching.1 r := hroot.resolve_right fun h =>
        h 2 (by decide) (by decide)
      exact (hX ⟨0, hv 0⟩ r hr hroot').2
    · rfl
  simp [walkerWangPlaquette, h0]

/-- The entries of the Hamiltonian of the semions with the wound loop as its plaquette: the
energy of the vacuum, the coefficient that creates a loop and the energy of configurations whose
labels do not fuse. -/
theorem walkerWangHamiltonian_semion :
    (semion.walkerWangHamiltonian semionBraiding thetaSphere thetaBranching curlSystem
      (EuclideanSpace.single (config ![1, 1, 1]) 1)).ofLp (config ![1, 1, 1]) = -5 / 2 ∧
    (semion.walkerWangHamiltonian semionBraiding thetaSphere thetaBranching curlSystem
      (EuclideanSpace.single (config ![1, 1, 1]) 1)).ofLp (config ![-1, -1, 1]) =
        Complex.I / 2 ∧
    ∀ l : Fin 3 → ℤˣ, ¬ l 1 * l 0 = l 2 →
      semion.walkerWangHamiltonian semionBraiding thetaSphere thetaBranching curlSystem
        (EuclideanSpace.single (config l) 1) = 0 := by
  have hfuse : (![1, 1, 1] : Fin 3 → ℤˣ) 1 * (![1, 1, 1] : Fin 3 → ℤˣ) 0 =
      (![1, 1, 1] : Fin 3 → ℤˣ) 2 := by decide
  have hne : config ![-1, -1, 1] ≠ config ![1, 1, 1] := fun hc => by
    have := congrArg (fun c => semion.dartLabel thetaSphere c 0) hc
    exact absurd this (by decide)
  refine ⟨?_, ?_, fun l hl => ?_⟩
  · simp only [walkerWangHamiltonian, _root_.sub_apply, _root_.neg_apply, _root_.add_apply,
      Fin.sum_univ_two, Fin.sum_univ_one, vertexProj_config, if_pos hfuse, WithLp.ofLp_sub,
      WithLp.ofLp_neg, WithLp.ofLp_add, Pi.sub_apply, Pi.neg_apply, Pi.add_apply,
      curlSystem_diagonal]
    simp
    norm_num
  · simp only [walkerWangHamiltonian, _root_.sub_apply, _root_.neg_apply, _root_.add_apply,
      Fin.sum_univ_two, Fin.sum_univ_one, vertexProj_config, if_pos hfuse, WithLp.ofLp_sub,
      WithLp.ofLp_neg, WithLp.ofLp_add, Pi.sub_apply, Pi.neg_apply, Pi.add_apply,
      curlSystem_entry]
    simp [hne]
    ring
  · simp only [walkerWangHamiltonian, _root_.sub_apply, _root_.neg_apply, _root_.add_apply,
      Fin.sum_univ_two, Fin.sum_univ_one, vertexProj_config, if_neg hl,
      curlSystem_not_fusing l hl]
    simp

end WalkerWangTest

end FusionTheory
