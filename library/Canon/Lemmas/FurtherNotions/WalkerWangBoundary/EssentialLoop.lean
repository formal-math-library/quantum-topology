/-
The strings on an essential curve and the ground states of a solid torus.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.VacuumString
import Canon.Lemmas.FusionTheory.WalkerWang.VertexIdentities
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.RegularSystems
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.LoopTrace
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.RegularRepresentation

/-!
# The strings on an essential curve

Let the boundary be one torus, and let a further curve, with a disc on it, close the manifold up.
The strings on this curve act on the ground space by the fusion rules, with the traces of the
regular representation, so they move one ground state to an orthonormal basis of the ground space.

## Main results

* `FurtherNotions.WalkerWang.exists_orthonormalBasis_loopOp`
-/

set_option synthInstance.maxSize 1024

namespace FurtherNotions.WalkerWang

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.RegularModel

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M} (B : T.Braiding) {Q : Type*}
  (S : Γ.PlaquetteSystem Q) (b : {dir : E → D // Γ.IsBranching dir})

/-- Strings on one curve multiply by the fusion rules. -/
theorem loopOp_mul_loopOp (q : Q) (s t : M) :
    (ofSystem S).loopOp T B b q s * (ofSystem S).loopOp T B b q t =
      ∑ u, (Fintype.card (T.V s t u) : ℂ) • (ofSystem S).loopOp T B b q u := by
  simp only [loopOp_ofSystem]
  exact walkerWangLoopOp_mul_of_local S.trivalent (isBondGauge_bondGauge B)
    (fusesAtVisits B S.trivalent S) q s t

/-- The adjoint of a string is the string with the dual label. -/
theorem star_loopOp (q : Q) (s : M) :
    star ((ofSystem S).loopOp T B b q s) = (ofSystem S).loopOp T B b q (T.dual s) := by
  simp only [loopOp_ofSystem]
  exact star_walkerWangLoopOp_of_local (isBondGauge_bondGauge B) S.trivalent
    (fusesAtVisits B S.trivalent S) (isUnitaryAtVisits S.trivalent)
    (isTrivialForVacuum S.trivalent) q s

/-- The vacuum string does nothing to admissible states. -/
theorem loopOp_one_apply (q : Q) {w : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hw : ∀ v, T.vertexProj Γ b v w = w) : (ofSystem S).loopOp T B b q T.one w = w := by
  rw [loopOp_ofSystem, walkerWangLoopOp_one B S.trivalent]
  refine PiLp.ext fun c => ?_
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  by_cases hc : w c = 0
  · rw [hc, mul_zero]
  · rw [if_pos, one_mul]
    intro v _
    by_contra hn
    have h := congrArg (fun f => f c) (hw v)
    simp only [vertexProj, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, if_neg hn,
      zero_mul] at h
    exact hc h.symm

/-- **The strings on an essential curve.** Let `K` consist of the curves of `L`, whose outside is
one torus, and one more curve `none`, belong to a closed manifold and run along each edge at most
once. Then the strings on `none` move one ground state to an orthonormal basis of the ground
space. -/
theorem exists_orthonormalBasis_loopOp (hB : B.IsNondegenerate) {P : Type*} [Fintype P]
    {L : PlaquetteCurves Γ P} {K : PlaquetteCurves Γ (Option P)}
    (hL : Nat.card V + Nat.card P + 1 = Nat.card E + Nat.card (Quot L.AreAdjacent))
    (hK : Nat.card V + Nat.card (Option P) = Nat.card E + Nat.card (Quot K.AreAdjacent))
    (hS : ∃ S, ofSystem S = K)
    (hKL : ∀ p, K.plaquetteOp T B b (some p) = L.plaquetteOp T B b p) :
    ∃ e : OrthonormalBasis M ℂ (L.groundSpace T B b),
      ∀ s, K.loopOp T B b none s (e T.one) = e s := by
  have := Fintype.ofFinite (Quot L.AreAdjacent)
  have := Fintype.ofFinite (Quot K.AreAdjacent)
  have hmulK : ∀ s t, K.loopOp T B b none s * K.loopOp T B b none t =
      ∑ u, (Fintype.card (T.V s t u) : ℂ) • K.loopOp T B b none u := by
    obtain ⟨S, rfl⟩ := hS
    exact loopOp_mul_loopOp B S b none
  have hstarK : ∀ s, star (K.loopOp T B b none s) = K.loopOp T B b none (T.dual s) := by
    obtain ⟨S, rfl⟩ := hS
    exact star_loopOp B S b none
  have hone : ∀ w ∈ L.groundSpace T B b, K.loopOp T B b none T.one w = w := by
    obtain ⟨S, rfl⟩ := hS
    exact fun w hw => loopOp_one_apply B S b none fun v =>
      sub_eq_zero.1 ((Submodule.mem_iInf _).1 (Submodule.mem_inf.1 hw).1 v)
  let W : M → Module.End ℂ (L.groundSpace T B b) := fun s =>
    (K.loopOp T B b none s).toLinearMap.restrict fun _ hw => loopOp_none_mem_groundSpace hKL s hw
  have hW : ∀ s w, (W s w : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) =
      K.loopOp T B b none s w := fun _ _ => rfl
  have hone' : W T.one = 1 := LinearMap.ext fun w => Subtype.ext (hone w w.2)
  have hmul : ∀ s t, W s * W t = ∑ u, (Fintype.card (T.V s t u) : ℂ) • W u := fun s t => by
    refine LinearMap.ext fun w => Subtype.ext ?_
    have h := congrArg (fun f => f (w : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)))
      (hmulK s t)
    simp only [mul_apply_eq_comp, _root_.sum_apply, smul_apply] at h
    simpa only [Module.End.mul_apply, hW, LinearMap.sum_apply, LinearMap.smul_apply,
      Submodule.coe_sum, Submodule.coe_smul] using h
  have hadj : ∀ s x y, inner ℂ (W s x) y = inner ℂ x (W (T.dual s) y) := fun s x y => by
    rw [Submodule.coe_inner, Submodule.coe_inner, hW, hW, ← hstarK,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  obtain ⟨e, he⟩ := exists_orthonormalBasis_cyclic (G := L.groundSpace T B b)
    (N := fun s t u => Fintype.card (T.V s t u)) (fun s t u => B.card_V_comm s t u)
    (fun s t u => T.card_V_dual_left s t u) T.dual_dual hone' hmul hadj
    (trace_loopOp_none_eq_sum_card hB hKL hK hL hone) (finrank_groundSpace_eq_card L b hB hL)
  exact ⟨e, fun s => congrArg Subtype.val (he s)⟩

end FurtherNotions.WalkerWang
