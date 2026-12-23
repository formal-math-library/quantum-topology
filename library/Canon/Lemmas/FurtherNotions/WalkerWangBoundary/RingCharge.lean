/-
Rings on the surface and the charge that they enclose.
-/
import Canon.Lemmas.LatticeConjectures.Modular.KirbyColour
import Canon.Lemmas.LatticeConjectures.WalkerWang.Doubling.Locality
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.ClosedString

/-!
# Rings and the charge that they enclose

A closed string on the boundary of a cellulated manifold, a ring, measures the charge that it
encloses. If it cuts the surface of a ball or of a solid torus in two, its values on the ground
states are the quantum dimensions. So they are in every state that agrees with a ground state on
this ring, in particular in one that agrees with it on all operators outside a region inside the
ring: such a state has trivial charge.

## Main results

* `FurtherNotions.WalkerWang.SurfaceString.op_apply_of_mem_groundSpace`: rings on the ground states.
* `FurtherNotions.WalkerWang.SurfaceString.op_apply_of_agrees`: rings on states that agree with a ground
  state there.
-/

set_option synthInstance.maxSize 1024

namespace FurtherNotions.WalkerWang

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.RegularModel

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} (T : FusionTheory M) (B : T.Braiding)
  (b : {dir : E → D // Γ.IsBranching dir}) {P : Type*} {L : PlaquetteCurves Γ P}

/-- The dimension of the ground space for at most one torus as boundary. -/
theorem finrank_groundSpace_eq_pow [Fintype P] (hB : B.IsNondegenerate) {g : ℕ} (hg : g ≤ 1)
    (hL : Nat.card V + Nat.card P + g = Nat.card E + Nat.card (Quot L.AreAdjacent)) :
    Module.finrank ℂ (L.groundSpace T B b) = Fintype.card M ^ g := by
  have := Fintype.ofFinite (Quot L.AreAdjacent)
  interval_cases g
  · have h0 : ∑ c, pieceGenus L c = 0 := by
      have := card_add_sum_pieceGenus L
      omega
    have h := finrank_groundSpace_eq_prod (T := T) L b hB
    rw [Finset.prod_eq_one fun c _ => ?_] at h
    · exact_mod_cast h
    · rw [Finset.sum_eq_zero_iff.1 h0 c (Finset.mem_univ c)]
      simp only [Nat.cast_zero, sub_zero, zpow_one, ← Finset.sum_div, pow_two]
      exact div_self (Finset.sum_pos (fun a _ => mul_pos (T.qdim_pos a) (T.qdim_pos a))
        ⟨T.one, Finset.mem_univ _⟩).ne'
  · rw [pow_one, finrank_groundSpace_eq_card L b hB hL]

namespace SurfaceString

/-- A ring in front of the projection that sums over its labels is its quantum dimension. -/
theorem op_plaquetteOp (C : SurfaceString L) (hC : C.stop = C.curves.start none) (t : M)
    (x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :
    C.op T B b t (C.curves.plaquetteOp T B b none x) =
      (T.qdim t : ℂ) • C.curves.plaquetteOp T B b none x := by
  have h : ∀ s, C.op T B b t (C.op T B b s x) =
      ∑ u, (Fintype.card (T.V t s u) : ℂ) • C.op T B b u x := fun s => by
    rw [← mul_apply_eq_comp, C.op_mul_op T B b hC, _root_.sum_apply]
    rfl
  simp only [PlaquetteCurves.plaquetteOp, ← C.op_eq_loopOp T B b hC, smul_apply, _root_.sum_apply,
    map_smul, map_sum, h, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have h := congrArg (fun x : ℝ => (x : ℂ)) (Modular.sum_qdim_mul_card_V_first T t u)
  push_cast at h
  rw [mul_left_comm, ← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [card_V_comm B t s u, mul_assoc]

/-- **A ring that can be contracted.** If a ring cuts the surface of a ball or of a solid torus in
two, it acts on the ground states as the quantum dimension of its label. -/
theorem op_apply_of_mem_groundSpace [Fintype P] (hB : B.IsNondegenerate) {g : ℕ} (hg : g ≤ 1)
    (hL : IsBoundedCellulation L g) (C : SurfaceString L) (hC : C.stop = C.curves.start none)
    (hcut : Nat.card (Quot C.curves.AreAdjacent) = Nat.card (Quot L.AreAdjacent) + 1)
    {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hΩ : Ω ∈ L.groundSpace T B b) (t : M) :
    C.op T B b t Ω = (T.qdim t : ℂ) • Ω := by
  obtain ⟨f, hchord, hjoin, hstart⟩ := C.isSubsystem
  have hp : ∀ p, C.curves.plaquetteOp T B b (some p) = L.plaquetteOp T B b p :=
    plaquetteOp_subsystem hchord hjoin hstart T B b
  have hle : C.curves.groundSpace T B b ≤ L.groundSpace T B b :=
    inf_le_inf_left _ (le_iInf fun p => (iInf_le _ (some p)).trans_eq (by rw [hp]))
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_groundSpace_eq_pow T B b hB hg hL.2, finrank_groundSpace_eq_pow T B b hB hg]
    have := hL.2
    rw [Finite.card_option, hcut]
    omega)
  have h : C.curves.plaquetteOp T B b none Ω = Ω :=
    sub_eq_zero.1 ((Submodule.mem_iInf _).1 (Submodule.mem_inf.1 (heq.ge hΩ)).2 none)
  rw [← h, C.op_plaquetteOp T B b hC]

/-- If the values of a ring in a state are the quantum dimensions, the state has trivial charge. -/
theorem op_apply_of_inner_eq (C : SurfaceString L) (hC : C.stop = C.curves.start none)
    {Φ : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hΦ : ‖Φ‖ = 1)
    (h : ∀ t, inner ℂ Φ (C.op T B b t Φ) = T.qdim t) (t : M) :
    C.op T B b t Φ = (T.qdim t : ℂ) • Φ := by
  have hp := C.curves.isStarProjection_plaquetteOp B b none
  set p := C.curves.plaquetteOp T B b none with hpdef
  have h1 : inner ℂ Φ (p Φ) = 1 := by
    rw [hpdef, PlaquetteCurves.plaquetteOp]
    simp only [← C.op_eq_loopOp T B b hC, smul_apply, _root_.sum_apply, inner_smul_right,
      inner_sum, h, ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_inv]
    rw [inv_mul_cancel₀ (Finset.sum_pos (fun s _ => mul_pos (T.qdim_pos s) (T.qdim_pos s))
      ⟨T.one, Finset.mem_univ _⟩).ne', Complex.ofReal_one]
  have h2 : p Φ = Φ := by
    have hs : inner ℂ (p Φ) (p Φ) = inner ℂ Φ (p Φ) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        hp.isSelfAdjoint.star_eq, ← mul_apply_eq_comp, hp.isIdempotentElem.eq]
    rw [h1, inner_self_eq_norm_sq_to_K] at hs
    refine ((inner_eq_one_iff_of_norm_eq_one hΦ ?_).1 h1).symm
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
      (RCLike.ofReal_injective (K := ℂ) (by simpa using hs))
  rw [← h2, C.op_plaquetteOp T B b hC]

/-- **No charge is hidden from a ring.** Let a ring cut the surface of a ball or of a solid torus in
two. If a state agrees with a ground state on this ring, for instance because it does so on every
operator outside a region inside the ring, then it has trivial charge there. -/
theorem op_apply_of_agrees [Fintype P] (hB : B.IsNondegenerate) {g : ℕ} (hg : g ≤ 1)
    (hL : IsBoundedCellulation L g) (C : SurfaceString L) (hC : C.stop = C.curves.start none)
    (hcut : Nat.card (Quot C.curves.AreAdjacent) = Nat.card (Quot L.AreAdjacent) + 1)
    {Ω Φ : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hΩ : Ω ∈ L.groundSpace T B b)
    (hΩ' : ‖Ω‖ = 1) (hΦ : ‖Φ‖ = 1)
    (h : ∀ t, inner ℂ Φ (C.op T B b t Φ) = inner ℂ Ω (C.op T B b t Ω)) (t : M) :
    C.op T B b t Φ = (T.qdim t : ℂ) • Φ :=
  C.op_apply_of_inner_eq T B b hC hΦ (fun t => by
    rw [h, C.op_apply_of_mem_groundSpace T B b hB hg hL hC hcut hΩ, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hΩ']
    simp) t

end SurfaceString

end FurtherNotions.WalkerWang
