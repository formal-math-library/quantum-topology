import Canon.LevinWen.ZModTwo
import Canon.Quantum.GroundSpace
import Canon.Lemmas.CombinatorialMap.Homology
import Canon.Lemmas.Quantum.GroundSpace
import Canon.Lemmas.Quantum.PauliString

/-!
# The ground space of the Levin–Wen model of `ℤ/2`-graded vector spaces

The first part is general: a Hamiltonian `H = -∑ i, P i` built from orthogonal projections `P i`
that have a common non-zero fixed vector is frustration-free, its ground space being the space of
common fixed vectors of the `P i`.

The second part gives closed formulas for the vertex projectors `Q_v`, the loop operators `B_p^s`
and the plaquette operators `B_p` of the Levin–Wen model of `ℤ/2`-graded vector spaces on a
combinatorial map, as operators on functions of the labellings `x : E → ZMod 2` of the edges. The
product of F-symbols in a matrix entry of `B_p^s` is `1` when the fusion rule holds at every
vertex of the face and `0` otherwise, so `B_p^s` translates a function by `s • ∂p` and cuts it
off.

The third part computes the ground space. The operators `Q_v` and `B_p` are commuting orthogonal
projections; the states fixed by all the `Q_v` are the functions supported on the cycles modulo 2,
and among them those fixed by all the `B_p` are the functions invariant under translation by
boundaries of faces. So the ground space is the space of functions on the first homology modulo 2,
of dimension `4 ^ g` on a map of genus `g`, and it is also the ground space of the toric code
Hamiltonian of the dual map, which has the products of `σᶻ` at the vertices of the map.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι]

/-- For `H = -∑ i, P i` on `ℂ^ι` where each `P i` is Hermitian and each `2 P i - 1` preserves the
norm (as it does when `P i` is an orthogonal projection) and the `P i` have a common non-zero
fixed vector, the ground space of `H` is the space of common fixed vectors of the `P i`. -/
theorem groundSpace_neg_sum_of_norm_two_smul_sub {κ : Type*} [Fintype κ]
    (P : κ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hP : ∀ i ψ, ‖(2 : ℂ) • P i ψ - ψ‖ = ‖ψ‖) (hs : ∀ i, IsSelfAdjoint (P i))
    (h0 : ∃ ψ, ψ ≠ 0 ∧ ∀ i, P i ψ = ψ) :
    (groundSpace (-∑ i, P i) : Set (EuclideanSpace ℂ ι)) = {ψ | ∀ i, P i ψ = ψ} := by
  let A : κ ⊕ κ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    Sum.elim (fun i => (2 : ℂ) • P i - 1) (fun _ => 1)
  let J : κ ⊕ κ → ℝ := fun _ => 1 / 2
  have hH : -∑ i, P i = -∑ j, (J j : ℂ) • A j := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [J, A, Sum.elim_inl, Sum.elim_inr]
    refine ContinuousLinearMap.ext fun ψ => ?_
    simp only [add_apply, smul_apply, sub_apply, one_apply_eq_self]
    push_cast
    module
  have hA : ∀ j ψ, ‖A j ψ‖ = ‖ψ‖ := by
    rintro (i | i) ψ
    · simpa [A] using hP i ψ
    · simp [A]
  have hfix : ∀ ψ, (∀ j, A j ψ = ψ) ↔ ∀ i, P i ψ = ψ := by
    intro ψ
    constructor
    · intro h i
      have := h (Sum.inl i)
      simp only [A, Sum.elim_inl, sub_apply, smul_apply, one_apply_eq_self] at this
      have h2 : (2 : ℂ) • P i ψ = (2 : ℂ) • ψ := by
        rw [two_smul ℂ ψ]
        exact sub_eq_iff_eq_add.mp this
      exact smul_right_injective (EuclideanSpace ℂ ι) (two_ne_zero : (2 : ℂ) ≠ 0) h2
    · rintro h (i | i)
      · simp only [A, Sum.elim_inl, sub_apply, smul_apply, one_apply_eq_self, h i]
        module
      · simp [A]
  have hsA : ∀ j, IsSelfAdjoint (A j) := by
    rintro (i | i)
    · exact IsSelfAdjoint.sub (R := EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
        ((show IsSelfAdjoint (2 : ℂ) from Complex.conj_ofReal 2).smul (hs i)) (.one _)
    · exact IsSelfAdjoint.one (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
  rw [hH, groundSpace_neg_sum_smul J (fun _ => by norm_num) A hA hsA]
  · ext ψ
    exact hfix ψ
  · obtain ⟨ψ, hψ, h⟩ := h0
    exact ⟨ψ, hψ, (hfix ψ).mpr h⟩

end Quantum

open Quantum Module

namespace LevinWen

open ZModTwo

variable {D V E F : Type*} [Fintype D] [Fintype E] [DecidableEq E]


variable {D V E F : Type*} [Fintype D] [Fintype E] [DecidableEq E]

/-- The value of `Q_v ψ` at a labelling `x`: the value of `ψ` when `x` meets the star of `v`
evenly, and zero otherwise. -/
theorem vertexProj_apply [DecidableEq V] (M : CombinatorialMapB D V E F) (v : V)
    (ψ : EuclideanSpace ℂ (E → ZMod 2)) (x : E → ZMod 2) :
    (vertexProj M v ψ).ofLp x = (if M.star v ⬝ᵥ x = 0 then 1 else 0) * ψ.ofLp x := by
  simp only [vertexProj, vertexSum, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal,
    M.star_dotProduct]
  rfl

/-- The vertex projector is `(1 + A_v) / 2`, where `A_v` is the product of `σᶻ` over the star of
the vertex. -/
theorem vertexProj_eq [DecidableEq V] (M : CombinatorialMapB D V E F) (v : V) :
    vertexProj M v = (1 / 2 : ℂ) • (1 + pauliZString (M.star v)) := by
  ext ψ x
  simp only [vertexProj_apply, smul_apply, add_apply, one_apply_eq_self,
    PiLp.smul_apply, PiLp.add_apply, pauliZString_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The product of F-symbols in a matrix entry of `B_p^s` is `1` when the labelling meets the
star of every vertex of the face evenly, and `0` otherwise. -/
theorem prod_fSymbol [DecidableEq V] [DecidableEq F] (M : CombinatorialMapB D V E F) (p : F)
    (s : ZMod 2) (x : E → ZMod 2) :
    ∏ d ∈ Finset.univ.filter (fun d => M.face d = p),
        fSymbol (legLabel M x d) (x (M.edge d)) (x (M.edge (M.rot d)))
          s (x (M.edge (M.rot d)) + s) (x (M.edge d) + s) =
      if ∀ d, M.face d = p → M.star (M.vert d) ⬝ᵥ x = 0 then 1 else 0 := by
  have key : ∀ d, fSymbol (legLabel M x d) (x (M.edge d)) (x (M.edge (M.rot d)))
      s (x (M.edge (M.rot d)) + s) (x (M.edge d) + s) =
        if M.star (M.vert d) ⬝ᵥ x = 0 then 1 else 0 := by
    intro d
    have h : ∀ s t a b : ZMod 2, (t - a - b + a + b = 0 ∧ t - a - b + (b + s) + (a + s) = 0 ∧
        s + a + (a + s) = 0 ∧ s + (b + s) + b = 0) ↔ t = 0 := by
      decide
    rw [M.star_dotProduct, fSymbol, legLabel, vertexSum]
    exact if_congr (h _ _ _ _) rfl rfl
  simp only [key]
  rw [Finset.prod_ite_zero]
  simp

/-- The value of `B_p^s ψ` at a labelling `x`: the value of `ψ` at `x + s • ∂p` when `x` meets
the star of every vertex of the face evenly, and zero otherwise. -/
theorem loopOp_apply [DecidableEq V] [DecidableEq F] (M : CombinatorialMapB D V E F) (p : F)
    (s : ZMod 2) (ψ : EuclideanSpace ℂ (E → ZMod 2)) (x : E → ZMod 2) :
    (loopOp M p s ψ).ofLp x =
      (if ∀ d, M.face d = p → M.star (M.vert d) ⬝ᵥ x = 0 then 1 else 0) *
        ψ.ofLp (x + s • M.dual.star p) := by
  simp only [loopOp, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.of_apply]
  simp only [prod_fSymbol]
  rw [Finset.sum_eq_single (x + s • M.dual.star p)]
  · have h1 : x = x + s • M.dual.star p + s • M.dual.star p := by
      rw [add_assoc, ZModModule.add_self, add_zero]
    have h2 : ∀ d, M.star (M.vert d) ⬝ᵥ (x + s • M.dual.star p) = M.star (M.vert d) ⬝ᵥ x := by
      intro d
      rw [dotProduct_add, dotProduct_smul, M.star_dotProduct_dual_star, smul_zero, add_zero]
    rw [if_pos h1]
    simp only [h2]
    rfl
  · intro y _ hy
    rw [if_neg, zero_mul]
    rintro rfl
    apply hy
    rw [add_assoc, ZModModule.add_self, add_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The value of `B_p ψ` at a labelling `x`: the mean of the values of `ψ` at `x` and at
`x + ∂p` when `x` meets the star of every vertex of the face evenly, and zero otherwise. -/
theorem plaquetteOp_apply [DecidableEq V] [DecidableEq F] (M : CombinatorialMapB D V E F) (p : F)
    (ψ : EuclideanSpace ℂ (E → ZMod 2)) (x : E → ZMod 2) :
    (plaquetteOp M p ψ).ofLp x =
      (if ∀ d, M.face d = p → M.star (M.vert d) ⬝ᵥ x = 0 then 1 else 0) *
        ((ψ.ofLp x + ψ.ofLp (x + M.dual.star p)) / 2) := by
  have h2 : ∀ f : ZMod 2 → ℂ, ∑ s, f s = f 0 + f 1 := fun f => Fin.sum_univ_two f
  have h3 : ∀ f : ZMod 2 → EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2),
      ∑ s, f s = f 0 + f 1 := fun f => Fin.sum_univ_two f
  simp only [plaquetteOp, qdim, h2, h3, smul_apply, add_apply, PiLp.smul_apply, PiLp.add_apply,
    loopOp_apply, smul_eq_mul, zero_smul, one_smul, add_zero, mul_one]
  ring


/-- A state is fixed by the vertex projector `Q_v` exactly when it is fixed by the product `A_v`
of `σᶻ` over the star of the vertex. -/
theorem vertexProj_apply_eq_self_iff [DecidableEq V] (M : CombinatorialMapB D V E F) (v : V)
    (ψ : EuclideanSpace ℂ (E → ZMod 2)) :
    vertexProj M v ψ = ψ ↔ pauliZString (M.star v) ψ = ψ := by
  rw [vertexProj_eq]
  simp only [smul_apply, add_apply, one_apply_eq_self]
  constructor
  · intro h
    have h2 : ψ + pauliZString (M.star v) ψ = ψ + ψ := by
      have := congrArg (fun φ => (2 : ℂ) • φ) h
      simpa [smul_smul, two_smul] using this
    exact add_left_cancel h2
  · intro h
    rw [h, ← two_smul ℂ ψ, smul_smul]
    norm_num

/-- A state is fixed by all the vertex projectors exactly when it vanishes at the labellings that
are not cycles. -/
theorem forall_vertexProj_apply_eq_self_iff [Fintype V] [DecidableEq V]
    (M : CombinatorialMapB D V E F) (ψ : EuclideanSpace ℂ (E → ZMod 2)) :
    (∀ v, vertexProj M v ψ = ψ) ↔ ∀ x, x ∉ M.cycleSpace → ψ.ofLp x = 0 := by
  simp only [vertexProj_apply_eq_self_iff, pauliZString_apply_eq_self_iff, M.mem_cycleSpace,
    not_forall]
  constructor
  · rintro h x ⟨v, hv⟩
    exact h v x hv
  · intro h v x hv
    exact h x ⟨v, hv⟩

/-- On the states that satisfy all the vertex constraints the plaquette operator `B_p` is
`(1 + B'_p) / 2`, where `B'_p` is the product of `σˣ` over the boundary of the face. -/
theorem plaquetteOp_apply_of_vertexProj [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
    (M : CombinatorialMapB D V E F) (p : F) (ψ : EuclideanSpace ℂ (E → ZMod 2))
    (hψ : ∀ v, vertexProj M v ψ = ψ) :
    plaquetteOp M p ψ = (1 / 2 : ℂ) • (ψ + pauliXString (M.dual.star p) ψ) := by
  rw [forall_vertexProj_apply_eq_self_iff] at hψ
  ext x
  rw [plaquetteOp_apply, PiLp.smul_apply, PiLp.add_apply, pauliXString_apply, smul_eq_mul]
  by_cases hx : x ∈ M.cycleSpace
  · rw [if_pos fun d _ => (M.mem_cycleSpace x).mp hx _]
    ring
  · have hx' : x + M.dual.star p ∉ M.cycleSpace := fun h =>
      hx ((Submodule.add_mem_iff_left _
        (M.boundarySpan_le_cycleSpace (M.dual_star_mem_boundarySpan p))).mp h)
    rw [hψ x hx, hψ _ hx']
    ring

/-- The operator `2 B_p - 1` preserves the norm: the plaquette operator is an orthogonal
projection. -/
theorem norm_two_smul_plaquetteOp_sub [DecidableEq V] [DecidableEq F]
    (M : CombinatorialMapB D V E F) (p : F) (ψ : EuclideanSpace ℂ (E → ZMod 2)) :
    ‖(2 : ℂ) • plaquetteOp M p ψ - ψ‖ = ‖ψ‖ := by
  classical
  have hc : ∀ x : E → ZMod 2, (∀ d, M.face d = p → M.star (M.vert d) ⬝ᵥ (x + M.dual.star p) = 0) ↔
      ∀ d, M.face d = p → M.star (M.vert d) ⬝ᵥ x = 0 := by
    intro x
    simp only [dotProduct_add, M.star_dotProduct_dual_star, add_zero]
  let f : (E → ZMod 2) → (E → ZMod 2) := fun x =>
    if ∀ d, M.face d = p → M.star (M.vert d) ⬝ᵥ x = 0 then x + M.dual.star p else x
  have hf : Function.Involutive f := by
    intro x
    by_cases hx : ∀ d, M.face d = p → M.star (M.vert d) ⬝ᵥ x = 0
    · simp only [f, if_pos hx, if_pos ((hc x).mpr hx)]
      rw [add_assoc, ZModModule.add_self, add_zero]
    · simp only [f, if_neg hx]
  have h : ‖(2 : ℂ) • plaquetteOp M p ψ - ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Equiv.sum_comp hf.toPerm (fun x => ‖ψ.ofLp x‖ ^ 2)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [PiLp.sub_apply, PiLp.smul_apply, plaquetteOp_apply, smul_eq_mul,
      Function.Involutive.coe_toPerm]
    by_cases hx : ∀ d, M.face d = p → M.star (M.vert d) ⬝ᵥ x = 0
    · simp only [f, if_pos hx]
      congr 2
      ring
    · simp only [f, if_neg hx, mul_zero, zero_mul, zero_sub, norm_neg]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Given the vertex constraints, a state is fixed by the plaquette operator `B_p` exactly when
it is invariant under translation of the labellings by the boundary of the face. -/
theorem plaquetteOp_apply_eq_self_iff [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
    (M : CombinatorialMapB D V E F) (p : F) (ψ : EuclideanSpace ℂ (E → ZMod 2))
    (hψ : ∀ v, vertexProj M v ψ = ψ) :
    plaquetteOp M p ψ = ψ ↔ pauliXString (M.dual.star p) ψ = ψ := by
  rw [plaquetteOp_apply_of_vertexProj M p ψ hψ]
  constructor
  · intro h
    have h2 : ψ + pauliXString (M.dual.star p) ψ = ψ + ψ := by
      have := congrArg (fun φ => (2 : ℂ) • φ) h
      simpa [smul_smul, two_smul] using this
    exact add_left_cancel h2
  · intro h
    rw [h, ← two_smul ℂ ψ, smul_smul]
    norm_num

/-- The vertex projector `Q_v` is Hermitian. -/
theorem isSelfAdjoint_vertexProj [DecidableEq V] (M : CombinatorialMapB D V E F) (v : V) :
    IsSelfAdjoint (vertexProj M v) := by
  rw [vertexProj_eq]
  exact (show IsSelfAdjoint (1 / 2 : ℂ) from by
    rw [isSelfAdjoint_iff, Complex.star_def, map_div₀, map_one, map_ofNat]).smul
    (IsSelfAdjoint.add (R := EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2))
      (.one _) (star_pauliZString _))

/-- The plaquette operator `B_p` is Hermitian. -/
theorem isSelfAdjoint_plaquetteOp [DecidableEq V] [DecidableEq F]
    (M : CombinatorialMapB D V E F) (p : F) : IsSelfAdjoint (plaquetteOp M p) := by
  classical
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro φ ψ
  have hc : ∀ x : E → ZMod 2, (∀ d, M.face d = p → M.star (M.vert d) ⬝ᵥ (x + M.dual.star p) = 0) ↔
      ∀ d, M.face d = p → M.star (M.vert d) ⬝ᵥ x = 0 := by
    intro x
    simp only [dotProduct_add, M.star_dotProduct_dual_star, add_zero]
  have key : ∑ x : E → ZMod 2,
      (if ∀ d, M.face d = p → M.star (M.vert d) ⬝ᵥ x = 0 then (1 : ℂ) else 0) *
        (ψ.ofLp x * (starRingEnd ℂ) (φ.ofLp (x + M.dual.star p))) =
      ∑ x : E → ZMod 2,
        (if ∀ d, M.face d = p → M.star (M.vert d) ⬝ᵥ x = 0 then (1 : ℂ) else 0) *
          (ψ.ofLp (x + M.dual.star p) * (starRingEnd ℂ) (φ.ofLp x)) := by
    rw [← Equiv.sum_comp (Equiv.addRight (M.dual.star p))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight, hc, add_assoc, ZModModule.add_self, add_zero]
  simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, RCLike.inner_apply, plaquetteOp_apply]
  have hl : ∀ x : E → ZMod 2, ψ.ofLp x * (starRingEnd ℂ)
      ((if ∀ d, M.face d = p → M.star (M.vert d) ⬝ᵥ x = 0 then (1 : ℂ) else 0) *
        ((φ.ofLp x + φ.ofLp (x + M.dual.star p)) / 2)) =
      (if ∀ d, M.face d = p → M.star (M.vert d) ⬝ᵥ x = 0 then (1 : ℂ) else 0) *
        (ψ.ofLp x * (starRingEnd ℂ) (φ.ofLp x)) / 2 +
      (if ∀ d, M.face d = p → M.star (M.vert d) ⬝ᵥ x = 0 then (1 : ℂ) else 0) *
        (ψ.ofLp x * (starRingEnd ℂ) (φ.ofLp (x + M.dual.star p))) / 2 := by
    intro x
    have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
    split_ifs <;> simp only [map_mul, map_div₀, map_add, map_one, map_zero, h2] <;> ring
  have hr : ∀ x : E → ZMod 2,
      (if ∀ d, M.face d = p → M.star (M.vert d) ⬝ᵥ x = 0 then (1 : ℂ) else 0) *
        ((ψ.ofLp x + ψ.ofLp (x + M.dual.star p)) / 2) * (starRingEnd ℂ) (φ.ofLp x) =
      (if ∀ d, M.face d = p → M.star (M.vert d) ⬝ᵥ x = 0 then (1 : ℂ) else 0) *
        (ψ.ofLp x * (starRingEnd ℂ) (φ.ofLp x)) / 2 +
      (if ∀ d, M.face d = p → M.star (M.vert d) ⬝ᵥ x = 0 then (1 : ℂ) else 0) *
        (ψ.ofLp (x + M.dual.star p) * (starRingEnd ℂ) (φ.ofLp x)) / 2 := by
    intro x
    ring
  simp only [hl, hr, Finset.sum_add_distrib, ← Finset.sum_div, key]

section Ground

variable [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]

/-- The vertex and face strings of the toric code on a combinatorial map have a common non-zero
fixed vector: the sum of the basis vectors of the boundaries. -/
theorem exists_ne_zero_fixed (M : CombinatorialMapB D V E F) :
    ∃ ψ : EuclideanSpace ℂ (E → ZMod 2), ψ ≠ 0 ∧
      (∀ v, pauliZString (M.star v) ψ = ψ) ∧ ∀ p, pauliXString (M.dual.star p) ψ = ψ := by
  classical
  refine ⟨WithLp.toLp 2 fun x => if x ∈ M.boundarySpan then (1 : ℂ) else 0, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun ψ : EuclideanSpace ℂ (E → ZMod 2) => ψ.ofLp 0) h
    simp at this
  · intro v
    rw [pauliZString_apply_eq_self_iff]
    intro x hx
    change (if x ∈ M.boundarySpan then (1 : ℂ) else 0) = 0
    rw [if_neg]
    intro hb
    exact hx ((M.mem_cycleSpace x).mp (M.boundarySpan_le_cycleSpace hb) v)
  · intro p
    rw [pauliXString_apply_eq_self_iff]
    intro x
    change (if x + M.dual.star p ∈ M.boundarySpan then (1 : ℂ) else 0) =
      if x ∈ M.boundarySpan then (1 : ℂ) else 0
    rw [Submodule.add_mem_iff_left _ (M.dual_star_mem_boundarySpan p)]

/-- The toric code Hamiltonian of the dual map has the products of `σˣ` around the faces of the
map, with the first coupling, and the products of `σᶻ` over the stars of its vertices, with the
second one. -/
theorem toricHamiltonian_dual (M : CombinatorialMapB D V E F) (Je Jm : ℝ) :
    M.dual.toricHamiltonian Je Jm =
      -(Je • ∑ p, pauliXString (M.dual.star p)) - Jm • ∑ v, pauliZString (M.star v) := by
  simp only [CombinatorialMapB.toricHamiltonian, M.dual_dual_star]

/-- For positive couplings, the ground space of the toric code Hamiltonian of the dual of a
combinatorial map is the set of states fixed by the products of `σᶻ` over the stars of the
vertices and by the products of `σˣ` around the faces. -/
theorem coe_groundSpace_toricHamiltonian (M : CombinatorialMapB D V E F) (Je Jm : ℝ)
    (hJe : 0 < Je) (hJm : 0 < Jm) :
    (groundSpace (M.dual.toricHamiltonian Je Jm) : Set (EuclideanSpace ℂ (E → ZMod 2))) =
      {ψ | (∀ v, pauliZString (M.star v) ψ = ψ) ∧ ∀ p, pauliXString (M.dual.star p) ψ = ψ} := by
  obtain ⟨ψ, h0, hZ, hX⟩ := exists_ne_zero_fixed M
  rw [toricHamiltonian_dual, coe_groundSpace_neg_smul_sum_sub_smul_sum Je Jm hJe hJm _ _
    (fun _ => norm_pauliXString_apply _) (fun _ => norm_pauliZString_apply _)
    (fun _ => star_pauliXString _) (fun _ => star_pauliZString _) ⟨ψ, h0, hX, hZ⟩]
  exact Set.ext fun φ => and_comm

/-- The ground space of the Levin–Wen Hamiltonian of `ℤ/2`-graded vector spaces is the set of
states fixed by all the vertex projectors and all the plaquette operators. -/
theorem coe_groundSpace_hamiltonian (M : CombinatorialMapB D V E F) :
    (groundSpace (hamiltonian M) : Set (EuclideanSpace ℂ (E → ZMod 2))) =
      {ψ | (∀ v, vertexProj M v ψ = ψ) ∧ ∀ p, plaquetteOp M p ψ = ψ} := by
  have hH : hamiltonian M = -∑ i : V ⊕ F, Sum.elim (vertexProj M) (plaquetteOp M) i := by
    simp only [hamiltonian, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_add,
      sub_eq_add_neg]
  rw [hH, groundSpace_neg_sum_of_norm_two_smul_sub]
  · ext ψ
    simp only [Set.mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  · rintro (v | p) ψ
    · simp only [Sum.elim_inl]
      have : (2 : ℂ) • vertexProj M v ψ - ψ = pauliZString (M.star v) ψ := by
        rw [vertexProj_eq]
        simp only [smul_apply, add_apply, one_apply_eq_self]
        module
      rw [this, norm_pauliZString_apply]
    · exact norm_two_smul_plaquetteOp_sub M p ψ
  · rintro (v | p)
    · exact isSelfAdjoint_vertexProj M v
    · exact isSelfAdjoint_plaquetteOp M p
  · obtain ⟨ψ, hψ0, hψZ, hψX⟩ := exists_ne_zero_fixed M
    have hv : ∀ v, vertexProj M v ψ = ψ := fun v =>
      (vertexProj_apply_eq_self_iff M v ψ).mpr (hψZ v)
    refine ⟨ψ, hψ0, ?_⟩
    rintro (v | p)
    · exact hv v
    · exact (plaquetteOp_apply_eq_self_iff M p ψ hv).mpr (hψX p)

/-- The Levin–Wen Hamiltonian of `ℤ/2`-graded vector spaces on a combinatorial map and the toric
code Hamiltonian of the dual map with positive couplings have the same ground space. -/
theorem groundSpace_hamiltonian_eq (M : CombinatorialMapB D V E F) (Je Jm : ℝ) (hJe : 0 < Je)
    (hJm : 0 < Jm) :
    groundSpace (hamiltonian M) = groundSpace (M.dual.toricHamiltonian Je Jm) := by
  apply SetLike.coe_injective
  rw [coe_groundSpace_hamiltonian, coe_groundSpace_toricHamiltonian M Je Jm hJe hJm]
  ext ψ
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hv, hp⟩
    exact ⟨fun v => (vertexProj_apply_eq_self_iff M v ψ).mp (hv v),
      fun p => (plaquetteOp_apply_eq_self_iff M p ψ hv).mp (hp p)⟩
  · rintro ⟨hv, hp⟩
    have hv' : ∀ v, vertexProj M v ψ = ψ := fun v =>
      (vertexProj_apply_eq_self_iff M v ψ).mpr (hv v)
    exact ⟨hv', fun p => (plaquetteOp_apply_eq_self_iff M p ψ hv').mpr (hp p)⟩

/-- On the states that satisfy all the vertex constraints, the Levin–Wen Hamiltonian of
`ℤ/2`-graded vector spaces is half the toric code Hamiltonian of the dual map with both couplings
equal to `1`, minus a constant. -/
theorem hamiltonian_apply_of_vertexProj (M : CombinatorialMapB D V E F)
    (ψ : EuclideanSpace ℂ (E → ZMod 2)) (hψ : ∀ v, vertexProj M v ψ = ψ) :
    hamiltonian M ψ = (1 / 2 : ℂ) • M.dual.toricHamiltonian 1 1 ψ -
      (((Fintype.card V : ℂ) + Fintype.card F) / 2) • ψ := by
  have hZ : ∀ v, pauliZString (M.star v) ψ = ψ := fun v =>
    (vertexProj_apply_eq_self_iff M v ψ).mp (hψ v)
  simp only [hamiltonian, toricHamiltonian_dual, sub_apply, neg_apply, sum_apply,
    hψ, hZ, plaquetteOp_apply_of_vertexProj M _ ψ hψ, one_smul, Finset.sum_const,
    Finset.card_univ, ← Finset.smul_sum, Finset.sum_add_distrib, smul_add, smul_sub, smul_neg]
  module

omit [Fintype V] [DecidableEq V] in
/-- A state fixed by all the face strings is invariant under translation of the labellings by
every sum of boundaries of faces. -/
theorem apply_add_of_mem_boundarySpan (M : CombinatorialMapB D V E F)
    (ψ : EuclideanSpace ℂ (E → ZMod 2)) (hψ : ∀ p, pauliXString (M.dual.star p) ψ = ψ)
    {b : E → ZMod 2} (hb : b ∈ M.boundarySpan) (x : E → ZMod 2) :
    ψ.ofLp (x + b) = ψ.ofLp x := by
  rw [CombinatorialMapB.boundarySpan, CombinatorialMapB.starSpan,
    Fintype.range_linearCombination] at hb
  induction hb using Submodule.span_induction generalizing x with
  | mem b hb =>
    obtain ⟨p, rfl⟩ := hb
    exact (pauliXString_apply_eq_self_iff _ ψ).mp (hψ p) x
  | zero => rw [add_zero]
  | add a b _ _ ha hb => rw [← add_assoc, hb, ha]
  | smul c b _ hb =>
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) c with rfl | rfl
    · rw [zero_smul, add_zero]
    · rw [one_smul, hb]

open Classical in
/-- The linear map from functions on the first homology modulo 2 to states: a function on the
classes of cycles is extended by zero to all labellings of the edges. -/
noncomputable def homologyStates (M : CombinatorialMapB D V E F) :
    ((M.cycleSpace ⧸ M.boundariesInCycles) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (E → ZMod 2) where
  toFun f := WithLp.toLp 2 fun x =>
    if h : x ∈ M.cycleSpace then f (Submodule.Quotient.mk ⟨x, h⟩) else 0
  map_add' f g := by
    ext x
    by_cases h : x ∈ M.cycleSpace <;> simp [h]
  map_smul' c f := by
    ext x
    by_cases h : x ∈ M.cycleSpace <;> simp [h]

open Classical in
/-- The value of the state of a function on homology at a cycle. -/
theorem homologyStates_apply_of_mem (M : CombinatorialMapB D V E F)
    (f : (M.cycleSpace ⧸ M.boundariesInCycles) → ℂ) {x : E → ZMod 2} (h : x ∈ M.cycleSpace) :
    (homologyStates M f).ofLp x = f (Submodule.Quotient.mk ⟨x, h⟩) := by
  change (if h : x ∈ M.cycleSpace then f (Submodule.Quotient.mk ⟨x, h⟩) else 0) = _
  rw [dif_pos h]

open Classical in
/-- The state of a function on homology vanishes at the labellings that are not cycles. -/
theorem homologyStates_apply_of_notMem (M : CombinatorialMapB D V E F)
    (f : (M.cycleSpace ⧸ M.boundariesInCycles) → ℂ) {x : E → ZMod 2} (h : x ∉ M.cycleSpace) :
    (homologyStates M f).ofLp x = 0 := by
  change (if h : x ∈ M.cycleSpace then f (Submodule.Quotient.mk ⟨x, h⟩) else 0) = _
  rw [dif_neg h]

/-- Functions on the first homology modulo 2 give different states. -/
theorem homologyStates_injective (M : CombinatorialMapB D V E F) :
    Function.Injective (homologyStates M) := by
  intro f g hfg
  funext q
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← homologyStates_apply_of_mem M f hx, ← homologyStates_apply_of_mem M g hx, hfg]

/-- The ground space of the Levin–Wen Hamiltonian of `ℤ/2`-graded vector spaces consists of the
states of the functions on the first homology modulo 2. -/
theorem groundSpace_hamiltonian_eq_range (M : CombinatorialMapB D V E F) :
    groundSpace (hamiltonian M) = LinearMap.range (homologyStates M) := by
  apply SetLike.coe_injective
  rw [coe_groundSpace_hamiltonian]
  ext ψ
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_range]
  constructor
  · rintro ⟨hv, hp⟩
    have hX : ∀ p, pauliXString (M.dual.star p) ψ = ψ := fun p =>
      (plaquetteOp_apply_eq_self_iff M p ψ hv).mp (hp p)
    rw [forall_vertexProj_apply_eq_self_iff] at hv
    refine ⟨fun q => ψ.ofLp (Quotient.out q : M.cycleSpace).1, ?_⟩
    ext x
    by_cases hx : x ∈ M.cycleSpace
    · rw [homologyStates_apply_of_mem M _ hx]
      have h1 : (Submodule.Quotient.mk (Quotient.out (Submodule.Quotient.mk ⟨x, hx⟩ :
          M.cycleSpace ⧸ M.boundariesInCycles)) : M.cycleSpace ⧸ M.boundariesInCycles) =
          Submodule.Quotient.mk ⟨x, hx⟩ := Quotient.out_eq' _
      rw [Submodule.Quotient.eq] at h1
      have h2 : ((Quotient.out (Submodule.Quotient.mk ⟨x, hx⟩ :
          M.cycleSpace ⧸ M.boundariesInCycles) : M.cycleSpace) : E → ZMod 2) - x ∈
          M.boundarySpan := h1
      have h3 := apply_add_of_mem_boundarySpan M ψ hX h2 x
      rw [add_sub_cancel] at h3
      exact h3
    · rw [homologyStates_apply_of_notMem M _ hx, hv x hx]
  · rintro ⟨f, rfl⟩
    have hv : ∀ v, vertexProj M v (homologyStates M f) = homologyStates M f := by
      rw [forall_vertexProj_apply_eq_self_iff]
      exact fun x hx => homologyStates_apply_of_notMem M f hx
    refine ⟨hv, fun p => ?_⟩
    rw [plaquetteOp_apply_eq_self_iff M p _ hv, pauliXString_apply_eq_self_iff]
    intro x
    have hb := M.boundarySpan_le_cycleSpace (M.dual_star_mem_boundarySpan p)
    by_cases hx : x ∈ M.cycleSpace
    · have hx' : x + M.dual.star p ∈ M.cycleSpace := Submodule.add_mem _ hx hb
      rw [homologyStates_apply_of_mem M f hx, homologyStates_apply_of_mem M f hx']
      congr 1
      rw [Submodule.Quotient.eq]
      change x + M.dual.star p - x ∈ M.boundarySpan
      rw [add_sub_cancel_left]
      exact M.dual_star_mem_boundarySpan p
    · have hx' : x + M.dual.star p ∉ M.cycleSpace := fun h =>
        hx ((Submodule.add_mem_iff_left _ hb).mp h)
      rw [homologyStates_apply_of_notMem M f hx, homologyStates_apply_of_notMem M f hx']

/-- On a combinatorial map of genus `g`, the ground space of the Levin–Wen Hamiltonian of
`ℤ/2`-graded vector spaces has dimension `4 ^ g`. -/
theorem finrank_groundSpace_hamiltonian (M : CombinatorialMapB D V E F) (g : ℕ)
    (hg : M.HasGenus g) : finrank ℂ (groundSpace (hamiltonian M)) = 4 ^ g := by
  have : Finite (M.cycleSpace ⧸ M.boundariesInCycles) :=
    Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  have : Fintype (M.cycleSpace ⧸ M.boundariesInCycles) := Fintype.ofFinite _
  rw [groundSpace_hamiltonian_eq_range, LinearMap.finrank_range_of_inj
    (homologyStates_injective M), Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
    M.card_homology g hg]

end Ground

end LevinWen
