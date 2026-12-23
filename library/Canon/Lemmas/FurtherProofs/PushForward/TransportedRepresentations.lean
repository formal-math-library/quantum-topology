/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.RepresentationClass
import Canon.Lemmas.FurtherProofs.PushForward.PointFrames
import Canon.Lemmas.FurtherProofs.PushForward.RelativeTransport

/-!
# Representations that a function on the base identifies

Let `Γ` act on the base of a twisting, and let `ψ₀` and `ψ₁` be homomorphisms of `Γ` to a compact
group `G`.  A continuous function `δ` on the base with values in `G` and
`δ (u x) = ψ₀ u * δ x * (ψ₁ u)⁻¹` identifies the bundles of the restrictions of a representation
of `G` along `ψ₀` and `ψ₁`.  So both restrictions act in the same way on the twisted classes.

## Main results

* `KTheory.CompactOperatorBundle.repAct_repPull_eq`
-/

open Matrix Topology

noncomputable section

namespace KTheory

/-- The class of an idempotent over `ℂ` is that of a representation. -/
theorem exists_repClass_eq {G : Type*} [Group G] [TopologicalSpace G]
    (P : EquivariantIdempotent (1 : G →* (ℂ →ₐ[ℂ] ℂ))) :
    ∃ (r : ℕ) (ρ : G →* Matrix (Fin r) (Fin r) ℂ) (hρ : Continuous ρ),
      equivariantK0.of P = idemClass _ ρ hρ 1 IsIdempotentElem.one intertwines_one := by
  have h : ∀ g, P.rep g * P.matrix = P.matrix * P.rep g := fun g => by
    have h := P.equivariant g
    have h1 : P.matrix.map ((1 : G →* (ℂ →ₐ[ℂ] ℂ)) g) = P.matrix := Matrix.ext fun a b => by simp
    simpa only [h1, Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id] using h
  obtain ⟨r, ρ, hρ, heq, -⟩ := exists_idemEquiv_free (q := (1 : G →* G)) (χ := fun _ => (1 : ℂ))
    P.continuous_rep P.isIdempotentElem h
  refine ⟨r, ρ, hρ, (idemClass_matrix P).symm.trans ?_⟩
  exact idemClass_congr _ _ _ _ _ _ heq

/-- The restriction of the class of a representation. -/
theorem repPull_idemClass {G K : Type*} [Group G] [TopologicalSpace G] [Group K]
    [TopologicalSpace K] (ψ : K →ₜ* G) {r : ℕ} {ρ : G →* Matrix (Fin r) (Fin r) ℂ}
    (hρ : Continuous ρ) :
    repPull ψ (idemClass _ ρ hρ 1 IsIdempotentElem.one intertwines_one) =
      idemClass _ (ρ.comp ψ.toMonoidHom) (hρ.comp ψ.continuous_toFun) 1 IsIdempotentElem.one
        intertwines_one := by
  let F : EquivariantIdempotent (1 : G →* (ℂ →ₐ[ℂ] ℂ)) :=
    ⟨r, ρ, hρ, 1, IsIdempotentElem.one, intertwines_one⟩
  exact (congrArg (repPull ψ) (idemClass_matrix F)).trans ((equivariantK0.restrict_of ψ F).trans
    (idemClass_matrix (equivariantK0.restrictIdempotent ψ F)).symm)

namespace CompactOperatorBundle

variable {Γ X H P : Type*} [Group Γ] [TopologicalSpace Γ] [TopologicalSpace X] [MulAction Γ X]
  [ContinuousSMul Γ X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction Γ P] {τ : CompactOperatorBundle Γ X H P}

/-- A section times a bounded continuous function on the base. -/
theorem IsSection.function_smul {h : X → ℂ} (hh : Continuous h) {C : ℝ} (hC : ∀ x, ‖h x‖ ≤ C)
    {f : P → H →L[ℂ] H} (hf : τ.IsSection f) : τ.IsSection fun p => h (τ.proj p) • f p := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  refine ⟨(hh.comp τ.continuous_proj).smul h1, fun p => (h2 p).smul _, fun p u => ?_,
    fun ε hε => ?_⟩
  · simp only [τ.proj_act, h3, mul_smul_comm, smul_mul_assoc]
  · obtain ⟨K, hK, hf⟩ := h4 (ε / (|C| + 1)) (div_pos hε (by positivity))
    refine ⟨K, hK, fun p hp => ?_⟩
    have hC' : ‖h (τ.proj p)‖ ≤ |C| + 1 := ((hC _).trans (le_abs_self C)).trans (by linarith)
    calc ‖h (τ.proj p) • f p‖ = ‖h (τ.proj p)‖ * ‖f p‖ := norm_smul _ _
      _ ≤ (|C| + 1) * ‖f p‖ := mul_le_mul_of_nonneg_right hC' (norm_nonneg _)
      _ < (|C| + 1) * (ε / (|C| + 1)) := mul_lt_mul_of_pos_left (hf p hp) (by positivity)
      _ = ε := by field_simp

variable (τ) in
/-- The value of a section with a unit adjoined at a frame, and its scalar at infinity. -/
def frameValue : Option P → Unitization ℂ τ.sectionAlgebra →ₐ[ℂ] (H →L[ℂ] H)
  | some p => τ.operatorAt p
  | none => (Algebra.ofId ℂ (H →L[ℂ] H)).comp (Unitization.fstHom ℂ τ.sectionAlgebra)

/-- A section with a unit adjoined is determined by its values at the frames and at infinity. -/
theorem eq_of_frameValue_eq (r s : Unitization ℂ τ.sectionAlgebra)
    (h : ∀ ω, τ.frameValue ω r = τ.frameValue ω s) : r = s := by
  have h0 : r.fst = s.fst := (algebraMap ℂ (H →L[ℂ] H)).injective (h none)
  refine Unitization.ext h0 (Subtype.ext (funext fun p => ?_))
  have h1 := h (some p)
  change τ.operatorAt p r = τ.operatorAt p s at h1
  rwa [operatorAt_apply, operatorAt_apply, h0, add_right_inj] at h1

/-- The values of a translate. -/
theorem frameValue_action (u : Γ) (ω : Option P) (r : Unitization ℂ τ.sectionAlgebra) :
    τ.frameValue ω (τ.action u r) = τ.frameValue (u⁻¹ • ω) r := by
  have h0 : (τ.action u r).fst = r.fst := τ.fstHom_action u r
  rcases ω with - | p
  · exact congrArg (algebraMap ℂ (H →L[ℂ] H)) h0
  · change τ.operatorAt p (τ.action u r) = τ.operatorAt (u⁻¹ • p) r
    rw [operatorAt_apply, operatorAt_apply, h0]
    congr 1
    induction r using Unitization.ind with
    | inl_add_inr c s =>
      have hc : τ.action u (Unitization.inl c + (s : Unitization ℂ τ.sectionAlgebra)) =
          Unitization.inl c + (τ.translate u s : Unitization ℂ τ.sectionAlgebra) := by
        simp [action, Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply,
          Unitization.algebraMap_eq_inl]
      rw [hc]
      simp [translate]

/-- The product with a bounded function on the base of an element whose scalar is zero. -/
theorem exists_frameValue_eq_smul {h : X → ℂ} (hh : Continuous h) {C : ℝ} (hC : ∀ x, ‖h x‖ ≤ C)
    {r : Unitization ℂ τ.sectionAlgebra} (hr : r.fst = 0) :
    ∃ s, ∀ ω : Option P, τ.frameValue ω s =
      (ω.elim 0 fun p => h (τ.proj p) : ℂ) • τ.frameValue ω r := by
  refine ⟨Unitization.inr ⟨_, IsSection.function_smul hh hC r.snd.2⟩, fun ω => ?_⟩
  rcases ω with - | p
  · exact (map_zero (algebraMap ℂ (H →L[ℂ] H))).trans (zero_smul ℂ _).symm
  · refine (τ.operatorAt_inr p _).trans ?_
    change h (τ.proj p) • r.snd.1 p = h (τ.proj p) • τ.operatorAt p r
    rw [operatorAt_apply, hr, map_zero, zero_add]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two representations of the group that an invertible bounded function on the base identifies act
in the same way on the classes of rank zero. -/
theorem repAct_eq_of_functions {ρ₀ ρ₁ : Γ →* Matrix ι ι ℂ} (hρ₀ : Continuous ρ₀)
    (hρ₁ : Continuous ρ₁) {S S' : X → Matrix ι ι ℂ} (hS : Continuous S) (hS' : Continuous S')
    {C : ℝ} (hC : ∀ x i j, ‖S x i j‖ ≤ C) (hC' : ∀ x i j, ‖S' x i j‖ ≤ C)
    (h1 : ∀ x, S' x * S x = 1) (h2 : ∀ x, S x * S' x = 1)
    (hρ : ∀ u x, ρ₀ u * S (u⁻¹ • x) = S x * ρ₁ u) (hρ' : ∀ u x, ρ₁ u * S' (u⁻¹ • x) = S' x * ρ₀ u)
    {c : equivariantK0 τ.action} (hc : τ.augmentation c = 0) :
    repAct (idemClass _ ρ₁ hρ₁ 1 IsIdempotentElem.one intertwines_one) c =
      repAct (idemClass _ ρ₀ hρ₀ 1 IsIdempotentElem.one intertwines_one) c := by
  have hmul : ∀ {S : X → Matrix ι ι ℂ} (_ : Continuous S) (_ : ∀ x i j, ‖S x i j‖ ≤ C) (i j : ι)
      (r : Unitization ℂ τ.sectionAlgebra), Unitization.fstHom ℂ τ.sectionAlgebra r = 0 →
        ∃ s, ∀ ω : Option P, τ.frameValue ω s =
          (ω.elim 0 fun p => S (τ.proj p) : Matrix ι ι ℂ) i j • τ.frameValue ω r :=
    fun {S} hS hC i j r hr => by
      obtain ⟨s, hs⟩ := exists_frameValue_eq_smul (hS.matrix_elem i j) (fun x => hC x i j) hr
      refine ⟨s, fun ω => (hs ω).trans ?_⟩
      rcases ω with - | p <;> rfl
  refine repAct_eq_of_transport (σ := τ.action) (ev := τ.frameValue)
    (S := fun ω : Option P => ω.elim 0 fun p => S (τ.proj p))
    (S' := fun ω : Option P => ω.elim 0 fun p => S' (τ.proj p)) eq_of_frameValue_eq
    frameValue_action hρ₀ hρ₁ τ.fstHom_action (hmul hS hC) (hmul hS' hC') (fun ω => ?_)
    (fun u ω => ?_) (fun u ω => ?_) hc
  · rcases ω with - | p
    · refine Or.inr fun r hr => ?_
      exact (congrArg (algebraMap ℂ (H →L[ℂ] H)) hr).trans (map_zero _)
    · exact Or.inl ⟨h1 _, h2 _⟩
  · rcases ω with - | p
    · exact (Matrix.mul_zero _).trans (Matrix.zero_mul _).symm
    · exact (congrArg (fun x => ρ₀ u * S x) (τ.proj_smul u⁻¹ p)).trans (hρ u _)
  · rcases ω with - | p
    · exact (Matrix.mul_zero _).trans (Matrix.zero_mul _).symm
    · exact (congrArg (fun x => ρ₁ u * S' x) (τ.proj_smul u⁻¹ p)).trans (hρ' u _)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **The restrictions of a representation along two homomorphisms that a function on the base
identifies** act in the same way on the classes of rank zero. -/
theorem repAct_repPull_eq (ψ₀ ψ₁ : Γ →ₜ* G) {δ : X → G} (hδ : Continuous δ)
    (hδψ : ∀ u x, δ (u • x) = ψ₀ u * δ x * (ψ₁ u)⁻¹) {c : equivariantK0 τ.action}
    (hc : τ.augmentation c = 0) (f : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) :
    repAct (repPull ψ₁ f) c = repAct (repPull ψ₀ f) c := by
  revert f
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext (φ := (repAct.flip c).comp (repPull ψ₁))
    (ψ := (repAct.flip c).comp (repPull ψ₀)) fun F => ?_)
  obtain ⟨r, ρ, hρ, hF⟩ := exists_repClass_eq F
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.flip_apply, hF, repPull_idemClass]
  have hbound : ∃ C : ℝ, ∀ (g : G) i j, ‖ρ g i j‖ ≤ C := by
    have h1 : ∀ i j, ∃ C : ℝ, ∀ g : G, ‖ρ g i j‖ ≤ C := fun i j => by
      obtain ⟨C, hC⟩ := (isCompact_range (hρ.matrix_elem i j).norm).bddAbove
      exact ⟨C, fun g => hC ⟨g, rfl⟩⟩
    choose C hC using h1
    refine ⟨∑ i, ∑ j, |C i j|, fun g i j => ((hC i j g).trans (le_abs_self _)).trans ?_⟩
    exact (Finset.single_le_sum (f := fun j => |C i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |C i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  obtain ⟨C, hC⟩ := hbound
  refine repAct_eq_of_functions (ρ₀ := ρ.comp ψ₀.toMonoidHom) (ρ₁ := ρ.comp ψ₁.toMonoidHom)
    (S := fun x => ρ (δ x)) (S' := fun x => ρ (δ x)⁻¹)
    (hρ.comp ψ₀.continuous_toFun) (hρ.comp ψ₁.continuous_toFun) (hρ.comp hδ) (hρ.comp hδ.inv)
    (fun x => hC _) (fun x => hC _) (fun x => ?_) (fun x => ?_) (fun u x => ?_) (fun u x => ?_) hc
  · simp only [← map_mul, inv_mul_cancel, map_one]
  · simp only [← map_mul, mul_inv_cancel, map_one]
  · change ρ (ψ₀ u) * ρ (δ (u⁻¹ • x)) = ρ (δ x) * ρ (ψ₁ u)
    rw [hδψ, ← map_mul, ← map_mul, map_inv, map_inv, inv_inv]
    simp only [mul_assoc, mul_inv_cancel_left]
  · change ρ (ψ₁ u) * ρ (δ (u⁻¹ • x))⁻¹ = ρ (δ x)⁻¹ * ρ (ψ₀ u)
    rw [hδψ, ← map_mul, ← map_mul, map_inv, map_inv]
    congr 1
    group

end CompactOperatorBundle

end KTheory
