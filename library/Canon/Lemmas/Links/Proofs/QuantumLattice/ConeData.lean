/-
Two versions of the automorphisms of a cone that compare a symmetry with a state.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.Homogeneity.Step
import Canon.Lemmas.Analysis.CStarAlgebra.Implementers
import Canon.Lemmas.Links.QuantumLattice.AutOn
import Canon.Lemmas.Quantum.Lattice.TwoDim.ConeGeometry
import Canon.Lemmas.Quantum.Lattice.TwoDim.IndexData
import Canon.Lemmas.Quantum.Lattice.TwoDim.PlanarCone
import Canon.Published.QuantumLattice.PlanarIndex

/-!
# Cone data and cone factorisations

Ogata's index of a state `ω` of a planar quantum spin system with a symmetry is computed from
automorphisms of the two halves of a cone, which make up for the effect on `ω` of the symmetry `β g`
of the upper half plane. The library has two versions of these automorphisms. In cone data,
unitaries `W g` implement `β g * (ηL g * ηR g)⁻¹` in a GNS representation of `ω`. In a cone
factorisation, automorphisms `β' g` that keep `ω` are `ηL g * ηR g * β g` up to inner automorphisms.

For a pure state, both versions have the same automorphisms, once these are inverted and moved past
`β g`. The step from the unitaries `W g` to the automorphisms `β' g` uses Kadison's transitivity
theorem: a unitary of the quasi-local algebra moves the cyclic vector to its image under `W g`, up
to a phase.

## Main results

* `Published.Links.ConeData.exists_isConeData_iff`: cone data and cone factorisations agree.
* `Published.Links.ConeData.isConeData_iff`: cone data with given unitaries, in any representation.
* `Published.Links.ConeData.planarCone_inter_halfPlane`: the halves of cones are the same.
* `Published.Links.ConeData.exists_unitary_apply_eq`: transitivity of the unitaries of the algebra
  in an irreducible representation.
-/

namespace Published.Links.ConeData

open Quantum.Lattice Published.QuantumLattice
open scoped InnerProductSpace

universe u v

variable {A : Type u} [CStarAlgebra A] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)}

/-- In an irreducible representation, unitaries of the algebra move a vector to every vector of the
same length, up to a phase. -/
theorem exists_unitary_apply_eq (hπ : π.IsIrreducibleRep) {x y : H} (h : ‖x‖ = ‖y‖) :
    ∃ (v : unitary A) (c : ℂ), ‖c‖ = 1 ∧ π v x = c • y := by
  obtain ⟨c, hc, hxy⟩ := RCLike.exists_norm_eq_mul_self ⟪x, y⟫_ℂ
  have hz : ⟪x, c • y⟫_ℂ = ⟪c • y, x⟫_ℂ := by
    rw [← inner_conj_symm (c • y) x, inner_smul_right, ← hxy]
    exact (RCLike.conj_ofReal _).symm
  have hn : ‖x‖ = ‖c • y‖ := by rw [norm_smul, hc, one_mul, h]
  set z := c • y
  let D : Submodule ℂ H := ℂ ∙ (x - z)
  set Q := D.starProjection
  have hQx : Q x = (2 : ℂ)⁻¹ • (x - z) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) fun w hw => ?_
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [show x - (2 : ℂ)⁻¹ • (x - z) = (2 : ℂ)⁻¹ • (x + z) by module, inner_smul_left,
      inner_smul_right, inner_sub_right, inner_add_left, inner_add_left, hz,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hn]
    ring
  obtain ⟨a, ha, haF⟩ := hπ.exists_isSelfAdjoint_apply_eq ((ℂ ∙ x) ⊔ D) (x := (Real.pi : ℂ) • Q)
    (IsSelfAdjoint.smul (Complex.conj_ofReal _) (isSelfAdjoint_starProjection D))
  refine ⟨selfAdjoint.expUnitary ⟨a, ha⟩, c, hc, ?_⟩
  have hπc : Continuous π := AddMonoidHomClass.continuous_of_bound π 1 fun b => by
    simpa using NonUnitalStarAlgHom.norm_apply_le π b
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ (H →L[ℂ] H)
  have hQD : Q x ∈ D := Submodule.starProjection_apply_mem D _
  rw [selfAdjoint.expUnitary_coe, NormedSpace.map_exp π hπc, map_smul,
    CStarAlgebra.exp_smul_apply_eq_sub (Q := Q)
      (haF x (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (by rw [haF _ (Submodule.mem_sup_right hQD), smul_apply,
        Submodule.starProjection_eq_self_iff.2 hQD]), hQx]
  module

variable {n : ℕ} {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι} {θ : ℝ}

/-- An automorphism that preserves all regions carries the inverse of `η` to an automorphism of a
region exactly if `η` is supported in the region. -/
theorem isAutOn_conj_inv_iff {b η : A ≃⋆ₐ[ℂ] A} (hb : b ∈ hι.regionPreserving)
    {Γ : Set (Fin 2 → ℤ)} : hι.IsAutOn Γ (b * η⁻¹ * b⁻¹) ↔ η ∈ hι.supportedAut Γ := by
  rw [isAutOn_iff_mem_supportedAut]
  refine ⟨fun h => ?_, fun h => hι.conj_mem_supportedAut hb (inv_mem h)⟩
  have h' := hι.conj_mem_supportedAut (inv_mem hb) (inv_mem h)
  rwa [show b⁻¹ * (b * η⁻¹ * b⁻¹)⁻¹ * b⁻¹⁻¹ = η by group] at h'

/-- The product of automorphisms of the two halves of a cone, inverted and moved past `b`. -/
theorem mul_inv_eq {ηL ηR : A ≃⋆ₐ[ℂ] A}
    (hL : ηL ∈ hι.supportedAut (planarCone θ ∩ halfPlane 0 false))
    (hR : ηR ∈ hι.supportedAut (planarCone θ ∩ halfPlane 0 true)) (b : A ≃⋆ₐ[ℂ] A) :
    b * (ηL * ηR)⁻¹ = b * ηL⁻¹ * b⁻¹ * (b * ηR⁻¹ * b⁻¹) * b := by
  rw [(hι.commute_of_supportedAut hL hR (Set.disjoint_left.2 fun p hp hp' => by
    simpa using hp.2.trans hp'.2.symm)).eq]
  group

variable {G : Type} [Group G] {U : G →* Matrix.unitaryGroup (Fin n) ℂ} {β : G →* (A ≃⋆ₐ[ℂ] A)}
  {ηL ηR : G → A ≃⋆ₐ[ℂ] A} {W : G → unitary (H →L[ℂ] H)}

/-- For given unitaries `W g` and any representation, the data `Quantum.Lattice.IsConeData` on the
halves of a cone consist of a factorisation `Published.QuantumLattice.IsConeFactorization` of the
automorphisms that the unitaries implement. -/
theorem isConeData_iff (hU : hι.IsOnSiteAction U (halfPlane 1 true) β) :
    IsConeData hι π (planarCone θ ∩ halfPlane 0 false) (planarCone θ ∩ halfPlane 0 true)
        β ηL ηR W ↔
      (∀ g, π.IsImplementer (β g * (ηL g * ηR g)⁻¹) (W g)) ∧
      IsConeFactorization hι U θ β (fun g => β g * (ηL g * ηR g)⁻¹)
        (fun g => β g * (ηL g)⁻¹ * (β g)⁻¹) fun g => β g * (ηR g)⁻¹ * (β g)⁻¹ := by
  refine ⟨fun h => ⟨h.implements, hU,
      fun g => (isAutOn_conj_inv_iff (h.preserving g)).2 (h.left_mem g),
      fun g => (isAutOn_conj_inv_iff (h.preserving g)).2 (h.right_mem g), fun g => ⟨1, ?_⟩⟩,
    fun ⟨h, h'⟩ => ⟨fun g => (isAutOn_conj_inv_iff (hU.mem_regionPreserving g)).1 (h'.left g),
      fun g => (isAutOn_conj_inv_iff (hU.mem_regionPreserving g)).1 (h'.right g),
      hU.mem_regionPreserving, h⟩⟩
  rw [map_one, one_mul, mul_inv_eq (h.left_mem g) (h.right_mem g)]

/-- **`Quantum.Lattice.IsConeData` and `Published.QuantumLattice.IsConeFactorization` have the same
automorphisms**, up to inversion and conjugation by `β g`. Let `π` be a GNS representation of a pure
state `ω`, and let `β` be the on-site action of the group on the upper half plane. Then some
unitaries complete `ηL` and `ηR` to cone data on the halves of a cone exactly if some automorphisms
`β' g` keep `ω` and factor with the automorphisms `β g * (ηL g)⁻¹ * (β g)⁻¹` and
`β g * (ηR g)⁻¹ * (β g)⁻¹` of the halves. All factorisations arise in this way, for inversion and
conjugation are bijections. -/
theorem exists_isConeData_iff (hU : hι.IsOnSiteAction U (halfPlane 1 true) β) {ω : A →ₗ[ℂ] ℂ}
    (hω : CStarAlgebra.IsPureState ω) {Ω : H} (hπ : π.IsGNSTriple ω Ω) :
    (∃ W, IsConeData hι π (planarCone θ ∩ halfPlane 0 false) (planarCone θ ∩ halfPlane 0 true)
        β ηL ηR W) ↔
      ∃ β' : G → A ≃⋆ₐ[ℂ] A, (∀ g a, ω (β' g a) = ω a) ∧
        IsConeFactorization hι U θ β β' (fun g => β g * (ηL g)⁻¹ * (β g)⁻¹)
          fun g => β g * (ηR g)⁻¹ * (β g)⁻¹ := by
  constructor
  · rintro ⟨W, h⟩
    have hv : ∀ g, ∃ v : unitary A, ∀ a,
        ω (Unitary.conjStarAlgAut ℂ A v ((β g * (ηL g * ηR g)⁻¹) a)) = ω a := fun g => by
      obtain ⟨v, c, hc, hv⟩ := exists_unitary_apply_eq (hω.isIrreducibleRep hπ)
        (Unitary.norm_map (W g) Ω).symm
      have hW : star (W g : H →L[ℂ] H) (π v Ω) = c • Ω := by
        rw [hv, map_smul, ← mul_apply_eq_comp, Unitary.star_mul_self_of_mem (W g).2,
          one_apply_eq_self]
      refine ⟨star v, fun a => ?_⟩
      rw [← hπ.inner_apply, ← hπ.inner_apply, Unitary.conjStarAlgAut_apply, map_mul, map_mul,
        h.implements g, Unitary.coe_star, star_star, map_star, mul_apply_eq_comp, mul_apply_eq_comp,
        mul_apply_eq_comp, mul_apply_eq_comp, hW, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, hW, map_smul, inner_smul_left, inner_smul_right,
        ← mul_assoc, RCLike.conj_mul, hc]
      simp
    choose v hv using hv
    obtain ⟨-, h'⟩ := (isConeData_iff hU).1 h
    refine ⟨fun g => Unitary.conjStarAlgAut ℂ A (v g) * (β g * (ηL g * ηR g)⁻¹), hv, hU,
      h'.left, h'.right, fun g => ?_⟩
    obtain ⟨w, hw⟩ := h'.exists_eq g
    exact ⟨v g * w, by rw [hw, map_mul]; group⟩
  · rintro ⟨β', hβ', h'⟩
    have h := hU.mem_regionPreserving
    have hL := fun g => (isAutOn_conj_inv_iff (h g)).1 (h'.left g)
    have hR := fun g => (isAutOn_conj_inv_iff (h g)).1 (h'.right g)
    have hW : ∀ g, ∃ w, π.IsImplementer (β g * (ηL g * ηR g)⁻¹) w := fun g => by
      obtain ⟨V, hV, -⟩ := hπ.existsUnique_implementer (β' g) (hβ' g)
      obtain ⟨v, hv⟩ := h'.exists_eq g
      have h1 : π.IsImplementer (Unitary.conjStarAlgAut ℂ A v) ⟨π v, Unitary.map_mem π v.2⟩ :=
        fun a => by rw [Unitary.conjStarAlgAut_apply, map_mul, map_mul, map_star]
      refine ⟨_, Eq.subst (motive := fun f => π.IsImplementer f _) ?_
        (h1.inv.mul fun a => (hπ.conj_apply hV a).symm)⟩
      rw [hv, mul_inv_eq (hL g) (hR g)]
      group
    choose W hW using hW
    exact ⟨W, hL, hR, h, hW⟩

/-- Below a right angle, the halves of a cone are those of the cone whose slope is the tangent. -/
theorem planarCone_inter_halfPlane (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    planarCone θ ∩ halfPlane 0 false = slopeCone (Real.tan θ) ∩ leftHalf ∧
      planarCone θ ∩ halfPlane 0 true = slopeCone (Real.tan θ) ∩ rightHalf := by
  rw [show planarCone θ = slopeCone (Real.tan θ) from
      Set.ext fun p => mem_planarCone_iff hθ.1 hθ.2,
    show halfPlane 0 false = leftHalf from Set.ext fun p => by simp [halfPlane, leftHalf],
    show halfPlane 0 true = rightHalf from Set.ext fun p => by simp [halfPlane, rightHalf]]
  exact ⟨rfl, rfl⟩

end Published.Links.ConeData
