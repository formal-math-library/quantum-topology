/-
Axes of rotations of three-space, and groups of four rotations.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Groups of four rotations of three-space

A rotation of three-space which is not the identity has an axis.  In a group of four rotations
without a common axis each element reverses the axes of the two others, so the three axes are
orthogonal.

## Main results

* `FurtherProofs.Orbifold.exists_axis`: the axis of a rotation.
* `FurtherProofs.Orbifold.exists_signs_of_card_eq_four`: groups of four rotations.
-/

open Module
open scoped RealInnerProductSpace

namespace FurtherProofs.Orbifold

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **A rotation of three-space** which is not the identity has an axis. -/
theorem exists_axis (hV : finrank ℝ V = 3) {a : V ≃ₗᵢ[ℝ] V}
    (hdet : LinearMap.det (a.toLinearEquiv : V →ₗ[ℝ] V) = 1) (ha : a ≠ 1) :
    ∃ u, ‖u‖ = 1 ∧ a u = u ∧ ∀ v, a v = v → ∃ c : ℝ, v = c • u := by
  let f : V →ₗ[ℝ] V := (a.toLinearEquiv : V →ₗ[ℝ] V)
  let K : Submodule ℝ V := (ContinuousLinearMap.id ℝ V - a).ker
  have hK (v) : v ∈ K ↔ a v = v := by
    rw [eq_comm, ← sub_eq_zero]
    rfl
  -- there is a fixed vector
  have h1 : LinearMap.det (f - 1) = 0 := by
    have hadj : LinearMap.det (LinearMap.adjoint (f - 1)) = LinearMap.det (f - 1) := by
      rw [← LinearMap.det_toMatrix (stdOrthonormalBasis ℝ V).toBasis, LinearMap.toMatrix_adjoint,
        Matrix.det_conjTranspose, star_trivial, LinearMap.det_toMatrix]
    have h2 : f - 1 = f * -LinearMap.adjoint (f - 1) := by
      refine LinearMap.ext fun v => ext_inner_right ℝ fun w => ?_
      obtain ⟨w, rfl⟩ := a.surjective w
      show ⟪a v - v, a w⟫ = ⟪a (-LinearMap.adjoint (f - 1) v), a w⟫
      rw [a.inner_map_map, inner_neg_left, LinearMap.adjoint_inner_left, inner_sub_left,
        a.inner_map_map]
      show _ = -⟪v, a w - w⟫
      rw [inner_sub_right, neg_sub]
    have h3 := congrArg LinearMap.det h2
    rw [map_mul, show LinearMap.det f = 1 from hdet, one_mul, ← neg_one_smul ℝ, LinearMap.det_smul,
      hV, hadj] at h3
    linarith
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h1).ne'
  have hau : a u = u := sub_eq_zero.1 hu
  -- the fixed vectors are a line
  have h2 : finrank ℝ K = 1 := by
    have h3 : finrank ℝ K ≠ 0 := fun h3 =>
      hu0 ((Submodule.mem_bot ℝ).1 (Submodule.finrank_eq_zero.1 h3 ▸ (hK u).2 hau))
    have h4 := K.finrank_add_finrank_orthogonal
    by_contra h5
    obtain ⟨l, hl, hal⟩ := a.reflections_generate_dim_aux (n := 1) (show finrank ℝ Kᗮ ≤ 1 by omega)
    match l, hl with
    | [], _ => exact ha hal
    | [v], _ =>
      rw [List.map_singleton, List.prod_singleton] at hal
      have h6 := Submodule.det_reflection (ℝ ∙ v)ᗮ
      rw [← hal, Submodule.orthogonal_orthogonal] at h6
      rcases eq_or_ne v 0 with rfl | hv
      · refine ha (hal.trans (LinearIsometryEquiv.ext fun w => ?_))
        exact Submodule.reflection_mem_subspace_eq_self (by simp)
      · rw [finrank_span_singleton hv, pow_one] at h6
        exact absurd (hdet.symm.trans h6) (by norm_num)
  refine ⟨‖u‖⁻¹ • u, norm_smul_inv_norm hu0, by rw [map_smul, hau], fun v hv => ?_⟩
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h2
    (fun h => hu0 (congrArg Subtype.val h) : (⟨u, (hK u).2 hau⟩ : K) ≠ 0) ⟨v, (hK v).2 hv⟩
  refine ⟨c * ‖u‖, ?_⟩
  rw [smul_smul, mul_inv_cancel_right₀ (norm_ne_zero_iff.2 hu0)]
  exact (congrArg Subtype.val hc).symm

/-- Three signs with product one are positive, or only one of them is. -/
private theorem signs_eq : ∀ ε : Fin 3 → ℤˣ, ∏ i, ε i = 1 →
    ε = 1 ∨ ∃ j, ε = fun i => if i = j then 1 else -1 := by
  decide

/-- **A group of four rotations** of three-space which fixes only the origin consists of the even
sign changes in an orthonormal basis. -/
theorem exists_signs_of_card_eq_four (hV : finrank ℝ V = 3) {G : Subgroup (V ≃ₗᵢ[ℝ] V)}
    (hG : Nat.card G = 4) (hdet : ∀ g ∈ G, LinearMap.det (g.toLinearEquiv : V →ₗ[ℝ] V) = 1)
    (h0 : ∀ v, (∀ g ∈ G, g v = v) → v = 0) : ∃ b : OrthonormalBasis (Fin 3) ℝ V,
      (∀ g ∈ G, ∃ ε : Fin 3 → ℤˣ, ∏ i, ε i = 1 ∧ ∀ i, g (b i) = ((ε i : ℤ) : ℝ) • b i) ∧
      ∀ ε : Fin 3 → ℤˣ, ∏ i, ε i = 1 → ∃ g ∈ G, ∀ i, g (b i) = ((ε i : ℤ) : ℝ) • b i := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  obtain ⟨⟨hcomm⟩⟩ := IsPGroup.isMulCommutative_of_card_eq_prime_sq (G := G) (p := 2) (by
    rw [hG]; norm_num)
  choose u hu1 hu hu' using fun g : {g : G // g ≠ 1} =>
    exists_axis hV (hdet g.1 g.1.2) fun h => g.2 (Subtype.ext h)
  -- the elements of the group reverse the axes of the other ones
  have hneg {g h : {g : G // g ≠ 1}} (hgh : g ≠ h) : h.1.1 (u g) = -u g := by
    obtain ⟨c, hc⟩ := hu' g (h.1.1 (u g)) (by
      have h1 := congrArg (fun k : G => k.1 (u g)) (hcomm g.1 h.1)
      exact h1.trans (congrArg h.1.1 (hu g)))
    have h1 := h.1.1.norm_map (u g)
    rw [hc, norm_smul, hu1, mul_one, Real.norm_eq_abs] at h1
    rcases eq_or_eq_neg_of_abs_eq h1 with rfl | rfl
    · rw [one_smul] at hc
      let S : Subgroup G :=
        { carrier := {k | k.1 (u g) = u g}
          mul_mem' := fun {a b} ha hb => (congrArg a.1 hb).trans ha
          one_mem' := rfl
          inv_mem' := fun {a} ha => a.1.symm_apply_eq.2 (Eq.symm ha) }
      have h2 : 2 < (S : Set G).ncard := (Set.two_lt_ncard_iff (Set.toFinite _)).2
        ⟨1, g.1, h.1, S.one_mem, hu g, hc, g.2.symm, h.2.symm, fun h => hgh (Subtype.ext h)⟩
      have h3 : Nat.card S ∣ 4 := hG ▸ S.card_subgroup_dvd_card
      have h4 : Nat.card S = 4 := by
        have h5 := Nat.le_of_dvd (by norm_num) h3
        change 2 < Nat.card S at h2
        interval_cases Nat.card S <;> omega
      have h5 : S = ⊤ := S.eq_top_of_card_eq (h4.trans hG.symm)
      refine absurd (h0 (u g) fun k hk => ?_) (norm_ne_zero_iff.1 ((hu1 g).trans_ne one_ne_zero))
      exact (h5 ▸ Subgroup.mem_top _ : (⟨k, hk⟩ : G) ∈ S)
    · rw [hc, neg_one_smul]
  have h3 : Nat.card {g : G // g ≠ 1} = 3 := by
    have := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card] at hG ⊢
    simp [Fintype.card_subtype_compl, hG]
  let e := (Finite.equivFinOfCardEq h3).symm
  have hb : Orthonormal ℝ fun i => u (e i) := by
    refine ⟨fun i => hu1 _, fun i j hij => ?_⟩
    have h1 := (e i).1.1.inner_map_map (u (e i)) (u (e j))
    rw [hu, hneg (e.injective.ne hij.symm), inner_neg_right] at h1
    linarith
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (s := Set.univ)
    (v := fun i => u (e i)) (hV.trans (Fintype.card_fin 3).symm) (hb.comp _ Subtype.val_injective)
  replace hb (i) : b i = u (e i) := hb i trivial
  have he (i j) : (e j).1.1 (b i) = (((if i = j then 1 else -1 : ℤˣ) : ℤ) : ℝ) • b i := by
    rw [hb]
    split_ifs with hij
    · rw [hij, hu]; simp
    · rw [hneg (e.injective.ne hij)]; simp
  refine ⟨b, fun g hg => ?_, fun ε hε => ?_⟩
  · by_cases h1 : g = 1
    · exact ⟨1, by simp, fun i => by simp [h1]⟩
    · obtain ⟨j, hj⟩ := e.surjective ⟨⟨g, hg⟩, fun h => h1 (congrArg Subtype.val h)⟩
      refine ⟨fun i => if i = j then 1 else -1, ?_, fun i => ?_⟩
      · clear hj
        revert j
        decide
      · rw [← he, hj]
  · rcases signs_eq ε hε with rfl | ⟨j, rfl⟩
    · exact ⟨1, G.one_mem, fun i => by simp⟩
    · exact ⟨_, (e j).1.2, fun i => he i j⟩

end FurtherProofs.Orbifold
