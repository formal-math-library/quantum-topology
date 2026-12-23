/-
Radial and bounded parabolic points of a subgroup with nearest orbit points near a set.
-/
import Canon.Lemmas.Kleinian.GeometricallyFinite.CuspRank
import Canon.Lemmas.Kleinian.GeometricallyFinite.CuspStabiliser
import Canon.Lemmas.Kleinian.Chords

/-!
# Subgroups with nearest orbit points over a set

Suppose that near every point of a chord of a set some orbit point of a subgroup is, up to a
bounded error, as near as any orbit point of the group. Then a radial point of the group in the set
is radial for the subgroup. A bounded parabolic point of the group is bounded parabolic for the
subgroup on the set if it is not isolated in it: at height one over the points of the set the
nearest orbit points lie in finitely many cosets of the stabiliser.

## Main results

* `Kleinian.isRadialPoint_of_near`: radial points.
* `Kleinian.isBoundedParabolicPoint_of_near`: bounded parabolic points.
-/

noncomputable section

open Filter Topology Set Matrix Complex
open scoped MatrixGroups

namespace Kleinian

open Hyperbolic Hyperbolic.UpperHalfSpace

variable {Γ Γ' : Subgroup SL(2, ℂ)} {Λ : Set (OnePoint ℂ)} {x : OnePoint ℂ}
  {o : Hyperbolic.UpperHalfSpace} {D : ℝ}

/-- The points over the coordinate of a point of the set lie on chords through the point at
infinity of the coordinates. -/
theorem smul_mk_mem_chords {G : SL(2, ℂ)} {z : ℂ} (h0 : moebiusAtInfinity G OnePoint.infty ∈ Λ)
    (hz : moebiusAtInfinity G (z : OnePoint ℂ) ∈ Λ) {t : ℝ} (ht : 0 < t) :
    G • Hyperbolic.UpperHalfSpace.mk z t ht ∈ chords Λ := by
  have h10 : translationMatrix z 1 0 = 0 := rfl
  refine ⟨G * translationMatrix z, t, ht, ?_, ?_, ?_⟩
  · change moebiusAtInfinity (G * translationMatrix z) _ ∈ Λ
    rwa [moebiusAtInfinity_mul, moebiusAtInfinity_translationMatrix, zero_add]
  · change moebiusAtInfinity (G * translationMatrix z) _ ∈ Λ
    rwa [moebiusAtInfinity_mul, (moebiusAtInfinity_infty_iff _).2 h10]
  · rw [mul_smul]
    congr 1
    refine Hyperbolic.UpperHalfSpace.ext ?_ ?_
    · rw [smul_z_of_lower_left_eq_zero _ h10]
      simp [translationMatrix]
    · rw [smul_t_of_lower_left_eq_zero _ h10]
      simp [translationMatrix]

/-- **Radial points of the subgroup.** -/
theorem isRadialPoint_of_near (hx : x ∈ Λ) (htwo : Λ.Nontrivial)
    (hnear : ∀ p ∈ chords Λ, ∀ γ ∈ Γ, ∃ h ∈ Γ', dist (h • o) p ≤ dist (γ • o) p + D)
    (hr : IsRadialPoint Γ x) : IsRadialPoint Γ' x := by
  obtain ⟨y, hy, hyx⟩ := htwo.exists_ne x
  obtain ⟨G, hG⟩ := exists_moebiusAtInfinity_infty_eq y
  change moebiusAtInfinity G OnePoint.infty = y at hG
  obtain ⟨z, hz⟩ : ∃ z : ℂ, moebiusAtInfinity G⁻¹ x = (z : OnePoint ℂ) := by
    induction h : moebiusAtInfinity G⁻¹ x using OnePoint.rec with
    | infty => exact absurd (by rw [← hG, ← h, moebiusAtInfinity_apply_inv]) hyx
    | coe z => exact ⟨z, rfl⟩
  have hg : moebiusAtInfinity (G * translationMatrix z) ((0 : ℂ) : OnePoint ℂ) = x := by
    rw [moebiusAtInfinity_mul, moebiusAtInfinity_translationMatrix, zero_add, ← hz,
      moebiusAtInfinity_apply_inv]
  obtain ⟨C, hC⟩ := hr.exists_dist_axis hg
  rw [← hg]
  refine isRadialPoint_of_dist_axis (C := C + 2 * dist basePoint o + D) fun ε hε => ?_
  obtain ⟨t, ht, htε, γ, hγ, hd⟩ := hC ε hε
  set p := (G * translationMatrix z) • Hyperbolic.UpperHalfSpace.mk 0 t ht
  obtain ⟨h, hh, hhd⟩ := hnear p ⟨_, t, ht, by
    change moebiusAtInfinity (G * translationMatrix z) _ ∈ Λ
    rwa [hg], by
    change moebiusAtInfinity (G * translationMatrix z) _ ∈ Λ
    rwa [moebiusAtInfinity_mul, (moebiusAtInfinity_infty_iff (translationMatrix z)).2 rfl, hG],
    rfl⟩ γ hγ
  refine ⟨t, ht, htε, h, hh, ?_⟩
  have h1 := dist_triangle (h • basePoint) (h • o) p
  have h2 := dist_triangle (γ • o) (γ • basePoint) p
  rw [dist_smul] at h1 h2
  rw [dist_comm o basePoint] at h2
  linarith

/-- **Bounded parabolic points of the subgroup.** -/
theorem isBoundedParabolicPoint_of_near [DiscreteTopology Γ] (hle : Γ' ≤ Γ) (hx : x ∈ Λ)
    (hacc : AccPt x (𝓟 Λ))
    (hnear : ∀ p ∈ chords Λ, ∀ γ ∈ Γ, ∃ h ∈ Γ', dist (h • o) p ≤ dist (γ • o) p + D)
    (hb : IsBoundedParabolicPoint Γ Λ x) : IsBoundedParabolicPoint Γ' Λ x := by
  classical
  obtain ⟨⟨τ, hτ, hpar, hfix⟩, K, hK, hxK, hcov⟩ := hb
  obtain ⟨G, hG⟩ := exists_moebiusAtInfinity_infty_eq x
  change moebiusAtInfinity G OnePoint.infty = x at hG
  -- the coordinates of the compact set are bounded
  have hK' : IsCompact (((↑) : ℂ → OnePoint ℂ) ⁻¹' (moebiusAtInfinity G ⁻¹' K)) := by
    have hc : IsClosed (moebiusAtInfinity G ⁻¹' K) :=
      hK.isClosed.preimage (Deformation.moebiusHomeomorph G).continuous
    exact ((OnePoint.isClosed_iff_of_notMem (by rwa [mem_preimage, hG])).1 hc).2
  obtain ⟨C, hC⟩ := (hK'.image (f := fun z : ℂ =>
    dist o (G • Hyperbolic.UpperHalfSpace.mk z 1 one_pos)) (continuous_const.dist
      ((isometry_smul _ G).continuous.comp (isOpenEmbedding_coords.isInducing.continuous_iff.2
        (continuous_id.prodMk continuous_const))))).bddAbove
  -- representatives of the finitely many cosets
  have hF : {f | f ∈ Γ ∧ dist (f • o) o ≤ 2 * C + D}.Finite := by
    refine (finite_dist_basePoint_le Γ (2 * C + D + 2 * dist basePoint o)).subset ?_
    rintro f ⟨hf, hd⟩
    refine ⟨hf, ?_⟩
    have h1 := dist_triangle4 basePoint o (f • o) (f • basePoint)
    rw [dist_smul f, dist_comm o (f • o), dist_comm o basePoint] at h1
    linarith
  let Q : SL(2, ℂ) → SL(2, ℂ) → Prop := fun f a =>
    a ∈ Γ ∧ moebiusAtInfinity a x = x ∧ a⁻¹ * f ∈ Γ'
  let c : SL(2, ℂ) → SL(2, ℂ) := fun f => if h : ∃ a, Q f a then h.choose else 1
  have hcfix : ∀ f, moebiusAtInfinity (c f) x = x := fun f => by
    simp only [c]
    split_ifs with h
    exacts [h.choose_spec.2.1, moebiusAtInfinity_one x]
  have hK'' : IsCompact (⋃ f ∈ hF.toFinset, moebiusAtInfinity (c f)⁻¹ '' K) :=
    hF.toFinset.finite_toSet.isCompact_biUnion fun f _ =>
      hK.image (Deformation.moebiusHomeomorph _).continuous
  have hxK'' : x ∉ ⋃ f ∈ hF.toFinset, moebiusAtInfinity (c f)⁻¹ '' K := by
    simp only [mem_iUnion, not_exists]
    rintro f - ⟨k, hk, e⟩
    refine hxK ?_
    rwa [← hcfix f, ← e, moebiusAtInfinity_apply_inv]
  have hcov' : ∀ y ∈ Λ, y ≠ x → ∃ δ ∈ Γ', moebiusAtInfinity δ x = x ∧
      moebiusAtInfinity δ y ∈ ⋃ f ∈ hF.toFinset, moebiusAtInfinity (c f)⁻¹ '' K := by
    intro y hy hyx
    obtain ⟨δ, hδ, hδx, hδy⟩ := hcov y hy hyx
    obtain ⟨z, hz⟩ : ∃ z : ℂ, moebiusAtInfinity G⁻¹ y = (z : OnePoint ℂ) := by
      induction h : moebiusAtInfinity G⁻¹ y using OnePoint.rec with
      | infty => exact absurd (by rw [← hG, ← h, moebiusAtInfinity_apply_inv]) hyx
      | coe z => exact ⟨z, rfl⟩
    have hGz : moebiusAtInfinity G (z : OnePoint ℂ) = y := by
      rw [← hz, moebiusAtInfinity_apply_inv]
    set p := G • Hyperbolic.UpperHalfSpace.mk z 1 one_pos
    -- the stabiliser carries the height-one point over `y` to one over the compact set
    have hfixG : moebiusAtInfinity δ (moebiusAtInfinity G OnePoint.infty) =
        moebiusAtInfinity G OnePoint.infty := by rw [hG, hδx]
    set d := G⁻¹ * δ * G
    have hd0 : d 1 0 = 0 := apply_one_zero_eq_zero_of_fixed hfixG
    have hd1 : ‖d 0 0‖ = 1 :=
      norm_apply_zero_zero_eq_one hτ hδ hpar (by rw [hG, hfix]) hfixG
    have hδp : dist (δ⁻¹ • o) p ≤ C := by
      have hmem : (d 0 0 ^ 2 * z + d 0 0 * d 0 1 : ℂ) ∈
          ((↑) : ℂ → OnePoint ℂ) ⁻¹' (moebiusAtInfinity G ⁻¹' K) := by
        rw [mem_preimage, mem_preimage, ← moebiusAtInfinity_coe_of_upper hd0,
          ← moebiusAtInfinity_mul, show G * d = δ * G by simp only [d]; group,
          moebiusAtInfinity_mul, hGz]
        exact hδy
      have e : δ • p = G • Hyperbolic.UpperHalfSpace.mk (d 0 0 ^ 2 * z + d 0 0 * d 0 1) 1 one_pos := by
        rw [← mul_smul, show δ * G = G * d by simp only [d]; group, mul_smul]
        congr 1
        refine Hyperbolic.UpperHalfSpace.ext ?_ ?_
        · rw [smul_z_of_lower_left_eq_zero _ hd0]
          rfl
        · rw [smul_t_of_lower_left_eq_zero _ hd0, normSq_eq_norm_sq, hd1]
          simp
      calc dist (δ⁻¹ • o) p = dist (δ • δ⁻¹ • o) (δ • p) := (dist_smul δ _ _).symm
        _ = dist o (δ • p) := by rw [smul_inv_smul]
        _ ≤ C := e ▸ hC ⟨_, hmem, rfl⟩
    obtain ⟨h, hh, hhd⟩ := hnear p (smul_mk_mem_chords (hG ▸ hx) (hGz ▸ hy) one_pos) δ⁻¹
      (inv_mem hδ)
    have hf : δ * h ∈ hF.toFinset := hF.mem_toFinset.2 ⟨mul_mem hδ (hle hh), by
      have h1 := dist_triangle_right (h • o) (δ⁻¹ • o) p
      rw [← dist_smul δ, ← mul_smul, smul_inv_smul] at h1
      linarith⟩
    obtain ⟨hcΓ, -, hcΓ'⟩ : Q (δ * h) (c (δ * h)) := by
      have he : ∃ a, Q (δ * h) a := ⟨δ, hδ, hδx, by rwa [inv_mul_cancel_left]⟩
      simp only [c, dif_pos he]
      exact he.choose_spec
    refine ⟨(c (δ * h))⁻¹ * δ, ?_, ?_, mem_biUnion hf ⟨_, hδy, ?_⟩⟩
    · have := mul_mem hcΓ' (inv_mem hh)
      rwa [← mul_assoc, mul_inv_cancel_right] at this
    · rw [moebiusAtInfinity_mul, hδx, moebiusAtInfinity_inv_eq_self (hcfix _)]
    · rw [moebiusAtInfinity_mul]
  refine ⟨?_, _, hK'', hxK'', hcov'⟩
  -- without a parabolic element the point would be isolated
  by_contra hno
  push Not at hno
  have hfin := finite_stabilizer_of_forall_not_isParabolic hle hτ hpar hfix
    fun δ hδ hδx hp => hno δ hδ hp hδx
  set S := ⋃ δ ∈ hfin.toFinset, moebiusAtInfinity δ⁻¹ '' (⋃ f ∈ hF.toFinset,
    moebiusAtInfinity (c f)⁻¹ '' K)
  have hS : IsClosed S := (hfin.toFinset.finite_toSet.isCompact_biUnion fun δ _ =>
    hK''.image (Deformation.moebiusHomeomorph _).continuous).isClosed
  have hxS : x ∉ S := by
    simp only [S, mem_iUnion, not_exists]
    rintro δ hδ ⟨k, hk, e⟩
    rw [hfin.mem_toFinset] at hδ
    refine hxK'' ?_
    rwa [show x = k by rw [← hδ.2, ← e, moebiusAtInfinity_apply_inv]]
  obtain ⟨y, ⟨hyS, hyΛ⟩, hyx⟩ := accPt_iff_nhds.1 hacc Sᶜ (hS.isOpen_compl.mem_nhds hxS)
  obtain ⟨δ, hδ, hδx, hδy⟩ := hcov' y hyΛ hyx
  exact hyS (mem_biUnion (hfin.mem_toFinset.2 ⟨hδ, hδx⟩)
    ⟨_, hδy, moebiusAtInfinity_inv_apply δ y⟩)

end Kleinian
