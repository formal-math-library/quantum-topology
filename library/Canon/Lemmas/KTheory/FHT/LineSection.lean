/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.LineClasses
import Canon.Lemmas.KTheory.FHT.FixedVector
import Canon.Lemmas.KTheory.Sections.Maps
import Canon.Lemmas.KTheory.Sections.PointGroups

/-!
# The section of a line of eigenvectors

Over a compact base fixed by a torus that is the whole group, a continuous family of splittings
with a continuous eigenvector of one weight gives an equivariant map of the scalars into the
sections, the projection onto the line of the vector in each frame of the family.  Over a point the
character of the image of a class, at the lift of a torus element that a splitting gives, is the
character of the weight times that of the class.

## Main definitions

* `KTheory.CompactOperatorBundle.TorusSplitting.lift`: the lift of the torus to the extension of
  the frame of a splitting.

## Main results

* `KTheory.CompactOperatorBundle.exists_lineHom`: the map.
* `KTheory.CompactOperatorBundle.character_lift_pointEquiv`: the characters at a point.
-/

open Filter InnerProductSpace LieStrata Set
open scoped Topology ZeroAtInfty Matrix.Norms.Operator
open ZeroAtInftyContinuousMap (mapValues)

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {ι G X P H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [Nontrivial H] [TopologicalSpace P]
  [MulAction G P] {τ : CompactOperatorBundle G X H P} {a : (ι → ℝ) → G}

/-- The lift of the torus to the extension of the frame of a splitting. -/
def TorusSplitting.lift (S : τ.TorusSplitting a) (y : ι → ℝ) : τ.FrameExtension S.frame :=
  (⟨(a y, S.rep y), S.smul_frame y⟩ : τ.frameSubgroup S.frame)

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The torus element of the lift. -/
@[simp]
theorem TorusSplitting.frameHom_lift (S : τ.TorusSplitting a) (y : ι → ℝ) :
    τ.frameHom S.frame (S.lift y) = a y := rfl

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The operator of the lift. -/
@[simp]
theorem TorusSplitting.frameRep_lift (S : τ.TorusSplitting a) (y : ι → ℝ) :
    τ.frameRep S.frame (S.lift y) = (S.rep y : H →L[ℂ] H) := rfl

omit [Nontrivial H] in
/-- The projection onto a line moved by a unitary operator. -/
theorem star_mul_rankOne_mul (w : unitary (H →L[ℂ] H)) (v : H) :
    star (w : H →L[ℂ] H) * rankOne ℂ v v * (w : H →L[ℂ] H) =
      rankOne ℂ (star (w : H →L[ℂ] H) v) (star (w : H →L[ℂ] H) v) := by
  ext x
  simp only [mul_apply_eq_comp, rankOne_apply, map_smul]
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

omit [Nontrivial H] in
/-- The inverse of a frame at a continuously varying compact operator depends continuously on
both. -/
theorem continuous_inverse_comp {Y : Type*} [TopologicalSpace Y] {ψ : Y → Frame H}
    (hψ : Continuous ψ) {f : Y → H →L[ℂ] H} (hf : Continuous f)
    (hc : ∀ y, IsCompactOperator (f y)) : Continuous fun y => (ψ y).inverse (f y) := by
  refine continuous_iff_continuousAt.2 fun y => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hle : ∀ y', ‖(ψ y').inverse (f y') - (ψ y).inverse (f y)‖ ≤
      ‖f y' - f y‖ + ‖f y - (ψ y').1 ((ψ y).inverse (f y))‖ := fun y' => by
    rw [← (ψ y').norm_apply, (ψ y').map_sub, Frame.apply_inverse]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hlim : Continuous fun y' =>
      ‖f y' - f y‖ + ‖f y - (ψ y').1 ((ψ y).inverse (f y))‖ :=
    (hf.sub continuous_const).norm.add (continuous_const.sub
      ((Frame.continuous_apply ((ψ y).isCompactOperator_inverse (hc y))).comp hψ)).norm
  exact squeeze_zero (fun _ => norm_nonneg _) hle
    (hlim.tendsto' y 0 (by simp [Frame.apply_inverse]))

variable [Fintype ι]

/-- **The map of the scalars of a line of eigenvectors.** -/
theorem exists_lineHom [CompactSpace X] (hsurj : Function.Surjective a)
    {S : X → τ.TorusSplitting a} (hS : IsContinuousFamily S) (hpoint : ∀ x, (S x).point = x)
    {ν : ι → ℤ} {v : X → H} (hv : Continuous v) (hv1 : ∀ x, ‖v x‖ = 1)
    (heig : ∀ x y, ((S x).rep y : H →L[ℂ] H) (v x) = (weightExp ν y : ℂ) • v x) :
    ∃ φ : Matrix (Fin 1) (Fin 1) ℂ →ₙₐ[ℂ] τ.Sections,
        (AlgAction.scalarMatrixAction G).IsEquivariant τ.sectionsAction φ ∧ Continuous φ ∧
        ∀ M x w, φ M (τ.act (S x).frame w) =
          M 0 0 • rankOne ℂ (star (w : H →L[ℂ] H) (v x)) (star (w : H →L[ℂ] H) (v x)) := by
  classical
  have hex : ∀ p, ∃ w, τ.act (S (τ.proj p)).frame w = p := fun p =>
    τ.exists_act_eq _ p (hpoint (τ.proj p))
  choose w hw using hex
  let Q : X → H →L[ℂ] H := fun x => rankOne ℂ (v x) (v x)
  have hQ : ∀ x, IsCompactOperator (Q x) := fun x => isCompactOperator_rankOne_apply _ _
  let f : P → H →L[ℂ] H := fun p =>
    star (w p : H →L[ℂ] H) * Q (τ.proj p) * (w p : H →L[ℂ] H)
  -- the value does not depend on the operator
  have hval : ∀ x u, f (τ.act (S x).frame u) = star (u : H →L[ℂ] H) * Q x * u := fun x u => by
    have hx : τ.proj (τ.act (S x).frame u) = x := (τ.proj_act _ _).trans (hpoint x)
    obtain ⟨z, hz⟩ := (τ.act_eq_act_iff (S x).frame u (w (τ.act (S x).frame u))).1 (by
      have h := hw (τ.act (S x).frame u)
      rw [hx] at h
      exact h.symm)
    show star (w _ : H →L[ℂ] H) * Q (τ.proj _) * _ = _
    rw [hx, hz, star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hzn : starRingEnd ℂ z * z = 1 := by
      obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
      have h1 : ‖z‖ = 1 := by
        have h2 := Unitary.norm_map u e
        rw [show (u : H →L[ℂ] H) e = z • (w (τ.act (S x).frame u) : H →L[ℂ] H) e from
          congrArg (fun T : H →L[ℂ] H => T e) hz, norm_smul, Unitary.norm_map, he, mul_one] at h2
        exact h2
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h1]
      simp
    rw [Complex.star_def, hzn, one_smul]
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    obtain ⟨U, hU, hpU, φ, -, hφ₂⟩ := τ.exists_trivialization (τ.proj p)
    let O : Set P := τ.proj ⁻¹' U
    have hO : IsOpen O := hU.preimage τ.continuous_proj
    have hmem : ∀ r : O, (S (τ.proj r.1)).frame ∈ τ.proj ⁻¹' U := fun r => by
      rw [mem_preimage, show τ.proj (S (τ.proj r.1)).frame = τ.proj r.1 from hpoint _]
      exact r.2
    let ψ : O → Frame H := fun r => (φ ⟨r.1, r.2⟩).2
    let ψ₀ : O → Frame H := fun r => (φ ⟨_, hmem r⟩).2
    have hψ : Continuous ψ := continuous_snd.comp
      (φ.continuous.comp (continuous_subtype_val.subtype_mk _))
    have hψ₀ : Continuous ψ₀ := continuous_snd.comp (φ.continuous.comp ((hS.continuous_frame.comp
      (τ.continuous_proj.comp continuous_subtype_val)).subtype_mk _))
    have hQc : Continuous fun r : O => Q (τ.proj r.1) := by
      have hv' : Continuous fun r : O => v (τ.proj r.1) :=
        hv.comp (τ.continuous_proj.comp continuous_subtype_val)
      exact (ContinuousLinearMap.smulRightL ℂ H H).continuous₂.comp
        (((innerSL ℂ).continuous.comp hv').prodMk hv')
    have heq : ∀ r : O, f r.1 = (ψ r).1 ((ψ₀ r).inverse (Q (τ.proj r.1))) := fun r => by
      have hm : τ.act (S (τ.proj r.1)).frame (w r.1) ∈ τ.proj ⁻¹' U := by
        rw [hw]
        exact r.2
      have h : ψ r = (ψ₀ r).act (w r.1) :=
        (congrArg (fun q => (φ q).2) (Subtype.ext (hw r.1).symm)).trans
          (hφ₂ ⟨_, hmem r⟩ _ hm)
      rw [h, Frame.act_apply, Frame.apply_inverse]
    have hon : ContinuousOn f O := continuousOn_iff_continuous_domRestrict.2
      ((Frame.continuous_apply_comp hψ (continuous_inverse_comp hψ₀ hQc fun r => hQ _)
        fun r => (ψ₀ r).isCompactOperator_inverse (hQ _)).congr fun r => (heq r).symm)
    exact hon.continuousAt (hO.mem_nhds hpU)
  have hf : τ.IsSection f := ⟨hcont,
    fun p => ((hQ _).clm_comp (star (w p : H →L[ℂ] H))).comp_clm (w p : H →L[ℂ] H),
    fun p u => by
      have h1 : τ.act p u = τ.act (S (τ.proj p)).frame (w p * u) := by rw [← τ.act_mul, hw]
      rw [h1, hval, Submonoid.coe_mul, star_mul]
      simp only [f, mul_assoc],
    fun ε _ => ⟨univ, isCompact_univ, fun p hp => absurd (mem_univ _) hp⟩⟩
  set s : τ.Sections := Sections.mk f hf
  have hsq : s * s = s := Sections.ext fun p => by
    rw [Sections.mul_apply, Sections.mk_apply, ← hw p, hval, star_mul_rankOne_mul]
    exact (isIdempotentElem_rankOne_self (by
      rw [← Unitary.coe_star, Unitary.norm_map, hv1])).eq
  have hfixed : ∀ g, τ.sectionsAction.toFun g s = s := fun g => Sections.ext fun p => by
    obtain ⟨y, hy⟩ := hsurj g⁻¹
    show f (g⁻¹ • p) = f p
    conv_lhs => rw [← hw p, τ.smul_act, ← hy, (S (τ.proj p)).smul_frame, τ.act_mul]
    rw [hval, Submonoid.coe_mul, star_mul]
    show _ = star (w p : H →L[ℂ] H) * Q (τ.proj p) * w p
    have hR : star ((S (τ.proj p)).rep y : H →L[ℂ] H) * Q (τ.proj p) *
        ((S (τ.proj p)).rep y : H →L[ℂ] H) = (Q (τ.proj p) : H →L[ℂ] H) := by
      rw [star_mul_rankOne_mul]
      have h1 : star ((S (τ.proj p)).rep y : H →L[ℂ] H) (v (τ.proj p)) =
          ((weightExp ν y)⁻¹ : Circle) • v (τ.proj p) := by
        have h := congrArg (fun x => (star ((S (τ.proj p)).rep y : H →L[ℂ] H) : H →L[ℂ] H) x)
          (heig (τ.proj p) y)
        rw [star_apply_apply, map_smul] at h
        conv_rhs => rw [h]
        rw [Circle.smul_def, smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]
      rw [h1]
      ext z
      simp only [rankOne_apply, Circle.smul_def, inner_smul_left, smul_smul]
      congr 1
      rw [mul_comm (starRingEnd ℂ _), mul_assoc, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq, Circle.norm_coe]
      simp
    calc _ = star (w p : H →L[ℂ] H) * (star ((S (τ.proj p)).rep y : H →L[ℂ] H) * Q (τ.proj p) *
          ((S (τ.proj p)).rep y : H →L[ℂ] H)) * w p := by simp only [mul_assoc]
      _ = _ := by rw [hR]
  let φ : Matrix (Fin 1) (Fin 1) ℂ →ₙₐ[ℂ] τ.Sections :=
    { toFun := fun M => M 0 0 • s
      map_smul' := fun c M => by simp [smul_smul]
      map_zero' := by simp
      map_add' := fun M N => by simp [add_smul]
      map_mul' := fun M N => by
        simp only [Matrix.mul_apply, Fin.sum_univ_one]
        rw [smul_mul_smul_comm, hsq] }
  refine ⟨φ, fun g M => ?_, ?_, fun M x u => ?_⟩
  · show M 0 0 • s = τ.sectionsAction.toFun g (M 0 0 • s)
    rw [map_smul, hfixed]
  · exact LinearMap.continuous_of_finiteDimensional
      (φ : Matrix (Fin 1) (Fin 1) ℂ →ₗ[ℂ] τ.Sections)
  · show M 0 0 • f (τ.act (S x).frame u) = _
    rw [hval, star_mul_rankOne_mul]

variable [Subsingleton X] [T2Space G]

/-- **The characters of the classes of a line over a point**, at the lift of the torus. -/
theorem character_lift_pointEquiv {φ : Matrix (Fin 1) (Fin 1) ℂ →ₙₐ[ℂ] τ.Sections}
    (hφ : (AlgAction.scalarMatrixAction G).IsEquivariant τ.sectionsAction φ) (hφc : Continuous φ)
    (hsurj : Function.Surjective a) (S : τ.TorusSplitting a) {v : H} (hv : ‖v‖ = 1) {ν : ι → ℤ}
    (heig : ∀ y, (S.rep y : H →L[ℂ] H) v = (weightExp ν y : ℂ) • v)
    (hval : ∀ M, φ M S.frame = M 0 0 • rankOne ℂ v v) (m : ℕ)
    (z : (AlgAction.scalarMatrixAction G).k0) (y : ι → ℝ) :
    equivariantK0.character (S.lift y) (τ.pointEquiv S.frame (rfl : 2 * m = 2 * m)
        (AlgAction.k0Map (mapValues (EuclideanSpace ℝ (Fin (2 * m))) φ hφc) (hφ.mapValues hφc)
          ((AlgAction.scalarMatrixAction G).k0EquivEuclideanEven m z)) :
      equivariantK0 (1 : τ.FrameExtension S.frame →* (ℂ →ₐ[ℂ] ℂ))) =
    (weightExp ν y : ℂ) * equivariantK0.character (a y) (AlgAction.scalarClass G
      (z : equivariantK0 (AlgAction.scalarMatrixAction G).unitAction)) := by
  rw [AlgAction.k0EquivEuclideanEven_natural (hf := hφ) (hc := hφc),
    τ.pointEquiv_k0EquivEuclideanEven]
  have hW : ∀ e : τ.FrameExtension S.frame, ∃ c : ℂ, τ.frameRep S.frame e v = c • v := fun e => by
    obtain ⟨y', hy'⟩ := hsurj (τ.frameHom S.frame e)
    obtain ⟨c, hc⟩ := τ.exists_frameRep_eq_smul_one S.frame (e := e * (S.lift y')⁻¹)
      (by rw [map_mul, map_inv, S.frameHom_lift, hy', mul_inv_cancel])
    refine ⟨c * weightExp ν y', ?_⟩
    conv_lhs => rw [← inv_mul_cancel_right e (S.lift y'), map_mul]
    rw [hc, smul_mul_assoc, one_mul, FunLike.coe_smul, Pi.smul_apply, S.frameRep_lift, heig,
      smul_smul]
  refine ((τ.isCompactOperatorModel S.frame).character_k0Equiv_line hv hW hφ hval z
    (S.lift y)).trans ?_
  rw [S.frameRep_lift, heig, inner_smul_right, inner_self_eq_one_of_norm_eq_one hv, mul_one,
    S.frameHom_lift]

end KTheory.CompactOperatorBundle
