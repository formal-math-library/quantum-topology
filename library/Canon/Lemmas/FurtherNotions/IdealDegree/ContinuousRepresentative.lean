/-
Continuous maps of glued tetrahedra with the points at infinity of a strong flattening.
-/
import Canon.Lemmas.ExtendedBloch.Decorated.GluingFlattening
import Canon.Lemmas.ExtendedBloch.Decorated.StrongDecoration
import Canon.Lemmas.FurtherNotions.IdealDegree.CornerIdealization

/-!
# Continuous maps with the points at infinity of a strong flattening

Let glued tetrahedra without their vertices be mapped to an oriented hyperbolic manifold, with
points at infinity at the vertices of the lifts. The map need not extend to the vertices. If the
shapes of the tetrahedra have a strong flattening, then null vectors of the points at infinity can
be scaled so that the group matches them over glued triangles, and there is a continuous map of the
glued space to the cusp compactification with the same points at infinity.

## Main results

* `FurtherNotions.IdealDegree.exists_matched_scales`
* `FurtherNotions.IdealDegree.exists_continuous_idealizationData_of_isStrongFlattening`
-/

noncomputable section

open Set Filter Topology Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure Complex
  ComplexConjugate StrongFlattening FlattenedBloch
open scoped MatrixGroups OnePoint

namespace FurtherNotions.IdealDegree

/-- The determinants of pairs of points at infinity, with the lower position first. -/
def pointDet (v : Fin 4 → OnePoint ℂ) (a b : Fin 4) : ℂ :=
  if a ≤ b then PreBloch.det (v a) (v b) else PreBloch.det (v b) (v a)

variable {v v' : Fin 4 → OnePoint ℂ}

/-- The determinants do not depend on the order of the positions. -/
theorem pointDet_comm (v : Fin 4 → OnePoint ℂ) (a b : Fin 4) : pointDet v a b = pointDet v b a := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [pointDet, h.le, h.not_ge]
  · rfl
  · simp [pointDet, h.le, h.not_ge]

/-- The determinants of different points are not zero. -/
theorem pointDet_ne_zero (hv : Function.Injective v) (a b : Fin 4) (hab : a ≠ b) :
    pointDet v a b ≠ 0 := by
  unfold pointDet
  split
  · exact mt (PreBloch.det_eq_zero_iff _ _).1 (hv.ne hab)
  · exact mt (PreBloch.det_eq_zero_iff _ _).1 (hv.ne hab.symm)

/-- The polar form of null vectors is the squared absolute value of the determinant. -/
theorem polar_infinityVector_eq (v : Fin 4 → OnePoint ℂ) (a b : Fin 4) :
    polar (infinityVector (v a)) (infinityVector (v b)) = ‖pointDet v a b‖ ^ 2 := by
  unfold pointDet
  split
  · rw [polar_infinityVector, normSq_eq_norm_sq]
  · rw [polar_comm, polar_infinityVector, normSq_eq_norm_sq]

/-- The shape of four points as a ratio of determinants. -/
theorem shape_eq_pointDet (hv : Function.Injective v) :
    (PreBloch.shape v hv).1 =
        pointDet v 0 3 * pointDet v 1 2 / (pointDet v 0 2 * pointDet v 1 3) ∧
      (1 - (PreBloch.shape v hv).1)⁻¹ =
        pointDet v 0 2 * pointDet v 1 3 / (pointDet v 0 1 * pointDet v 2 3) := by
  have hd (a b : Fin 4) (h : a ≠ b) := pointDet_ne_zero hv a b h
  have e : (PreBloch.shape v hv).1 =
      pointDet v 0 3 * pointDet v 1 2 / (pointDet v 0 2 * pointDet v 1 3) := by
    show PreBloch.det _ _ * PreBloch.det _ _ / (PreBloch.det _ _ * PreBloch.det _ _) = _
    simp [pointDet, PreBloch.det]
    ring
  refine ⟨e, ?_⟩
  rw [e, inv_eq_iff_eq_inv, inv_div, eq_div_iff, sub_mul, one_mul, div_mul_cancel₀]
  · simp [pointDet, PreBloch.det]
    ring
  all_goals exact mul_ne_zero (hd _ _ (by decide)) (hd _ _ (by decide))

/-- The corner ratios of two triangles differ by the scales of the null vectors of their
vertices. -/
theorem mul_norm_cornerRatio (hv : Function.Injective v) (hv' : Function.Injective v')
    {i i' : Fin 4} {κ : Fin 3 → ℝ} (hκ : ∀ j, 0 < κ j) (h : ∀ j k, κ j * κ k *
      ‖pointDet v' (i'.succAbove j) (i'.succAbove k)‖ ^ 2 =
        ‖pointDet v (i.succAbove j) (i.succAbove k)‖ ^ 2) (j : Fin 3) :
    κ j * ‖cornerRatio (pointDet v') i' (i'.succAbove j)‖ =
      ‖cornerRatio (pointDet v) i (i.succAbove j)‖ := by
  have hpos {w : Fin 4 → OnePoint ℂ} (hw : Function.Injective w) (i a : Fin 4) :
      0 < ‖cornerRatio (pointDet w) i a‖ :=
    norm_pos_iff.2 (div_ne_zero (starProd_ne_zero (pointDet_ne_zero hw) a)
      (pairProd_ne_zero (pointDet_ne_zero hw) _))
  have hmul {w : Fin 4 → OnePoint ℂ} (hw : Function.Injective w) (i : Fin 4) {j k : Fin 3}
      (hjk : j ≠ k) : ‖cornerRatio (pointDet w) i (i.succAbove j)‖ *
        ‖cornerRatio (pointDet w) i (i.succAbove k)‖ =
          ‖pointDet w (i.succAbove j) (i.succAbove k)‖ ^ 2 := by
    rw [← norm_mul, cornerRatio_mul (pointDet_ne_zero hw) (pointDet_comm w)
      (Fin.succAbove_right_injective.ne hjk) (Fin.succAbove_ne i j) (Fin.succAbove_ne i k),
      norm_pow]
  have hs {j k : Fin 3} (hjk : j ≠ k) :
      κ j * ‖cornerRatio (pointDet v') i' (i'.succAbove j)‖ *
        (κ k * ‖cornerRatio (pointDet v') i' (i'.succAbove k)‖) =
      ‖cornerRatio (pointDet v) i (i.succAbove j)‖ *
        ‖cornerRatio (pointDet v) i (i.succAbove k)‖ := by
    rw [hmul hv i hjk, ← h j k, ← hmul hv' i' hjk]
    ring
  obtain ⟨k, l, hjk, hjl, hkl⟩ : ∃ k l, j ≠ k ∧ j ≠ l ∧ k ≠ l := by revert j; decide
  refine (pow_left_inj₀ (mul_pos (hκ j) (hpos hv' _ _)).le (hpos hv _ _).le two_ne_zero).1
    (mul_right_cancel₀ (mul_pos (hpos hv i (i.succAbove k)) (hpos hv i (i.succAbove l))).ne' ?_)
  linear_combination (κ l * ‖cornerRatio (pointDet v') i' (i'.succAbove l)‖ *
      (κ j * ‖cornerRatio (pointDet v') i' (i'.succAbove j)‖)) * hs hjk +
    (‖cornerRatio (pointDet v) i (i.succAbove j)‖ * ‖cornerRatio (pointDet v) i (i.succAbove k)‖) *
      hs hjl - (κ j * ‖cornerRatio (pointDet v') i' (i'.succAbove j)‖) ^ 2 * hs hkl

/-- The scale of the null vector of a corner given by the potentials of the corners. -/
def potentialScale (v : Fin 4 → OnePoint ℂ) (c : Fin 4 → ℂ) (a : Fin 4) : ℝ :=
  ‖pairProd (pointDet v) 0‖ / ‖starProd (pointDet v) a‖ * Real.exp (-(c a).re)

/-- In the triangle opposite to `i` the scale is given by the logarithm of a pair of edges. -/
theorem potentialScale_mul (hv : Function.Injective v) {F : Flattening}
    (hF : F.z = PreBloch.shape v hv) (c : Fin 4 → ℂ) (i a : Fin 4) :
    potentialScale v c a * ‖cornerRatio (pointDet v) i a‖ =
      Real.exp (-(sideLog F a i + c a).re) := by
  have hd := pointDet_ne_zero hv
  have h0 := exp_flat F.z.2.1 F.z.2.2 F.p F.q
  have h1 := congrArg norm (exp_pairLog hd (h0.1.trans (by rw [hF, (shape_eq_pointDet hv).1]))
    (h0.2.trans (by rw [hF, (shape_eq_pointDet hv).2])) (pair a i))
  have hs : ‖pairSign F.p F.q (pair a i)‖ = 1 := by
    generalize pair a i = k
    fin_cases k <;> simp [pairSign]
  rw [norm_mul, hs, one_mul, norm_div, norm_exp] at h1
  have hp := norm_ne_zero_iff.2 (pairProd_ne_zero hd (pair a i))
  have hp0 := norm_ne_zero_iff.2 (pairProd_ne_zero hd 0)
  have ht := norm_ne_zero_iff.2 (starProd_ne_zero hd a)
  rw [add_re, neg_add, Real.exp_add, Real.exp_neg (sideLog F a i).re, h1, potentialScale,
    cornerRatio, norm_div]
  field_simp

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- **Matched null vectors.** For glued tetrahedra with ideal vertices whose shapes have a strong
flattening, the null vectors of the vertices can be scaled so that the group matches them over glued
triangles. -/
theorem exists_matched_scales (hΓ : S.IsOriented) {K : OrderedGluing} {ε : Fin K.numTet → ℤ}
    (hε : K.IsOrientation ε) {v : Fin K.numTet → Fin 4 → OnePoint ℂ}
    (hv : ∀ t, Function.Injective (v t)) {F : Fin K.numTet → Flattening}
    (hz : ∀ t, (F t).z = PreBloch.shape (v t) (hv t)) (hF : IsStrongFlattening K ε F) :
    letI := infinityAction hΓ
    ∃ ρ : Fin K.numTet → Fin 4 → ℝ, (∀ t i, 0 < ρ t i) ∧
      ∀ (a : Fin K.numTet × Fin 4) (γ : S.Γ), (∀ j, γ • v a.1 (a.2.succAbove j) =
          v (K.partner a).1 ((K.partner a).2.succAbove j)) →
        ∀ j, S.linearAction hΓ γ
            (ρ a.1 (a.2.succAbove j) • infinityVector (v a.1 (a.2.succAbove j))) =
          ρ (K.partner a).1 ((K.partner a).2.succAbove j) •
            infinityVector (v (K.partner a).1 ((K.partner a).2.succAbove j)) := by
  let _ := infinityAction hΓ
  obtain ⟨c, -, -, hc, -⟩ := exists_potentials_of_isStrongFlattening hε hF
  refine ⟨fun t => potentialScale (v t) (c t), fun t i => ?_, fun a γ hγ j => ?_⟩
  · have hd := pointDet_ne_zero (hv t)
    exact mul_pos (div_pos (norm_pos_iff.2 (pairProd_ne_zero hd 0))
      (norm_pos_iff.2 (starProd_ne_zero hd i))) (Real.exp_pos _)
  · choose κ hκ h using fun j => exists_smul_infinityVector hΓ γ (v a.1 (a.2.succAbove j))
    have hR := mul_norm_cornerRatio (hv a.1) (hv (K.partner a).1) (i := a.2)
      (i' := (K.partner a).2) hκ (fun j k => by
        rw [← polar_infinityVector_eq, ← polar_infinityVector_eq, ← hγ, ← hγ,
          ← S.polar_linearAction hΓ γ (infinityVector (v a.1 _)), h, h, map_smul, map_smul,
          LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
        ring) j
    have hne : ‖cornerRatio (pointDet (v (K.partner a).1)) (K.partner a).2
        ((K.partner a).2.succAbove j)‖ ≠ 0 :=
      norm_ne_zero_iff.2 (div_ne_zero (starProd_ne_zero (pointDet_ne_zero (hv _)) _)
        (pairProd_ne_zero (pointDet_ne_zero (hv _)) _))
    rw [map_smul, h, smul_smul, hγ]
    congr 1
    refine mul_right_cancel₀ hne ?_
    rw [potentialScale_mul (hv _) (hz _), mul_assoc, hR, potentialScale_mul (hv _) (hz _),
      ← hc a j]

/-- Only the identity fixes a null vector of a point that is not a parabolic fixed point. -/
theorem eq_one_of_linearAction_infinityVector (hΓ : S.IsOriented) {w : OnePoint ℂ}
    (hw : ¬ IsParabolicFixedPoint S.Γ w) {γ : S.Γ}
    (h : S.linearAction hΓ γ (infinityVector w) = infinityVector w) : γ = 1 := by
  let _ := infinityAction hΓ
  by_contra hγ
  have hfix : γ • w = w := by
    obtain ⟨κ, hκ, e⟩ := exists_smul_infinityVector hΓ γ w
    have e' := congrArg (polar (infinityVector w)) (h.symm.trans e)
    rw [map_smul, polar_infinityVector, polar_infinityVector, (PreBloch.det_eq_zero_iff _ _).2 rfl,
      map_zero, eq_comm, smul_eq_zero_iff_right hκ.ne', normSq_eq_zero] at e'
    exact ((PreBloch.det_eq_zero_iff _ _).1 e').symm
  obtain ⟨A, hA, hn⟩ := isLoxodromic_of_fixed S.free hw (moebius_lift_mem hΓ γ) hfix
    (by rw [moebius_lift]; exact fun h => hγ (Subtype.ext h))
  obtain ⟨G, hG⟩ := exists_moebiusAtInfinity_infty_eq w
  obtain ⟨κ, hκ, e⟩ := exists_congruence_infinityVector G ∞
  set C := G⁻¹ * A * G with hC
  have h1 : congruence C (infinityVector ∞) = infinityVector ∞ := by
    rw [linearAction_eq_congruence, ← congruence_eq_of_moebius_eq hA] at h
    rw [hC, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, e, hG, map_smul, h, ← hG,
      ← e, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have h2 : horoballVector C = (1, 0, 0) := by
    simpa [horoballVector, infinityVector, PreBloch.coord] using h1
  rw [horoballVector_eq, Prod.mk.injEq, Prod.mk.injEq, normSq_eq_zero] at h2
  have hdet := HalfSpaceAux.det_entries C
  rw [h2.2.1, mul_zero, sub_zero] at hdet
  have h3 : C 1 1 = conj (C 0 0) := by
    refine mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hdet) (hdet.trans ?_)
    rw [mul_conj, h2.1, ofReal_one]
  have h4 : A.val.trace = (2 * (C 0 0).re : ℝ) := by
    have e : A.val.trace = C.val.trace := by
      rw [hC, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
        ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
    rw [e, Matrix.trace_fin_two]
    exact (congrArg (C 0 0 + ·) h3).trans (add_conj _)
  refine hn ((Kleinian.Gluing.sq_mem_iff _).2 ?_)
  have h5 := abs_re_le_norm (C 0 0)
  rw [norm_def, h2.1, Real.sqrt_one] at h5
  rw [h4]
  simpa [abs_mul] using h5

/-- The group moves the vectors of corners. -/
theorem IsCornerVector.linearAction (hΓ : S.IsOriented) (γ : S.Γ) {w : OnePoint ℂ} {u : Space}
    (h : IsCornerVector S.Γ w u) :
    letI := infinityAction hΓ
    IsCornerVector S.Γ (γ • w) (S.linearAction hΓ γ u) := by
  rcases h with h | ⟨hw, c, hc, rfl⟩
  · exact .inl (congruence_mem_future _ h)
  · obtain ⟨κ, hκ, e⟩ := exists_smul_infinityVector hΓ γ w
    exact .inr ⟨CuspidalHalfSpace.isParabolicFixedPoint_moebiusAtInfinity
      (moebius_lift_mem hΓ γ) hw, c * κ, mul_pos hc hκ, by rw [map_smul, e, smul_smul]⟩

/-- **Equivariant vectors of corners.** The null vectors of points at infinity that are not
parabolic fixed points are mapped to the open cone, compatibly with the group. -/
theorem exists_cornerVectors (hΓ : S.IsOriented) :
    ∃ ψ : Space → Space, (∀ (γ : S.Γ) x, ψ (S.linearAction hΓ γ x) = S.linearAction hΓ γ (ψ x)) ∧
      ∀ (w : OnePoint ℂ) (c : ℝ), 0 < c → IsCornerVector S.Γ w (ψ (c • infinityVector w)) := by
  let _ := infinityAction hΓ
  let _ : MulAction S.Γ Space :=
    { smul := fun γ x => S.linearAction hΓ γ x
      one_smul := fun x => by
        show S.linearAction hΓ 1 x = x
        rw [map_one, Module.End.one_apply]
      mul_smul := fun γ δ x => by
        show S.linearAction hΓ (γ * δ) x = S.linearAction hΓ γ (S.linearAction hΓ δ x)
        rw [map_mul, Module.End.mul_apply] }
  have hP (γ : S.Γ) (x y : Space) (h : ∀ (w : OnePoint ℂ) (c : ℝ), 0 < c →
      x = c • infinityVector w → IsCornerVector S.Γ w y) (w : OnePoint ℂ) (c : ℝ) (hc : 0 < c)
      (e : γ • x = c • infinityVector w) : IsCornerVector S.Γ w (γ • y) := by
    obtain ⟨κ, hκ, e'⟩ := exists_smul_infinityVector hΓ γ⁻¹ w
    have e1 : x = (c * κ) • infinityVector (γ⁻¹ • w) := by
      rw [← inv_smul_smul γ x, e]
      exact (map_smul _ _ _).trans (by rw [e', smul_smul])
    have h' := (h _ _ (mul_pos hc hκ) e1).linearAction hΓ γ
    rw [smul_inv_smul] at h'
    exact h'
  obtain ⟨ψ, hψ, h⟩ := EquivariantChain.exists_equivariant_section (G := S.Γ)
    (fun x y : Space => ∀ (w : OnePoint ℂ) (c : ℝ), 0 < c → x = c • infinityVector w →
      IsCornerVector S.Γ w y) hP fun x => by
    by_cases hx : ∃ (w : OnePoint ℂ) (c : ℝ), 0 < c ∧ x = c • infinityVector w ∧
        ¬ IsParabolicFixedPoint S.Γ w
    · obtain ⟨w, c, hc, rfl, hw⟩ := hx
      refine ⟨(1, 1, 0), fun _ _ _ _ => .inl (by simp [future, quad]), fun γ hγ => ?_⟩
      rw [eq_one_of_linearAction_infinityVector hΓ hw (γ := γ) (smul_right_injective Space hc.ne'
        ((map_smul _ _ _).symm.trans hγ)), one_smul]
    · push Not at hx
      exact ⟨x, fun w c hc e => .inr ⟨hx w c hc e, c, hc, e⟩, fun γ hγ => hγ⟩
  exact ⟨ψ, hψ, fun w c hc => h _ w c hc rfl⟩

/-- **Continuous maps with given points at infinity.** If the shapes of an idealization have a
strong flattening, then there is an idealization of a continuous map with the same points at
infinity. -/
theorem exists_continuous_idealizationData_of_isStrongFlattening (hΓ : S.IsOriented)
    {K : OrderedGluing} {f : K.Space → CuspCompactification S.Γ} (I : IdealizationData S.Γ K f)
    {ε : Fin K.numTet → ℤ} {F : Fin K.numTet → Flattening} (hz : ∀ t, (F t).z = I.shape t)
    (hF : IsStrongFlattening K ε F) :
    ∃ (φ : C(K.Space, CuspCompactification S.Γ)) (I' : IdealizationData S.Γ K φ),
      I'.point = I.point := by
  let _ := infinityAction hΓ
  obtain ⟨ρ, hρ, hmatch⟩ := exists_matched_scales hΓ hF.1 I.distinct hz hF
  obtain ⟨ψ, hψ, hψ'⟩ := exists_cornerVectors hΓ
  refine exists_continuous_idealizationData hΓ I.distinct
    (u := fun t i => ψ (ρ t i • infinityVector (I.point t i))) (fun t i => hψ' _ _ (hρ t i))
    fun a => ?_
  obtain ⟨A, hA, -, hp⟩ := I.exists_glue a
  have hγ (j) : (⟨moebius A, hA⟩ : S.Γ) • I.point a.1 (a.2.succAbove j) =
      I.point (K.partner a).1 ((K.partner a).2.succAbove j) :=
    (moebiusAtInfinity_eq_of_moebius_eq (moebius_lift hΓ _) _).trans (hp j)
  exact ⟨⟨moebius A, hA⟩, fun j => ⟨hγ j, (hψ _ _).symm.trans (congrArg ψ (hmatch a _ hγ j))⟩⟩

end FurtherNotions.IdealDegree

end
