/-
The monodromy in the holonomy along a fibre of a hyperbolic mapping torus.
-/
import Canon.Lemmas.Hyperbolic.FibreHolonomy
import Canon.Lemmas.Hyperbolic.GeodesicLine
import Canon.Lemmas.Hyperbolic.PuncturedPlaneTorus
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Topology.MappingTorus.Basic

/-!
# The monodromy and the holonomy along the fibre

For a complete hyperbolic structure with orientation preserving group on a mapping torus, the
holonomy along the fibre composed with the automorphism induced by the monodromy is conjugate,
by a covering isometry, to the holonomy.  For a monodromy with a fixed point the conjugating
isometry is read on the lift of the upward path through that point.

* `Hyperbolic.exists_loopHolonomy`: the holonomy on all loops of the mapping torus.
* `Hyperbolic.IsHolonomyAlong.monodromy_conj`, `IsHolonomyAlong.monodromy_conj_of_fixed`.
* `Hyperbolic.exists_fixed_point_of_sq_eq_neg_one`: a matrix of square `-1` has a fixed point in
  hyperbolic space.
* `Hyperbolic.ne_inv_conj_of_free`: in a group acting freely nothing is conjugate to its inverse.
* `Hyperbolic.conjPunctured`: the reflection of the punctured plane, which reverses the unit
  circle.
-/

open Filter Topology

noncomputable section

universe u

namespace Hyperbolic

variable {S : Type u} [TopologicalSpace S] {φ : S ≃ₜ S}

/-- A structure with orientation preserving group gives a homomorphism on the fundamental group
of the mapping torus with values in its group, the inverse of the value at a loop moving the base
point to the end of the lift of the loop; it restricts to the holonomy along the fibre. -/
theorem exists_loopHolonomy (K : CompleteStructure (MappingTorusB φ))
    (hK : K.Γ ≤ orientationPreserving) {x₀ : S} {q₀ : UpperHalfSpace}
    (hq : K.proj q₀ = MappingTorusB.mk φ (x₀, 0)) :
    ∃ R : FundamentalGroup (MappingTorusB φ) (fibreInclusion φ x₀) →*
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      IsHolonomyAlong K q₀ (R.comp (FundamentalGroup.map (fibreInclusion φ) x₀)) ∧
      ∀ u : Path (fibreInclusion φ x₀) (fibreInclusion φ x₀),
        pslIsometry (R (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk u))) ∈ K.Γ ∧
        ∀ L : C(unitInterval, UpperHalfSpace), L 0 = q₀ → (∀ t, K.proj (L t) = u t) →
          L 1 = (pslIsometry (R (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk u))))⁻¹ q₀ := by
  have hp := K.proj_isQuotientCoveringMap
  let e : K.proj ⁻¹' {fibreInclusion φ x₀} := ⟨q₀, hq⟩
  let R := (pslOfMem hK).comp (((MulEquiv.inv' K.Γ).symm.toMonoidHom).comp
    (hp.fundamentalGroupToMulOpposite e))
  have key : ∀ u : Path (fibreInclusion φ x₀) (fibreInclusion φ x₀),
      pslIsometry (R (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk u))) ∈ K.Γ ∧
      ∀ L : C(unitInterval, UpperHalfSpace), L 0 = q₀ → (∀ t, K.proj (L t) = u t) →
        L 1 = (pslIsometry (R (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk u))))⁻¹ q₀ := by
    intro u
    refine ⟨?_, fun L h0 hL => ?_⟩
    · rw [MonoidHom.comp_apply, pslIsometry_pslOfMem]
      exact SetLike.coe_mem _
    · rw [MonoidHom.comp_apply, pslIsometry_pslOfMem]
      set c := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk u)
      have h1 := hp.unop_fundamentalGroupToMulOpposite_smul (e := e) (γ := c)
      have hend : K.proj (L 1) = fibreInclusion φ x₀ := by rw [hL, u.target]
      have h2 : (hp.isCoveringMap.monodromy c e).1 = L 1 := by
        refine congrArg Subtype.val (hp.isCoveringMap.monodromy_eq_of_map_eq (ey := ⟨L 1, hend⟩)
          (Path.Homotopic.Quotient.mk (⟨L, h0, rfl⟩ : Path q₀ (L 1))) ?_)
        exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hL))
      rw [← h2]
      show _ = ((((MulOpposite.unop (hp.fundamentalGroupToMulOpposite e c))⁻¹ : K.Γ) :
        UpperHalfSpace ≃ᵢ UpperHalfSpace))⁻¹ q₀
      rw [InvMemClass.coe_inv, inv_inv]
      exact h1.symm
  refine ⟨R, ⟨hq, fun γ => ?_⟩, key⟩
  exact key (γ.map (fibreInclusion φ).continuous)

/-- The homotopy in the mapping torus from the monodromy followed by the inclusion of the fibre
to the inclusion of the fibre. -/
def upwardHomotopy (φ : S ≃ₜ S) :
    ((fibreInclusion φ).comp (φ : C(S, S))).Homotopy (fibreInclusion φ) where
  toFun q := MappingTorusB.mk φ (φ q.2, (q.1 : ℝ))
  continuous_toFun := (MappingTorusB.continuous_mk φ).comp (by fun_prop)
  map_zero_left x := rfl
  map_one_left x := by
    show MappingTorusB.mk φ (φ x, ((1 : unitInterval) : ℝ)) = MappingTorusB.mk φ (x, 0)
    rw [← MappingTorusB.mk_apply_add_one φ x 0, zero_add]
    rfl

/-- The holonomy along the fibre of the image of a class by the monodromy, carried back to the
base point along `δ`, is the conjugate of the holonomy of the class by the holonomy of the loop
that comes down from the base point and follows `δ`. -/
theorem IsHolonomyAlong.monodromy_loop {K : CompleteStructure (MappingTorusB φ)}
    {x₀ : S} {q₀ : UpperHalfSpace}
    {r : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : IsHolonomyAlong K q₀ r)
    {R : FundamentalGroup (MappingTorusB φ) (fibreInclusion φ x₀) →*
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hR : IsHolonomyAlong K q₀ (R.comp (FundamentalGroup.map (fibreInclusion φ) x₀)))
    (δ : Path (φ x₀) x₀) (c : FundamentalGroup S x₀) :
    let A := R (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (((upwardHomotopy φ).evalAt x₀).symm.trans (δ.map (fibreInclusion φ).continuous))))
    r (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.map (φ : C(S, S)) x₀ c)) = A * r c * A⁻¹ := by
  intro A
  have hr := h.unique hR
  rw [hr, MonoidHom.comp_apply, MonoidHom.comp_apply,
    FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
  set v := (upwardHomotopy φ).evalAt x₀
  have hv : FundamentalGroup.fundamentalGroupMulEquivOfPath v
      (FundamentalGroup.map ((fibreInclusion φ).comp (φ : C(S, S))) x₀ c) =
      FundamentalGroup.map (fibreInclusion φ) x₀ c := by
    induction c using Quotient.inductionOn with
    | h p =>
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
      have hn := Path.Homotopic.map_trans_evalAt (upwardHomotopy φ) p
      refine Quotient.sound ?_
      exact Path.Homotopic.trans ((Path.Homotopic.refl v.symm).hcomp hn)
        (Path.Homotopic.trans ⟨(Path.Homotopy.transAssoc _ _ _).symm⟩
          (Path.Homotopic.trans (Path.Homotopic.hcomp ⟨(Path.Homotopy.reflSymmTrans v).symm⟩
            (Path.Homotopic.refl _)) ⟨Path.Homotopy.reflTrans _⟩))
  have hv' := congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath v.symm) hv
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply,
    FundamentalGroup.map_comp_apply] at hv'
  rw [show FundamentalGroup.map (fibreInclusion φ) (φ x₀)
      (FundamentalGroup.map (φ : C(S, S)) x₀ c) = _ from hv',
    ← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
  exact (congrArg R (FundamentalGroup.fundamentalGroupMulEquivOfPath_loop _ _)).trans
    (by rw [MulAut.conj_apply, map_mul, map_mul, map_inv])

/-- The holonomy along the fibre composed with the automorphism induced by the monodromy, carried
back to the base point along any path, is conjugate to the holonomy by a covering isometry. -/
theorem IsHolonomyAlong.monodromy_conj {K : CompleteStructure (MappingTorusB φ)}
    (hK : K.Γ ≤ orientationPreserving) {x₀ : S} {q₀ : UpperHalfSpace}
    {r : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : IsHolonomyAlong K q₀ r) (δ : Path (φ x₀) x₀) :
    ∃ A, pslIsometry A ∈ K.Γ ∧ ∀ c, r (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.map (φ : C(S, S)) x₀ c)) = A * r c * A⁻¹ := by
  obtain ⟨R, hR, hloop⟩ := exists_loopHolonomy K hK h.1
  exact ⟨_, (hloop _).1, h.monodromy_loop hR δ⟩

/-- When the monodromy fixes the base point, the holonomy of the image of a class is `A⁻¹ r A`
for the covering isometry `A` whose inverse moves the base point to the end of the lift of the
upward path. -/
theorem IsHolonomyAlong.monodromy_conj_of_fixed {K : CompleteStructure (MappingTorusB φ)}
    (hK : K.Γ ≤ orientationPreserving) {x₀ : S} (hfix : φ x₀ = x₀) {q₀ : UpperHalfSpace}
    {r : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : IsHolonomyAlong K q₀ r) {L : C(unitInterval, UpperHalfSpace)} (h0 : L 0 = q₀)
    (hL : ∀ t : unitInterval, K.proj (L t) = MappingTorusB.mk φ (x₀, (t : ℝ))) :
    ∃ A, pslIsometry A ∈ K.Γ ∧ L 1 = (pslIsometry A)⁻¹ q₀ ∧
      ∀ c, r (FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl x₀).cast hfix rfl)
        (FundamentalGroup.map (φ : C(S, S)) x₀ c)) = A⁻¹ * r c * A := by
  obtain ⟨R, hR, hloop⟩ := exists_loopHolonomy K hK h.1
  let δ : Path (φ x₀) x₀ := (Path.refl x₀).cast hfix rfl
  have e₀ : fibreInclusion φ x₀ = ((fibreInclusion φ).comp (φ : C(S, S))) x₀ :=
    (congrArg (fun y => fibreInclusion φ y) hfix).symm
  let u : Path (fibreInclusion φ x₀) (fibreInclusion φ x₀) :=
    ((upwardHomotopy φ).evalAt x₀).cast e₀ rfl
  obtain ⟨hmem, hend⟩ := hloop u
  refine ⟨_, hmem, hend L h0 fun t => (hL t).trans ?_, fun c => ?_⟩
  · show MappingTorusB.mk φ (x₀, (t : ℝ)) = MappingTorusB.mk φ (φ x₀, (t : ℝ))
    rw [hfix]
  · have hℓ : Path.Homotopic
        (((upwardHomotopy φ).evalAt x₀).symm.trans (δ.map (fibreInclusion φ).continuous))
        u.symm := by
      refine Path.Homotopic.trans (Path.Homotopic.hcomp (Path.Homotopic.refl _)
        (Path.Homotopic.refl _)) ?_
      have e : δ.map (fibreInclusion φ).continuous =
          (Path.refl (fibreInclusion φ x₀)).cast e₀.symm rfl :=
        Path.ext (funext fun _ => rfl)
      rw [e]
      exact ⟨(Path.Homotopy.transRefl u.symm).cast (Path.ext (funext fun _ => rfl)) rfl⟩
    have e1 := h.monodromy_loop hR δ c
    simp only [Path.Homotopic.Quotient.eq.2 hℓ] at e1
    have e2 : R (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk u.symm)) =
        (R (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk u)))⁻¹ := by
      rw [← map_inv]
      rfl
    rw [e2, inv_inv] at e1
    exact e1

/-- A matrix of square `-1` fixes a point of hyperbolic space. -/
theorem exists_fixed_point_of_sq_eq_neg_one {g : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (hg : g 0 0 + g 1 1 = 0) : ∃ p : UpperHalfSpace, g • p = p := by
  have hd : g 1 1 = -g 0 0 := by linear_combination hg
  have hdet := Geodesic.det_eq g
  by_cases hc : g 1 0 = 0
  · have ha : g 0 0 ≠ 0 := by
      intro ha
      simp [hc, ha] at hdet
    have hn : Complex.normSq (g 0 0) = 1 := by
      have h1 : g 0 0 * g 0 0 = -1 := by rw [hc, hd] at hdet; linear_combination -hdet
      have h2 : Complex.normSq (g 0 0) * Complex.normSq (g 0 0) = 1 := by
        rw [← Complex.normSq_mul, h1, Complex.normSq_neg, Complex.normSq_one]
      nlinarith [Complex.normSq_nonneg (g 0 0)]
    refine ⟨UpperHalfSpace.mk (-(g 0 1) / (2 * g 0 0)) 1 one_pos, ?_⟩
    refine UpperHalfSpace.ext ?_ ?_
    · rw [Geodesic.smul_z, hc, hd]
      have h3 : starRingEnd ℂ (g 0 0) * g 0 0 = 1 := by
        rw [mul_comm, Complex.mul_conj, hn, Complex.ofReal_one]
      simp [hn]
      field_simp
      linear_combination -(g 0 1) * h3
    · rw [Geodesic.smul_t, hc, hd]
      simp [hn]
  · have hn : 0 < ‖g 1 0‖ := norm_pos_iff.2 hc
    refine ⟨UpperHalfSpace.mk (g 0 0 / g 1 0) (1 / ‖g 1 0‖) (by positivity), ?_⟩
    have hz : g 1 0 * (g 0 0 / g 1 0) + g 1 1 = 0 := by
      rw [mul_div_cancel₀ _ hc, hd, add_neg_cancel]
    have hden : Complex.normSq (g 1 0) * (1 / ‖g 1 0‖) ^ 2 = 1 := by
      rw [Complex.normSq_eq_norm_sq]; field_simp
    refine UpperHalfSpace.ext ?_ ?_
    · rw [Geodesic.smul_z]
      show ((g 0 0 * (g 0 0 / g 1 0) + g 0 1) * starRingEnd ℂ (g 1 0 * (g 0 0 / g 1 0) + g 1 1) +
        g 0 0 * starRingEnd ℂ (g 1 0) * ((1 / ‖g 1 0‖ : ℝ) : ℂ) ^ 2) /
          ((Complex.normSq (g 1 0 * (g 0 0 / g 1 0) + g 1 1) +
            Complex.normSq (g 1 0) * (1 / ‖g 1 0‖) ^ 2 : ℝ) : ℂ) = g 0 0 / g 1 0
      rw [hz, map_zero, Complex.normSq_zero, zero_add, hden, mul_zero, zero_add,
        Complex.ofReal_one, div_one, eq_div_iff hc]
      have h4 : starRingEnd ℂ (g 1 0) * g 1 0 * ((1 / ‖g 1 0‖ : ℝ) : ℂ) ^ 2 = 1 := by
        rw [mul_comm (starRingEnd ℂ (g 1 0)), Complex.mul_conj, ← Complex.ofReal_pow,
          ← Complex.ofReal_mul, hden, Complex.ofReal_one]
      linear_combination g 0 0 * h4
    · rw [Geodesic.smul_t]
      show 1 / ‖g 1 0‖ / (Complex.normSq (g 1 0 * (g 0 0 / g 1 0) + g 1 1) +
        Complex.normSq (g 1 0) * (1 / ‖g 1 0‖) ^ 2) = 1 / ‖g 1 0‖
      rw [hz, Complex.normSq_zero, zero_add, hden, div_one]

/-- In a group of isometries without fixed points, no element conjugates an element whose square
is not trivial to its inverse, when both come from `PSL(2, ℂ)`. -/
theorem ne_inv_conj_of_free {K : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hfree : ∀ g ∈ K, ∀ p : UpperHalfSpace, g p = p → g = 1)
    {A T : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (hA : pslIsometry A ∈ K)
    (hT : T * T ≠ 1) : A * T * A⁻¹ ≠ T⁻¹ := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective A
  obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective T
  intro h
  rw [mul_inv_eq_iff_eq_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul] at h
  -- entrywise, up to a sign
  obtain ⟨ε, hε, he⟩ : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ a.1 * m.1 = ε • ((m⁻¹).1 * a.1) := by
    rcases (Pleated.coe_eq_coe_iff _ _).1 h with h' | h'
    · exact ⟨1, Or.inl rfl, by rw [one_smul]; exact congrArg Subtype.val h'.symm⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have h'' := congrArg Subtype.val h'
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_mul] at h''
      rw [h'', neg_smul, one_smul, neg_neg]
  have e := fun i j => congrFun (congrFun he i) j
  simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.smul_apply,
    Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul, Matrix.of_apply] at e
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  simp at e00 e01 e10 e11
  have hm := Geodesic.det_eq m
  have ha := Geodesic.det_eq a
  rcases hε with rfl | rfl
  · -- then `a` has trace zero, and so a fixed point
    have h00 : (a 0 0 + a 1 1) * m 0 1 = 0 := by linear_combination e01
    have h10 : (a 0 0 + a 1 1) * m 1 0 = 0 := by linear_combination e10
    have hdd : (a 0 0 + a 1 1) * (m 0 0 - m 1 1) = 0 := by linear_combination e00 - e11
    have htr : a 0 0 + a 1 1 = 0 := by
      by_contra htr
      have hb := (mul_eq_zero.1 h00).resolve_left htr
      have hc := (mul_eq_zero.1 h10).resolve_left htr
      have had := sub_eq_zero.1 ((mul_eq_zero.1 hdd).resolve_left htr)
      apply hT
      rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff,
        Matrix.SpecialLinearGroup.mem_center_iff]
      refine ⟨m 0 0 * m 0 0, ?_, ?_⟩
      · rw [hb, hc, ← had] at hm
        have : m 0 0 * m 0 0 = 1 := by linear_combination hm
        simp [this]
      · rw [Matrix.SpecialLinearGroup.coe_mul]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hb, hc, had]
    obtain ⟨p, hp⟩ := exists_fixed_point_of_sq_eq_neg_one htr
    have h1 : moebius a = 1 := hfree _ hA p hp
    rcases (moebius_eq_one_iff a).1 h1 with h2 | h2 <;>
      · rw [h2] at htr
        simp at htr
  · -- then `m` has trace zero, and its square is the identity
    apply hT
    have htr : m 0 0 + m 1 1 = 0 := by
      linear_combination (1 / 2 : ℂ) * (a 1 1 * e00 - a 1 0 * e01 - a 0 1 * e10 + a 0 0 * e11)
        - (m 0 0 + m 1 1) * ha
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff,
      Matrix.SpecialLinearGroup.mem_center_iff]
    refine ⟨-1, by simp, ?_⟩
    have hd : m 1 1 = -m 0 0 := by linear_combination htr
    rw [hd] at hm
    rw [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hd] <;>
      first | linear_combination hm | ring

/-- The reflection `z ↦ conj z` of the punctured plane. -/
def conjPunctured : punctured ≃ₜ punctured where
  toFun z := ⟨starRingEnd ℂ z.1, (map_ne_zero _).2 z.2⟩
  invFun z := ⟨starRingEnd ℂ z.1, (map_ne_zero _).2 z.2⟩
  left_inv z := Subtype.ext (Complex.conj_conj _)
  right_inv z := Subtype.ext (Complex.conj_conj _)
  continuous_toFun := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _

/-- The reflection fixes the base point of the punctured plane. -/
theorem conjPunctured_base : conjPunctured puncturedBase = puncturedBase :=
  Subtype.ext (map_one _)

/-- The change of base point along a constant path with another name of its end casts the
loop. -/
theorem fundamentalGroupMulEquivOfPath_refl_cast {X : Type*} [TopologicalSpace X] {x y : X}
    (h : y = x) (p : Path y y) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl x).cast h rfl)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.cast h.symm h.symm)) := by
  subst h
  exact FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _

/-- The reflection reverses the unit circle. -/
theorem conjPunctured_loop :
    FundamentalGroup.fundamentalGroupMulEquivOfPath
        ((Path.refl puncturedBase).cast conjPunctured_base rfl)
        (FundamentalGroup.map (conjPunctured : C(punctured, punctured)) puncturedBase
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk puncturedLoop))) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk puncturedLoop))⁻¹ := by
  refine (fundamentalGroupMulEquivOfPath_refl_cast conjPunctured_base
    (puncturedLoop.map (conjPunctured : C(punctured, punctured)).continuous)).trans ?_
  have e : (puncturedLoop.map (conjPunctured : C(punctured, punctured)).continuous).cast
      conjPunctured_base.symm conjPunctured_base.symm = puncturedLoop.symm := by
    refine Path.ext (funext fun t => Subtype.ext ?_)
    show starRingEnd ℂ (Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I)) =
      Complex.exp (2 * Real.pi * ((unitInterval.symm t : ℝ) : ℂ) * Complex.I)
    rw [← Complex.exp_conj, unitInterval.coe_symm_eq, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-1, ?_⟩
    simp [Complex.conj_ofReal, map_ofNat]
    ring
  rw [e]
  rfl

end Hyperbolic

end
