/-
Lines which are given by planes of imaginary quaternions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ConvexFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.NormalLine

/-!
# Planes of imaginary quaternions as complex lines

The imaginary quaternions which are orthogonal to an imaginary unit `u` are a complex line: the
number `i` acts as the product with `u`.  Vectors of this plane, not all of them zero, embed it in
`ℂ^m`.

## Main definitions

* `FurtherProofs.InstantonKnot.IsPlaneFrame u q`: vectors `q` which are orthogonal to `u`.
* `FurtherProofs.InstantonKnot.planeLine u q`: the projection onto the line.

## Main results

* `FurtherProofs.InstantonKnot.IsPlaneFrame.exists_turn`: the automorphism of the quaternions
  which carries the plane to the line.
* `FurtherProofs.InstantonKnot.IsPlaneFrame.turn_eq`: it is unique.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsLineBy.isSmoothAt_turn`: smooth frames of the
  bundle of the line.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate RealInnerProductSpace Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {m : ℕ}

/-- The vectors `q` are orthogonal to the imaginary unit `u`, and not all of them are zero. -/
structure IsPlaneFrame (u : ℍ[ℝ]) (q : Fin m → ℍ[ℝ]) : Prop where
  re_unit : u.re = 0
  norm_unit : ‖u‖ = 1
  re_eq_zero (a : Fin m) : (q a).re = 0
  inner_eq_zero (a : Fin m) : ⟪u, q a⟫ = 0
  exists_ne_zero : ∃ a, q a ≠ 0

/-- The projection onto the complex line of the vectors `q`. -/
def planeLine (u : ℍ[ℝ]) (q : Fin m → ℍ[ℝ]) : Matrix (Fin m) (Fin m) ℂ :=
  fun a b => (∑ c, ‖q c‖ ^ 2)⁻¹ • (⟨⟪q a, q b⟫, ⟪u * q a, q b⟫⟩ : ℂ)

/-- Automorphisms do not change the line. -/
theorem planeLine_map {U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : ∀ p q, U (p * q) = U p * U q) (u : ℍ[ℝ])
    (q : Fin m → ℍ[ℝ]) : planeLine (U u) (fun a => U (q a)) = planeLine u q := by
  funext a b
  simp only [planeLine, ← hU, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map]

private theorem apply_one {U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : ∀ p q, U (p * q) = U p * U q) : U 1 = 1 :=
  (mul_eq_left₀ (show U 1 ≠ 0 by simp)).1 (by rw [← hU, mul_one])

namespace IsPlaneFrame

variable {u : ℍ[ℝ]} {q : Fin m → ℍ[ℝ]} (h : IsPlaneFrame u q)
include h

theorem sum_pos : 0 < ∑ c, ‖q c‖ ^ 2 := by
  obtain ⟨a, ha⟩ := h.exists_ne_zero
  exact Finset.sum_pos' (fun c _ => sq_nonneg _)
    ⟨a, Finset.mem_univ a, pow_pos (norm_pos_iff.2 ha) 2⟩

/-- The plane is the image of that of the second coordinate. -/
private theorem exists_ofPair : ∃ U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ p q, U (p * q) = U p * U q) ∧
    U 1 = 1 ∧ U (ofPair Complex.I 0) = u ∧ ∃ t : Fin m → ℂ, ∀ a, U (ofPair 0 (t a)) = q a := by
  obtain ⟨a, ha⟩ := h.exists_ne_zero
  obtain ⟨U, hU, hU'⟩ := exists_quaternionMap (v := ‖q a‖⁻¹ • q a) h.re_unit
    (by simp [h.re_eq_zero]) h.norm_unit
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)])
    (by rw [real_inner_smul_right, h.inner_eq_zero, mul_zero])
  have h1 : U (ofPair Complex.I 0) = u := by simp [hU']
  have h0 : U 1 = 1 := by simp [hU']
  refine ⟨U, hU, h0, h1, fun b => ⟨(U.symm (q b)).imJ, (U.symm (q b)).imK⟩, fun b => ?_⟩
  have h2 : (U.symm (q b)).re = 0 := by
    have h3 := U.inner_map_map 1 (U.symm (q b))
    rw [h0, U.apply_symm_apply] at h3
    simpa [Quaternion.inner_def, h.re_eq_zero] using h3.symm
  have h3 : (U.symm (q b)).imI = 0 := by
    have h3 := U.inner_map_map (ofPair Complex.I 0) (U.symm (q b))
    rw [h1, U.apply_symm_apply, h.inner_eq_zero] at h3
    simpa [Quaternion.inner_def] using h3.symm
  refine (congrArg U ?_).trans (U.apply_symm_apply (q b))
  ext <;> simp [h2, h3]

omit h in
private theorem projectsOnto_planeLine {t : Fin m → ℂ} (h0 : 0 < ∑ c, ‖ofPair 0 (t c)‖ ^ 2) :
    ProjectsOnto (planeLine (ofPair Complex.I 0) fun a => ofPair 0 (t a))
      fun a => (√(∑ c, ‖ofPair 0 (t c)‖ ^ 2))⁻¹ • conj (t a) := by
  set D := ∑ c, ‖ofPair 0 (t c)‖ ^ 2 with hD
  have h1 (a b : Fin m) : ((√D)⁻¹ • conj (t a)) * conj ((√D)⁻¹ • conj (t b)) =
      D⁻¹ • (conj (t a) * t b) := by
    have h2 : D⁻¹ = (√D)⁻¹ * (√D)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt h0.le]
    simp only [h2, Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.conj_conj,
      Complex.ofReal_mul]
    ring
  refine ⟨?_, fun a b => ?_⟩
  · have h2 : ∑ a, conj (t a) * t a = (D : ℂ) := by
      rw [hD, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun a _ => by
        rw [norm_ofPair_zero, Complex.ofReal_pow, ← Complex.conj_mul']
    simp only [h1]
    rw [← Finset.smul_sum, h2, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ h0.ne',
      Complex.ofReal_one]
  · rw [h1, planeLine]
    refine congrArg (D⁻¹ • ·) ?_
    apply Complex.ext <;> simp [Quaternion.inner_def]
    ring

theorem exists_projectsOnto : ∃ s, ProjectsOnto (planeLine u q) s := by
  obtain ⟨U, hU, -, rfl, t, ht⟩ := h.exists_ofPair
  obtain rfl : (fun a => U (ofPair 0 (t a))) = q := funext ht
  have h0 := h.sum_pos
  simp only [planeLine_map hU, U.norm_map] at h0 ⊢
  exact ⟨_, projectsOnto_planeLine h0⟩

/-- **The plane is the line**, by an automorphism of the quaternions. -/
theorem exists_turn : ∃ U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ p q, U (p * q) = U p * U q) ∧
    U u = ofPair Complex.I 0 ∧
      ∀ a, U (q a) = √(∑ c, ‖q c‖ ^ 2) • ofPair 0 (conj (unitVector (planeLine u q) a)) := by
  obtain ⟨U, hU, -, rfl, t, ht⟩ := h.exists_ofPair
  obtain rfl : (fun a => U (ofPair 0 (t a))) = q := funext ht
  have h0 := h.sum_pos
  simp only [planeLine_map hU, U.norm_map] at h0 ⊢
  have h1 := projectsOnto_planeLine h0
  obtain ⟨c, hc⟩ := h1.exists_eq_mul h1.projectsOnto_unitVector
  refine ⟨U.symm.trans (lineTurn c⁻¹), fun p q => ?_, ?_, fun a => ?_⟩
  · obtain ⟨p, rfl⟩ := U.surjective p
    obtain ⟨q, rfl⟩ := U.surjective q
    simp only [← hU, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
      lineTurn_mul]
  · rw [LinearIsometryEquiv.trans_apply, U.symm_apply_apply, lineTurn_ofPair, mul_zero]
  · rw [LinearIsometryEquiv.trans_apply, U.symm_apply_apply, lineTurn_ofPair, hc]
    set r := √(∑ c, ‖ofPair 0 (t c)‖ ^ 2)
    have h2 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 h0).ne'
    have h3 (w : ℂ) : r • ofPair 0 w = ofPair 0 (r * w) := by ext <;> simp
    rw [h3, Circle.coe_inv_eq_conj, map_mul, Complex.real_smul, map_mul, Complex.conj_ofReal,
      Complex.conj_conj, Complex.ofReal_inv]
    refine congrArg (ofPair 0) ?_
    field_simp

/-- **An expansion** of the quaternions in the plane and its unit. -/
theorem eq_add_sum (p : ℍ[ℝ]) : p = ⟪1, p⟫ • (1 : ℍ[ℝ]) + ⟪u, p⟫ • u +
    (∑ c, ‖q c‖ ^ 2)⁻¹ • ∑ a, (⟪q a, p⟫ • q a + ⟪u * q a, p⟫ • (u * q a)) := by
  have h0 := h.sum_pos
  obtain ⟨U, hU, hU1, rfl, t, ht⟩ := h.exists_ofPair
  have h1 (a : Fin m) : ⟪q a, p⟫ • q a + ⟪U (ofPair Complex.I 0) * q a, p⟫ •
      (U (ofPair Complex.I 0) * q a) = ‖q a‖ ^ 2 •
        (p - (⟪1, p⟫ • (1 : ℍ[ℝ]) + ⟪U (ofPair Complex.I 0), p⟫ • U (ofPair Complex.I 0))) := by
    obtain ⟨p, rfl⟩ := U.surjective p
    rw [← ht, ← hU, ← hU1]
    simp only [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map, ← map_smul,
      ← map_add, ← map_sub]
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    refine congrArg U ?_
    ext <;> simp [Quaternion.inner_def] <;> ring
  simp only [h1]
  rw [← Finset.sum_smul, inv_smul_smul₀ h0.ne', add_sub_cancel]

/-- **The automorphism is unique.** -/
theorem turn_eq {U U' : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : ∀ p q, U (p * q) = U p * U q)
    (hU' : ∀ p q, U' (p * q) = U' p * U' q) (h1 : U u = U' u) (h2 : ∀ a, U (q a) = U' (q a)) :
    U = U' := by
  refine LinearIsometryEquiv.ext fun p => ?_
  rw [h.eq_add_sum p]
  simp only [map_add, map_smul, map_sum, hU, hU', h1, h2, apply_one hU, apply_one hU']

end IsPlaneFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {P : M → Matrix (Fin m) (Fin m) ℂ} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **Smooth frames** of the bundle of the line. -/
theorem QuaternionBundle.IsLineBy.isSmoothAt_turn (hF : F.IsLineBy P U) {x : M} {u : M → ℍ[ℝ]}
    {q : M → Fin m → ℍ[ℝ]} {W : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hu : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x)
    (hq : ∀ a, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => q y a) x)
    (h : ∀ᶠ y in 𝓝 x, IsPlaneFrame (u y) (q y) ∧ (∀ p r, W y (p * r) = W y p * W y r) ∧
      W y (u y) = ofPair Complex.I 0 ∧
        ∀ a, W y (q y a) = √(∑ c, ‖q y c‖ ^ 2) • ofPair 0 (conj (unitVector (P y) a)))
    (p : ℍ[ℝ]) : F.IsSmoothAt (fun y => U y (W y p)) x := by
  have hin {a b : M → ℍ[ℝ]} (ha : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ a x)
      (hb : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ b x) : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => ⟪a y, b y⟫) x :=
    (contDiff_inner (𝕜 := ℝ) (E := ℍ[ℝ])).contDiffAt.comp_contMDiffAt (ha.prodMk_space hb)
  have h0 := h.self_of_nhds.1.sum_pos
  have hD : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => ∑ c, ‖q y c‖ ^ 2) x := by
    simp only [← real_inner_self_eq_norm_sq]
    exact contMDiffAt_finsetSum fun c _ => hin (hq c) (hq c)
  have hi := hF.isSmooth_I.isSmoothAt x
  have hs (a : Fin m) : F.IsSmoothAt (fun y => √(∑ c, ‖q y c‖ ^ 2) •
      U y (ofPair 0 (conj (unitVector (P y) a)))) x :=
    .smul ((Real.contDiffAt_sqrt h0.ne').comp_contMDiffAt (f := fun y => ∑ c, ‖q y c‖ ^ 2) hD)
      ((hF.isSmooth_vector a).isSmoothAt x)
  have hsum {f : Fin m → M → ℍ[ℝ]} (hf : ∀ a, F.IsSmoothAt (f a) x) :
      F.IsSmoothAt (fun y => ∑ a, f a y) x :=
    (contMDiffAt_finsetSum (t := Finset.univ) fun a _ => hf a).congr_of_eventuallyEq
      (.of_forall fun y => map_sum _ _ _)
  have h1 : F.IsSmoothAt (fun y => ⟪1, p⟫ • (1 : ℍ[ℝ]) + ⟪u y, p⟫ • U y (ofPair Complex.I 0) +
      (∑ c, ‖q y c‖ ^ 2)⁻¹ • ∑ a, (⟪q y a, p⟫ • (√(∑ c, ‖q y c‖ ^ 2) •
        U y (ofPair 0 (conj (unitVector (P y) a)))) + ⟪u y * q y a, p⟫ •
          (U y (ofPair Complex.I 0) * (√(∑ c, ‖q y c‖ ^ 2) •
            U y (ofPair 0 (conj (unitVector (P y) a))))))) x :=
    .add (.add (.smul contMDiffAt_const (isSmooth_one.isSmoothAt x))
      (.smul (hin hu contMDiffAt_const) hi)) (.smul (hD.inv₀ h0.ne') (hsum fun a =>
        .add (.smul (hin (hq a) contMDiffAt_const) (hs a)) (.smul (hin
          (contDiff_mul.contDiffAt.comp_contMDiffAt (hu.prodMk_space (hq a))) contMDiffAt_const)
            (isSmoothAt_mul hi (hs a)))))
  refine h1.congr_of_eventuallyEq (h.mono fun y ⟨h2, h3, h4, h5⟩ => ?_)
  refine (congrArg (fun r => U y (W y r)) (h2.eq_add_sum p)).trans ?_
  simp only [map_add, map_smul, map_sum, h3, h4, h5, hF.map_mul, apply_one h3,
    apply_one (hF.map_mul y)]

end FurtherProofs.InstantonKnot
