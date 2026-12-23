/-
Two functions which define one link of the 3-sphere have the same cone points up to a
diffeomorphism.
-/
import Canon.InstantonFloer.Orbifold
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Arc
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Basic
import Canon.Lemmas.FurtherProofs.SingularForms.ConicalAt
import Canon.Lemmas.FurtherProofs.SingularForms.MovingSubmersion
import Canon.Lemmas.FurtherProofs.SingularForms.SubmersionMultiple
import Canon.Manifold.Orientation.Sphere

/-!
# Defining functions of one link

The orbifold metric of a link in the 3-sphere is built from a complex function which vanishes on the
link to the first order.  Two such functions need not differ by a smooth factor, but a
diffeomorphism of the 3-sphere, which keeps the orientation and the points of the link and of the
arc, carries one of them to a multiple of the other one, or of its conjugate, near each point of the
link.

## Main results

* `FurtherProofs.Orbifold.exists_multiple`: a multiple of the first function which can be joined
  to the second one.
* `FurtherProofs.Orbifold.exists_diffeomorph_isConicalAt`: the diffeomorphism.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate RealInnerProductSpace
open Set Metric SingularInstanton Function Filter

noncomputable section

namespace FurtherProofs.Orbifold

/-- A real linear map to the complex numbers with two independent values on the frame at a unit
quaternion takes all values on the vectors orthogonal to it. -/
theorem exists_inner_eq_zero_and_eq {D : ℍ[ℝ] →L[ℝ] ℂ} {q : ℍ[ℝ]}
    (hD : ∃ a b, (D (q * imUnit a) * conj (D (q * imUnit b))).im ≠ 0) (z : ℂ) :
    ∃ w, ⟪q, w⟫ = 0 ∧ D w = z := by
  obtain ⟨a, b, hab⟩ := hD
  have hu (a : Fin 3) : ⟪q, q * imUnit a⟫ = 0 := by
    simpa using inner_self_sum_smul_mul_imUnit q (Pi.single a 1)
  have h1 := im_smul_sub (D (q * imUnit a)) (D (q * imUnit b)) z
  set r := (D (q * imUnit a) * conj (D (q * imUnit b))).im
  refine ⟨r⁻¹ • ((z * conj (D (q * imUnit b))).im • (q * imUnit a) -
    (z * conj (D (q * imUnit a))).im • (q * imUnit b)), ?_, ?_⟩
  · simp [inner_smul_right, inner_sub_right, hu]
  · rw [map_smul, map_sub, map_smul, map_smul, h1, smul_smul, inv_mul_cancel₀ hab, one_smul]

/-- Two real linear maps `D` and `D'` take all values on the vectors orthogonal to a unit
quaternion, and they vanish on one of these vectors, `v`.  Then `D'` is there a combination of `D`
and its conjugate, with coefficients of different sizes. -/
theorem exists_eq_mul_add_mul_conj {D D' : ℍ[ℝ] →L[ℝ] ℂ} {q v : ℍ[ℝ]} (hq : ‖q‖ = 1)
    (hD : ∃ a b, (D (q * imUnit a) * conj (D (q * imUnit b))).im ≠ 0)
    (hD' : ∃ a b, (D' (q * imUnit a) * conj (D' (q * imUnit b))).im ≠ 0) (hv0 : v ≠ 0)
    (hv : ⟪q, v⟫ = 0) (h : D v = 0) (h' : D' v = 0) :
    ∃ α β : ℂ, (∀ w, ⟪q, w⟫ = 0 → D' w = α * D w + β * conj (D w)) ∧ ‖α‖ ≠ ‖β‖ := by
  have hu (a : Fin 3) : ⟪q, q * imUnit a⟫ = 0 := by
    simpa using inner_self_sum_smul_mul_imUnit q (Pi.single a 1)
  have hker {w : ℍ[ℝ]} (hw : ⟪q, w⟫ = 0) (hDw : D w = 0) : ∃ c : ℝ, w = c • v := by
    refine InstantonKnot.exists_smul_of_frameDeriv hq hD hv hw hv0 ?_ ?_
    · rw [← h]
      conv_rhs => rw [← sum_inner_smul_mul_imUnit hq hv, map_sum]
      simp only [map_smul]
    · rw [← hDw]
      conv_rhs => rw [← sum_inner_smul_mul_imUnit hq hw, map_sum]
      simp only [map_smul]
  obtain ⟨w₁, h1, h1'⟩ := exists_inner_eq_zero_and_eq hD 1
  obtain ⟨w₂, h2, h2'⟩ := exists_inner_eq_zero_and_eq hD Complex.I
  have hT {w : ℍ[ℝ]} (hw : ⟪q, w⟫ = 0) : D' w = (D w).re • D' w₁ + (D w).im • D' w₂ := by
    obtain ⟨c, hc⟩ := hker (w := w - (D w).re • w₁ - (D w).im • w₂)
      (by simp [inner_sub_right, inner_smul_right, hw, h1, h2])
      (by
        rw [map_sub, map_sub, map_smul, map_smul, h1', h2']
        refine Complex.ext ?_ ?_ <;> simp)
    have h3 := congrArg D' hc
    rw [map_sub, map_sub, map_smul, map_smul, map_smul, h', smul_zero] at h3
    linear_combination h3
  have hαβ {w : ℍ[ℝ]} (hw : ⟪q, w⟫ = 0) : D' w = (D' w₁ - Complex.I * D' w₂) / 2 * D w +
      (D' w₁ + Complex.I * D' w₂) / 2 * conj (D w) := by
    rw [hT hw]
    refine Complex.ext ?_ ?_ <;> simp <;> ring
  refine ⟨_, _, fun w hw => hαβ hw, fun h3 => ?_⟩
  set α := (D' w₁ - Complex.I * D' w₂) / 2
  set β := (D' w₁ + Complex.I * D' w₂) / 2
  obtain ⟨a, b, hab⟩ := hD'
  refine hab ?_
  have h4 (z z' : ℂ) : ((α * z + β * conj z) * conj (α * z' + β * conj z')).im =
      (Complex.normSq α - Complex.normSq β) * (z * conj z').im := by
    simp [Complex.normSq_apply]
    ring
  rw [hαβ (hu a), hαβ (hu b), h4, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h3,
    sub_self, zero_mul]

/-- The coefficients of the real linear map which carries the numbers `u a x` to the numbers `v a x`
depend continuously on `x`, up to a positive factor. -/
theorem exists_continuous_coefficients {X : Type*} [TopologicalSpace X] {u v : Fin 3 → X → ℂ}
    (hu : ∀ a, Continuous (u a)) (hv : ∀ a, Continuous (v a)) :
    ∃ A : X → ℂ, Continuous A ∧ ∃ B : X → ℂ, Continuous B ∧ ∀ x,
      (∃ a b, (u a x * conj (u b x)).im ≠ 0) → ∃ r : ℝ, 0 < r ∧ ∀ α β : ℂ,
        (∀ a, v a x = α * u a x + β * conj (u a x)) → A x = r * α ∧ B x = r * β := by
  refine ⟨fun x => ∑ a, ∑ b, -Complex.I * (u a x * conj (u b x)).im *
    (v a x * conj (u b x) - v b x * conj (u a x)), by fun_prop,
    fun x => ∑ a, ∑ b, Complex.I * (u a x * conj (u b x)).im *
      (v a x * u b x - v b x * u a x), by fun_prop, fun x ⟨a, b, hab⟩ =>
      ⟨∑ a, ∑ b, 2 * (u a x * conj (u b x)).im ^ 2, ?_, fun α β h => ?_⟩⟩
  · refine Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => by positivity)
      ⟨a, Finset.mem_univ a, Finset.sum_pos' (fun b _ => by positivity) ⟨b, Finset.mem_univ b, ?_⟩⟩
    positivity
  · simp only [Complex.ofReal_sum, Finset.sum_mul, h]
    refine ⟨Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_,
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_⟩
    · refine Complex.ext ?_ ?_ <;> simp [pow_two] <;> ring
    · refine Complex.ext ?_ ?_ <;> simp [pow_two] <;> ring

attribute [local instance] fact_finrank_four

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {ζ ζ' : ℍ[ℝ] → ℂ}

/-- The points of the 3-sphere are unit quaternions. -/
private theorem norm_toQuaternion_sphere (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖toQuaternion x‖ = 1 :=
  (norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 x.2)

/-- The inclusion of the 3-sphere into the quaternions is smooth. -/
private theorem contMDiff_coe_toQuaternion :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => toQuaternion x :=
  Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff.comp_contMDiff
    contMDiff_coe_sphere

/-- A defining function of a link on the 3-sphere is the restriction of a smooth function. -/
private theorem eq_extension (h : IsDefiningFunction Γ ζ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ζ (toQuaternion x) = h.simpleFunction.extension (toQuaternion x) :=
  (h.simpleFunction.extension_apply (norm_toQuaternion_sphere x)).symm

/-- A defining function of a link is smooth on the 3-sphere. -/
theorem contMDiff_definingFunction (h : IsDefiningFunction Γ ζ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞
      fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ζ (toQuaternion x) :=
  (h.simpleFunction.contDiff_extension.comp_contMDiff contMDiff_coe_toQuaternion).congr
    (eq_extension h)

/-- A defining function of a link vanishes at the points of the link. -/
theorem definingFunction_eq_zero_iff (h : IsDefiningFunction Γ ζ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ζ (toQuaternion x) = 0 ↔ x ∈ ⋃ i, range (Γ.link i) := by
  rw [h.2.1 _ (norm_toQuaternion_sphere x)]
  simp only [mem_iUnion, mem_range]
  exact exists_congr fun i => exists_congr fun t =>
    ⟨fun hx => (Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective hx)).symm,
      fun hx => by rw [hx]⟩

/-- The derivative of the restriction to the 3-sphere of a function of the quaternions. -/
theorem exists_hasMFDerivAt {F : ℍ[ℝ] → ℂ} (hF : ContDiff ℝ ∞ F)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ∃ L : TangentSpace (𝓡 3) x →L[ℝ] ℂ,
      HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ)
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => F (toQuaternion x)) x L ∧
      ∀ u, L u = fderiv ℝ F (toQuaternion x) (toQuaternion
        (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val x u)) := by
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) x :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)
  have h2 := (hF.differentiable (by simp) (toQuaternion x)).hasFDerivAt.comp
    (x : EuclideanSpace ℝ (Fin 4))
    Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.hasFDerivAt
  exact ⟨_, h2.hasMFDerivAt.comp x h1.hasMFDerivAt, fun u => rfl⟩

/-- The tangent vectors at a point of the 3-sphere are orthogonal to it. -/
theorem inner_toQuaternion_mfderiv (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (u : TangentSpace (𝓡 3) x) :
    ⟪toQuaternion x, toQuaternion
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val x u)⟫ = 0 := by
  refine (inner_toQuaternion _ _).trans (Submodule.mem_orthogonal_singleton_iff_inner_right.1 ?_)
  rw [← range_mvfderiv_subtypeVal (n := 3) x]
  exact ⟨u, rfl⟩

/-- Every vector orthogonal to a point of the 3-sphere is a tangent vector there. -/
theorem exists_toQuaternion_mfderiv_eq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {w : ℍ[ℝ]}
    (hw : ⟪toQuaternion x, w⟫ = 0) :
    ∃ u : TangentSpace (𝓡 3) x, toQuaternion
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val x u) = w := by
  have h1 : toQuaternion (Quaternion.linearIsometryEquivTuple w) = w :=
    Quaternion.linearIsometryEquivTuple.symm_apply_apply w
  have h2 : Quaternion.linearIsometryEquivTuple w ∈
      (ℝ ∙ (x : EuclideanSpace ℝ (Fin 4)))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← inner_toQuaternion, h1, hw]
  rw [← range_mvfderiv_subtypeVal (n := 3) x] at h2
  obtain ⟨u, hu⟩ := h2
  exact ⟨u, (congrArg toQuaternion hu).trans h1⟩

variable (Γ) in
/-- The derivatives of all functions which vanish on a link are zero on the direction of the link, a
tangent vector of the 3-sphere. -/
theorem exists_velocity (i : Fin n) (t : ℝ) : ∃ v : ℍ[ℝ], v ≠ 0 ∧
    ⟪toQuaternion (Γ.link i t), v⟫ = 0 ∧ ∀ F : ℍ[ℝ] → ℂ, ContDiff ℝ ∞ F →
      (∀ s, F (toQuaternion (Γ.link i s)) = 0) →
        fderiv ℝ F (toQuaternion (Γ.link i t)) v = 0 := by
  have h1 := InstantonKnot.hasDerivAt_toQuaternion
    ((Γ.link.contMDiff i).mdifferentiableAt (x := t) (by simp))
  refine ⟨toQuaternion (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val (Γ.link i t)
    (mfderiv 𝓘(ℝ) (𝓡 3) (Γ.link i) t (1 : ℝ))), fun h2 => ?_, ?_, fun F hF h2 => ?_⟩
  · have h3 := Quaternion.linearIsometryEquivTuple.symm.injective (h2.trans (map_zero _).symm)
    have h4 := Manifold.injective_mfderiv_coe_sphere _ (h3.trans (map_zero _).symm)
    exact Γ.link.mfderiv_ne_zero i t (ContinuousLinearMap.ext_ring h4)
  · have h2 := h1.norm_sq
    simp only [norm_toQuaternion_sphere] at h2
    have h3 := h2.unique (hasDerivAt_const t _)
    linarith
  · have h3 := (hF.differentiable (by simp) (toQuaternion (Γ.link i t))).hasFDerivAt
    exact (h3.comp_hasDerivAt t h1).unique
      ((hasDerivAt_const t 0).congr_of_eventuallyEq (.of_forall h2))

/-- Near a point of the link the arc is a curve along which a defining function does not vanish to
the second order. -/
theorem exists_curve (h : IsDefiningFunction Γ ζ) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : ∃ i t, x = Γ.link i t) (hxS : x ∈ Γ.arc '' Icc 0 1) :
    ∃ γ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ γ ∧ γ 0 = x ∧
      deriv ((fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ζ (toQuaternion x)) ∘ γ) 0 ≠ 0 ∧
      ∀ P : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Prop, (∀ᶠ s in 𝓝 0, P (γ s)) →
        ∀ᶠ y in 𝓝 x, y ∈ Γ.arc '' Icc 0 1 → P y := by
  obtain ⟨i, t, hx⟩ := hx
  obtain ⟨s, hs, rfl⟩ := hxS
  refine ⟨fun r => Γ.arc (s + r), Γ.contMDiff_arc.comp (contDiff_const.add contDiff_id).contMDiff,
    congrArg Γ.arc (add_zero s), ?_, fun P hP => ?_⟩
  · have hd := deriv_comp_const_add (f := fun r => ζ (toQuaternion (Γ.arc r))) s 0
    rw [add_zero] at hd
    refine hd.trans_ne ?_
    obtain ⟨i₀, i₁, t₀, t₁, -, h0, h1, hn0, hn1⟩ := Γ.exists_ends
    have hm (r : ℝ) := Γ.contMDiff_arc.mdifferentiableAt (x := r) (by simp)
    rcases hs.1.eq_or_lt with rfl | hs0
    · exact InstantonKnot.deriv_definingFunction_ne_zero h (hm 0) h0 hn0
    · rcases hs.2.eq_or_lt with rfl | hs1
      · exact InstantonKnot.deriv_definingFunction_ne_zero h (hm 1) h1 hn1
      · exact (Γ.arc_ne_link s ⟨hs0, hs1⟩ i t hx).elim
  · have h1 : ∀ᶠ r in 𝓝 s, P (Γ.arc r) := by
      have h2 : Tendsto (fun r => r - s) (𝓝 s) (𝓝 0) := by
        simpa using (continuous_id.sub continuous_const).tendsto (f := fun r : ℝ => r - s) s
      filter_upwards [h2.eventually hP] with r hr
      rwa [add_sub_cancel] at hr
    obtain ⟨U, hU, hUo, hsU⟩ := _root_.eventually_nhds_iff.1 h1
    have h3 : IsClosed (Γ.arc '' (Icc 0 1 \ U)) :=
      ((isCompact_Icc.diff hUo).image Γ.contMDiff_arc.continuous).isClosed
    have h4 : Γ.arc s ∉ Γ.arc '' (Icc 0 1 \ U) := by
      rintro ⟨r, hr, hrs⟩
      exact hr.2 (Γ.injOn_arc hr.1 hs hrs ▸ hsU)
    filter_upwards [h3.isOpen_compl.mem_nhds h4] with y hy hyS
    obtain ⟨r, hr, rfl⟩ := hyS
    exact hU r (not_not.1 fun h5 => hy ⟨r, ⟨hr, h5⟩, rfl⟩)

/-- **A multiple close to the other function**: for two defining functions of a link with an arc
there is a function with the cone points of the first one, which is the second one on the arc near
the link, and all functions of the segment between them are submersions at the points of the
link. -/
theorem exists_multiple (h : IsDefiningFunction Γ ζ) (h' : IsDefiningFunction Γ ζ') :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f ∧
      (∀ i t, IsConicalAt ζ f (Γ.link i t)) ∧
      (∀ i t, ∀ᶠ x in 𝓝 (Γ.link i t), x ∈ Γ.arc '' Icc 0 1 → f x = ζ' (toQuaternion x)) ∧
      ∀ i t, ∀ s ∈ Icc (0 : ℝ) 1, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ)
        (fun x => (1 - s) • f x + s • ζ' (toQuaternion x)) (Γ.link i t)) := by
  let F := h.simpleFunction.extension
  let F' := h'.simpleFunction.extension
  have hF : ContDiff ℝ ∞ F := h.simpleFunction.contDiff_extension
  have hF' : ContDiff ℝ ∞ F' := h'.simpleFunction.contDiff_extension
  have hq := contMDiff_coe_toQuaternion.continuous
  let K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⋃ i, range (Γ.link i)
  have hK : IsCompact K := isCompact_iUnion fun i => Γ.link.isCompact_range_component i
  have hmem (i : Fin n) (t : ℝ) : Γ.link i t ∈ K := mem_iUnion.2 ⟨i, t, rfl⟩
  -- the derivatives along the frame, and the coefficients
  have hu {G : ℍ[ℝ] → ℂ} (hG : ContDiff ℝ ∞ G) (a : Fin 3) :
      Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        fderiv ℝ G (toQuaternion x) (toQuaternion x * imUnit a) :=
    ((hG.continuous_fderiv (by simp)).comp hq).clm_apply (hq.mul continuous_const)
  obtain ⟨A, hA, B, hB, hAB⟩ := exists_continuous_coefficients (hu hF) (hu hF')
  let z (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ := ζ (toQuaternion x)
  let z' (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ := ζ' (toQuaternion x)
  have hK' (x) (hx : x ∈ K) : ∃ L L' : TangentSpace (𝓡 3) x →L[ℝ] ℂ,
      HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) z x L ∧ HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) z' x L' ∧ Surjective L ∧
        ‖A x‖ ≠ ‖B x‖ ∧ ∃ r : ℝ, 0 < r ∧ ∀ u, r * L' u = A x * L u + B x * conj (L u) := by
    obtain ⟨L, hL, hLu⟩ := exists_hasMFDerivAt hF x
    obtain ⟨L', hL', hLu'⟩ := exists_hasMFDerivAt hF' x
    rw [← funext (eq_extension h)] at hL
    rw [← funext (eq_extension h')] at hL'
    obtain ⟨i, t, rfl⟩ : ∃ i t, Γ.link i t = x := by simpa [K] using hx
    obtain ⟨v, hv0, hv, hFv⟩ := exists_velocity Γ i t
    have hD {ξ : ℍ[ℝ] → ℂ} (hξ : IsDefiningFunction Γ ξ) : ∃ a b,
        (fderiv ℝ hξ.simpleFunction.extension (toQuaternion (Γ.link i t))
          (toQuaternion (Γ.link i t) * imUnit a) *
          conj (fderiv ℝ hξ.simpleFunction.extension (toQuaternion (Γ.link i t))
            (toQuaternion (Γ.link i t) * imUnit b))).im ≠ 0 := by
      obtain ⟨a, b, hab⟩ := hξ.2.2 i t
      refine ⟨a, b, ?_⟩
      rwa [SimpleFunction.fderiv_extension _ (norm_toQuaternion_sphere _),
        SimpleFunction.fderiv_extension _ (norm_toQuaternion_sphere _)]
    obtain ⟨α, β, hαβ, hne⟩ := exists_eq_mul_add_mul_conj (norm_toQuaternion_sphere _) (hD h)
      (hD h') hv0 hv
      (hFv F hF fun s =>
        (eq_extension h _).symm.trans ((definingFunction_eq_zero_iff h _).2 (hmem i s)))
      (hFv F' hF' fun s =>
        (eq_extension h' _).symm.trans ((definingFunction_eq_zero_iff h' _).2 (hmem i s)))
    obtain ⟨r, hr, hr'⟩ := hAB _ (hD h)
    obtain ⟨hA', hB'⟩ := hr' α β fun a => hαβ _ (by
      simpa using inner_self_sum_smul_mul_imUnit (toQuaternion (Γ.link i t)) (Pi.single a 1))
    refine ⟨L, L', hL, hL', fun c => ?_, ?_, r, hr, fun u => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := exists_inner_eq_zero_and_eq (hD h) c
      obtain ⟨u, rfl⟩ := exists_toQuaternion_mfderiv_eq _ hw
      exact ⟨u, hLu u⟩
    · rw [hA', hB', norm_mul, norm_mul]
      exact (mul_right_injective₀ (norm_ne_zero_iff.2 (Complex.ofReal_ne_zero.2 hr.ne'))).ne hne
    · rw [hLu, hLu', hA', hB', hαβ _ (inner_toQuaternion_mfderiv _ u)]
      ring
  have hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ z := contMDiff_definingFunction h
  obtain ⟨a, b, ha, hb, hS, hab⟩ := exists_multiples hz (contMDiff_definingFunction h') hK
    (isCompact_Icc.image Γ.contMDiff_arc.continuous).isClosed (definingFunction_eq_zero_iff h)
    (fun x hx => (definingFunction_eq_zero_iff h' x).2 hx) hA hB
    (fun x hx => by
      obtain ⟨-, -, -, -, -, h1, -⟩ := hK' x hx
      exact h1)
    (fun x hx => by
      obtain ⟨L, L', hL, hL', -, -, h1⟩ := hK' x hx
      exact ⟨L, L', hL, hL', h1⟩)
    fun x hx hxS => exists_curve h (by simpa [K, eq_comm] using hx) hxS
  have hmul {g g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ}
      (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g) (hg' : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g') :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => g x * g' x :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff (hg.prodMk_space hg')
  have hre {z w : ℂ} (hz : 0 < (z * w).re) : z ≠ 0 := fun h0 => by simp [h0] at hz
  let f (x) : ℂ := a x * z x + b x * conj (z x)
  have hfa {y} (hy : b y = 0) : f y = a y * z y := by simp only [f, hy, zero_mul, add_zero]
  have hfb {y} (hy : a y = 0) : f y = b y * conj (z y) := by simp only [f, hy, zero_mul, zero_add]
  refine ⟨f, (hmul ha hz).add
    (hmul hb (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contMDiff hz)), fun i t => ?_,
    fun i t => .of_forall hS, fun i t s hs => ?_⟩
  · rcases hab _ (hmem i t) with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
    · exact ⟨a, .of_forall ha, hre h2, .inl (h1.mono fun y hy => hfa hy)⟩
    · exact ⟨b, .of_forall hb, hre h2, .inr (h1.mono fun y hy => hfb hy)⟩
  · obtain ⟨L, L', hL, hL', hLs, -, r, hr, h3⟩ := hK' _ (hmem i t)
    have h0 : z (Γ.link i t) = 0 := (definingFunction_eq_zero_iff h _).2 (hmem i t)
    rcases hab _ (hmem i t) with ⟨h4, h1, h2⟩ | ⟨h4, h1, h2⟩
    · exact surjective_mfderiv_smul_add_smul hL hL' ((ha _).mdifferentiableAt (by simp))
        (h1.mono fun y hy => hfa hy) h0 hLs hr h3 h4 h2 hs
    · exact surjective_mfderiv_smul_add_smul (w := fun x => conj (z x))
        (L := Complex.conjCLE.toContinuousLinearMap.comp L)
        (Complex.conjCLE.toContinuousLinearMap.hasMFDerivAt.comp _ hL) hL'
        ((hb _).mdifferentiableAt (by simp)) (h1.mono fun y hy => hfb hy) (by simp [h0])
        (Complex.conjCLE.surjective.comp hLs) hr (fun u => by simpa [add_comm] using h3 u) h4 h2 hs

/-- **Two defining functions of one link have the same cone points up to a diffeomorphism** which
keeps the orientation of the 3-sphere and the points of the link and of the arc. -/
theorem exists_diffeomorph_isConicalAt (h : IsDefiningFunction Γ ζ)
    (h' : IsDefiningFunction Γ ζ') :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ ∧
      (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        toQuaternion x ∈ Γ.singularSet → Φ x = x) ∧
      ∀ i t, IsConicalAt ζ (fun x => ζ' (toQuaternion (Φ x))) (Γ.link i t) := by
  obtain ⟨f, hf, hfc, hfa, hfs⟩ := exists_multiple h h'
  obtain ⟨ψ, hψ, hψS, hψK⟩ := Manifold.exists_isotopy_comp_eq hf (contMDiff_definingFunction h')
    (S := (⋃ i, range (Γ.link i)) ∪ Γ.arc '' Icc 0 1)
    (isCompact_iUnion fun i => Γ.link.isCompact_range_component i).isClosed subset_union_left
    (fun x hx => by
      obtain ⟨i, t, rfl⟩ := by simpa using hx
      filter_upwards [hfa i t] with y hy hyS
      refine hyS.elim (fun hyK => ?_) hy
      obtain ⟨j, s, rfl⟩ := by simpa using hyK
      obtain ⟨a, -, -, h1⟩ := hfc j s
      rw [(definingFunction_eq_zero_iff h' _).2 hyK]
      rcases h1 with h1 | h1
      · rw [h1.self_of_nhds, (definingFunction_eq_zero_iff h _).2 hyK, mul_zero]
      · rw [h1.self_of_nhds, (definingFunction_eq_zero_iff h _).2 hyK, map_zero, mul_zero])
    fun x hx => by
      obtain ⟨i, t, rfl⟩ := by simpa using hx
      exact hfs i t
  refine ⟨ψ 1, Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ.1 hψ.2.1 1,
    fun x hx => hψS 1 x ?_, fun i t => ?_⟩
  · rcases hx with ⟨i, t, hx⟩ | ⟨s, hs, hx⟩
    · rw [Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective hx)]
      exact .inl (mem_iUnion.2 ⟨i, t, rfl⟩)
    · exact .inr ⟨s, hs, (Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective hx)).symm⟩
  · obtain ⟨a, ha, ha0, h1⟩ := hfc i t
    have h2 := hψK _ (mem_iUnion.2 ⟨i, t, rfl⟩)
    exact ⟨a, ha, ha0, h1.imp (fun h1 => h2.mp (h1.mono fun y hy hy' => hy'.trans hy)) fun h1 =>
      h2.mp (h1.mono fun y hy hy' => hy'.trans hy)⟩

end FurtherProofs.Orbifold
