/-
The cylinder over a link with an arc in the 3-sphere as a surface with a sheet, with the product
orbifold metric and the translation invariant model connection.
-/
import Canon.InstantonFloer.Cobordism
import Canon.Lemmas.InstantonFloer.Admissible
import Canon.Lemmas.InstantonFloer.GreatHopf
import Canon.Lemmas.InstantonFloer.HopfField
import Canon.Lemmas.InstantonFloer.SphereIntegral
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The cylinder over a link with an arc

For a link with an arc `Γ` in the 3-sphere the cylinder `ℝ × K` over the link is a surface, the
cylinder `ℝ × ω` over the arc is a sheet for it, the product `dt² + ǧ` of an orbifold metric of
`Γ` is an orbifold metric along the cylinder, and a model connection of `Γ`, taken constant in
the time, is a model connection along the cylinder and the sheet.

## Main definitions

* `SingularInstanton.ArcLink.linkCylinder`, `SingularInstanton.ArcLink.arcCylinder`: the two
  cylinders.

## Main results

* `SingularInstanton.ArcLink.isSurface_linkCylinder`,
  `SingularInstanton.ArcLink.isSheet_arcCylinder`,
  `SingularInstanton.IsOrbifoldMetric.cylinder`, `SingularInstanton.IsSingularModel.cylinder`.
* `SingularInstanton.exists_smul_add_eq_of_im_mul_conj_ne_zero`: two complex numbers that are
  independent over the reals span the plane.
-/

open scoped Manifold Quaternion ContDiff ComplexConjugate Topology RealInnerProductSpace
open Metric Filter

noncomputable section

namespace SingularInstanton

variable {n : ℕ}

/-- Two complex numbers with non-real quotient span the plane over the reals. -/
theorem exists_smul_add_eq_of_im_mul_conj_ne_zero {u v : ℂ} (h : (u * conj v).im ≠ 0) (z : ℂ) :
    ∃ r s : ℝ, r • u + s • v = z := by
  refine ⟨(z * conj v).im / (u * conj v).im, (u * conj z).im / (u * conj v).im, ?_⟩
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]
    ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]
    ring

/-- A quaternion orthogonal to the unit quaternion `x` is a combination of `x i`, `x j` and
`x k`. -/
theorem exists_sum_smul_mul_imUnit_eq {x v : ℍ[ℝ]} (hx : ‖x‖ = 1) (hv : ⟪x, v⟫ = 0) :
    ∃ c : Fin 3 → ℝ, ∑ a, c a • (x * imUnit a) = v := by
  refine ⟨![(star x * v).imI, (star x * v).imJ, (star x * v).imK], ?_⟩
  have hre : (star x * v).re = 0 := by
    rw [inner_eq_components] at hv
    simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]
    linarith
  have h : ∑ a, ![(star x * v).imI, (star x * v).imJ, (star x * v).imK] a • imUnit a =
      star x * v := by
    obtain ⟨e0, e1, e2, e3⟩ :=
      sum_smul_imUnit_components ![(star x * v).imI, (star x * v).imJ, (star x * v).imK]
    ext
    · rw [e0, hre]
    · rw [e1]; rfl
    · rw [e2]; rfl
    · rw [e3]; rfl
  calc ∑ a, ![(star x * v).imI, (star x * v).imJ, (star x * v).imK] a • (x * imUnit a)
      = x * (star x * v) := by
        conv_rhs => rw [← h, Finset.mul_sum]
        simp only [mul_smul_comm]
    _ = v := by rw [← mul_assoc, mul_star_of_norm_eq_one hx, one_mul]

/-- A differentiable curve on the sphere is orthogonal to its velocity. -/
theorem inner_deriv_eq_zero_of_norm_eq_one {γ : ℝ → ℍ[ℝ]} (hn : ∀ s, ‖γ s‖ = 1) {v : ℍ[ℝ]}
    {s : ℝ} (hd : HasDerivAt γ v s) : ⟪γ s, v⟫ = 0 := by
  have h1 := hd.norm_sq
  have h2 : HasDerivAt (fun u => ‖γ u‖ ^ 2) 0 s := by
    simp only [hn]
    exact hasDerivAt_const s _
  have h3 := h1.unique h2
  linarith

/-- The map from `ℝ⁴` to the quaternions commutes with derivatives. -/
theorem hasDerivAt_toQuaternion {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {v : EuclideanSpace ℝ (Fin 4)}
    {s : ℝ} (hd : HasDerivAt γ v s) :
    HasDerivAt (fun u => toQuaternion (γ u)) (toQuaternion v) s :=
  (Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.toContinuousLinearMap
    |>.hasFDerivAt).comp_hasDerivAt s hd

/-- The map from `ℝ⁴` to the quaternions is smooth. -/
theorem contDiff_toQuaternion : ContDiff ℝ ∞ toQuaternion :=
  Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff

namespace ArcLink

variable (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)

/-- The cylinder over the link of `Γ`, as a subset of `ℝ × ℍ`. -/
def linkCylinder : Set (ℝ × ℍ[ℝ]) :=
  {p | ∃ i θ, p.2 = toQuaternion (Γ.link i θ)}

/-- The cylinder over the arc of `Γ`, as a subset of `ℝ × ℍ`. -/
def arcCylinder : Set (ℝ × ℍ[ℝ]) :=
  {p | ∃ s ∈ Set.Icc (0 : ℝ) 1, p.2 = toQuaternion (Γ.arcCoe s)}

/-- The slices of the complement of the two cylinders are the complement of the link and the
arc. -/
theorem sliceComplement_cylinder (t : ℝ) :
    sliceComplement Γ.linkCylinder Γ.arcCylinder t = Γ.complement := by
  ext x
  simp [sliceComplement, complement, singularSet, linkCylinder, arcCylinder, and_assoc]

/-- A point of the union of the two cylinders is a point over the link and the arc. -/
theorem mem_cylinders_iff (p : ℝ × ℍ[ℝ]) :
    p ∈ Γ.linkCylinder ∪ Γ.arcCylinder ↔ p.2 ∈ Γ.singularSet := Iff.rfl

variable {Γ}

/-- The defining function of the link, taken constant in the time, defines the cylinder over
the link on all of `ℝ × ℍ`. -/
theorem isSurfaceFunctionOn_linkCylinder {ζ : ℍ[ℝ] → ℂ} (h : IsDefiningFunction Γ ζ) :
    IsSurfaceFunctionOn Γ.linkCylinder Set.univ fun _ => ζ := by
  refine ⟨isOpen_univ, ?_, fun t x hx _ => h.2.1 x hx, ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun x : ℍ[ℝ] => ζ (‖x‖⁻¹ • x))
        {x | ‖x‖⁻¹ • x ∈ sphere (0 : ℍ[ℝ]) 1} := h.1
    refine h1.comp contDiff_snd.contDiffOn fun p hp => ?_
    simp only [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm hp.1
  · rintro ⟨t, x⟩ ⟨⟨i, θ, hx⟩, -⟩ z
    obtain ⟨a, b, hab⟩ := h.2.2 i θ
    subst hx
    obtain ⟨r, s, hrs⟩ := exists_smul_add_eq_of_im_mul_conj_ne_zero hab z
    refine ⟨Fin.cons 0 (fun k => (if k = a then r else 0) + if k = b then s else 0), ?_⟩
    simp only [surfaceDeriv, deriv_const', smul_zero, zero_add, Fin.cons_succ, add_smul,
      Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact hrs

/-- The link has norm one. -/
theorem norm_link (i : Fin n) (θ : ℝ) : ‖toQuaternion (Γ.link i θ)‖ = 1 := by
  rw [norm_toQuaternion]
  exact mem_sphere_zero_iff_norm.1 (Γ.link i θ).2

/-- The arc has norm one. -/
theorem norm_arc (s : ℝ) : ‖toQuaternion (Γ.arcCoe s)‖ = 1 := by
  rw [norm_toQuaternion]
  exact mem_sphere_zero_iff_norm.1 (Γ.arcCoe_mem_sphere s)

/-- The cylinder over a link with a defining function is a surface. -/
theorem isSurface_linkCylinder {ζ : ℍ[ℝ] → ℂ} (h : IsDefiningFunction Γ ζ) :
    IsSurface Γ.linkCylinder :=
  ⟨fun _ ⟨i, θ, hp⟩ => hp ▸ norm_link i θ, fun _ _ _ =>
    ⟨Set.univ, fun _ => ζ, trivial, isSurfaceFunctionOn_linkCylinder h⟩⟩

/-- The cylinder over the arc is closed. -/
theorem isClosed_arcCylinder : IsClosed Γ.arcCylinder := by
  have he : Γ.arcCylinder =
      Prod.snd ⁻¹' ((fun s => toQuaternion (Γ.arcCoe s)) '' Set.Icc 0 1) := by
    ext p
    exact exists_congr fun s => and_congr_right fun _ => eq_comm
  rw [he]
  exact ((isCompact_Icc.image (continuous_toQuaternion.comp Γ.contDiff_arcCoe.continuous))
    |>.isClosed).preimage continuous_snd

/-- The velocities of the arc and of the link at an end of the arc are independent in `ℍ`. -/
theorem deriv_arc_ne_smul {s₀ : ℝ} (hs₀ : s₀ = 0 ∨ s₀ = 1) :
    ∃ i θ, Γ.arcCoe s₀ = Γ.link i θ ∧ ∀ c : ℝ, deriv Γ.arcCoe s₀ ≠
      c • deriv (fun u => (Γ.link i u : EuclideanSpace ℝ (Fin 4))) θ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨i, j, s, t, -, h0, h1, hn0, hn1⟩ := Γ.exists_ends
  have key : ∀ {s' θ : ℝ} {k : Fin n}, Γ.arc s' = Γ.link k θ →
      (∀ c : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) Γ.arc s' (1 : ℝ) ≠
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Γ.link k) θ (1 : ℝ)) →
      ∀ c : ℝ, deriv Γ.arcCoe s' ≠
        c • deriv (fun u => (Γ.link k u : EuclideanSpace ℝ (Fin 4))) θ := by
    intro s' θ k hp hne c e
    rw [show Γ.arcCoe = fun u => (Γ.arc u : EuclideanSpace ℝ (Fin 4)) from rfl,
      deriv_coe_eq_mfderiv Γ.contMDiff_arc, deriv_coe_eq_mfderiv (Γ.link.contMDiff k)] at e
    replace e := e.trans (congrArg (fun w : EuclideanSpace ℝ (Fin 4) => c • w)
      (mfderiv_coe_congr_point hp.symm _))
    refine hne c (injective_mvfderiv_subtypeVal_sphere (n := 3) (Γ.arc s') ?_)
    exact e.trans (map_smul (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        (Γ.arc s') : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4)) c
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Γ.link k) θ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ))).symm
  rcases hs₀ with rfl | rfl
  · exact ⟨i, s, congrArg Subtype.val h0, key h0 hn0⟩
  · exact ⟨j, t, congrArg Subtype.val h1, key h1 hn1⟩

/-- A function with smooth composite with the projection to the sphere is differentiable at the
unit quaternions. -/
theorem differentiableAt_of_isDefiningFunction {ζ : ℍ[ℝ] → ℂ} (h : IsDefiningFunction Γ ζ)
    {x : ℍ[ℝ]} (hx : ‖x‖ = 1) : DifferentiableAt ℝ (fun y => ζ (‖y‖⁻¹ • y)) x := by
  refine (h.1.contDiffAt ?_).differentiableAt (by simp)
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  refine mem_of_superset (isOpen_ne.mem_nhds hx0) fun y (hy : y ≠ 0) => ?_
  simp only [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm]
  exact norm_smul_inv_norm hy

/-- The differential of a defining function kills the velocity of the link. -/
theorem fderiv_link_eq_zero {ζ : ℍ[ℝ] → ℂ} (h : IsDefiningFunction Γ ζ) (i : Fin n) (θ : ℝ) :
    fderiv ℝ (fun y => ζ (‖y‖⁻¹ • y)) (toQuaternion (Γ.link i θ))
      (toQuaternion (deriv (fun u => (Γ.link i u : EuclideanSpace ℝ (Fin 4))) θ)) = 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hd : Differentiable ℝ fun u => (Γ.link i u : EuclideanSpace ℝ (Fin 4)) :=
    (contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp (Γ.link.contMDiff i))).differentiable
      (n := ∞) (by simp)
  have h1 := (differentiableAt_of_isDefiningFunction h (norm_link i θ)).hasFDerivAt.comp_hasDerivAt
    θ (hasDerivAt_toQuaternion (hd θ).hasDerivAt)
  have h2 : HasDerivAt ((fun y => ζ (‖y‖⁻¹ • y)) ∘
      fun u => toQuaternion (Γ.link i u : EuclideanSpace ℝ (Fin 4))) 0 θ := by
    have e : ((fun y => ζ (‖y‖⁻¹ • y)) ∘
        fun u => toQuaternion (Γ.link i u : EuclideanSpace ℝ (Fin 4))) = fun _ => (0 : ℂ) := by
      funext u
      simp only [Function.comp_apply, norm_link, inv_one, one_smul]
      exact (h.2.1 _ (norm_link i u)).2 ⟨i, u, rfl⟩
    rw [e]
    exact hasDerivAt_const θ 0
  exact h1.unique h2

/-- The differential of a defining function along the frame. -/
theorem fderiv_mul_imUnit {ζ : ℍ[ℝ] → ℂ} (h : IsDefiningFunction Γ ζ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (k : Fin 3) : fderiv ℝ (fun y => ζ (‖y‖⁻¹ • y)) x (x * imUnit k) = frameDeriv k ζ x := by
  rw [← frameDeriv_eq_of_hasFDerivAt k (differentiableAt_of_isDefiningFunction h hx).hasFDerivAt]
  simp only [frameDeriv, norm_frameCurve, hx, inv_one, one_smul]

/-- A local defining function of a surface, composed with the projection to `ℝ × S³`, is
differentiable at the points of `ℝ × S³` in its domain, and its differential is the differential
along the frame. -/
theorem _root_.SingularInstanton.IsSurfaceFunctionOn.hasFDerivAt {S V : Set (ℝ × ℍ[ℝ])}
    {ξ : ℝ → ℍ[ℝ] → ℂ} (hξ : IsSurfaceFunctionOn S V ξ) {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (hV : (t, x) ∈ V) :
    HasFDerivAt (fun q : ℝ × ℍ[ℝ] => ξ q.1 (‖q.2‖⁻¹ • q.2))
        (fderiv ℝ (fun q : ℝ × ℍ[ℝ] => ξ q.1 (‖q.2‖⁻¹ • q.2)) (t, x)) (t, x) ∧
      ∀ c : Fin 4 → ℝ, fderiv ℝ (fun q : ℝ × ℍ[ℝ] => ξ q.1 (‖q.2‖⁻¹ • q.2)) (t, x)
        (c 0, ∑ k : Fin 3, c k.succ • (x * imUnit k)) = surfaceDeriv ξ (t, x) c := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hcont : ContinuousAt (fun q : ℝ × ℍ[ℝ] => (q.1, ‖q.2‖⁻¹ • q.2)) (t, x) :=
    continuousAt_fst.prodMk ((continuousAt_snd.norm.inv₀ (by simp [hx0])).smul continuousAt_snd)
  have hnhds : {q : ℝ × ℍ[ℝ] | q.2 ≠ 0 ∧ (q.1, ‖q.2‖⁻¹ • q.2) ∈ V} ∈ 𝓝 (t, x) :=
    inter_mem ((isOpen_ne.preimage continuous_snd).mem_nhds hx0)
      (hcont.preimage_mem_nhds (hξ.1.mem_nhds (by simpa [hx] using hV)))
  have hd := ((hξ.2.1.contDiffAt hnhds).differentiableAt (by simp)).hasFDerivAt
  refine ⟨hd, fun c => ?_⟩
  set Z := fderiv ℝ (fun q : ℝ × ℍ[ℝ] => ξ q.1 (‖q.2‖⁻¹ • q.2)) (t, x)
  have ht : deriv (fun s => ξ s x) t = Z (1, 0) := by
    refine HasDerivAt.deriv ?_
    have hl : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : ℍ[ℝ])) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (hd.comp_hasDerivAt t hl).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by simp [hx])
  have hk : ∀ k, frameDeriv k (ξ t) x = Z (0, x * imUnit k) := fun k => by
    refine HasDerivAt.deriv ?_
    have hg : HasDerivAt (fun s : ℝ => (t, x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit k)))
        ((0 : ℝ), x * imUnit k) 0 :=
      (hasDerivAt_const 0 t).prodMk (hasDerivAt_frameCurve x (imUnit k))
    have hd' : HasFDerivAt (fun q : ℝ × ℍ[ℝ] => ξ q.1 (‖q.2‖⁻¹ • q.2)) Z
        (t, x * (Real.cos 0 • (1 : ℍ[ℝ]) + Real.sin 0 • imUnit k)) := by
      rw [frameCurve_zero]; exact hd
    exact (hd'.comp_hasDerivAt 0 hg).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by
        simp only [Function.comp_apply, norm_frameCurve, hx, inv_one, one_smul])
  have hsum : ((c 0, ∑ k : Fin 3, c k.succ • (x * imUnit k)) : ℝ × ℍ[ℝ]) =
      c 0 • ((1 : ℝ), (0 : ℍ[ℝ])) + ∑ k : Fin 3, c k.succ • ((0 : ℝ), x * imUnit k) := by
    ext : 1 <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [hsum, map_add, map_smul, map_sum]
  simp only [map_smul, surfaceDeriv, ht, hk]

/-- At an end of the arc the differential of a defining function of the cylinder over the link
does not kill the velocity of the arc, which is normal to the link there. -/
theorem fderiv_arc_ne_zero {V : Set (ℝ × ℍ[ℝ])} {ξ : ℝ → ℍ[ℝ] → ℂ}
    (hξ : IsSurfaceFunctionOn Γ.linkCylinder V ξ) {s₀ t₀ : ℝ} (hs₀ : s₀ = 0 ∨ s₀ = 1)
    (hV : (t₀, toQuaternion (Γ.arcCoe s₀)) ∈ V) :
    fderiv ℝ (fun q : ℝ × ℍ[ℝ] => ξ q.1 (‖q.2‖⁻¹ • q.2)) (t₀, toQuaternion (Γ.arcCoe s₀))
      (0, toQuaternion (deriv Γ.arcCoe s₀)) ≠ 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨i, θ, hp, hne⟩ := Γ.deriv_arc_ne_smul hs₀
  intro hzero
  have hx := norm_link (Γ := Γ) i θ
  have hL : HasDerivAt (fun u => toQuaternion (Γ.link i u : EuclideanSpace ℝ (Fin 4)))
      (toQuaternion (deriv (fun u => (Γ.link i u : EuclideanSpace ℝ (Fin 4))) θ)) θ :=
    hasDerivAt_toQuaternion ((contMDiff_iff_contDiff.1
      (contMDiff_coe_sphere.comp (Γ.link.contMDiff i))).differentiable (n := ∞) (by simp) θ
      |>.hasDerivAt)
  have ha : HasDerivAt (fun s => toQuaternion (Γ.arcCoe s)) (toQuaternion (deriv Γ.arcCoe s₀))
      s₀ := hasDerivAt_toQuaternion ((Γ.contDiff_arcCoe.differentiable (by simp)) s₀).hasDerivAt
  have hoa := inner_deriv_eq_zero_of_norm_eq_one (fun s => norm_arc (Γ := Γ) s) ha
  have hol := inner_deriv_eq_zero_of_norm_eq_one (fun u => norm_link (Γ := Γ) i u) hL
  rw [hp] at hoa hzero hV
  obtain ⟨ca, hca⟩ := exists_sum_smul_mul_imUnit_eq hx hoa
  obtain ⟨cl, hcl⟩ := exists_sum_smul_mul_imUnit_eq hx hol
  obtain ⟨hd, hZ⟩ := hξ.hasFDerivAt hx hV
  set Z := fderiv ℝ (fun q : ℝ × ℍ[ℝ] => ξ q.1 (‖q.2‖⁻¹ • q.2))
    (t₀, toQuaternion (Γ.link i θ : EuclideanSpace ℝ (Fin 4)))
  -- along the lines of the cylinder and along the link the defining function vanishes
  have hvan : ∀ {γ : ℝ → ℝ × ℍ[ℝ]} {u₀ : ℝ} {v : ℝ × ℍ[ℝ]}, HasDerivAt γ v u₀ →
      γ u₀ = (t₀, toQuaternion (Γ.link i θ)) → (∀ u, γ u ∈ Γ.linkCylinder) → Z v = 0 := by
    intro γ u₀ v hγ h0 hmem
    refine (HasFDerivAt.comp_hasDerivAt u₀ (h0.symm ▸ hd) hγ).unique
      ((hasDerivAt_const u₀ (0 : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (hξ.1.mem_nhds (h0.symm ▸ hV))] with u hu
    obtain ⟨j, φ, hj⟩ := hmem u
    have hn : ‖(γ u).2‖ = 1 := hj ▸ norm_link j φ
    simp only [Function.comp_apply, hn, inv_one, one_smul]
    exact (hξ.2.2.1 _ _ hn hu).2 (hmem u)
  let M : (Fin 4 → ℝ) →ₗ[ℝ] ℂ := Fintype.linearCombination ℝ
    (Fin.cons (Z (1, 0)) fun k => Z (0, toQuaternion (Γ.link i θ) * imUnit k))
  have hM : ∀ c : Fin 4 → ℝ, M c =
      Z (c 0, ∑ k : Fin 3, c k.succ • (toQuaternion (Γ.link i θ) * imUnit k)) := fun c => by
    have hsum : ((c 0, ∑ k : Fin 3, c k.succ • (toQuaternion (Γ.link i θ) * imUnit k)) :
        ℝ × ℍ[ℝ]) = c 0 • ((1 : ℝ), (0 : ℍ[ℝ])) +
          ∑ k : Fin 3, c k.succ • ((0 : ℝ), toQuaternion (Γ.link i θ) * imUnit k) := by
      ext : 1 <;> simp [Prod.fst_sum, Prod.snd_sum]
    rw [hsum, map_add, map_smul, map_sum]
    simp only [M, Fintype.linearCombination_apply, Fin.sum_univ_succ (n := 3), Fin.cons_zero,
      Fin.cons_succ, map_smul]
  have hsurj : LinearMap.range M = ⊤ := LinearMap.range_eq_top.2 fun z => by
    obtain ⟨c, hc⟩ := hξ.2.2.2 _ ⟨⟨i, θ, rfl⟩, hV⟩ z
    exact ⟨c, by rw [hM, hZ, hc]⟩
  have hker : Module.finrank ℝ (LinearMap.ker M) = 2 := by
    have := LinearMap.finrank_range_add_finrank_ker M
    rw [hsurj, finrank_top, Complex.finrank_real_complex, Module.finrank_fin_fun] at this
    omega
  have h0ker : (Fin.cons 1 0 : Fin 4 → ℝ) ∈ LinearMap.ker M := by
    rw [LinearMap.mem_ker, hM]
    simpa using hvan ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ _)) rfl
      fun u => ⟨i, θ, rfl⟩
  have hlker : (Fin.cons 0 cl : Fin 4 → ℝ) ∈ LinearMap.ker M := by
    rw [LinearMap.mem_ker, hM]
    simpa [hcl] using hvan ((hasDerivAt_const θ t₀).prodMk hL) rfl fun u => ⟨i, u, rfl⟩
  have haker : (Fin.cons 0 ca : Fin 4 → ℝ) ∈ LinearMap.ker M := by
    rw [LinearMap.mem_ker, hM]
    simpa [hca] using hzero
  have hcl0 : cl ≠ 0 := by
    intro e'
    rw [e'] at hcl
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hcl
    exact Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
      ((Γ.link.contMDiff i).mdifferentiableAt (by simp)) (Γ.link.mfderiv_ne_zero i θ)
      (Quaternion.linearIsometryEquivTuple.symm.injective
        (hcl.symm.trans (map_zero Quaternion.linearIsometryEquivTuple.symm).symm))
  have hli : LinearIndependent ℝ
      ![(⟨_, h0ker⟩ : LinearMap.ker M), ⟨_, hlker⟩] := by
    rw [LinearIndependent.pair_iff]
    intro r r' e
    have e' : r • (Fin.cons 1 0 : Fin 4 → ℝ) + r' • Fin.cons 0 cl = 0 := congrArg Subtype.val e
    have er : r = 0 := by simpa using congrFun e' 0
    refine ⟨er, (smul_eq_zero.1 (?_ : r' • cl = 0)).resolve_right hcl0⟩
    funext k
    simpa [er] using congrFun e' k.succ
  have hspan := hli.span_eq_top_of_card_eq_finrank (by simp [hker])
  have hmem : (⟨_, haker⟩ : LinearMap.ker M) ∈ Submodule.span ℝ
      (Set.range ![(⟨_, h0ker⟩ : LinearMap.ker M), ⟨_, hlker⟩]) := hspan ▸ trivial
  obtain ⟨f, hf⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 hmem
  have hf' : f 0 • (Fin.cons 1 0 : Fin 4 → ℝ) + f 1 • Fin.cons 0 cl = Fin.cons 0 ca := by
    simpa [Fin.sum_univ_two] using congrArg Subtype.val hf
  refine hne (f 1) (Quaternion.linearIsometryEquivTuple.symm.injective ?_)
  rw [map_smul]
  show toQuaternion _ = f 1 • toQuaternion _
  rw [← hca, ← hcl, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := congrFun hf' k.succ
  simp at this
  rw [← this, mul_smul]

/-- A piece of the cylinder over the arc: for an open interval `J` of parameters, the points
with parameter in `J` and time in `(t₀ - ε, t₀ + ε)` are the part of the cylinder in an open
set. -/
theorem exists_isOpen_arcCylinder_piece {s₀ t₀ ε : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1)
    (hε : 0 < ε) :
    ∃ U : Set (ℝ × ℍ[ℝ]), IsOpen U ∧ (t₀, toQuaternion (Γ.arcCoe s₀)) ∈ U ∧
      ∀ p : ℝ × ℍ[ℝ], p ∈ Γ.arcCylinder ∩ U ↔ |p.1 - t₀| < ε ∧
        ∃ s ∈ Set.Icc (0 : ℝ) 1, |s - s₀| < ε ∧ p.2 = toQuaternion (Γ.arcCoe s) := by
  have hinj : ∀ {s s' : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → s' ∈ Set.Icc (0 : ℝ) 1 →
      toQuaternion (Γ.arcCoe s) = toQuaternion (Γ.arcCoe s') → s = s' := fun hs hs' e =>
    Γ.injOn_arcCoe hs hs' (Quaternion.linearIsometryEquivTuple.symm.injective e)
  have hC : IsClosed ((fun s => toQuaternion (Γ.arcCoe s)) '' (Set.Icc 0 1 \ ball s₀ ε)) :=
    ((isCompact_Icc.diff isOpen_ball).image
      (continuous_toQuaternion.comp Γ.contDiff_arcCoe.continuous)).isClosed
  refine ⟨ball t₀ ε ×ˢ ((fun s => toQuaternion (Γ.arcCoe s)) '' (Set.Icc 0 1 \ ball s₀ ε))ᶜ,
    isOpen_ball.prod hC.isOpen_compl, ⟨mem_ball_self hε, ?_⟩, fun p => ?_⟩
  · rintro ⟨s, ⟨hs, hs'⟩, e⟩
    exact hs' (hinj hs hs₀ e ▸ mem_ball_self hε)
  · constructor
    · rintro ⟨⟨s, hs, e⟩, h1, h2⟩
      refine ⟨by simpa [Real.dist_eq] using h1, s, hs, ?_, e⟩
      by_contra hns
      exact h2 ⟨s, ⟨hs, by simpa [Real.dist_eq] using hns⟩, e.symm⟩
    · rintro ⟨h1, s, hs, h2, e⟩
      refine ⟨⟨s, hs, e⟩, by simpa [Real.dist_eq] using h1, ?_⟩
      rintro ⟨s', ⟨hs', hs''⟩, e'⟩
      rw [hinj hs' hs (e'.trans e)] at hs''
      exact hs'' (by simpa [Real.dist_eq] using h2)

/-- The patch `(a, b) ↦ (t₀ + b, arc (s₀ + σ a))` of the cylinder over the arc. -/
theorem hasFDerivAt_arcPatch (t₀ s₀ σ : ℝ) :
    HasFDerivAt (fun v : ℝ × ℝ => (t₀ + v.2, toQuaternion (Γ.arcCoe (s₀ + σ * v.1))))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((σ • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (toQuaternion (deriv Γ.arcCoe s₀))))
      0 := by
  have h1 : HasFDerivAt (fun v : ℝ × ℝ => t₀ + v.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
    (hasFDerivAt_snd (p := (0 : ℝ × ℝ))).const_add t₀
  have h2 : HasFDerivAt (fun v : ℝ × ℝ => s₀ + σ * v.1) (σ • ContinuousLinearMap.fst ℝ ℝ ℝ) 0 :=
    ((hasFDerivAt_fst (p := (0 : ℝ × ℝ))).const_mul σ).const_add s₀
  have hd : HasDerivAt (fun s => toQuaternion (Γ.arcCoe s)) (toQuaternion (deriv Γ.arcCoe s₀))
      (s₀ + σ * (0 : ℝ × ℝ).1) := by
    simpa using
      hasDerivAt_toQuaternion ((Γ.contDiff_arcCoe.differentiable (by simp)) s₀).hasDerivAt
  have h3 : HasFDerivAt (fun v : ℝ × ℝ => toQuaternion (Γ.arcCoe (s₀ + σ * v.1))) _ 0 :=
    HasFDerivAt.comp (g := fun s => toQuaternion (Γ.arcCoe s)) (0 : ℝ × ℝ) hd.hasFDerivAt h2
  refine h1.prodMk (h3.congr_fderiv ?_)
  refine ContinuousLinearMap.ext fun v => ?_
  simp [smul_smul]

/-- The derivative of a patch of the cylinder over the arc is injective. -/
theorem injective_fderiv_arcPatch {s₀ σ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) (hσ : σ ≠ 0)
    (t₀ : ℝ) : Function.Injective
      (fderiv ℝ (fun v : ℝ × ℝ => (t₀ + v.2, toQuaternion (Γ.arcCoe (s₀ + σ * v.1)))) 0) := by
  rw [(hasFDerivAt_arcPatch t₀ s₀ σ).fderiv]
  intro v v' h
  have h1 : v.2 = v'.2 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.coe_fst', smul_eq_mul] at h2
  have hne : toQuaternion (deriv Γ.arcCoe s₀) ≠ 0 := fun e =>
    Γ.deriv_arcCoe_ne_zero hs₀ (Quaternion.linearIsometryEquivTuple.symm.injective
      (e.trans (map_zero Quaternion.linearIsometryEquivTuple.symm).symm))
  exact Prod.ext (mul_left_cancel₀ hσ (smul_left_injective ℝ hne h2)) h1

/-- Near each of its parameters the arc has no double points, as its velocity does not
vanish. -/
theorem exists_injOn_arcCoe {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ δ > 0, Set.InjOn Γ.arcCoe (ball s₀ δ) := by
  set v := deriv Γ.arcCoe s₀
  set g : ℝ → ℝ := fun s => ⟪v, Γ.arcCoe s⟫
  have hg : ∀ s, deriv g s = ⟪v, deriv Γ.arcCoe s⟫ := fun s => by
    have h := (hasDerivAt_const s v).inner ℝ
      ((Γ.contDiff_arcCoe.differentiable (by simp)) s).hasDerivAt
    simpa using h.deriv
  have hpos : 0 < ⟪v, v⟫ := real_inner_self_pos.2 (Γ.deriv_arcCoe_ne_zero hs₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (((continuous_const.inner (Γ.contDiff_arcCoe.continuous_deriv (by simp))).continuousAt
      (x := s₀)).preimage_mem_nhds (Ioi_mem_nhds hpos))
  refine ⟨δ, hδ, fun a ha b hb e => ?_⟩
  rw [Real.ball_eq_Ioo] at ha hb hball
  have hmono : StrictMonoOn g (Set.Ioo (s₀ - δ) (s₀ + δ)) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (continuous_const.inner Γ.contDiff_arcCoe.continuous).continuousOn fun x hx => by
        rw [interior_Ioo] at hx
        rw [hg]
        exact hball hx
  exact hmono.injOn ha hb (by simp only [g, e])

/-- The cylinder over the arc is a sheet for every surface that is the cylinder over the link near
it. -/
theorem isSheet_arcCylinder_of_eventually {S : Set (ℝ × ℍ[ℝ])}
    (hS : ∀ p ∈ Γ.arcCylinder, ∀ᶠ q in 𝓝 p, q ∈ S ↔ q ∈ Γ.linkCylinder) :
    IsSheet S Γ.arcCylinder := by
  refine ⟨isClosed_arcCylinder, fun p ⟨s, _, hp⟩ => hp ▸ norm_arc s, ?_⟩
  rintro ⟨t₀, x⟩ ⟨s₀, hs₀, rfl⟩
  obtain ⟨O, hOS, hO, hpO⟩ := _root_.eventually_nhds_iff.1
    (hS (t₀, toQuaternion (Γ.arcCoe s₀)) ⟨s₀, hs₀, rfl⟩)
  have hinj : ∀ {s s' : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → s' ∈ Set.Icc (0 : ℝ) 1 →
      toQuaternion (Γ.arcCoe s) = toQuaternion (Γ.arcCoe s') → s = s' := fun hs hs' e =>
    Γ.injOn_arcCoe hs hs' (Quaternion.linearIsometryEquivTuple.symm.injective e)
  have hball : ∀ (v : ℝ × ℝ) (ε : ℝ), v ∈ ball 0 ε ↔ |v.1| < ε ∧ |v.2| < ε := fun v ε => by
    simp [Prod.norm_def, Real.norm_eq_abs]
  have hclosed {v : ℝ × ℝ} {ε : ℝ} (hv : v ∈ closedBall 0 ε) : |v.1| ≤ ε :=
    (norm_fst_le v).trans (mem_closedBall_zero_iff.1 hv)
  have hnot : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t,
      (t, toQuaternion (Γ.arcCoe s)) ∉ Γ.linkCylinder := fun s hs t ⟨i, θ, e⟩ =>
    Γ.arcCoe_ne_link hs i θ (Quaternion.linearIsometryEquivTuple.symm.injective e)
  have hsmooth : ∀ σ : ℝ, ContDiff ℝ ∞
      fun v : ℝ × ℝ => (t₀ + v.2, toQuaternion (Γ.arcCoe (s₀ + σ * v.1))) := fun σ =>
    (contDiff_const.add contDiff_snd).prodMk (contDiff_toQuaternion.comp
      (Γ.contDiff_arcCoe.comp (contDiff_const.add (contDiff_const.mul contDiff_fst))))
  by_cases hend : s₀ = 0 ∨ s₀ = 1
  · -- the sign with which the parameter enters the arc
    obtain ⟨σ, hσ, hσI⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ a : ℝ, |a| < 1 → (s₀ + σ * a ∈ Set.Icc (0 : ℝ) 1 ↔ 0 ≤ a) := by
      rcases hend with rfl | rfl
      · refine ⟨1, Or.inl rfl, fun a ha => ?_⟩
        simp only [one_mul, zero_add, Set.mem_Icc]
        exact ⟨fun h => h.1, fun h => ⟨h, (abs_lt.1 ha).2.le⟩⟩
      · refine ⟨-1, Or.inr rfl, fun a ha => ?_⟩
        simp only [Set.mem_Icc]
        exact ⟨fun h => by linarith, fun h => ⟨by linarith [(abs_lt.1 ha).2], by linarith⟩⟩
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have habs : ∀ a : ℝ, |σ * a| = |a| := fun a => by rcases hσ with rfl | rfl <;> simp
    obtain ⟨δ, hδ0, hδ⟩ := Γ.exists_injOn_arcCoe hs₀
    obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.mem_nhds_iff.1 ((hsmooth σ).continuous.continuousAt
      (x := 0) |>.preimage_mem_nhds (hO.mem_nhds (by simpa using hpO)))
    obtain ⟨ε, hε, hεh, hεδ, hεO⟩ : ∃ ε, 0 < ε ∧ ε ≤ 1 / 2 ∧ ε < δ ∧ ε ≤ ε₀ :=
      ⟨min (min (1 / 2) ε₀) (δ / 2), by positivity, (min_le_left _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans_lt (half_lt_self hδ0), (min_le_left _ _).trans (min_le_right _ _)⟩
    obtain ⟨U, hU, hpU, hiff⟩ := Γ.exists_isOpen_arcCylinder_piece (t₀ := t₀) hs₀ hε
    refine ⟨fun v => (t₀ + v.2, toQuaternion (Γ.arcCoe (s₀ + σ * v.1))), U, ε, hε,
      hU, hpU, hsmooth σ, by simp, injective_fderiv_arcPatch hs₀ (by rintro rfl; simp at hσσ) t₀,
      ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
    · intro v hv v' hv' e
      simp only [Prod.mk.injEq, add_right_inj] at e
      have hm : ∀ u ∈ closedBall (0 : ℝ × ℝ) ε, s₀ + σ * u.1 ∈ ball s₀ δ := fun u hu => by
        rw [mem_ball, Real.dist_eq, add_sub_cancel_left, habs]
        exact (hclosed hu).trans_lt hεδ
      have e2 := hδ (hm v hv) (hm v' hv')
        (Quaternion.linearIsometryEquivTuple.symm.injective e.2)
      exact Prod.ext (mul_left_cancel₀ (by rintro rfl; simp at hσσ) (add_left_cancel e2)) e.1
    · ext q
      rw [hiff q]
      constructor
      · rintro ⟨h1, s, hs, h2, e⟩
        have hsa : s₀ + σ * (σ * (s - s₀)) = s := by rw [← mul_assoc, hσσ]; ring
        refine ⟨⟨(σ * (s - s₀), q.1 - t₀), ⟨(hball _ _).2 ⟨by rwa [habs], h1⟩, ?_⟩, ?_⟩, ?_⟩
        · exact (hσI _ (by rw [habs]; linarith)).1 (hsa.symm ▸ hs)
        · simp only [hsa, ← e, add_sub_cancel]
        · exact ((hiff q).2 ⟨h1, s, hs, h2, e⟩).2
      · rintro ⟨⟨v, ⟨hv, hv0⟩, rfl⟩, -⟩
        obtain ⟨h1, h2⟩ := (hball v _).1 hv
        exact ⟨by simpa using h2, _, (hσI v.1 (by linarith)).2 hv0,
          by rw [add_sub_cancel_left, habs]; exact h1, rfl⟩
    · rintro v ⟨hv, hv0 : 0 ≤ v.1⟩
      obtain ⟨h1, -⟩ := (hball v _).1 hv
      refine (hOS _ (hball₀ (ball_subset_ball hεO hv))).trans ⟨fun hm => ?_, fun h0 => ?_⟩
      · by_contra hne
        have hpos : 0 < v.1 := lt_of_le_of_ne hv0 (Ne.symm hne)
        refine hnot (s₀ + σ * v.1) ?_ _ hm
        rw [abs_lt] at h1
        rcases hend with rfl | rfl <;> rcases hσ with rfl | rfl <;>
          have := (hσI (1 / 4) (by norm_num)).2 (by norm_num) <;>
          simp only [Set.mem_Icc] at this <;> constructor <;> linarith [this.1, this.2]
      · obtain ⟨i, θ, hp, -⟩ := Γ.deriv_arc_ne_smul hend
        exact ⟨i, θ, by simp [h0, hp]⟩
    · intro V ξ hV hξ
      have hP := hasFDerivAt_arcPatch (Γ := Γ) t₀ s₀ σ
      have hd : HasFDerivAt (fun q : ℝ × ℍ[ℝ] => ξ q.1 (‖q.2‖⁻¹ • q.2))
          (fderiv ℝ (fun q : ℝ × ℍ[ℝ] => ξ q.1 (‖q.2‖⁻¹ • q.2))
            (t₀, toQuaternion (Γ.arcCoe s₀)))
          (t₀ + (0 : ℝ × ℝ).2, toQuaternion (Γ.arcCoe (s₀ + σ * (0 : ℝ × ℝ).1))) := by
        simpa using (hξ.hasFDerivAt (norm_arc s₀) hV).1
      have hc : HasFDerivAt
          (fun v : ℝ × ℝ => ξ (t₀ + v.2) (‖toQuaternion (Γ.arcCoe (s₀ + σ * v.1))‖⁻¹ •
            toQuaternion (Γ.arcCoe (s₀ + σ * v.1))))
          ((fderiv ℝ (fun q : ℝ × ℍ[ℝ] => ξ q.1 (‖q.2‖⁻¹ • q.2))
            (t₀, toQuaternion (Γ.arcCoe s₀))).comp
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
              ((σ • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
                (toQuaternion (deriv Γ.arcCoe s₀))))) 0 :=
        HasFDerivAt.comp (g := fun q : ℝ × ℍ[ℝ] => ξ q.1 (‖q.2‖⁻¹ • q.2)) (0 : ℝ × ℝ) hd hP
      rw [hc.fderiv]
      have hv : ((0 : ℝ), σ • toQuaternion (deriv Γ.arcCoe s₀)) =
          σ • ((0 : ℝ), toQuaternion (deriv Γ.arcCoe s₀)) := by simp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, hv, map_smul]
      have hξ' : IsSurfaceFunctionOn Γ.linkCylinder (V ∩ O) ξ :=
        ⟨hξ.1.inter hO, hξ.2.1.mono fun q hq => ⟨hq.1, hq.2.1⟩,
          fun t x hx h => (hξ.2.2.1 t x hx h.1).trans (hOS _ h.2),
          fun q hq => hξ.2.2.2 q ⟨(hOS q hq.2.2).2 hq.1, hq.2.1⟩⟩
      exact smul_ne_zero (by rintro rfl; simp at hσσ) (fderiv_arc_ne_zero hξ' hend ⟨hV, hpO⟩)
  · have hs : s₀ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hs₀.1 fun e => hend (Or.inl e.symm),
        lt_of_le_of_ne hs₀.2 fun e => hend (Or.inr e)⟩
    set ε := min s₀ (1 - s₀) with hεdef
    have hε : 0 < ε := lt_min hs.1 (by linarith [hs.2])
    have hI : ∀ a : ℝ, |a| ≤ ε → s₀ + 1 * a ∈ Set.Icc (0 : ℝ) 1 := fun a ha => by
      rw [abs_le] at ha
      constructor <;> linarith [min_le_left s₀ (1 - s₀), min_le_right s₀ (1 - s₀)]
    obtain ⟨U, hU, hpU, hiff⟩ := Γ.exists_isOpen_arcCylinder_piece (t₀ := t₀) hs₀ hε
    refine ⟨fun v => (t₀ + v.2, toQuaternion (Γ.arcCoe (s₀ + 1 * v.1))), U, ε, hε, hU, hpU,
      hsmooth 1, by simp, injective_fderiv_arcPatch hs₀ one_ne_zero t₀, ?_,
      Or.inl ⟨?_, fun hm => absurd ((hOS _ hpO).1 hm) (hnot s₀ hs t₀)⟩⟩
    · intro v hv v' hv' e
      simp only [Prod.mk.injEq, add_right_inj] at e
      have e2 := hinj (hI v.1 (hclosed hv)) (hI v'.1 (hclosed hv')) e.2
      exact Prod.ext (by linarith) e.1
    · ext q
      rw [hiff q]
      constructor
      · rintro ⟨h1, s, hs, h2, e⟩
        exact ⟨⟨(s - s₀, q.1 - t₀), (hball _ _).2 ⟨h2, h1⟩, by simp [← e]⟩,
          ((hiff q).2 ⟨h1, s, hs, h2, e⟩).2⟩
      · rintro ⟨⟨v, hv, rfl⟩, -⟩
        obtain ⟨h1, h2⟩ := (hball v _).1 hv
        exact ⟨by simpa using h2, _, hI v.1 h1.le, by simpa using h1, rfl⟩

/-- The cylinder over the arc is a sheet for the cylinder over the link. -/
theorem isSheet_arcCylinder : IsSheet Γ.linkCylinder Γ.arcCylinder :=
  isSheet_arcCylinder_of_eventually fun _ _ => .of_forall fun _ => Iff.rfl

/-- The product of the line with an orbifold metric of the link is an orbifold metric along the
cylinder over the link. -/
theorem _root_.SingularInstanton.IsOrbifoldMetric.cylinder {G : Gram} (h : IsOrbifoldMetric Γ G) :
    IsOrbifoldMetricAlong Γ.linkCylinder fun _ x => productGram (G x) := by
  obtain ⟨ζ, hζ, hsym, Q, hQ, hhom, hgram, hpos⟩ := h
  refine ⟨fun t x hx hmem => ?_, fun t₀ x₀ _ => ⟨Set.univ, fun _ => ζ,
    fun p => p.2.1 ^ 2 + Q ((p.1.2.1, p.1.2.2), (p.2.2.1, p.2.2.2)), trivial,
    isSurfaceFunctionOn_linkCylinder hζ, ?_, ?_, ?_, ?_⟩⟩
  · have hz : ζ x ≠ 0 := fun e => hmem ((hζ.2.1 x hx).1 e)
    show (productGram (G x)).transpose = productGram (G x)
    ext μ ν
    refine Fin.cases (Fin.cases rfl (fun k => ?_) ν) (fun k => Fin.cases ?_ (fun l => ?_) ν) μ
    · simp [productGram]
    · simp [productGram]
    · simpa [productGram] using (hsym x hx hz).apply k l
  · exact ((contDiff_fst.comp contDiff_snd).pow 2).add (hQ.comp
      (((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk
        (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))))
  · intro p ξ r
    show (r • ξ).1 ^ 2 + Q ((p.2.1, p.2.2), r • (ξ.2.1, ξ.2.2)) = _
    rw [hhom, Prod.smul_fst, smul_eq_mul]
    ring
  · rintro t x w ⟨hx, -, hw⟩ hw0 c
    have hsd : surfaceDeriv (fun _ : ℝ => ζ) (t, x) c = ∑ a, c a.succ • frameDeriv a ζ x := by
      simp [surfaceDeriv]
    have h3 := hgram x w hx hw hw0 fun a => c a.succ
    show _ = c 0 ^ 2 + Q ((x, w), (∑ k : Fin 3, c k.succ • (x * imUnit k),
      surfaceDeriv (fun _ : ℝ => ζ) (t, x) c / (2 * w)))
    rw [hsd, ← h3]
    simp [Fin.sum_univ_succ (n := 3), productGram, sq]
  · rintro t x w ⟨hx, -, hw⟩ c z hz hne
    have hsd : surfaceDeriv (fun _ : ℝ => ζ) (t, x) c = ∑ a, c a.succ • frameDeriv a ζ x := by
      simp [surfaceDeriv]
    show 0 < c 0 ^ 2 + Q ((x, w), (∑ k : Fin 3, c k.succ • (x * imUnit k), z))
    by_cases hc : (fun a => c a.succ) ≠ (0 : Fin 3 → ℝ) ∨ z ≠ 0
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (hpos x w hx hw (fun a => c a.succ) z (hsd ▸ hz) hc)
    · rw [not_or, not_not, not_not] at hc
      have hc0 : c 0 ≠ 0 := fun e0 => by
        rcases hne with h1 | h1
        · exact h1 (funext fun μ => Fin.cases e0 (fun a => congrFun hc.1 a) μ)
        · exact h1 hc.2
      have hQ0 : Q ((x, w), (∑ k : Fin 3, c k.succ • (x * imUnit k), z)) = 0 := by
        have hzero : Q ((x, w), (0 : ℍ[ℝ] × ℂ)) = 0 := by simpa using hhom (x, w) 0 0
        have he : (∑ k : Fin 3, c k.succ • (x * imUnit k)) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [show c k.succ = 0 from congrFun hc.1 k, zero_smul]
        rw [he, hc.2]
        exact hzero
      rw [hQ0, add_zero]
      positivity

/-- The holonomy of a translation invariant connection without `dt` part around a curve in the
cylinder is the holonomy of the connection on the sphere around the projected curve. -/
theorem _root_.SingularInstanton.holonomyCylinder_const (M : Form) (γ : ℝ → ℝ × ℍ[ℝ]) :
    holonomyCylinder (fun _ => ((0 : ℍ[ℝ] → ℍ[ℝ]), M)) γ =
      holonomyAround M fun τ => (γ τ).2 := by
  have h : ∀ τ, alongCurveCylinder (fun _ => ((0 : ℍ[ℝ] → ℍ[ℝ]), M)) γ τ =
      alongCurve M (fun s => (γ s).2) τ := fun τ => by
    simp [alongCurveCylinder]
  have hT : ∀ u, IsTransportCylinder (fun _ => ((0 : ℍ[ℝ] → ℍ[ℝ]), M)) γ (2 * Real.pi) u ↔
      IsTransport M (fun τ => (γ τ).2) (2 * Real.pi) u := fun u => by
    simp only [IsTransportCylinder, IsTransport, h]
  have hU : (∃! w, ∃ u, IsTransportCylinder (fun _ => ((0 : ℍ[ℝ] → ℍ[ℝ]), M)) γ (2 * Real.pi) u ∧
      u (2 * Real.pi) = w) ↔ ∃! w, ∃ u, IsTransport M (fun τ => (γ τ).2) (2 * Real.pi) u ∧
      u (2 * Real.pi) = w :=
    existsUnique_congr fun w => exists_congr fun u => and_congr_left' (hT u)
  simp only [holonomyCylinder, holonomyAround, transport]
  split_ifs with h1 h2 h2
  · obtain ⟨u, hu, e⟩ := h1.choose_spec.1
    exact h2.unique ⟨u, (hT u).1 hu, e⟩ h2.choose_spec.1
  · exact absurd (hU.1 h1) h2
  · exact absurd (hU.2 h2) h1
  · rfl

/-- A disc transverse to the cylinder over the link at its centre projects to a disc transverse
to the link. -/
theorem linearIndependent_disc_link {ζ : ℍ[ℝ] → ℂ} (hζ : IsDefiningFunction Γ ζ)
    {δ : EuclideanSpace ℝ (Fin 2) → ℝ × ℍ[ℝ]} (hδ : ContDiff ℝ ∞ δ) {r : ℝ} (hr : r ≠ 0)
    {i : Fin n} {θ : ℝ} (hθ : (δ 0).2 = toQuaternion (Γ.link i θ))
    (htr : ∀ V ξ, δ 0 ∈ V → IsSurfaceFunctionOn Γ.linkCylinder V ξ → Function.Surjective
      (fderiv ℝ (fun y => ξ (δ y).1 (‖(δ y).2‖⁻¹ • (δ y).2)) 0)) :
    LinearIndependent ℝ ![fderiv ℝ (fun y => (δ (r • y)).2) 0 (EuclideanSpace.single 0 1),
      fderiv ℝ (fun y => (δ (r • y)).2) 0 (EuclideanSpace.single 1 1),
      toQuaternion (deriv (fun u => (Γ.link i u : EuclideanSpace ℝ (Fin 4))) θ)] := by
  have hd2 : HasFDerivAt (fun y => (δ y).2) (fderiv ℝ (fun y => (δ y).2) 0) 0 :=
    ((contDiff_snd.comp hδ).differentiable (by simp) 0).hasFDerivAt
  have hr' : fderiv ℝ (fun y => (δ (r • y)).2) 0 = r • fderiv ℝ (fun y => (δ y).2) 0 := by
    have h1 : HasFDerivAt (fun y => (δ y).2) (fderiv ℝ (fun y => (δ y).2) 0)
        (r • (0 : EuclideanSpace ℝ (Fin 2))) := by rwa [smul_zero]
    refine ((HasFDerivAt.comp (g := fun y => (δ y).2) (0 : EuclideanSpace ℝ (Fin 2)) h1
      ((hasFDerivAt_id 0).const_smul r)).congr_fderiv ?_).fderiv
    simp
  have hx : ‖(δ 0).2‖ = 1 := hθ ▸ norm_link i θ
  set Z := fderiv ℝ (fun y => ζ (‖y‖⁻¹ • y)) (δ 0).2 with hZdef
  have hL : fderiv ℝ (fun y => ζ (‖(δ y).2‖⁻¹ • (δ y).2)) 0 =
      Z.comp (fderiv ℝ (fun y => (δ y).2) 0) :=
    (HasFDerivAt.comp (g := fun y => ζ (‖y‖⁻¹ • y)) (0 : EuclideanSpace ℝ (Fin 2))
      (differentiableAt_of_isDefiningFunction hζ hx).hasFDerivAt hd2).fderiv
  have hsurj := htr Set.univ (fun _ => ζ) trivial (isSurfaceFunctionOn_linkCylinder hζ)
  rw [hL] at hsurj
  have hinj : Function.Injective (Z.comp (fderiv ℝ (fun y => (δ y).2) 0)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (Z.comp (fderiv ℝ (fun y => (δ y).2) 0)).toLinearMap)
      (by simp [Complex.finrank_real_complex])).2 hsurj
  have hZ0 : Z (toQuaternion (deriv (fun u => (Γ.link i u : EuclideanSpace ℝ (Fin 4))) θ)) = 0 := by
    rw [hZdef, hθ]
    exact fderiv_link_eq_zero hζ i θ
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hr', smul_apply,
    ← map_smul, ← map_add] at hg
  have h01 : g 0 • (r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      g 1 • (r • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 := hinj (by
    have := congrArg Z hg
    simpa [map_add, map_smul, hZ0, smul_smul, mul_comm] using this)
  have e0 := congrArg (fun v => v 0) h01
  have e1 := congrArg (fun v => v 1) h01
  simp [hr] at e0 e1
  have hK : toQuaternion (deriv (fun u => (Γ.link i u : EuclideanSpace ℝ (Fin 4))) θ) ≠ 0 := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    exact fun e => Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
      ((Γ.link.contMDiff i).mdifferentiableAt (by simp)) (Γ.link.mfderiv_ne_zero i θ)
      (Quaternion.linearIsometryEquivTuple.symm.injective
        (e.trans (map_zero Quaternion.linearIsometryEquivTuple.symm).symm))
  have e2 : g 2 = 0 := by
    simpa [e0, e1, hK] using hg
  intro k
  fin_cases k <;> simp [e0, e1, e2]

/-- A disc transverse to the cylinder over the arc at its centre projects to a disc transverse to
the arc. -/
theorem linearIndependent_disc_arc {δ : EuclideanSpace ℝ (Fin 2) → ℝ × ℍ[ℝ]}
    (hδ : ContDiff ℝ ∞ δ) {r : ℝ} (hr : r ≠ 0) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hsx : (δ 0).2 = toQuaternion (Γ.arcCoe s))
    (htr : ∀ φ : ℝ × ℝ → ℝ × ℍ[ℝ], ContDiff ℝ ∞ φ → φ 0 = δ 0 →
      (∀ᶠ v in 𝓝 0, φ v ∈ Γ.arcCylinder) → Function.Injective (fderiv ℝ φ 0) →
      Function.Injective fun q : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) =>
        fderiv ℝ δ 0 q.1 + fderiv ℝ φ 0 q.2) :
    LinearIndependent ℝ ![fderiv ℝ (fun y => (δ (r • y)).2) 0 (EuclideanSpace.single 0 1),
      fderiv ℝ (fun y => (δ (r • y)).2) 0 (EuclideanSpace.single 1 1),
      toQuaternion (deriv Γ.arcCoe s)] := by
  have hd : HasFDerivAt δ (fderiv ℝ δ 0) 0 := (hδ.differentiable (by simp) 0).hasFDerivAt
  have hr' : fderiv ℝ (fun y => (δ (r • y)).2) 0 =
      r • (ContinuousLinearMap.snd ℝ ℝ ℍ[ℝ]).comp (fderiv ℝ δ 0) := by
    have h1 : HasFDerivAt (fun y => (δ y).2)
        ((ContinuousLinearMap.snd ℝ ℝ ℍ[ℝ]).comp (fderiv ℝ δ 0))
        (r • (0 : EuclideanSpace ℝ (Fin 2))) := by
      rw [smul_zero]
      exact hasFDerivAt_snd.comp (0 : EuclideanSpace ℝ (Fin 2)) hd
    refine ((HasFDerivAt.comp (g := fun y => (δ y).2) (0 : EuclideanSpace ℝ (Fin 2)) h1
      ((hasFDerivAt_id 0).const_smul r)).congr_fderiv ?_).fderiv
    simp
  have hsI : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hs
  have hinj := htr (fun v => ((δ 0).1 + v.2, toQuaternion (Γ.arcCoe (s + 1 * v.1))))
    ((contDiff_const.add contDiff_snd).prodMk (contDiff_toQuaternion.comp
      (Γ.contDiff_arcCoe.comp (contDiff_const.add (contDiff_const.mul contDiff_fst)))))
    (by ext : 1 <;> simp [hsx]) ?_ (injective_fderiv_arcPatch hsI one_ne_zero _)
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hr', smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at hg
    set q : EuclideanSpace ℝ (Fin 2) := (g 0 * r) • EuclideanSpace.single 0 1 +
      (g 1 * r) • EuclideanSpace.single 1 1 with hq
    have hq2 : (fderiv ℝ δ 0 q).2 + g 2 • toQuaternion (deriv Γ.arcCoe s) = 0 := by
      rw [← hg, hq, map_add, map_smul, map_smul]
      simp [smul_smul]
    have h0 := @hinj (q, (g 2, -(fderiv ℝ δ 0 q).1)) (0, 0) (by
      simp only [map_zero, add_zero, (hasFDerivAt_arcPatch (δ 0).1 s 1).fderiv,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', one_smul]
      ext : 1
      · simp
      · simpa using hq2)
    simp only [Prod.mk.injEq, Prod.mk_eq_zero] at h0
    obtain ⟨hq0, h2, -⟩ := h0
    have e0 := congrArg (fun v => v 0) hq0
    have e1 := congrArg (fun v => v 1) hq0
    simp [hq, hr] at e0 e1
    intro k
    fin_cases k <;> simp [e0, e1, h2]
  · have hc : Continuous fun v : ℝ × ℝ => s + 1 * v.1 := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (IsOpen.mem_nhds isOpen_Ioo (by simpa using hs))] with v hv
    exact ⟨_, Set.Ioo_subset_Icc_self hv, rfl⟩

/-- A model connection of a link with an arc, constant in the time, is a model connection along
the two cylinders. -/
theorem _root_.SingularInstanton.IsSingularModel.cylinder {M : Form} (h : IsSingularModel Γ M)
    {ζ : ℍ[ℝ] → ℂ} (hζ : IsDefiningFunction Γ ζ) :
    IsSingularModelAlong Γ.linkCylinder Γ.arcCylinder
      fun _ => ((0 : ℍ[ℝ] → ℍ[ℝ]), M) := by
  obtain ⟨hsm, hre, ε, hε, hflat, hhol⟩ := h
  refine ⟨⟨?_, fun a => ?_, fun t x => ?_⟩, fun p hp => ?_, fun δ hδ hd => ⟨?_, ?_⟩⟩
  · refine (contDiffOn_const (c := (0 : ℍ[ℝ]))).congr fun q _ => ?_
    simp [restrict]
  · simp only [sliceComplement_cylinder]
    refine (ContDiffOn.comp (hsm a) contDiff_snd.contDiffOn fun q hq => hq).congr fun q hq => ?_
    have hq' : ‖q.2‖⁻¹ • q.2 ∈ Γ.complement := hq
    simp [restrict, hq']
  · simp only [sliceComplement_cylinder]
    refine ⟨by simp [restrict], fun hx => by simp [restrict], fun a => ⟨?_, fun hx => ?_⟩⟩
    · by_cases hx : x ∈ Γ.complement
      · simpa [restrict, hx] using hre a x hx
      · simp [restrict, hx]
    · simp [restrict, hx]
  · have hb : ∀ (t : ℝ) (x : ℍ[ℝ]), x ∈ Γ.complement → x ∈ thickening ε Γ.singularSet → ∀ k,
        curvatureElectric (fun _ => ((0 : ℍ[ℝ] → ℍ[ℝ]), M)) t k x = 0 ∧
          curvatureForm M k x = 0 := fun t x hx hx' k =>
      ⟨by simp [curvatureElectric, covDeriv, frameDeriv, Ring.lie_def], hflat k x ⟨hx, hx'⟩⟩
    refine ⟨Prod.snd ⁻¹' thickening ε Γ.singularSet, fun _ _ => imUnit 0, 0, 0,
      isOpen_thickening.preimage continuous_snd, self_subset_thickening hε _ hp,
      contDiffOn_const, fun k => ⟨contDiffOn_const, contDiffOn_const⟩, fun t x hx hU => ?_⟩
    rw [sliceComplement_cylinder] at hx
    exact ⟨re_imUnit 0, norm_imUnit 0,
      fun k => by simpa using hb t x hx hU k, fun ⟨k, hk⟩ => by simp at hk⟩
  all_goals
    have hd1 : ContDiff ℝ ∞ fun y => (δ y).2 := contDiff_snd.comp hδ
    obtain ⟨ρ, hρ, hρsub⟩ : ∃ ρ > 0, ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ < ρ → (δ y).2 ∈
        thickening ε Γ.singularSet ∨ δ 0 ∉ Γ.linkCylinder ∪ Γ.arcCylinder := by
      by_cases h0 : δ 0 ∈ Γ.linkCylinder ∪ Γ.arcCylinder
      · obtain ⟨ρ, hρ, hs⟩ := Metric.mem_nhds_iff.1 (hd1.continuous.continuousAt.preimage_mem_nhds
          (isOpen_thickening.mem_nhds (self_subset_thickening hε _ ((Γ.mem_cylinders_iff _).1 h0))))
        exact ⟨ρ, hρ, fun y hy => Or.inl (hs (mem_ball_zero_iff.2 hy))⟩
      · exact ⟨1, one_pos, fun _ _ => Or.inr h0⟩
  · intro h0 htr
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hρ)] with r ⟨hr0, hr1⟩
    rw [holonomyCylinder_const]
    have hpoint : δ (r • (0 : EuclideanSpace ℝ (Fin 2))) = δ 0 := by rw [smul_zero]
    have hmain := hhol (fun y => (δ (r • y)).2) (hd1.comp (contDiff_id.const_smul r))
      (fun y hy => by
        rw [mem_closedBall_zero_iff] at hy
        have hn : ‖r • y‖ ≤ r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
          exact mul_le_of_le_one_right hr0.le hy
        obtain ⟨h1, h2⟩ := hd (r • y) (hn.trans (hr1.trans_le (min_le_left _ _)).le)
        refine ⟨h1, (hρsub _ (hn.trans_lt (hr1.trans_le (min_le_right _ _)))).resolve_right
          (fun hh => hh (Or.inl h0)), fun hy0 hm => h2 (smul_ne_zero hr0.ne' hy0) hm⟩)
    obtain ⟨i, θ, hθ⟩ := h0
    refine hmain.1 i θ (by simp [hθ]) ?_
    exact linearIndependent_disc_link hζ hδ hr0.ne' hθ htr
  · intro h0 hnot htr
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hρ)] with r ⟨hr0, hr1⟩
    rw [holonomyCylinder_const]
    have hmain := hhol (fun y => (δ (r • y)).2) (hd1.comp (contDiff_id.const_smul r))
      (fun y hy => by
        rw [mem_closedBall_zero_iff] at hy
        have hn : ‖r • y‖ ≤ r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
          exact mul_le_of_le_one_right hr0.le hy
        obtain ⟨h1, h2⟩ := hd (r • y) (hn.trans (hr1.trans_le (min_le_left _ _)).le)
        refine ⟨h1, (hρsub _ (hn.trans_lt (hr1.trans_le (min_le_right _ _)))).resolve_right
          (fun hh => hh (Or.inr h0)), fun hy0 hm => h2 (smul_ne_zero hr0.ne' hy0) hm⟩)
    obtain ⟨s, hs, hsx⟩ := h0
    have hsI : s ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hs.1 fun e => hnot ?_, lt_of_le_of_ne hs.2 fun e => hnot ?_⟩
      · obtain ⟨i, θ, hp', -⟩ := Γ.deriv_arc_ne_smul (s₀ := s) (Or.inl e.symm)
        exact ⟨i, θ, hsx.trans (congrArg toQuaternion hp')⟩
      · obtain ⟨i, θ, hp', -⟩ := Γ.deriv_arc_ne_smul (s₀ := s) (Or.inr e)
        exact ⟨i, θ, hsx.trans (congrArg toQuaternion hp')⟩
    exact hmain.2 s hsI (by simp [hsx]) (linearIndependent_disc_arc hδ hr0.ne' hsI hsx htr)

end ArcLink

end SingularInstanton
