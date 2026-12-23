/-
Diffeomorphisms of the 3-sphere as maps of the orbifolds along the zeros of functions.
-/
import Canon.Lemmas.InstantonFloer.SphereIntegral
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Quotient
import Canon.Lemmas.FurtherProofs.Orbifold.Lift
import Canon.Lemmas.FurtherProofs.SingularForms.ConicalAt

/-!
# Diffeomorphisms and branched double covers

A diffeomorphism of the 3-sphere which carries the zeros of one function to those of another one
lifts near each point to the branched double covers, if the functions have the same cone points.  So
it is a diffeomorphism of the orbifolds.

## Main definition

* `FurtherProofs.Orbifold.toConeSphere`: the unit sphere of `ℝ⁴` as an orbifold.

## Main result

* `FurtherProofs.Orbifold.exists_openPartialHomeomorph_coneSphere`.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Metric SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The unit sphere of `ℝ⁴` as an orbifold which is singular at the zeros of `ζ`. -/
def toConeSphere (ζ : SimpleFunction) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ ConeSphere ζ where
  toFun x := ⟨toQuaternion x, toQuaternion_mem_sphere x⟩
  invFun y := ⟨Quaternion.linearIsometryEquivTuple y.1, mem_sphere_zero_iff_norm.2
    ((LinearIsometryEquiv.norm_map _ _).trans (mem_sphere_zero_iff_norm.1 y.2))⟩
  left_inv _ := Subtype.ext (Quaternion.linearIsometryEquivTuple.apply_symm_apply _)
  right_inv _ := Subtype.ext (Quaternion.linearIsometryEquivTuple.symm_apply_apply _)
  continuous_toFun := (continuous_toQuaternion.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (Quaternion.linearIsometryEquivTuple.continuous.comp
    continuous_subtype_val).subtype_mk _

/-- A nonzero smooth function has a smooth square root near a point, with a given value there. -/
private theorem exists_sqrt {a : S3 → ℂ} {x : S3}
    (ha : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ a y) (h0 : a x ≠ 0) {c : ℂ} (hc : c ^ 2 = a x) :
    ∃ b : S3 → ℂ, b x = c ∧
      ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ b y ∧ b y ≠ 0 ∧ b y ^ 2 = a y := by
  refine ⟨fun y => c * Complex.exp (Complex.log (a y / a x) / 2), by simp [h0], ?_⟩
  have h1 : ∀ᶠ y in 𝓝 x, a y / a x ∈ Complex.slitPlane := by
    refine (ha.self_of_nhds.continuousAt.div_const _).eventually
      (Complex.isOpen_slitPlane.mem_nhds ?_)
    simp [h0]
  filter_upwards [ha, h1] with y hy hy1
  have hc0 : c ≠ 0 := fun h => h0 (by rw [← hc, h, zero_pow two_ne_zero])
  refine ⟨?_, mul_ne_zero hc0 (Complex.exp_ne_zero _), ?_⟩
  · have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => c * Complex.exp (Complex.log (z / a x) / 2)) (a y) :=
      contDiffAt_const.mul ((((Complex.contDiffAt_log hy1).restrict_scalars ℝ).comp (a y)
        (contDiffAt_id.div_const _)).div_const _).cexp
    exact h2.contMDiffAt.comp y hy
  · rw [mul_pow, hc, ← Complex.exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero,
      Complex.exp_log (Complex.slitPlane_ne_zero hy1), mul_div_cancel₀ _ h0]

/-- The point of the sphere in `ℝ⁴`. -/
private def spherePoint {ζ : SimpleFunction} (y : DoubleCover ζ) : S3 :=
  (toConeSphere ζ).symm y.proj

private theorem toQuaternion_spherePoint {ζ : SimpleFunction} (y : DoubleCover ζ) :
    toQuaternion (spherePoint y) = y.point :=
  congrArg Subtype.val ((toConeSphere ζ).apply_symm_apply y.proj)

private theorem spherePoint_eq {ζ : SimpleFunction} {y : DoubleCover ζ} {x : S3}
    (h : y.point = toQuaternion x) : spherePoint y = x :=
  (toConeSphere ζ).injective (Subtype.ext ((toQuaternion_spherePoint y).trans h))

private theorem contMDiff_spherePoint {ζ : SimpleFunction} :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (spherePoint (ζ := ζ)) :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  (Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.contDiff.contMDiff.comp
    DoubleCover.contMDiff_point).codRestrict_sphere _

/-- A smooth map into the ambient space of a double cover with values in it. -/
private theorem exists_map {ζ ζ' : SimpleFunction} {U : Set (DoubleCover ζ)} (hU : IsOpen U)
    {k : DoubleCover ζ → ℍ[ℝ] × ℂ} (hk : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × ℂ) ∞ k U)
    (h : ∀ y ∈ U, k y ∈ ζ'.rootSet) (z : DoubleCover ζ') :
    ∃ e : DoubleCover ζ → DoubleCover ζ', ContMDiffOn (𝓡 3) (𝓡 3) ∞ e U ∧
      ∀ y ∈ U, (e y).pair = k y := by
  classical
  let e : DoubleCover ζ → DoubleCover ζ' := fun y => if hy : y ∈ U then ⟨k y, h y hy⟩ else z
  have he (y) (hy : y ∈ U) : (e y).pair = k y := congrArg Subtype.val (dif_pos hy)
  refine ⟨e, fun y hy => ContMDiffAt.contMDiffWithinAt ?_, he⟩
  have h1 : (fun u => (e u).pair) =ᶠ[𝓝 y] k := by
    filter_upwards [hU.mem_nhds hy] with u hu using he u hu
  have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × ℂ) ∞ (fun u => (e u).pair) y :=
    (hk.contMDiffAt (hU.mem_nhds hy)).congr_of_eventuallyEq h1
  exact ζ'.isSubmersiveLevelSet.contMDiffAt_of_val SimpleFunction.finrank_equation
    (Topology.IsInducing.subtypeVal.continuousAt_iff.2 h2.continuousAt) h2

private theorem contMDiffAt_mul {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {f g : M → ℂ} {y : M}
    (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ f y) (hg : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ g y) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun u => f u * g u) y :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt.comp y (hf.prodMk_space hg)

private theorem contMDiff_toQuaternion :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x : S3 => toQuaternion x :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
    contMDiff_coe_sphere

private theorem contMDiff_toFun (ζ : SimpleFunction) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x : S3 => ζ.toFun (toQuaternion x) :=
  (ζ.contDiff_extension.contMDiff.comp contMDiff_toQuaternion).congr fun x =>
    (ζ.extension_apply (mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere x))).symm

/-- A diffeomorphism of the 3-sphere lifts to the double covers near a point, if the functions
differ by a smooth factor and an automorphism of the complex numbers. -/
private theorem exists_lift {ζ ζ' : SimpleFunction} (Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (σ : ℂ ≃A[ℝ] ℂ)
    {W : Set S3} (hW : IsOpen W) {b : S3 → ℂ} (hb : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ b W)
    (hb0 : ∀ y ∈ W, b y ≠ 0)
    (h : ∀ y ∈ W, ζ'.toFun (toQuaternion (Φ y)) = b y ^ 2 * σ (ζ.toFun (toQuaternion y)))
    (z : DoubleCover ζ) (z' : DoubleCover ζ') :
    ∃ e : OpenPartialHomeomorph (DoubleCover ζ) (DoubleCover ζ'), e.source = spherePoint ⁻¹' W ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target ∧
      ∀ y ∈ e.source, (e y).pair =
        (toQuaternion (Φ (spherePoint y)), b (spherePoint y) * σ y.root) := by
  have hq := contMDiff_toQuaternion
  obtain ⟨f, hf, hfp⟩ := exists_map (ζ := ζ) (ζ' := ζ')
    (hW.preimage contMDiff_spherePoint.continuous)
    (k := fun y => (toQuaternion (Φ (spherePoint y)), b (spherePoint y) * σ y.root))
    (fun y hy => ContMDiffAt.contMDiffWithinAt <|
      (hq.comp (Φ.contMDiff.comp contMDiff_spherePoint)).contMDiffAt.prodMk_space <|
        contMDiffAt_mul ((hb.contMDiffAt (hW.mem_nhds hy)).comp y contMDiff_spherePoint.contMDiffAt)
          (σ.toContinuousLinearEquiv.contDiff.contMDiff.comp
            DoubleCover.contMDiff_root).contMDiffAt)
    (fun y hy => ⟨mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere _), by
      refine Eq.trans ?_ (h _ hy).symm
      rw [toQuaternion_spherePoint, ← y.root_sq, map_pow, mul_pow]⟩) z'
  have hc : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : DoubleCover ζ' => Φ.symm (spherePoint y) :=
    Φ.symm.contMDiff.comp contMDiff_spherePoint
  obtain ⟨g, hg, hgp⟩ := exists_map (ζ := ζ') (ζ' := ζ) (hW.preimage hc.continuous)
    (k := fun y => (toQuaternion (Φ.symm (spherePoint y)),
      σ.symm (y.root * (b (Φ.symm (spherePoint y)))⁻¹)))
    (fun y hy => ContMDiffAt.contMDiffWithinAt <|
      (hq.comp hc).contMDiffAt.prodMk_space <|
        σ.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp y <|
          contMDiffAt_mul DoubleCover.contMDiff_root.contMDiffAt <|
            (contDiffAt_inv ℝ (hb0 _ hy)).contMDiffAt.comp y
              ((hb.contMDiffAt (hW.mem_nhds hy)).comp y hc.contMDiffAt))
    (fun y hy => ⟨mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere _), by
      refine σ.injective ?_
      have h1 := h _ hy
      rw [Φ.apply_symm_apply, toQuaternion_spherePoint, ← y.root_sq] at h1
      change σ (σ.symm _ ^ 2) = _
      rw [map_pow, σ.apply_symm_apply, mul_pow, h1]
      have h2 := hb0 _ hy
      field_simp
      rfl⟩) z
  have hfs {y : DoubleCover ζ} (hy : spherePoint y ∈ W) : spherePoint (f y) = Φ (spherePoint y) :=
    spherePoint_eq (congrArg Prod.fst (hfp y hy))
  have hgs {y : DoubleCover ζ'} (hy : Φ.symm (spherePoint y) ∈ W) :
      spherePoint (g y) = Φ.symm (spherePoint y) := spherePoint_eq (congrArg Prod.fst (hgp y hy))
  let e : OpenPartialHomeomorph (DoubleCover ζ) (DoubleCover ζ') :=
    { toFun := f
      invFun := g
      source := spherePoint ⁻¹' W
      target := (fun y => Φ.symm (spherePoint y)) ⁻¹' W
      map_source' := fun y hy => by
        rw [mem_preimage, hfs hy, Φ.symm_apply_apply]
        exact hy
      map_target' := fun y hy => by
        rw [mem_preimage, hgs hy]
        exact hy
      left_inv' := fun y hy => by
        have h1 : Φ.symm (spherePoint (f y)) = spherePoint y := by rw [hfs hy, Φ.symm_apply_apply]
        refine Subtype.ext ((hgp (f y) (by rw [mem_preimage, h1]; exact hy)).trans
          (Prod.ext ?_ ?_))
        · rw [h1]
          exact toQuaternion_spherePoint y
        · rw [h1, show (f y).root = b (spherePoint y) * σ y.root from congrArg Prod.snd (hfp y hy),
            mul_comm, inv_mul_cancel_left₀ (hb0 _ hy)]
          exact σ.symm_apply_apply _
      right_inv' := fun y hy => by
        have h1 : Φ (spherePoint (g y)) = spherePoint y := by rw [hgs hy, Φ.apply_symm_apply]
        refine Subtype.ext ((hfp (g y) (by rw [mem_preimage, hgs hy]; exact hy)).trans
          (Prod.ext ?_ ?_))
        · rw [h1]
          exact toQuaternion_spherePoint y
        · rw [hgs hy, show (g y).root = σ.symm (y.root * (b (Φ.symm (spherePoint y)))⁻¹) from
            congrArg Prod.snd (hgp y hy), σ.apply_symm_apply, mul_comm,
            inv_mul_cancel_right₀ (hb0 _ hy)]
          rfl
      open_source := hW.preimage contMDiff_spherePoint.continuous
      open_target := hW.preimage hc.continuous
      continuousOn_toFun := hf.continuousOn
      continuousOn_invFun := hg.continuousOn }
  exact ⟨e, rfl, hf, hg, hfp⟩

/-- The orbifold is regular where the root is not zero. -/
theorem DoubleCover.mem_regular_iff {ζ : SimpleFunction} {y : DoubleCover ζ} :
    y ∈ OrbifoldSpace.regular (I := 𝓡 3) (X := ConeSphere ζ) ↔ y.root ≠ 0 := by
  rw [Ne, ← neg_one_smul_eq_iff]
  refine ⟨fun h h1 => absurd (h (-1) h1) (by decide), fun h u hu => ?_⟩
  exact (Int.units_eq_one_or u).resolve_right fun h1 => h (h1 ▸ hu)

/-- **A diffeomorphism of the 3-sphere which keeps the cone points** is one of the orbifolds. -/
theorem exists_openPartialHomeomorph_coneSphere {ζ ζ' : SimpleFunction}
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h0 : ∀ x, ζ'.toFun (toQuaternion (Φ x)) = 0 → ζ.toFun (toQuaternion x.1) = 0)
    (h : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ζ.toFun (toQuaternion x) = 0 →
      IsConicalAt ζ.toFun (fun y => ζ'.toFun (toQuaternion (Φ y))) x) :
    ∃ j : OpenPartialHomeomorph (ConeSphere ζ) (ConeSphere ζ'), j.source = univ ∧ j.target = univ ∧
      (∀ x (y : ConeSphere ζ), toQuaternion x.1 = y.1 → (j y).1 = toQuaternion (Φ x)) ∧
      ∀ y, ∃ e, OrbifoldSpace.IsLift (I := 𝓡 3) (I' := 𝓡 3) j y e := by
  let F : ConeSphere ζ ≃ₜ ConeSphere ζ' :=
    ((toConeSphere ζ).symm.trans Φ.toHomeomorph).trans (toConeSphere ζ')
  refine ⟨F.toOpenPartialHomeomorph, rfl, rfl, fun x y hxy => ?_, fun y => ?_⟩
  · rw [← show (toConeSphere ζ) x = y from Subtype.ext hxy]
    exact congrArg (fun u => toQuaternion (Φ u)) ((toConeSphere ζ).symm_apply_apply x)
  set x := (toConeSphere ζ).symm y
  -- the functions differ by a smooth factor near all points
  have hx : IsConicalAt ζ.toFun (fun y => ζ'.toFun (toQuaternion (Φ y))) x := by
    by_cases hz : ζ.toFun (toQuaternion x) = 0
    · exact h x hz
    have h1 : ∀ᶠ u : S3 in 𝓝 x, ζ.toFun (toQuaternion u) ≠ 0 :=
      (contMDiff_toFun ζ).continuous.continuousAt.eventually_ne hz
    refine ⟨fun u => ζ'.toFun (toQuaternion (Φ u)) * (ζ.toFun (toQuaternion u))⁻¹, ?_,
      mul_ne_zero (mt (h0 x) hz) (inv_ne_zero hz), .inl ?_⟩
    · filter_upwards [h1] with u hu
      exact contMDiffAt_mul ((contMDiff_toFun ζ').comp Φ.contMDiff).contMDiffAt
        ((contDiffAt_inv ℝ hu).contMDiffAt.comp u (contMDiff_toFun ζ).contMDiffAt)
    · filter_upwards [h1] with u hu
      rw [inv_mul_cancel_right₀ hu]
  obtain ⟨a, ha, ha0, hor⟩ := hx
  obtain ⟨σ, hσ⟩ : ∃ σ : ℂ ≃A[ℝ] ℂ, ∀ᶠ u in 𝓝 x,
      ζ'.toFun (toQuaternion (Φ u)) = a u * σ (ζ.toFun (toQuaternion u)) :=
    hor.elim (fun h => ⟨.refl ℝ ℂ, h⟩) fun h => ⟨Complex.conjCAE, h⟩
  let z : DoubleCover ζ := OrbifoldSpace.lift (I := 𝓡 3) y
  let z' : DoubleCover ζ' := OrbifoldSpace.lift (I := 𝓡 3) (F y)
  have hz : z.point = toQuaternion x :=
    (congrArg Subtype.val (OrbifoldSpace.proj_lift (I := 𝓡 3) y)).trans
      (congrArg Subtype.val ((toConeSphere ζ).apply_symm_apply y)).symm
  have hz' : z'.point = toQuaternion (Φ x) :=
    congrArg Subtype.val (OrbifoldSpace.proj_lift (I := 𝓡 3) (F y))
  have hzz : z'.root ^ 2 = a x * σ z.root ^ 2 := by
    rw [z'.root_sq, hz', hσ.self_of_nhds, ← map_pow, z.root_sq, hz]
  obtain ⟨c, hc, hcz⟩ : ∃ c, c ^ 2 = a x ∧ c * σ z.root = z'.root := by
    by_cases hr : σ z.root = 0
    · refine ⟨_, Complex.cpow_nat_inv_pow (a x) two_ne_zero, ?_⟩
      rw [hr, zero_pow two_ne_zero, mul_zero] at hzz
      rw [hr, mul_zero, pow_eq_zero_iff two_ne_zero |>.1 hzz]
    · exact ⟨z'.root / σ z.root, by rw [div_pow, hzz, mul_div_cancel_right₀ _ (pow_ne_zero 2 hr)],
        div_mul_cancel₀ _ hr⟩
  obtain ⟨b, hbx, hb⟩ := exists_sqrt ha ha0 hc
  obtain ⟨W, hW, hWo, hxW⟩ := _root_.mem_nhds_iff.1 (hb.and hσ)
  obtain ⟨e, hes, he, he', hep⟩ := exists_lift Φ σ hWo
    (fun u hu => (hW hu).1.1.contMDiffWithinAt) (fun u hu => (hW hu).1.2.1)
    (fun u hu => by rw [(hW hu).1.2.2, (hW hu).2]) z z'
  have hzW : z ∈ e.source := by
    rw [hes, mem_preimage, spherePoint_eq hz]
    exact hxW
  have hr (u : DoubleCover ζ) (hu : u ∈ e.source) : (e u).root ≠ 0 ↔ u.root ≠ 0 := by
    have h1 : b (spherePoint u) ≠ 0 := (hW (hes ▸ hu :)).1.2.1
    rw [show (e u).root = b (spherePoint u) * σ u.root from congrArg Prod.snd (hep u hu),
      mul_ne_zero_iff, map_ne_zero_iff σ σ.injective]
    exact and_iff_right h1
  refine ⟨e, he, he', hzW, Subtype.ext ?_, fun _ => mem_univ _, fun {u} hu => ?_, fun {u} hu => ?_⟩
  · refine (hep z hzW).trans (Prod.ext ?_ ?_)
    · rw [spherePoint_eq hz]
      exact hz'.symm
    · rw [spherePoint_eq hz, hbx]
      exact hcz
  · exact Subtype.ext (congrArg Prod.fst (hep u hu))
  · exact (DoubleCover.mem_regular_iff (ζ := ζ')).trans
      ((hr u hu).trans (DoubleCover.mem_regular_iff (ζ := ζ)).symm)

end FurtherProofs.Orbifold

end
