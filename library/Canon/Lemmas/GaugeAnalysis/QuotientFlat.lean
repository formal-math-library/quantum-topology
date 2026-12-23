/-
The flat connection of the orbit spaces of the three-sphere.
-/
import Canon.InstantonFloer.Closed.Trajectory
import Canon.Lemmas.GaugeAnalysis.QuotientFrame
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Canon.Lemmas.Manifold.MFDerivZero

/-!
# The flat connection of `S³ / G`

In the descended frame the constant form `(i, j, k)` is a flat connection, with holonomy the
inclusion of `G` in the unit quaternions.  A gauge transformation fixing it is `p ↦ p⁻¹ k p` for a
unit quaternion `k` commuting with `G`, so it is irreducible exactly when `G` is not commutative.
It is no gauge image of the trivial connection unless `G` is trivial.

## Main results

* `GaugeAnalysis.isIrreducible_unitForm_iff`: irreducible exactly for non-commutative groups.
* `GaugeAnalysis.not_exists_gaugeTransform_zero_eq_unitForm`: not trivial.
* `GaugeAnalysis.not_hasOnlyTrivialReducible_of_commutative`: for a non-trivial commutative group the
  unperturbed functional has a reducible critical point besides the trivial one.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Metric Module Manifold3 InstantonFloer.Closed

noncomputable section

namespace GaugeAnalysis

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- The unit sphere of Euclidean four-space. -/
abbrev UnitThreeSphere : Type :=
  sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The form with the constant components `i`, `j`, `k`. -/
def unitForm (M : Type*) : Form M := fun a _ => SingularInstanton.imUnit a

/-- A point of the three-sphere as a quaternion. -/
def unitPoint (x : UnitThreeSphere) : ℍ[ℝ] :=
  Quaternion.linearIsometryEquivTuple.symm (x : EuclideanSpace ℝ (Fin 4))

/-- The point is a gauge transformation of the sphere. -/
theorem unitPoint_mem_gaugeGroup : unitPoint ∈ gaugeGroup UnitThreeSphere :=
  ⟨Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff.comp_contMDiff
      contMDiff_coe_sphere, fun p =>
    (Quaternion.linearIsometryEquivTuple.symm.norm_map _).trans (norm_eq_of_mem_sphere p)⟩

/-- The point moves along the `a`-th field with velocity the point times the `a`-th unit. -/
theorem deriv_unitPoint (a : Fin 3) (p : UnitThreeSphere) :
    sphereModel.deriv a unitPoint p = unitPoint p * SingularInstanton.imUnit a := by
  change Manifold.frameDeriv sphereModel.toFun a (fun q : UnitThreeSphere =>
    Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.toContinuousLinearMap
      (q : EuclideanSpace ℝ (Fin 4))) p = _
  rw [Manifold.frameDeriv_clm_apply sphereModel.toFun a _
    ((contMDiff_coe_sphere p).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))]
  change Quaternion.linearIsometryEquivTuple.symm
    (mvfderiv (𝓡 3) Subtype.val p (Manifold.quatFrame p (EuclideanSpace.single a 1))) = _
  rw [Manifold.mvfderiv_coe_quatFrame]
  have hv : ∀ v : EuclideanSpace ℝ (Fin 4),
      (Quaternion.linearIsometryEquivTuple.symm v).re = v 0 ∧
        (Quaternion.linearIsometryEquivTuple.symm v).imI = v 1 ∧
        (Quaternion.linearIsometryEquivTuple.symm v).imJ = v 2 ∧
        (Quaternion.linearIsometryEquivTuple.symm v).imK = v 3 := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  unfold unitPoint
  ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      hv] <;>
    fin_cases a <;>
    simp [SingularInstanton.imUnit, Manifold.quatMul_apply_zero, Manifold.quatMul_apply_one,
      Manifold.quatMul_apply_two, Manifold.quatMul_apply_three]

/-- A function on the three-sphere whose derivatives along the frame vanish is constant. -/
theorem eq_of_sphereModel_deriv_eq_zero {u : UnitThreeSphere → ℍ[ℝ]}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u) (h : ∀ a x, sphereModel.deriv a u x = 0)
    (x y : UnitThreeSphere) :
    u x = u y := by
  have : PreconnectedSpace UnitThreeSphere := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  refine Manifold.eq_of_mfderiv_eq_zero_of_isPreconnected isOpen_univ isPreconnected_univ
    (fun z _ => (hu z).mdifferentiableAt (by simp)) (fun z _ => ?_) (mem_univ x) (mem_univ y)
  refine ContinuousLinearMap.coe_injective
    ((sphereModel.isFrame.toBasisAt (mem_univ z)).ext fun a => ?_)
  rw [IsLocalFrameOn.toBasisAt_coe]
  exact h a z

/-- Two quaternions commuting with one that is not real commute with each other. -/
theorem mul_comm_of_mul_comm_of_not_real {k g h : ℍ[ℝ]}
    (hk : k.imI ≠ 0 ∨ k.imJ ≠ 0 ∨ k.imK ≠ 0) (hg : g * k = k * g) (hh : h * k = k * h) :
    g * h = h * g := by
  have eg := Quaternion.ext_iff.1 hg
  have eh := Quaternion.ext_iff.1 hh
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at eg eh
  obtain ⟨-, g1, g2, g3⟩ := eg
  obtain ⟨-, h1, h2, h3⟩ := eh
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · ring
  all_goals
    rcases hk with hk | hk | hk <;> refine mul_left_cancel₀ hk ?_ <;> grobner

variable {G : Subgroup (sphere (0 : ℍ[ℝ]) 1)} [Finite G]
  {e : OrientedFrame (SphereQuotient.orientation G)}

omit [Finite G] in
/-- The form is a connection. -/
theorem isConnection_unitForm [Finite G] : IsConnection (unitForm (SphereQuotient G)) :=
  fun a => ⟨contMDiff_const, fun _ => SingularInstanton.re_imUnit a⟩

omit [Finite G] in
/-- A point and its translate by an element of the group lie over one point. -/
theorem sphereCover_translate {h : sphere (0 : ℍ[ℝ]) 1} (hh : h ∈ G) (x : UnitThreeSphere) :
    ∃ y, sphereCover G y = sphereCover G x ∧ unitPoint y = (h : ℍ[ℝ]) * unitPoint x := by
  refine ⟨Quaternion.unitSphereHomeomorph (h * Quaternion.unitSphereHomeomorph.symm x),
    ((sphereCover_eq_iff G x _).2 ⟨h, hh, Homeomorph.symm_apply_apply _ _⟩).symm, ?_⟩
  exact congrArg Subtype.val
    (Homeomorph.symm_apply_apply Quaternion.unitSphereHomeomorph
      (h * Quaternion.unitSphereHomeomorph.symm x))

variable (he : ∀ a x, mfderiv (𝓡 3) (𝓡 3) (sphereCover G) x (sphereModel.toFun a x) =
  e.toFun a (sphereCover G x))

include he in
/-- **The form is flat.** -/
theorem starCurvature_unitForm : starCurvature e (unitForm (SphereQuotient G)) = 0 := by
  funext a y
  have hd : ∀ b c, e.deriv b (unitForm (SphereQuotient G) c) y = 0 := fun b c => by
    change mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun _ => SingularInstanton.imUnit c) y (e.toFun b y) = 0
    rw [mfderiv_const]
    rfl
  simp only [starCurvature, hd, structureFunction_sphereQuotient he]
  simp [unitForm, SingularInstanton.lie_imUnit]

include he in
/-- A gauge transformation fixing the form is `p ↦ p⁻¹ k p` for a unit `k` commuting with the
group. -/
theorem exists_eq_conj_of_fixes {g : SphereQuotient G → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup (SphereQuotient G))
    (hfix : gaugeTransform e g (unitForm (SphereQuotient G)) = unitForm (SphereQuotient G)) :
    ∃ k : ℍ[ℝ], ‖k‖ = 1 ∧ (∀ h ∈ G, (h : ℍ[ℝ]) * k = k * (h : ℍ[ℝ])) ∧
      ∀ x, g (sphereCover G x) = star (unitPoint x) * k * unitPoint x := by
  set f : UnitThreeSphere → ℍ[ℝ] := fun x => g (sphereCover G x) with hfdef
  have hP := unitPoint_mem_gaugeGroup
  have hf : f ∈ gaugeGroup UnitThreeSphere :=
    ⟨hg.1.comp (isLocalDiffeomorph_sphereCover G).contMDiff, fun x => hg.2 _⟩
  have hdf : ∀ a x, sphereModel.deriv a f x =
      f x * SingularInstanton.imUnit a - SingularInstanton.imUnit a * f x := fun a x => by
    rw [hfdef, deriv_comp_sphereCover he a x (mdifferentiableAt_of_mem_gaugeGroup hg _)]
    have h := congrArg (fun q => g (sphereCover G x) * q)
      (congrFun (congrFun hfix a) (sphereCover G x))
    have hne : g (sphereCover G x) ≠ 0 := fun h0 => by simpa [h0] using hg.2 (sphereCover G x)
    simp only [gaugeTransform, unitForm, mul_add, ← mul_assoc, mul_inv_cancel₀ hne, one_mul] at h
    exact eq_sub_of_add_eq' h
  set u : UnitThreeSphere → ℍ[ℝ] := fun x => unitPoint x * f x * star (unitPoint x) with hudef
  have hu : u ∈ gaugeGroup UnitThreeSphere :=
    mul_mem_gaugeGroup (mul_mem_gaugeGroup hP hf) (star_mem_gaugeGroup hP)
  have hdu : ∀ a x, sphereModel.deriv a u x = 0 := fun a x => by
    rw [hudef, sphereModel.deriv_fun_mul a
      (mdifferentiableAt_of_mem_gaugeGroup (mul_mem_gaugeGroup hP hf) x)
      (mdifferentiableAt_of_mem_gaugeGroup (star_mem_gaugeGroup hP) x),
      sphereModel.deriv_fun_mul a (mdifferentiableAt_of_mem_gaugeGroup hP x)
      (mdifferentiableAt_of_mem_gaugeGroup hf x),
      deriv_star_of_mem_gaugeGroup sphereModel hP, deriv_unitPoint, hdf]
    simp only [← mul_assoc, star_mul_of_mem_gaugeGroup hP, one_mul]
    noncomm_ring
  obtain ⟨x₀, -⟩ := surjective_sphereCover G (SphereQuotient.mk G 1)
  have hconj : ∀ x, f x = star (unitPoint x) * u x₀ * unitPoint x := fun x => by
    rw [← eq_of_sphereModel_deriv_eq_zero hu.1 hdu x x₀, hudef]
    simp only [← mul_assoc, star_mul_of_mem_gaugeGroup hP, one_mul]
    rw [mul_assoc, star_mul_of_mem_gaugeGroup hP, mul_one]
  refine ⟨u x₀, hu.2 x₀, fun h hh => ?_, hconj⟩
  obtain ⟨y, hy, hyP⟩ := sphereCover_translate hh x₀
  have h1 : u y = u x₀ := eq_of_sphereModel_deriv_eq_zero hu.1 hdu y x₀
  have h2 : f y = f x₀ := congrArg g hy
  rw [hudef] at h1
  simp only [hyP, h2, star_mul] at h1
  have hn : star (h : ℍ[ℝ]) * (h : ℍ[ℝ]) = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, norm_eq_of_mem_sphere h]
    simp
  calc (h : ℍ[ℝ]) * u x₀ = (h : ℍ[ℝ]) * (unitPoint x₀ * f x₀ * star (unitPoint x₀)) := rfl
    _ = (h : ℍ[ℝ]) * unitPoint x₀ * f x₀ * (star (unitPoint x₀) * star (h : ℍ[ℝ])) *
        (h : ℍ[ℝ]) := by
      simp only [mul_assoc, hn, mul_one]
    _ = u x₀ * (h : ℍ[ℝ]) := congrArg (· * (h : ℍ[ℝ])) h1

include he in
/-- A unit commuting with the group gives a gauge transformation fixing the form. -/
theorem exists_fixes_of_commute {k : ℍ[ℝ]} (hk : ‖k‖ = 1)
    (hcomm : ∀ h ∈ G, (h : ℍ[ℝ]) * k = k * (h : ℍ[ℝ])) :
    ∃ g ∈ gaugeGroup (SphereQuotient G),
      gaugeTransform e g (unitForm (SphereQuotient G)) = unitForm (SphereQuotient G) ∧
        ∀ x, g (sphereCover G x) = star (unitPoint x) * k * unitPoint x := by
  have hP := unitPoint_mem_gaugeGroup
  set f : UnitThreeSphere → ℍ[ℝ] := fun x => star (unitPoint x) * k * unitPoint x with hfdef
  have hc : (fun _ : UnitThreeSphere => k) ∈ gaugeGroup UnitThreeSphere :=
    ⟨contMDiff_const, fun _ => hk⟩
  have hf : f ∈ gaugeGroup UnitThreeSphere :=
    mul_mem_gaugeGroup (mul_mem_gaugeGroup (star_mem_gaugeGroup hP) hc) hP
  set g : SphereQuotient G → ℍ[ℝ] :=
    fun y => f (Function.surjInv (surjective_sphereCover G) y) with hgdef
  have hgf : ∀ x, g (sphereCover G x) = f x := fun x => by
    obtain ⟨h, hh, hy⟩ := (sphereCover_eq_iff G x _).1
      (Function.surjInv_eq (surjective_sphereCover G) (sphereCover G x)).symm
    set s := Function.surjInv (surjective_sphereCover G) (sphereCover G x) with hs
    have hP' : unitPoint s = (h : ℍ[ℝ]) * unitPoint x := congrArg Subtype.val hy
    have hn : star (h : ℍ[ℝ]) * (h : ℍ[ℝ]) = 1 := by
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, norm_eq_of_mem_sphere h]
      simp
    change star (unitPoint s) * k * unitPoint s = _
    rw [hP', star_mul, hfdef]
    calc star (unitPoint x) * star (h : ℍ[ℝ]) * k * ((h : ℍ[ℝ]) * unitPoint x)
        = star (unitPoint x) * (star (h : ℍ[ℝ]) * (k * (h : ℍ[ℝ]))) * unitPoint x := by
          simp only [mul_assoc]
      _ = star (unitPoint x) * k * unitPoint x := by
          rw [← hcomm h hh, ← mul_assoc (star (h : ℍ[ℝ])), hn, one_mul]
  have hg : g ∈ gaugeGroup (SphereQuotient G) :=
    ⟨contMDiff_of_comp_sphereCover G (by simp only [hgf]; exact hf.1), fun y => hf.2 _⟩
  refine ⟨g, hg, funext fun a => funext fun y => ?_, hgf⟩
  obtain ⟨x, rfl⟩ := surjective_sphereCover G y
  have hd := deriv_comp_sphereCover he a x (mdifferentiableAt_of_mem_gaugeGroup hg _)
  simp only [hgf] at hd
  have hne : f x ≠ 0 := fun h0 => by simpa [h0] using hf.2 x
  rw [gaugeTransform, hgf, ← hd]
  refine mul_left_cancel₀ hne ?_
  simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [hfdef, sphereModel.deriv_fun_mul a
    (mdifferentiableAt_of_mem_gaugeGroup (mul_mem_gaugeGroup (star_mem_gaugeGroup hP) hc) x)
    (mdifferentiableAt_of_mem_gaugeGroup hP x),
    sphereModel.deriv_fun_mul a (mdifferentiableAt_of_mem_gaugeGroup (star_mem_gaugeGroup hP) x)
    (mdifferentiableAt_of_mem_gaugeGroup hc x), deriv_star_of_mem_gaugeGroup sphereModel hP,
    deriv_unitPoint, show sphereModel.deriv a (fun _ : UnitThreeSphere => k) x = 0 by
      simp only [OrientedFrame.deriv, Manifold.frameDeriv, mfderiv_const]; rfl]
  simp only [unitForm, ← mul_assoc, star_mul_of_mem_gaugeGroup hP, one_mul, mul_zero, zero_add]
  noncomm_ring

include he in
/-- **The form is irreducible exactly when the group is not commutative.** -/
theorem isIrreducible_unitForm_iff :
    IsIrreducible e (unitForm (SphereQuotient G)) ↔ ∃ g ∈ G, ∃ h ∈ G, g * h ≠ h * g := by
  have hP := unitPoint_mem_gaugeGroup
  obtain ⟨x₀, -⟩ := surjective_sphereCover G (SphereQuotient.mk G 1)
  have hpm : ∀ k c : ℍ[ℝ], star (unitPoint x₀) * k * unitPoint x₀ = c →
      k = unitPoint x₀ * c * star (unitPoint x₀) := fun k c h => by
    simp only [← h, ← mul_assoc, mul_star_of_mem_gaugeGroup hP, one_mul]
    rw [mul_assoc, mul_star_of_mem_gaugeGroup hP, mul_one]
  constructor
  · intro hirr
    by_contra hall
    push Not at hall
    obtain ⟨k, hk, hk1, hk2, hkc⟩ : ∃ k : ℍ[ℝ], ‖k‖ = 1 ∧ k ≠ 1 ∧ k ≠ -1 ∧
        ∀ h ∈ G, (h : ℍ[ℝ]) * k = k * (h : ℍ[ℝ]) := by
      by_cases hG : ∃ g ∈ G, (g : ℍ[ℝ]) ≠ 1 ∧ (g : ℍ[ℝ]) ≠ -1
      · obtain ⟨g, hg, h1, h2⟩ := hG
        exact ⟨g, norm_eq_of_mem_sphere g, h1, h2,
          fun h hh => congrArg Subtype.val (hall h hh g hg)⟩
      · push Not at hG
        refine ⟨SingularInstanton.imUnit 0, SingularInstanton.norm_imUnit 0, fun h => ?_,
          fun h => ?_, fun h hh => ?_⟩
        · simpa [SingularInstanton.re_imUnit] using congrArg QuaternionAlgebra.re h
        · simpa [SingularInstanton.re_imUnit] using congrArg QuaternionAlgebra.re h
        · by_cases h1 : (h : ℍ[ℝ]) = 1
          · simp [h1]
          · simp [hG h hh h1]
    obtain ⟨g, hg, hfix, hval⟩ := exists_fixes_of_commute he hk hkc
    rcases hirr g hg hfix with h | h
    · exact hk1 (by
        rw [hpm k 1 (by rw [← hval, h]; rfl), mul_one, mul_star_of_mem_gaugeGroup hP])
    · exact hk2 (by
        rw [hpm k (-1) (by rw [← hval, h]; rfl), mul_neg, mul_one, neg_mul,
          mul_star_of_mem_gaugeGroup hP])
  · rintro ⟨a, ha, b, hb, hab⟩ g hg hfix
    obtain ⟨k, hk, hcomm, hval⟩ := exists_eq_conj_of_fixes he hg hfix
    have hreal : k.imI = 0 ∧ k.imJ = 0 ∧ k.imK = 0 := by
      by_contra h
      simp only [not_and_or] at h
      exact hab (Subtype.ext (mul_comm_of_mul_comm_of_not_real h (hcomm a ha) (hcomm b hb)))
    have hk' : k = (k.re : ℍ[ℝ]) :=
      Quaternion.ext _ _ rfl (by simpa using hreal.1) (by simpa using hreal.2.1)
        (by simpa using hreal.2.2)
    have hsq : k = 1 ∨ k = -1 := by
      rw [hk', Quaternion.norm_coe, Real.norm_eq_abs, abs_eq one_pos.le] at hk
      rcases hk with hk | hk <;> rw [hk', hk] <;> simp
    rcases hsq with rfl | rfl
    · refine Or.inl (funext fun y => ?_)
      obtain ⟨x, rfl⟩ := surjective_sphereCover G y
      rw [hval, mul_one, star_mul_of_mem_gaugeGroup hP]
      rfl
    · refine Or.inr (funext fun y => ?_)
      obtain ⟨x, rfl⟩ := surjective_sphereCover G y
      rw [hval, mul_neg, mul_one, neg_mul, star_mul_of_mem_gaugeGroup hP]
      rfl

include he in
/-- **The form is no gauge image of the trivial connection** unless the group is trivial. -/
theorem not_exists_gaugeTransform_zero_eq_unitForm (hG : G ≠ ⊥) :
    ¬ ∃ g ∈ gaugeGroup (SphereQuotient G), unitForm (SphereQuotient G) = gaugeTransform e g 0 := by
  rintro ⟨g, hg, hfix⟩
  obtain ⟨h, hh, hne⟩ : ∃ h ∈ G, h ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hG ((Subgroup.eq_bot_iff_forall G).2 hall)
  have hP := unitPoint_mem_gaugeGroup
  set f : UnitThreeSphere → ℍ[ℝ] := fun x => g (sphereCover G x) with hfdef
  have hf : f ∈ gaugeGroup UnitThreeSphere :=
    ⟨hg.1.comp (isLocalDiffeomorph_sphereCover G).contMDiff, fun x => hg.2 _⟩
  have hdf : ∀ a x, sphereModel.deriv a f x = f x * SingularInstanton.imUnit a := fun a x => by
    rw [hfdef, deriv_comp_sphereCover he a x (mdifferentiableAt_of_mem_gaugeGroup hg _)]
    have h1 := congrArg (fun q => g (sphereCover G x) * q)
      (congrFun (congrFun hfix a) (sphereCover G x))
    have hne0 : g (sphereCover G x) ≠ 0 := fun h0 => by simpa [h0] using hg.2 (sphereCover G x)
    simp only [gaugeTransform, unitForm, Pi.zero_apply, mul_zero, zero_mul, zero_add, ← mul_assoc,
      mul_inv_cancel₀ hne0, one_mul] at h1
    exact h1.symm
  set u : UnitThreeSphere → ℍ[ℝ] := fun x => f x * star (unitPoint x) with hudef
  have hu : u ∈ gaugeGroup UnitThreeSphere := mul_mem_gaugeGroup hf (star_mem_gaugeGroup hP)
  have hdu : ∀ a x, sphereModel.deriv a u x = 0 := fun a x => by
    rw [hudef, sphereModel.deriv_fun_mul a (mdifferentiableAt_of_mem_gaugeGroup hf x)
      (mdifferentiableAt_of_mem_gaugeGroup (star_mem_gaugeGroup hP) x),
      deriv_star_of_mem_gaugeGroup sphereModel hP, deriv_unitPoint, hdf]
    simp only [← mul_assoc, star_mul_of_mem_gaugeGroup hP, one_mul]
    noncomm_ring
  obtain ⟨x₀, -⟩ := surjective_sphereCover G (SphereQuotient.mk G 1)
  obtain ⟨y, hy, hyP⟩ := sphereCover_translate hh x₀
  have h1 := eq_of_sphereModel_deriv_eq_zero hu.1 hdu y x₀
  simp only [hudef, hfdef, hy, hyP, star_mul] at h1
  have h2 := mul_left_cancel₀ (fun h0 => by simpa [h0] using hg.2 (sphereCover G x₀)) h1
  have h3 : star (h : ℍ[ℝ]) = 1 :=
    mul_left_cancel₀ (fun h0 => by simpa [h0] using (star_mem_gaugeGroup hP).2 x₀)
      (h2.trans (mul_one _).symm)
  exact hne (Subtype.ext (star_injective (h3.trans (star_one _).symm)))

variable [MeasurableSpace (SphereQuotient G)] [BorelSpace (SphereQuotient G)]

include he in
/-- The form is a critical point of the unperturbed functional. -/
theorem unitForm_mem_criticalSet_zero (P : PerturbationFamily e) :
    unitForm (SphereQuotient G) ∈ criticalSet P P.zero := by
  refine ⟨isConnection_unitForm, ?_⟩
  funext a x
  simp [vectorField, PerturbationFamily.gradient, PerturbationFamily.zero,
    starCurvature_unitForm he]

include he in
/-- **A non-trivial commutative group gives a second reducible critical point**: the trivial
connection is not the only one up to gauge. -/
theorem not_hasOnlyTrivialReducible_of_commutative (P : PerturbationFamily e) (hG : G ≠ ⊥)
    (hcomm : ∀ g ∈ G, ∀ h ∈ G, g * h = h * g) : ¬ HasOnlyTrivialReducible P P.zero := fun h =>
  not_exists_gaugeTransform_zero_eq_unitForm he hG
    (h.2.2 _ (unitForm_mem_criticalSet_zero he P) fun hirr => by
      obtain ⟨a, ha, b, hb, hab⟩ := (isIrreducible_unitForm_iff he).1 hirr
      exact hab (hcomm a ha b hb))

end GaugeAnalysis

end
