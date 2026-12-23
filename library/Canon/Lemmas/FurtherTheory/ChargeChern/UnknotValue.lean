/-
The angle and the first homology of the surgery framed by zero on the unknot.
-/
import Canon.Lemmas.EulerStructure.ZeroSurgery.Values
import Canon.Lemmas.EulerStructure.ZeroSurgeryCharge
import Canon.Lemmas.FurtherTheory.ChargeChern.WindingShift
import Canon.Lemmas.Manifold.CirclePeriod
import Canon.Lemmas.Manifold.PeriodLift
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.SurgeryLinkingHomology
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# The angle on the surgery framed by zero

On the manifold obtained from the 3-sphere by the surgery framed by `0` along the great circle the
angle of the second coordinate is a map to the circle.  Its winding identifies the first homology
with the integers.

## Main results

* `FurtherTheory.ChargeChern.exists_angle`: the angle and its class.
* `FurtherTheory.ChargeChern.windingHom_injective`: the angle detects the classes.
* `FurtherTheory.ChargeChern.exists_structure_neg_one`: a structure of the charge `-1`.
-/

open scoped Manifold ContDiff Topology
open Set Metric AlgebraicTopology SmoothEulerStructure

noncomputable section

namespace FurtherTheory.ChargeChern

open Knot.SphereTube Manifold3.UnknotSurgery Manifold3.ZeroSurgery
  Manifold3.IsChargeStructure

/-- The 3-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {φ : S3 → M}
  {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ ℤ}

/-- On the surgery framed by `0` along the great circle the angle of the second coordinate
extends to a map to the circle, which has a class. -/
theorem exists_angle
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ) :
    ∃ (f : C(M, Circle))
      (α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ ℤ),
      (∀ y ∈ greatCircle.complement,
        (f (φ y) : ℂ) = phase (wCoord (y : EuclideanSpace ℝ (Fin 4)))) ∧
      IsWindingHom (fun x => (f x : ℂ)) α := by
  classical
  have := hφ.1
  obtain ⟨-, -, H, r, s, he, -⟩ := id hφ
  obtain ⟨K, T', hT', hK⟩ := Manifold3.UnknotCharge.exists_directedTube_zero hφ
  let ph (y : greatCircle.complement) : Circle :=
    ⟨phase (wCoord ((y : S3) : EuclideanSpace ℝ (Fin 4))),
      mem_sphere_zero_iff_norm.2 (norm_phase ((mem_complement_greatCircle _).1 y.2))⟩
  let F : M → Circle := fun x =>
    if h : ∃ y : greatCircle.complement, φ y = x then ph h.choose
    else if h : ∃ t : ℝ, T' 0 (t, 0) = x then Circle.exp h.choose else 1
  have hF : ∀ y : greatCircle.complement, F (φ y) = ph y := by
    intro y
    have h : ∃ z : greatCircle.complement, φ z = φ y := ⟨y, rfl⟩
    simp only [F, dif_pos h]
    exact congrArg ph (he.injective h.choose_spec)
  have hcore : ∀ (t : ℝ) (y : greatCircle.complement), φ y ≠ T' 0 (t, 0) := by
    intro t y hy
    have hm : T' 0 (t, 0) ∈ (K.complement : Set M) := hK ▸ ⟨y, hy⟩
    exact (Knot.Link.mem_complement K _).1 hm 0 t (T'.core 0 t).symm
  have hT : ∀ p : ℝ × ℂ, F (T' 0 p) = Circle.exp p.1 := by
    rintro ⟨t, w⟩
    rcases eq_or_ne w 0 with rfl | hw
    · have h1 : ¬ ∃ y : greatCircle.complement, φ y = T' 0 (t, 0) :=
        fun ⟨y, hy⟩ => hcore t y hy
      have h2 : ∃ t' : ℝ, T' 0 (t', 0) = T' 0 (t, 0) := ⟨t, rfl⟩
      simp only [F, dif_neg h1, dif_pos h2]
      obtain ⟨-, -, m, hm⟩ := T'.injective h2.choose_spec
      exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
    · obtain ⟨z, rfl⟩ : ∃ z, Complex.exp z = w := ⟨Complex.log w, Complex.exp_log hw⟩
      have he2 : ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = z := Complex.re_add_im z
      rw [← he2, hT']
      have hne := Complex.exp_ne_zero ((z.re : ℂ) + (t : ℂ) * Complex.I)
      refine (hF ⟨_, (tube 0).mem_complement 0 _ hne⟩).trans (Circle.ext ?_)
      change phase (wCoord _) = _
      rw [phase_wCoord_tube_zero, Circle.coe_exp, phase, Complex.exp_add, norm_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp, Complex.ofReal_re,
        Complex.ofReal_exp, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  have hph : Continuous ph := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_iff_continuousAt.2 fun y =>
      (contDiffAt_phase ((mem_complement_greatCircle _).1 y.2)).continuousAt.comp
        (f := fun y : greatCircle.complement => wCoord ((y : S3) : EuclideanSpace ℝ (Fin 4)))
        (contDiff_wCoord.continuous.comp
          (continuous_subtype_val.comp continuous_subtype_val)).continuousAt
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ (K.complement : Set M)
    · rw [← hK] at hx
      obtain ⟨y, rfl⟩ := hx
      exact he.continuousAt_iff.1 (hph.continuousAt.congr (Filter.Eventually.of_forall fun z =>
        (hF z).symm))
    · obtain ⟨i, t, ht⟩ : ∃ i t, K i t = x := by
        simpa [Knot.Link.mem_complement] using hx
      obtain rfl := Subsingleton.elim i 0
      rw [← T'.core] at ht
      subst ht
      intro S hS
      have h := ((Circle.exp.continuous.comp continuous_fst).continuousAt (x := ((t : ℝ), (0 : ℂ))))
        (show S ∈ 𝓝 (Circle.exp t) by rwa [← hT (t, 0)])
      exact Filter.mem_map.2 (Filter.mem_of_superset ((T'.isOpenMap 0).image_mem_nhds h)
        (by rintro _ ⟨p, hp, rfl⟩; show F (T' 0 p) ∈ S; rw [hT p]; exact hp))
  obtain ⟨β, hβ, -⟩ := Manifold.exists_windingHom_circle_coe
  refine ⟨⟨F, hFc⟩, β.comp (HomologicalComplex.homologyMap
    (singularChainMap ℤ (⟨F, hFc⟩ : C(M, Circle))) 1).hom.toAddMonoidHom,
    fun y hy => congrArg Subtype.val (hF ⟨y, hy⟩),
    continuous_subtype_val.comp hFc, fun x => Circle.norm_coe _, fun σ θ hσ hθ => ?_⟩
  show ((β ((HomologicalComplex.homologyMap (singularChainMap ℤ (⟨F, hFc⟩ : C(M, Circle))) 1).hom
      (cycleClass ℤ (singularChainComplexB ℤ M) 1
        (singularChainComplexB.ofSimplex ℤ 1 σ))) : ℤ) : ℝ) = _
  rw [homologyMap_cycleClass ℤ _ 1 _ (isCycle_ofSimplex_one ℤ σ hσ.symm),
    singularChainComplexB.map_ofSimplex]
  exact hβ _ θ (congrArg F hσ) hθ

/-- The surgery framed by `0` along the great circle is path connected. -/
theorem pathConnectedSpace_zeroSurgery
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ) :
    PathConnectedSpace M := by
  have := hφ.1
  obtain ⟨K, T', hT', -⟩ := Manifold3.UnknotCharge.exists_directedTube_zero hφ
  obtain ⟨-, -, -, -, -, he, -⟩ := id hφ
  have hr := range_eq_complement hφ hT'
  have : SimplyConnectedSpace S3 :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hs := (isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_complement_of_tube
    (tube 0)) : PathConnectedSpace greatCircle.complement)
  have hA : IsPathConnected (range fun y : greatCircle.complement => φ y) :=
    isPathConnected_range he.continuous
  have hB : IsPathConnected (range (T' 0)) := isPathConnected_range (T'.continuous 0)
  have hy : tube 0 0 (0, 1) ∈ greatCircle.complement := (tube 0).mem_complement 0 _ one_ne_zero
  have hm : T' 0 (0, 1) = φ (tube 0 0 (0, 1)) := by simpa using hT' 0 0 0
  have hu := hA.union hB ⟨_, ⟨⟨_, hy⟩, rfl⟩, ⟨(0, 1), hm⟩⟩
  refine pathConnectedSpace_iff_univ.2 ((congrArg IsPathConnected ?_).mp hu)
  refine eq_univ_of_forall fun x => ?_
  by_cases hx : x ∈ (K.complement : Set M)
  · exact Or.inl (hr ▸ hx)
  · obtain ⟨i, t, ht⟩ : ∃ i t, K i t = x := by simpa [Knot.Link.mem_complement] using hx
    obtain rfl := Subsingleton.elim i 0
    exact Or.inr ⟨(t, 0), (T'.core 0 t).trans ht⟩

/-- **The angle detects the classes.** -/
theorem windingHom_injective
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ)
    {f : C(M, Circle)}
    (hf : ∀ y ∈ greatCircle.complement,
      (f (φ y) : ℂ) = phase (wCoord (y : EuclideanSpace ℝ (Fin 4))))
    (hα : IsWindingHom (fun x => (f x : ℂ)) α) {μ : C(stdSimplex ℝ (Fin 2), M)}
    (hμ : ∀ s, μ s = φ (tube 0 0
      (0, Complex.exp (2 * Real.pi * (s : Fin 2 → ℝ) 1 * Complex.I)))) :
    Function.Injective α := by
  have := hφ.1
  have := pathConnectedSpace_zeroSurgery hφ
  obtain ⟨x⟩ : Nonempty M := inferInstance
  obtain ⟨E⟩ := hφ.nonempty_abelianization_mulEquiv_zmod x
  rw [Knot.SphereTube.sphereLinkingNumber_corePair_tube] at E
  let e : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) ≃+ ℤ :=
    (Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) x).symm.trans (MulEquiv.toAdditiveLeft E)
  have h1 := windingHom_meridian hf hα 1 (μ := μ) fun s => by rw [hμ, Int.cast_one, mul_one]
  have hlin : ∀ z : ℤ, α (e.symm z) = z * α (e.symm 1) := fun z => by
    refine (congrArg α ?_).trans ((map_zsmul α z _).trans (smul_eq_mul _ _))
    exact (congrArg e.symm (by simp)).trans (map_zsmul e.symm.toAddMonoidHom z 1)
  have h0 : α (e.symm 1) ≠ 0 := fun h => by
    have h2 := hlin (e (cycleClass ℤ (singularChainComplexB ℤ M) 1
      (singularChainComplexB.ofSimplex ℤ 1 μ)))
    rw [h, mul_zero] at h2
    exact zero_ne_one (h2.symm.trans ((congrArg α (e.symm_apply_apply _)).trans h1))
  intro a b hab
  rw [← e.symm_apply_apply a, ← e.symm_apply_apply b, hlin (e a), hlin (e b)] at hab
  exact e.injective (mul_right_cancel₀ h0 hab)

/-- Some manifold, the product of the circle and the 2-sphere, has a structure presented by the
charge `-1` on the great circle framed by `0`. -/
theorem exists_structure_neg_one :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N) (ψ : S3 → N)
      (τ : SmoothEulerStructure (𝓡 3) N),
      Manifold3.IsChargeStructure oN (tube 0) ψ (fun _ => -1) τ := by
  obtain ⟨N, i₁, i₂, i₃, oN, hN⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere
    (tube 0) (fun i => preserves_sphereOrientation 0 i)
    (p := 0) (q := 1) fun _ => isCoprime_one_right
  obtain ⟨ψ, hψ⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ 0 1 oN).1 hN
  obtain ⟨v, hv, -, h⟩ := Manifold3.UnknotCharge.exists_isChargeStructure_zero_neg_one hψ
  exact ⟨N, i₁, i₂, i₃, oN, ψ, _, h⟩

end FurtherTheory.ChargeChern
