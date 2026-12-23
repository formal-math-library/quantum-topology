/-
Lemmas only: a zero surgery has a map to the circle that generates all of them.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Manifold.CircleClassRealisation
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.CircleValue
import Canon.Lemmas.Topology.CircleClass
import Canon.Lemmas.Topology.CircleFibre

/-!
# A generator of the maps of a zero surgery to the circle

The first homology of a zero surgery on a knot of the 3-sphere is infinite cyclic.  So every map to
the circle is, up to homotopy, a power of one smooth map.

## Main results

* `FurtherTheorems.ZeroSurgery.isCircleGenerator_of_forall`: a smooth map whose class generates the
  homomorphisms of the fundamental group to `ℤ`.
* `FurtherTheorems.ZeroSurgery.IsCircleGenerator.of_isPreconnected`: where there is a generator, every
  submersion with connected fibres is one.
* `FurtherTheorems.ZeroSurgery.exists_isCircleGenerator`: zero surgeries.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter

noncomputable section

namespace FurtherTheorems.ZeroSurgery

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A smooth map to the circle of which the class has all homomorphisms of the fundamental group to
`ℤ` for powers is a generator. -/
theorem isCircleGenerator_of_forall [ConnectedSpace M] {f : C(M, Circle)}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => (f x : ℂ)) (x₀ : M)
    (h : ∀ φ : FundamentalGroup M x₀ →* Multiplicative ℤ, ∃ m : ℤ, ∀ γ,
      φ γ = Circle.fundamentalGroupEquiv (f x₀) (FundamentalGroup.map f x₀ γ) ^ m) :
    IsCircleGenerator fun x => (f x : ℂ) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  refine ⟨hf, fun x => Circle.norm_coe _, fun η => ?_⟩
  obtain ⟨m, hm⟩ := h ((Circle.fundamentalGroupEquiv (η x₀)).toMonoidHom.comp
    (FundamentalGroup.map η x₀))
  have e : f ^ m = (⟨fun w => w ^ m, continuous_zpow m⟩ : C(Circle, Circle)).comp f :=
    ContinuousMap.ext fun _ => rfl
  have hp : ∀ γ, Circle.fundamentalGroupEquiv ((f ^ m) x₀) (FundamentalGroup.map (f ^ m) x₀ γ) =
      Circle.fundamentalGroupEquiv (η x₀) (FundamentalGroup.map η x₀ γ) := fun γ => by
    rw [e, FundamentalGroup.map_comp_apply]
    exact (Circle.fundamentalGroupEquiv_map_zpow m _ _).trans (hm γ).symm
  obtain ⟨u, hu⟩ := Circle.exists_lift_of_forall_map_eq_one (η * (f ^ m)⁻¹) x₀ fun γ =>
    (Circle.fundamentalGroupEquiv _).injective <| by
      rw [Circle.fundamentalGroupEquiv_map_mul, Circle.fundamentalGroupEquiv_map_inv', hp,
        mul_inv_cancel, map_one]
  refine ⟨m, u, fun x => ?_⟩
  have hx : f x ^ m * (η * (f ^ m)⁻¹) x = η x :=
    (mul_comm _ _).trans (inv_mul_cancel_right (η x) (f x ^ m))
  rw [hu x, ← Circle.coe_zpow, ← Circle.coe_mul, hx]

/-- A function with a local extremum has no differential there. -/
theorem mfderiv_eq_zero_of_isLocalExtr {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ) f x) (h : IsLocalExtr f x) :
    mfderiv (𝓡 3) 𝓘(ℝ) f x = 0 := by
  have h1 : mfderiv (𝓡 3) 𝓘(ℝ) f x =
      fderivWithin ℝ (f ∘ (extChartAt (𝓡 3) x).symm) (range (𝓡 3)) (extChartAt (𝓡 3) x x) :=
    hf.mfderiv
  rw [h1, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
  refine IsLocalExtr.fderiv_eq_zero
    (IsLocalExtr.comp_continuous ?_ (continuousAt_extChartAt_symm x))
  rwa [extChartAt_to_inv]

section Fibration

variable [CompactSpace M] [ConnectedSpace M]

/-- A submersion of a closed manifold to the circle has no logarithm. -/
theorem not_exists_eq_exp {q : M → ℂ} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ q)
    (hd : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) q x ≠ 0) :
    ¬ ∃ u : C(M, ℝ), ∀ x, q x = Circle.exp (u x) := by
  rintro ⟨u, hu⟩
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty u.continuous.continuousOn
  have hg : ∀ x, starRingEnd ℂ (q x₀) * q x = Circle.exp (u x - u x₀) := fun x => by
    rw [hu, hu, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← Circle.exp_neg, ← Circle.exp_add,
      neg_add_eq_sub]
  have key : ∀ L : ℂ →L[ℝ] ℝ, IsLocalExtr (fun x => L (starRingEnd ℂ (q x₀) * q x)) x₀ →
      ∀ v, L (starRingEnd ℂ (q x₀) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) q x₀ v)) = 0 :=
      fun L hL v => by
    let A : ℂ →L[ℝ] ℝ := L.comp (ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ (q x₀)))
    have hA : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ) A (q x₀) := A.differentiableAt.mdifferentiableAt
    have hqd := (hq x₀).mdifferentiableAt (by simp)
    have h0 := mfderiv_eq_zero_of_isLocalExtr (hA.comp x₀ hqd) hL
    rw [mfderiv_comp x₀ hA hqd, mfderiv_eq_fderiv, A.fderiv] at h0
    exact congrArg (fun B => B v) h0
  have h0 : q x₀ ≠ 0 := hu x₀ ▸ Circle.coe_ne_zero _
  refine hd x₀ (ContinuousLinearMap.ext fun v => ?_)
  refine (mul_eq_zero.1 (Complex.ext (key Complex.reCLM (.inr ?_) v)
    (key Complex.imCLM (.inr ?_) v))).resolve_left ((map_ne_zero _).2 h0)
  · refine Eventually.of_forall fun x => ?_
    simp only [hg, sub_self, Circle.exp_zero, Complex.reCLM_apply, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Circle.coe_one, Complex.one_re]
    exact Real.cos_le_one _
  · have hu' : ∀ᶠ x in 𝓝 x₀, u x₀ - π < u x := u.continuous.continuousAt.eventually_const_lt
      (sub_lt_self _ Real.pi_pos)
    filter_upwards [hu'] with x hx
    simp only [hg, sub_self, Circle.exp_zero, Complex.imCLM_apply, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_im, Circle.coe_one, Complex.one_im]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.2 (hx₀ (mem_univ x))) (by linarith)

/-- **A fibration with connected fibres is a generator**, if there is one. -/
theorem IsCircleGenerator.of_isPreconnected {θ : M → ℂ} (hθ : IsCircleGenerator θ) {q : M → ℂ}
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ q) (hq1 : ∀ x, ‖q x‖ = 1)
    (hd : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) q x ≠ 0) (hc : IsPreconnected (q ⁻¹' {1})) :
    IsCircleGenerator q := by
  let Q : C(M, Circle) := ⟨fun x => ⟨q x, mem_sphere_zero_iff_norm.2 (hq1 x)⟩,
    hq.continuous.subtype_mk _⟩
  let Θ : C(M, Circle) := ⟨fun x => ⟨θ x, mem_sphere_zero_iff_norm.2 (hθ.norm_eq_one x)⟩,
    hθ.contMDiff.continuous.subtype_mk _⟩
  obtain ⟨m, u, hu⟩ := hθ.exists_zpow Q
  -- the map is the power of a map that takes all values
  have hm : m = 1 ∨ m = -1 := by
    by_contra hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact not_exists_eq_exp hq hd ⟨u, fun x => (hu x).trans (by rw [zpow_zero, one_mul])⟩
    let r : C(M, Circle) := ⟨fun x => Θ x * Circle.exp (u x / m), by fun_prop⟩
    have hr : ∀ x, r x ^ m = Q x := fun x => Circle.ext <| by
      rw [hu x]
      show ((Θ x * Circle.exp (u x / m)) ^ m : Circle) = (θ x ^ m * Circle.exp (u x) : ℂ)
      rw [mul_zpow, ← Circle.exp_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 hm0)]
      rfl
    have hs : Function.Surjective r := fun w => by
      by_contra! hw
      obtain ⟨F, hF⟩ := Circle.exists_lift_of_forall_ne r w hw
      exact not_exists_eq_exp hq hd ⟨m • F, fun x => congrArg Subtype.val
        ((hr x).symm.trans (by rw [← hF, ← Circle.exp_zsmul]; rfl))⟩
    have h1 : ∀ x, r x ^ m = 1 → x ∈ q ⁻¹' {1} := fun x h => congrArg Subtype.val
      ((hr x).symm.trans h)
    have hf : (r '' (q ⁻¹' {1})).Countable := (countable_range fun k : ℤ =>
      Circle.exp (k * (2 * π) / m)).mono <| by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 (((Circle.exp_intCast_mul (Complex.arg (r x)) m).trans
        (by rw [Circle.exp_arg])).trans ((hr x).trans (Circle.ext hx)))
      exact ⟨k, (congrArg (fun t => Circle.exp (t / m)) hk.symm).trans (by
        rw [mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 hm0), Circle.exp_arg])⟩
    obtain ⟨x, hx⟩ := hs 1
    obtain ⟨y, hy⟩ := hs (Circle.exp (2 * π / m))
    have hxy := hf.isTotallyDisconnected _ subset_rfl (hc.image r r.continuous.continuousOn)
      (mem_image_of_mem r (h1 x (by rw [hx, one_zpow]))) (mem_image_of_mem r (h1 y (by
        rw [hy, ← Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 hm0),
          Circle.exp_two_pi])))
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 (hy.symm.trans (hxy.symm.trans hx))
    rw [div_eq_iff (Int.cast_ne_zero.2 hm0)] at hk
    have hkm : (k : ℝ) * m = 1 := mul_right_cancel₀ Real.two_pi_pos.ne' (by linarith)
    exact hm (Int.eq_one_or_neg_one_of_mul_eq_one (by exact_mod_cast (mul_comm _ _).trans hkm))
  have hmm : m * m = 1 := by rcases hm with rfl | rfl <;> rfl
  refine ⟨hq, hq1, fun η => ?_⟩
  obtain ⟨n, v, hv⟩ := hθ.exists_zpow η
  refine ⟨m * n, ⟨fun x => v x - (m * n : ℤ) * u x, by fun_prop⟩, fun x => congrArg Subtype.val
    (?_ : η x = Q x ^ (m * n) * Circle.exp (v x - (m * n : ℤ) * u x))⟩
  rw [show η x = Θ x ^ n * Circle.exp (v x) from Circle.ext (hv x),
    show Q x = Θ x ^ m * Circle.exp (u x) from Circle.ext (hu x), mul_zpow, ← zpow_mul, ← mul_assoc,
    hmm, one_mul, ← Circle.exp_intCast_mul, mul_assoc, ← Circle.exp_add, add_sub_cancel]

end Fibration

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡 3) ∞ M]

/-- A manifold with infinite cyclic first homology has a generator. -/
theorem exists_isCircleGenerator_of_mulEquiv {x₀ : M}
    (E : Abelianization (FundamentalGroup M x₀) ≃* Multiplicative ℤ) :
    ∃ θ : M → ℂ, IsCircleGenerator θ := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨f, hf, hfE⟩ := Manifold.exists_contMDiff_circle_fundamentalGroupEquiv_eq (I := 𝓡 3)
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 3) M)
    (E.toMonoidHom.comp (Abelianization.of (G := FundamentalGroup M x₀)))
  refine ⟨_, isCircleGenerator_of_forall hf x₀ fun φ => ?_⟩
  obtain ⟨m, hm⟩ := MonoidHom.exists_eq_zpow_of_bijective E.toMonoidHom E.bijective
    (Abelianization.lift φ)
  refine ⟨m, fun γ => ?_⟩
  rw [hfE, ← Abelianization.lift_apply_of φ γ, hm]
  rfl

/-- **A zero surgery has a generator.** -/
theorem exists_isCircleGenerator
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    {o : Manifold.Orientation (𝓡 3) M} (hz : T.IsZeroFramed)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 0)
      (fun _ => 1) o) : ∃ θ : M → ℂ, IsCircleGenerator θ := by
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  obtain ⟨E⟩ := hM.nonempty_abelianization_mulEquiv_zmod
    (T.isZeroFramed_iff_forall_hasFraming_zero.1 hz 0) x₀
  exact exists_isCircleGenerator_of_mulEquiv E

end FurtherTheorems.ZeroSurgery

end
