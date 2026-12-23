/-
A diffeomorphism which permutes the classes of disjoint curves is isotopic to one which permutes
the curves.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.NormalFormSmooth
import Canon.Lemmas.Surface.NormalCurveDisc
import Canon.Lemmas.Surface.SmoothPrimitive
import Canon.Surface.NielsenThurstonTypes.Proofs.ClosedReduction.Orbit

/-!
# Permuting curves exactly

A diffeomorphism of an oriented surface which carries each of finitely many disjoint smooth curves,
none of them contractible, to a curve freely homotopic to one of them is isotopic to a
diffeomorphism which permutes the curves.

## Main result

* `FurtherTheorems.FibredClass.exists_diffeomorph_permuting`.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Topology Surface

noncomputable section

namespace FurtherTheorems.FibredClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {m : ℕ} {γ : Fin m → ℝ → S}

/-- The curves of a system may be run backwards and renumbered. -/
theorem isCurveSystem_comp_mul (hγ : IsCurveSystem γ) {s : Fin m → Fin m} (hs : Injective s)
    {ε : Fin m → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    IsCurveSystem fun i t => γ (s i) (ε i * t) := by
  refine ⟨fun i => (hγ.contMDiff (s i)).comp (contDiff_const.mul contDiff_id).contMDiff,
    fun i t => ?_, fun i t => ?_, fun i j t t' h => ?_, fun i t => hγ.isInteriorPoint _ _⟩
  · rcases hε i with h | h
    · simpa [h] using hγ.periodic (s i) t
    · have := hγ.periodic (s i) (-t - 1)
      simp only [h]
      rw [show -1 * t = -t - 1 + 1 by ring, this]
      ring_nf
  · exact mfderiv_comp_mul_ne_zero (by rcases hε i with h | h <;> simp [h])
      ((hγ.contMDiff (s i)).mdifferentiableAt (by simp)) (hγ.mfderiv_ne_zero _ _)
  · obtain ⟨hij, k, hk⟩ := hγ.eq_imp _ _ _ _ h
    obtain rfl := hs hij
    rcases hε i with h | h
    · exact ⟨rfl, k, by simpa [h] using hk⟩
    · exact ⟨rfl, -k, by push_cast; linarith [show -t' = -t + k by simpa [h] using hk]⟩

/-- A diffeomorphism carries the curves of a system to a system. -/
theorem isCurveSystem_diffeomorph (hγ : IsCurveSystem γ) (h : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) :
    IsCurveSystem fun i t => h (γ i t) := by
  refine ⟨fun i => h.contMDiff.comp (hγ.contMDiff i), fun i t => congrArg h (hγ.periodic i t),
    fun i t h0 => ?_, fun i j t t' e => hγ.eq_imp i j t t' (h.injective e), fun i t => ?_⟩
  · have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (h ∘ γ i) t = 0 := h0
    rw [mfderiv_comp t (h.mdifferentiable (by simp) _)
      ((hγ.contMDiff i).mdifferentiableAt (by simp))] at h1
    refine hγ.mfderiv_ne_zero i t (ContinuousLinearMap.ext fun v => ?_)
    refine ((h.isLocalDiffeomorph (γ i t)).mfderivToContinuousLinearEquiv (by simp)).injective ?_
    rw [← ContinuousLinearEquiv.coe_coe, IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe]
    exact (DFunLike.congr_fun h1 v).trans (map_zero _).symm
  · exact ((h.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1 (hγ.isInteriorPoint i t)

variable [T2Space S]

/-- A curve of a system is parametrised by an embedded circle. -/
theorem exists_circleMap_curve (hγ : IsCurveSystem γ) (i : Fin m) :
    ∃ c : C(Circle, S), IsEmbedding c ∧ range c = range (γ i) ∧
      ∀ t : ℝ, c (Circle.exp (2 * Real.pi * t)) = γ i t := by
  obtain ⟨c, hc⟩ := exists_circleMap_of_periodic (hγ.contMDiff i).continuous (hγ.periodic i)
  have hsurj : ∀ z : Circle, ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = z := fun z => by
    obtain ⟨a, rfl⟩ := Circle.exp_surjective z
    exact ⟨a / (2 * Real.pi), congrArg Circle.exp (mul_div_cancel₀ a (by positivity))⟩
  refine ⟨c, (c.continuous.isClosedEmbedding fun z w h => ?_).isEmbedding, ?_, hc⟩
  · obtain ⟨s, rfl⟩ := hsurj z
    obtain ⟨t, rfl⟩ := hsurj w
    rw [hc, hc] at h
    obtain ⟨-, k, rfl⟩ := hγ.eq_imp _ _ _ _ h
    rw [mul_add, Circle.exp_add, mul_comm (2 * Real.pi) (k : ℝ), Circle.exp_int_mul_two_pi,
      mul_one]
  · rw [← (show Surjective fun t : ℝ => Circle.exp (2 * Real.pi * t) from hsurj).range_comp c]
    exact congrArg range (funext hc)

omit [T2Space S] in
/-- The map at a time of an isotopy of the surface. -/
def timeSlice (Φ : (ℝ × S) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × S))
    (hΦ : ∀ x, (Φ x).1 = x.1) (t : ℝ) : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S where
  toFun x := (Φ (t, x)).2
  invFun x := (Φ.symm (t, x)).2
  left_inv x := by
    dsimp only
    rw [show (t, (Φ (t, x)).2) = Φ (t, x) from Prod.ext (hΦ (t, x)).symm rfl, Φ.symm_apply_apply]
  right_inv x := by
    have h1 : (Φ.symm (t, x)).1 = t := by rw [← hΦ, Φ.apply_symm_apply]
    dsimp only
    rw [show (t, (Φ.symm (t, x)).2) = Φ.symm (t, x) from Prod.ext h1.symm rfl,
      Φ.apply_symm_apply]
  contMDiff_toFun := contMDiff_snd.comp (Φ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  contMDiff_invFun :=
    contMDiff_snd.comp (Φ.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- **Permuting curves exactly.**  Let a diffeomorphism carry each of finitely many disjoint smooth
curves, none of them contractible, to a curve freely homotopic to one of them, to different ones for
different curves.  It is isotopic to a diffeomorphism which permutes the curves. -/
theorem exists_diffeomorph_permuting (o : Manifold.Orientation (𝓡∂ 2) S) (hγ : IsCurveSystem γ)
    (hn : ∀ i, ¬ IsContractibleCurve (range (γ i))) (h : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S)
    {s : Fin m → Fin m} (hs : Injective s)
    (hh : ∀ i, CurveHomotopic (h '' range (γ i)) (range (γ (s i)))) :
    ∃ (p : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (G : I → S ≃ₜ S), Continuous (fun q : I × S => G q.1 q.2) ∧
      G 0 = Homeomorph.refl S ∧ (∀ x, p x = G 1 (h x)) ∧
        ∃ r : Equiv.Perm (Fin m), ∀ i, p '' range (γ i) = range (γ (r i)) := by
  have hγ₁ := isCurveSystem_diffeomorph hγ h
  have hr₁ : ∀ i, range (fun t => h (γ i t)) = h '' range (γ i) := fun i => range_comp h (γ i)
  choose c hc hcr hct using exists_circleMap_curve hγ₁
  choose d hd hdr hdt using exists_circleMap_curve hγ
  choose ε hε hH using fun i => exists_loopHomotopic_of_curveHomotopic (hh i) (hc i)
    ((hcr i).trans (hr₁ i)) (hd (s i)) (hdr (s i))
  have hγ₂ := isCurveSystem_comp_mul hγ hs hε
  obtain ⟨-, Φ, hΦ, hΦ0, hΦ1⟩ := hγ₁.smoothIsotopic_of_forall_not_loopHomotopic o hγ₂
    (fun i x hx => hn i ⟨d i, hd i, hdr i, h.symm x, by
      refine (hx.comp h.symm.continuous).homotopic (c := d i) (c' := ContinuousMap.const _ _)
        (fun t => ?_) fun t => rfl
      simp [hdt]⟩)
    fun i => by simpa only [hct, hdt] using hH i
  let T := timeSlice Φ hΦ
  have hTc : Continuous fun q : I × S => T q.1 q.2 := continuous_snd.comp (Φ.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have hsmooth := hγ.isSmoothSimpleClosedCurve
  have hr₂ : ∀ i, range (fun t => γ (s i) (ε i * t)) = range (γ (s i)) := fun i =>
    (mul_left_surjective₀ (by rcases hε i with h | h <;> simp [h])).range_comp (γ (s i))
  have hU : (h.trans (T 1)) '' (⋃ i, range (γ i)) = ⋃ i, range (γ i) := by
    have h1 : (fun x => (Φ (1, x)).2) '' (⋃ i, h '' range (γ i)) = ⋃ i, range (γ (s i)) := by
      simpa only [hr₁, hr₂] using hΦ1
    rw [← image_iUnion, (Finite.injective_iff_surjective.1 hs).iUnion_comp
      fun i => range (γ i)] at h1
    exact (image_comp (fun x => (Φ (1, x)).2) h _).trans h1
  have hp : ∀ i, ∃ j, (h.trans (T 1)) '' range (γ i) = range (γ j) := fun i =>
    IsSmoothSimpleClosedCurve.exists_eq_of_subset_iUnion hsmooth hγ.pairwise_disjoint_range
      ((hsmooth i).image _) ((image_mono (subset_iUnion _ i)).trans hU.subset)
  choose r hr using hp
  have hinj : Injective r := fun i j hij => by
    have h1 : range (γ i) = range (γ j) :=
      image_injective.2 (h.trans (T 1)).injective ((hr i).trans (hij ▸ (hr j).symm))
    exact (hγ.eq_imp i j 0 _ (h1.subset (mem_range_self 0)).choose_spec.symm).1
  exact ⟨h.trans (T 1), fun t => (T t).toHomeomorph, hTc,
    Homeomorph.ext fun x => congrArg Prod.snd (hΦ0 x), fun x => rfl,
    Equiv.ofBijective r (Finite.injective_iff_bijective.1 hinj), hr⟩

end FurtherTheorems.FibredClass
