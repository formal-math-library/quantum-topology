/-
The local estimates for a thickened slice.
-/
import Canon.Lemmas.Goldman.Ergodicity.MassBound.Thickening
import Canon.Goldman.LiouvilleMeasure
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The local estimates for a thickened slice

Near a parameter where the density of the pairing is not zero the thickened slice is a local
diffeomorphism onto tuples.  Its relator stays within a multiple of `‖w‖` of the centre, and the
Haar measure of its part over `B r × K × B ε` is at least a multiple of `r ^ k * ε ^ k` times the
integral of the density over `K`, with constants that do not depend on the slice.

The comparison of the density with the Jacobian of the frame and that of Haar measure with
Lebesgue measure in the chart are hypotheses here.

## Main results

* `Goldman.thickFrame_comp`: the frame for another choice of the right inverse.
* `Goldman.exists_thickening_estimates`: the estimates.
-/

open Filter Function MeasureTheory Set Metric LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

universe u

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type} [Group π] {g : ℕ} {C : Submodule ℝ E}

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- Composing `s` with an endomorphism composes the frame with it. -/
theorem thickFrame_comp {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : π ≃* SurfaceGroup g) (σ : Q → (π →* G)) (q : Q)
    (s : C →L[ℝ] (Fin g ⊕ Fin g → E)) (A : C →L[ℝ] C) :
    thickFrame e σ q (s ∘L A) = thickFrame e σ q s ∘L
      (ContinuousLinearMap.id ℝ C).prodMap ((ContinuousLinearMap.id ℝ Q).prodMap A) := by
  ext v i <;> simp [thickFrame]

omit [FiniteDimensional ℝ E] in
/-- Absolute values of determinants are multiplicative. -/
private theorem abs_det_comp {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (a b : V →L[ℝ] V) : |(a ∘L b).det| = |a.det| * |b.det| := by
  simp [ContinuousLinearMap.det, abs_mul]

/-- The relator differential at the values of a representation on the generators. -/
private abbrev relatorMap (e : π ≃* SurfaceGroup g) (φ : π →* G) :
    (Fin g → E) × (Fin g → E) →ₗ[ℝ] E :=
  relatorDifferential ((chartAdRep 𝓘(ℝ, E)).comp
      (translatedFamily 𝓘(ℝ, E) (genValues e φ) (basePoint 𝓘(ℝ, E) g G)))
    (fun i => FreeGroup.of (Sum.inl i)) (fun i => FreeGroup.of (Sum.inr i))

/-- The derivative of `fun a => x i * param (a i)`, translated to the identity from the right. -/
private def tupleDeriv (x : Fin g ⊕ Fin g → G) (a : Fin g ⊕ Fin g → E) :
    (Fin g ⊕ Fin g → E) →L[ℝ] (Fin g ⊕ Fin g → E) :=
  ContinuousLinearMap.pi fun i =>
    (chartAd 𝓘(ℝ, E) (x i * param 𝓘(ℝ, E) G (a i)) ∘L chartLogDeriv 𝓘(ℝ, E) G (a i)) ∘L
      ContinuousLinearMap.proj i

/-- The Jacobian of the translated chart is bounded at the origin. -/
private theorem exists_abs_det_tupleDeriv_le [CompactSpace G] [T2Space G] :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x : Fin g ⊕ Fin g → G,
      |(tupleDeriv x (basePoint 𝓘(ℝ, E) g G)).det| ≤ C₂ := by
  have h : Continuous fun x : Fin g ⊕ Fin g → G => (tupleDeriv x (basePoint 𝓘(ℝ, E) g G)).det := by
    refine ContinuousLinearMap.continuous_det.comp (continuous_clm_apply.2 fun v => ?_)
    refine continuous_pi fun i => ?_
    simp only [tupleDeriv, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply]
    have ho : ∀ x : Fin g ⊕ Fin g → G,
        x i * param 𝓘(ℝ, E) G (basePoint 𝓘(ℝ, E) g G i) = x i := fun x => by
      rw [show param 𝓘(ℝ, E) G (basePoint 𝓘(ℝ, E) g G i) = 1 from param_origin _, mul_one]
    simp only [ho]
    exact (continuous_chartAd.comp (continuous_apply i)).clm_apply continuous_const
  obtain ⟨C₂, hC₂⟩ := (isCompact_range h).isBounded.exists_norm_le
  exact ⟨max C₂ 0, le_max_right _ _, fun x => (hC₂ _ ⟨x, rfl⟩).trans (le_max_left _ _)⟩

/-- Around a point where the differential is invertible a smooth map between tuples is injective
and scales the measure by about its Jacobian. -/
private theorem eventually_measure_image_ge {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (ν : Measure V)
    [ν.IsAddHaarMeasure] {f : V → V} {x : V} (hf : ContDiffAt ℝ ∞ f x)
    (hdet : (fderiv ℝ f x).det ≠ 0) :
    ∀ᶠ O in (𝓝 x).smallSets, ∀ S ⊆ O, MeasurableSet S → MeasurableSet (f '' S) ∧
      ENNReal.ofReal (|(fderiv ℝ f x).det| / 2) * ν S ≤ ν (f '' S) := by
  have h1 : ContDiffAt ℝ 1 f x := hf.of_le (by simp)
  let f' : V ≃L[ℝ] V :=
    (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap ((Module.End.isUnit_iff _).1
      ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)))).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt f (f' : V →L[ℝ] V) x :=
    (h1.hasStrictFDerivAt one_ne_zero).congr_fderiv (ContinuousLinearMap.ext fun v => rfl)
  set F := hstrict.toOpenPartialHomeomorph f
  have hd : ∀ᶠ y in 𝓝 x, y ∈ F.source ∧ HasFDerivAt f (fderiv ℝ f y) y ∧
      |(fderiv ℝ f x).det| / 2 ≤ |(fderiv ℝ f y).det| := by
    refine (F.open_source.eventually_mem hstrict.mem_toOpenPartialHomeomorph_source).and
      (((h1.eventually (by simp)).mono fun y hy =>
        (hy.differentiableAt one_ne_zero).hasFDerivAt).and ?_)
    refine (continuousAt_const (y := |(fderiv ℝ f x).det| / 2)).eventually_lt
      ((ContinuousLinearMap.continuous_det.continuousAt.comp
        (h1.continuousAt_fderiv one_ne_zero)).abs) (half_lt_self (abs_pos.2 hdet)) |>.mono
          fun y hy => hy.le
  refine (eventually_smallSets_forall.2 hd).mono fun O hO S hS hSm => ?_
  have hS' : ∀ y ∈ S, y ∈ F.source ∧ HasFDerivAt f (fderiv ℝ f y) y ∧
      |(fderiv ℝ f x).det| / 2 ≤ |(fderiv ℝ f y).det| := fun y hy => hO y (hS hy)
  have hinj : InjOn f S := fun a ha b hb hab => F.injOn (hS' a ha).1 (hS' b hb).1 hab
  have hder : ∀ y ∈ S, HasFDerivWithinAt f (fderiv ℝ f y) S y := fun y hy =>
    (hS' y hy).2.1.hasFDerivWithinAt
  refine ⟨measurable_image_of_fderivWithin hSm hder hinj, ?_⟩
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image ν hSm hder hinj, ← setLIntegral_const]
  exact setLIntegral_mono' hSm fun y hy => ENNReal.ofReal_le_ofReal (hS' y hy).2.2

variable [CompactSpace G] [T2Space G] [MeasurableSpace G]
  (e : π ≃* SurfaceGroup g) {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
  (Bc : E →L[ℝ] E →L[ℝ] ℝ) {c : π × π →₀ ℤ} {d : ℕ}
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hnd : ∀ a, (∀ b, Bc a b = 0) → a = 0)
  (hCo : C = Bc.toBilinForm.orthogonal (centerSubmodule 𝓘(ℝ, E) G))
  (Lp : (Fin g ⊕ Fin g → E) ≃L[ℝ] C × (EuclideanSpace ℝ (Fin d) × C))
  {κ : ℝ} (hκ : 0 ≤ κ)
  (hframe : ∀ (σ : EuclideanSpace ℝ (Fin d) → (π →* G)) (q : EuclideanSpace ℝ (Fin d)),
    (∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ (fun z => σ z γ) q) →
    ∀ s : C →L[ℝ] (Fin g ⊕ Fin g → E),
      (∀ w : C, relatorDifferential ((chartAdRep 𝓘(ℝ, E)).comp
          (translatedFamily 𝓘(ℝ, E) (genValues e (σ q)) (basePoint 𝓘(ℝ, E) g G)))
        (fun i => FreeGroup.of (Sum.inl i)) (fun i => FreeGroup.of (Sum.inr i))
        (fun i => s w (Sum.inl i), fun i => s w (Sum.inr i)) = w) →
      pairingDensity 𝓘(ℝ, E) B c σ q ≤
        κ * |(thickFrame e σ q s ∘L (Lp : (Fin g ⊕ Fin g → E) →L[ℝ] _)).det|)
  [MeasurableSpace E] [BorelSpace E] (μ : Measure G) (νI : Measure (Fin g ⊕ Fin g → E))
  [νI.IsAddHaarMeasure] {a : ℝ≥0∞} (ha0 : a ≠ 0) (ha1 : a ≠ ⊤)
  {W : Set (Fin g ⊕ Fin g → E)} (hW : W ∈ 𝓝 (basePoint 𝓘(ℝ, E) g G))
  (hchart : ∀ (x : Fin g ⊕ Fin g → G) (S : Set (Fin g ⊕ Fin g → E)), MeasurableSet S → S ⊆ W →
    a * νI S ≤ Measure.pi (fun _ : Fin g ⊕ Fin g => μ)
      ((fun ξ i => x i * param 𝓘(ℝ, E) G (ξ i)) '' S))

include Bc hB hsym hnd hCo hκ hframe νI ha0 ha1 hW hchart in
/-- **The local estimates** for a thickened slice at a parameter with non-zero density. -/
theorem exists_thickening_estimates [PreconnectedSpace G] :
    ∃ (A : ℝ≥0) (L : ℝ), 0 < L ∧
      ∀ (D : Set (EuclideanSpace ℝ (Fin d))) (σ : EuclideanSpace ℝ (Fin d) → (π →* G)), IsOpen D →
      (∀ q ∈ D, ∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ (fun z => σ z γ) q) →
      (∀ q ∈ D, σ q ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) →
      ∀ q₀ ∈ D, pairingDensity 𝓘(ℝ, E) B c σ q₀ ≠ 0 →
        ∃ (U : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ)
          (y : EuclideanSpace ℝ (Fin d) × C → (Fin g ⊕ Fin g → G)),
          IsOpen U ∧ q₀ ∈ U ∧ U ⊆ D ∧ 0 < δ ∧ ContinuousOn y (U ×ˢ closedBall 0 δ) ∧
          (∀ q ∈ U, y (q, 0) = genValues e (σ q)) ∧
          (∀ q ∈ U, ∀ w : C, ‖w‖ ≤ δ →
            FreeGroup.lift (y (q, w)) (freeRelator g) ∈ adjointBall E (L * ‖w‖)) ∧
          ∀ K ⊆ U, MeasurableSet K → ∀ r ε : ℝ, 0 ≤ r → r ≤ δ → 0 ≤ ε → ε ≤ δ →
            ENNReal.ofReal (r ^ Module.finrank ℝ C * ε ^ Module.finrank ℝ C) *
                ∫⁻ q in K, ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c σ q) ≤
              A * Measure.pi (fun _ : Fin g ⊕ Fin g => μ) (thickening C y K r ε) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  -- the measures
  let νC : Measure C := Measure.addHaar
  set νP := νC.prod ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod νC)
  have : νP.IsAddHaarMeasure :=
    have : ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod νC).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure _ _
    Measure.prod.instIsAddHaarMeasure _ _
  set cP : ℝ≥0 := Measure.addHaarScalarFactor (νI.map Lp) νP
  have hcP : νI.map Lp = cP • νP := Measure.isAddLeftInvariant_eq_smul _ _
  have hcP0 : cP ≠ 0 := (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  set v := νC (closedBall 0 1)
  have hv0 : v ≠ 0 := (measure_closedBall_pos νC 0 one_pos).ne'
  have hv1 : v ≠ ⊤ := measure_closedBall_lt_top.ne
  set k := Module.finrank ℝ C
  have hball : ∀ r : ℝ, 0 ≤ r → νC (closedBall 0 r) = ENNReal.ofReal (r ^ k) * v :=
    fun r hr => Measure.addHaar_closedBall' νC 0 hr
  set Y := a * cP * v * v with hY
  have hY0 : Y ≠ 0 := by simp [hY, ha0, hcP0, hv0]
  have hY1 : Y ≠ ⊤ := by
    simp [hY, ENNReal.mul_eq_top, ha1, hv1]
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_abs_det_tupleDeriv_le (E := E) (G := G) (g := g)
  let Ψ : E → E →L[ℝ] E := fun b => chartAd 𝓘(ℝ, E) (param 𝓘(ℝ, E) G b)
  set o := origin 𝓘(ℝ, E) G
  set L := ‖fderiv ℝ Ψ o ∘L C.subtypeL‖ + 1 with hL
  refine ⟨(ENNReal.ofReal (8 * κ * (C₂ + 1)) * Y⁻¹).toNNReal, L, by positivity,
    fun D σ hD hsm hmin q₀ hq₀ hne => ?_⟩
  -- the right inverse at the point
  have hrange : ∀ q ∈ D, LinearMap.range (relatorMap (E := E) e (σ q)) = C := fun q hq => by
    rw [hCo]
    exact range_relatorDifferential_eq 𝓘(ℝ, E) Bc hB hsym hnd _
      ((mem_minimalInfinitesimalCentralizer_iff e (σ q)).1 (hmin q hq))
  obtain ⟨S₀, hS₀⟩ := LinearMap.exists_rightInverse_of_surjective
    ((relatorMap (E := E) e (σ q₀)).codRestrict C fun z =>
      hrange q₀ hq₀ ▸ LinearMap.mem_range_self _ z)
    (LinearMap.range_eq_top.2 fun w => by
      obtain ⟨z, hz⟩ := (SetLike.ext_iff.1 (hrange q₀ hq₀) (w : E)).2 w.2
      exact ⟨z, Subtype.ext hz⟩)
  let s₀ : C →L[ℝ] (Fin g ⊕ Fin g → E) := LinearMap.toContinuousLinearMap
    { toFun := fun w => Sum.elim (S₀ w).1 (S₀ w).2
      map_add' := fun w w' => by funext i; cases i <;> simp
      map_smul' := fun t w => by funext i; cases i <;> simp }
  let R : EuclideanSpace ℝ (Fin d) × C → G :=
    fun p => FreeGroup.lift (thickTuple e σ s₀ p) (freeRelator g)
  have hRsm : ∀ q ∈ D, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × C) 𝓘(ℝ, E) ∞ R (q, 0) :=
    fun q hq => contMDiffAt_lift_thickTuple e (hsm q hq) s₀ _
  obtain ⟨PC, hPC⟩ := C.subtype.exists_leftInverse_of_injective C.ker_subtype
  let A : EuclideanSpace ℝ (Fin d) → C →L[ℝ] C := fun q => LinearMap.toContinuousLinearMap PC ∘L
    rightLogDeriv 𝓘(ℝ, E) R (q, 0) ∘L ContinuousLinearMap.inr ℝ _ C
  have hA : ∀ q ∈ D, ∀ w, (A q w : E) =
      relatorMap e (σ q) (fun i => s₀ w (Sum.inl i), fun i => s₀ w (Sum.inr i)) := fun q hq w => by
    show ((PC (rightLogDeriv 𝓘(ℝ, E) R (q, 0) (0, w)) : C) : E) = _
    rw [rightLogDeriv_lift_thickTuple e (hsm q hq) s₀ w]
    set z := relatorMap (E := E) e (σ q) (fun i => s₀ w (Sum.inl i), fun i => s₀ w (Sum.inr i))
    have hz : z ∈ C := hrange q hq ▸ LinearMap.mem_range_self _ _
    exact congrArg Subtype.val (LinearMap.congr_fun hPC ⟨z, hz⟩)
  have hA0 : A q₀ = ContinuousLinearMap.id ℝ C := ContinuousLinearMap.ext fun w => Subtype.ext <| by
    rw [hA q₀ hq₀]
    exact congrArg Subtype.val (LinearMap.congr_fun hS₀ w)
  have hAc : ContinuousAt A q₀ := by
    have h : ContinuousAt (fun q : EuclideanSpace ℝ (Fin d) =>
        rightLogDeriv 𝓘(ℝ, E) R (q, 0)) q₀ :=
      ContinuousAt.comp (f := fun q : EuclideanSpace ℝ (Fin d) => (q, (0 : C))) (x := q₀)
        (contDiffAt_rightLogDeriv 𝓘(ℝ, E) (hRsm q₀ hq₀)).continuousAt
        (continuousAt_id.prodMk continuousAt_const)
    exact continuousAt_const.clm_comp (h.clm_comp continuousAt_const)
  let M : EuclideanSpace ℝ (Fin d) → (Fin g ⊕ Fin g → E) →L[ℝ] (Fin g ⊕ Fin g → E) := fun q =>
    (Lp.symm : _ →L[ℝ] (Fin g ⊕ Fin g → E)) ∘L
      ((ContinuousLinearMap.id ℝ C).prodMap
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prodMap (A q))) ∘L
        (Lp : (Fin g ⊕ Fin g → E) →L[ℝ] _)
  have hM : ∀ᶠ q in 𝓝 q₀, (1 / 2 : ℝ) ≤ |(M q).det| ∧
      A q ∈ range ((↑) : (C ≃L[ℝ] C) → C →L[ℝ] C) := by
    refine Eventually.and ?_ (hAc.preimage_mem_nhds
      (ContinuousLinearEquiv.isOpen.mem_nhds ⟨ContinuousLinearEquiv.refl ℝ C, hA0.symm⟩))
    have hM0 : M q₀ = ContinuousLinearMap.id ℝ _ := by
      simp only [M, hA0]
      ext1 z
      simp
    have hc : ContinuousAt M q₀ := continuousAt_clm_apply.2 fun z => by
      simp only [M, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map]
      exact Lp.symm.continuous.continuousAt.comp
        (continuousAt_const.prodMk (continuousAt_const.prodMk
          (hAc.clm_apply continuousAt_const)))
    refine ((continuousAt_const (y := (1 / 2 : ℝ))).eventually_lt
      ((ContinuousLinearMap.continuous_det.continuousAt.comp hc).abs) ?_).mono fun q hq => hq.le
    rw [comp_apply, hM0]
    simp [ContinuousLinearMap.det]
    norm_num
  -- the thickened slice in the chart
  let x₀ := genValues e (σ q₀)
  let F : (Fin g ⊕ Fin g → E) → (Fin g ⊕ Fin g → E) := fun ξ i =>
    chart 𝓘(ℝ, E) G ((x₀ i)⁻¹ * thickMap e σ s₀ (Lp ξ) i)
  let ξ : EuclideanSpace ℝ (Fin d) → (Fin g ⊕ Fin g → E) := fun q => Lp.symm (0, q, 0)
  have hξc : Continuous ξ := Lp.symm.continuous.comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hone : ∀ i, (x₀ i)⁻¹ * thickMap e σ s₀ (Lp (ξ q₀)) i = 1 := fun i => by
    simp [ξ, x₀, thickMap, (rightLogDeriv_transversal (G := G) C).2.1]
  have hsrc : ∀ᶠ z in 𝓝 (ξ q₀), ∀ i,
      (x₀ i)⁻¹ * thickMap e σ s₀ (Lp z) i ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).source :=
    eventually_all.2 fun i => eventually_mem_chart 𝓘(ℝ, E) (continuousAt_const.mul
      ((contMDiffAt_thickMap e (hsm q₀ hq₀) s₀ i).continuousAt.comp_of_eq
        Lp.continuous.continuousAt (by simp [ξ]))) (hone i)
  have hFsm : ∀ q ∈ D, (∀ i, (x₀ i)⁻¹ * thickMap e σ s₀ (Lp (ξ q)) i ∈
      (extChartAt 𝓘(ℝ, E) (1 : G)).source) → ContDiffAt ℝ ∞ F (ξ q) ∧
        tupleDeriv x₀ (F (ξ q)) ∘L fderiv ℝ F (ξ q) =
          thickFrame e σ q s₀ ∘L (Lp : (Fin g ⊕ Fin g → E) →L[ℝ] _) := by
    intro q hq hs
    have hsm' : ∀ i, ContMDiffAt 𝓘(ℝ, Fin g ⊕ Fin g → E) 𝓘(ℝ, E) ∞
        (fun z => thickMap e σ s₀ (Lp z) i) (ξ q) := fun i =>
      ContMDiffAt.comp (ξ q) (g := fun p => thickMap e σ s₀ p i) (f := Lp)
        (by rw [show Lp (ξ q) = (0, q, 0) from Lp.apply_symm_apply _]
            exact contMDiffAt_thickMap e (hsm q hq) s₀ i)
        Lp.contDiff.contDiffAt.contMDiffAt
    have hFi : ∀ i, ContDiffAt ℝ ∞ (fun z => F z i) (ξ q) := fun i =>
      contDiffAt_chart_comp 𝓘(ℝ, E) (contMDiffAt_const.mul (hsm' i))
        (by rw [← extChartAt_source 𝓘(ℝ, E)]; exact hs i)
    refine ⟨contDiffAt_pi.2 hFi, ContinuousLinearMap.ext fun z => funext fun i => ?_⟩
    have h1 := rightLogDeriv_comp 𝓘(ℝ, E) (y := fun p => thickMap e σ s₀ p i) (f := Lp)
      (q := ξ q) (by rw [show Lp (ξ q) = (0, q, 0) from Lp.apply_symm_apply _]
                     exact contMDiffAt_thickMap e (hsm q hq) s₀ i) Lp.differentiableAt
    rw [show Lp (ξ q) = (0, q, 0) from Lp.apply_symm_apply _, Lp.fderiv,
      rightLogDeriv_thickMap e (hsm q hq) s₀ i] at h1
    have h2 : logDeriv 𝓘(ℝ, E) (fun z => (x₀ i)⁻¹ * thickMap e σ s₀ (Lp z) i) (ξ q) =
        chartLogDeriv 𝓘(ℝ, E) G (F (ξ q) i) ∘L fderiv ℝ (fun z => F z i) (ξ q) :=
      logDeriv_eq_chartLogDeriv_comp 𝓘(ℝ, E) (contMDiffAt_const.mul (hsm' i)) (hs i)
    rw [ChartCalculus.logDeriv_const_mul] at h2
    have h3 := DFunLike.congr_fun h1 z
    rw [rightLogDeriv, h2] at h3
    show chartAd 𝓘(ℝ, E) (x₀ i * param 𝓘(ℝ, E) G (F (ξ q) i))
      (chartLogDeriv 𝓘(ℝ, E) G (F (ξ q) i) (fderiv ℝ F (ξ q) z i)) = _
    rw [show x₀ i * param 𝓘(ℝ, E) G (F (ξ q) i) = thickMap e σ s₀ (Lp (ξ q)) i by
      rw [show param 𝓘(ℝ, E) G (F (ξ q) i) = (x₀ i)⁻¹ * thickMap e σ s₀ (Lp (ξ q)) i from
        (extChartAt 𝓘(ℝ, E) (1 : G)).left_inv (hs i), mul_inv_cancel_left]]
    rw [fderiv_apply ((contDiffAt_pi.2 hFi).differentiableAt (by simp))] at h3
    exact h3
  have hF₀ := hFsm q₀ hq₀ hsrc.self_of_nhds
  have hFbase : F (ξ q₀) = basePoint 𝓘(ℝ, E) g G :=
    funext fun i => congrArg (chart 𝓘(ℝ, E) G) (hone i)
  -- the density near the point
  have hden : ∀ q ∈ D, A q ∈ range ((↑) : (C ≃L[ℝ] C) → C →L[ℝ] C) →
      (1 / 2 : ℝ) ≤ |(M q).det| → pairingDensity 𝓘(ℝ, E) B c σ q ≤
        2 * κ * |(thickFrame e σ q s₀ ∘L (Lp : (Fin g ⊕ Fin g → E) →L[ℝ] _)).det| := by
    intro q hq ⟨T, hT⟩ hdet
    have hsq := hframe σ q (hsm q hq) (s₀ ∘L (T.symm : C →L[ℝ] C)) fun w => by
      refine (hA q hq (T.symm w)).symm.trans ?_
      rw [← hT]
      simp
    refine hsq.trans ?_
    have hs : thickFrame e σ q s₀ ∘L (Lp : (Fin g ⊕ Fin g → E) →L[ℝ] _) =
        (thickFrame e σ q (s₀ ∘L (T.symm : C →L[ℝ] C)) ∘L
          (Lp : (Fin g ⊕ Fin g → E) →L[ℝ] _)) ∘L M q := by
      have hs₀ : s₀ = (s₀ ∘L (T.symm : C →L[ℝ] C)) ∘L A q := by
        rw [← hT]; ext w; simp
      conv_lhs => rw [hs₀, thickFrame_comp]
      ext z i
      simp [M]
    rw [hs, abs_det_comp, mul_comm 2 κ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    nlinarith [abs_nonneg (thickFrame e σ q (s₀ ∘L (T.symm : C →L[ℝ] C)) ∘L
      (Lp : (Fin g ⊕ Fin g → E) →L[ℝ] _)).det]
  set h₀ := |(fderiv ℝ F (ξ q₀)).det| with hh₀
  have hdet0 : (fderiv ℝ F (ξ q₀)).det ≠ 0 := fun h => hne <| le_antisymm (by
    refine (hden q₀ hq₀ ⟨ContinuousLinearEquiv.refl ℝ C, hA0.symm⟩ (by
      simpa using hM.self_of_nhds.1)).trans (le_of_eq ?_)
    rw [← hF₀.2, abs_det_comp, h, abs_zero, mul_zero, mul_zero])
    (Real.sqrt_nonneg _)
  have hsmall : ∀ᶠ q in 𝓝 q₀, q ∈ D ∧ pairingDensity 𝓘(ℝ, E) B c σ q ≤
      4 * κ * (C₂ + 1) * h₀ := by
    have hc : ContinuousAt (fun q => (tupleDeriv x₀ (F (ξ q))).det) q₀ := by
      refine ContinuousLinearMap.continuous_det.continuousAt.comp
        (continuousAt_clm_apply.2 fun z => continuousAt_pi.2 fun i => ?_)
      have hb : ContinuousAt (fun q => F (ξ q) i) q₀ :=
        (continuous_apply i).continuousAt.comp
          ((hF₀.1.continuousAt).comp hξc.continuousAt)
      have hs : F (ξ q₀) i = o := by rw [hFbase]
      have hp : ContinuousAt (fun b => chartAd 𝓘(ℝ, E) (x₀ i * param 𝓘(ℝ, E) G b) ∘L
          chartLogDeriv 𝓘(ℝ, E) G b) (F (ξ q₀) i) := by
        rw [hs]
        have hp := contMDiffAt_param 𝓘(ℝ, E) (mem_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G))
        exact (contDiffAt_chartAd 𝓘(ℝ, E) (contMDiffAt_const.mul hp)).continuousAt.clm_comp
          (contDiffAt_logDeriv 𝓘(ℝ, E) hp).continuousAt
      exact (ContinuousAt.comp (f := fun q => F (ξ q) i) hp hb).clm_apply continuousAt_const
    have h1 : ∀ᶠ q in 𝓝 q₀, |(tupleDeriv x₀ (F (ξ q))).det| < C₂ + 1 := by
      refine hc.abs.eventually_lt continuousAt_const ?_
      rw [hFbase]
      linarith [hC₂ x₀]
    have h2 : ∀ᶠ q in 𝓝 q₀, |(fderiv ℝ F (ξ q)).det| < 2 * h₀ := by
      refine (ContinuousLinearMap.continuous_det.continuousAt.comp
        (((hF₀.1.of_le (m := 1) (by simp)).continuousAt_fderiv one_ne_zero).comp
          hξc.continuousAt)).abs.eventually_lt continuousAt_const ?_
      simp only [comp_apply, ← hh₀]
      linarith [abs_pos.2 hdet0]
    filter_upwards [hM, hD.mem_nhds hq₀, hξc.continuousAt.eventually hsrc, h1, h2]
      with q hMq hqD hsq hq1 hq2
    refine ⟨hqD, (hden q hqD hMq.2 hMq.1).trans ?_⟩
    rw [← (hFsm q hqD hsq).2, abs_det_comp,
      show 4 * κ * (C₂ + 1) * h₀ = 2 * κ * ((C₂ + 1) * (2 * h₀)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hq1.le hq2.le (abs_nonneg _) (by linarith))
      (by linarith)
  -- the relator near the point
  let φ : EuclideanSpace ℝ (Fin d) × C → E →L[ℝ] E := fun p => chartAd 𝓘(ℝ, E) (R p)
  have hR1 : ∀ q, R (q, 0) = 1 := fun q => by
    show FreeGroup.lift (thickTuple e σ s₀ (q, 0)) _ = 1
    rw [thickTuple_zero, lift_genValues_freeRelator]
  have hφ : ContDiffAt ℝ ∞ φ (q₀, 0) := contDiffAt_chartAd 𝓘(ℝ, E) (hRsm q₀ hq₀)
  have hφd : ‖fderiv ℝ φ (q₀, 0) ∘L ContinuousLinearMap.inr ℝ _ C‖ < L := by
    have hc : DifferentiableAt ℝ (fun p => chart 𝓘(ℝ, E) G (R p)) (q₀, 0) :=
      (contDiffAt_chart_comp_of_eq_one 𝓘(ℝ, E) (hRsm q₀ hq₀) (hR1 _)).differentiableAt (by simp)
    have heq : φ =ᶠ[𝓝 (q₀, 0)] Ψ ∘ fun p => chart 𝓘(ℝ, E) G (R p) := by
      filter_upwards [eventually_mem_chart 𝓘(ℝ, E) (hRsm q₀ hq₀).continuousAt (hR1 _)] with p hp
      show chartAd 𝓘(ℝ, E) (R p) = chartAd 𝓘(ℝ, E) (param 𝓘(ℝ, E) G (chart 𝓘(ℝ, E) G (R p)))
      rw [show param 𝓘(ℝ, E) G (chart 𝓘(ℝ, E) G (R p)) = R p from
        (extChartAt 𝓘(ℝ, E) (1 : G)).left_inv hp]
    have hΨ : DifferentiableAt ℝ Ψ (chart 𝓘(ℝ, E) G (R (q₀, 0))) := by
      rw [hR1]
      exact (contDiffAt_chartAd 𝓘(ℝ, E) (contMDiffAt_param 𝓘(ℝ, E)
        (mem_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G)))).differentiableAt (by simp)
    have hd : fderiv ℝ φ (q₀, 0) ∘L ContinuousLinearMap.inr ℝ _ C =
        fderiv ℝ Ψ o ∘L C.subtypeL := ContinuousLinearMap.ext fun w => by
      rw [heq.fderiv_eq, fderiv_comp (f := fun p => chart 𝓘(ℝ, E) G (R p)) (q₀, (0 : C)) hΨ hc,
        hR1]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        Submodule.subtypeL_apply]
      congr 1
      have h : rightLogDeriv 𝓘(ℝ, E) R (q₀, 0) (0, w) = _ :=
        rightLogDeriv_lift_thickTuple e (hsm q₀ hq₀) s₀ w
      rw [rightLogDeriv, hR1, chartAd_one, ContinuousLinearMap.id_comp,
        logDeriv_of_eq_one 𝓘(ℝ, E) (x := R) (hR1 _)] at h
      rw [h, ← hA q₀ hq₀, hA0]
      rfl
    rw [hd, hL]
    linarith
  have hrel : ∀ᶠ p : EuclideanSpace ℝ (Fin d) × C in 𝓝 (q₀, 0), HasFDerivAt φ (fderiv ℝ φ p) p ∧
      ‖fderiv ℝ φ p ∘L ContinuousLinearMap.inr ℝ _ C‖ ≤ L := by
    have h1 : ContDiffAt ℝ 1 φ (q₀, 0) := hφ.of_le (by simp)
    refine ((h1.eventually (by simp)).mono fun p hp =>
      (hp.differentiableAt one_ne_zero).hasFDerivAt).and ?_
    exact ((((h1.continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const).norm).eventually_lt
      continuousAt_const hφd).mono fun p hp => hp.le
  -- the measure of images near the point
  obtain ⟨O, hO, hOimg⟩ := eventually_smallSets.1
    (eventually_measure_image_ge νI hF₀.1 hdet0)
  have hbox : ∀ᶠ p : C × (EuclideanSpace ℝ (Fin d) × C) in 𝓝 (0, q₀, 0),
      Lp.symm p ∈ O ∧ F (Lp.symm p) ∈ W ∧
        ∀ i, (x₀ i)⁻¹ * thickMap e σ s₀ p i ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).source := by
    have h : ∀ᶠ z in 𝓝 (ξ q₀), z ∈ O ∧ F z ∈ W ∧ ∀ i,
        (x₀ i)⁻¹ * thickMap e σ s₀ (Lp z) i ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).source :=
      (show ∀ᶠ z in 𝓝 (ξ q₀), z ∈ O from hO).and
        ((hF₀.1.continuousAt.eventually
          (show ∀ᶠ a in 𝓝 (F (ξ q₀)), a ∈ W from hFbase.symm ▸ hW)).and hsrc)
    exact (Lp.symm.continuous.continuousAt.eventually h).mono fun p hp =>
      ⟨hp.1, hp.2.1, fun i => by simpa using hp.2.2 i⟩
  have hcont : ∀ᶠ p : EuclideanSpace ℝ (Fin d) × C in 𝓝 (q₀, 0),
      ContinuousAt (thickTuple e σ s₀) p := by
    have htgt : ∀ᶠ p : EuclideanSpace ℝ (Fin d) × C in 𝓝 (q₀, 0),
        p.1 ∈ D ∧ ∀ i, o + s₀ p.2 i ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).target := by
      refine ((continuous_fst.tendsto (q₀, (0 : C))).eventually (hD.eventually_mem hq₀)).and
        (eventually_all.2 fun i => ContinuousAt.preimage_mem_nhds (by fun_prop)
          ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G)).mem_nhds ?_))
      simp only [map_zero, Pi.zero_apply, add_zero]
      exact mem_extChartAt_target (I := 𝓘(ℝ, E)) (1 : G)
    exact htgt.mono fun p hp => continuousAt_pi.2 fun i =>
      ((contMDiffAt_param 𝓘(ℝ, E) (hp.2 i)).continuousAt.comp
        (f := fun p : EuclideanSpace ℝ (Fin d) × C => o + s₀ p.2 i) (by fun_prop)).mul
        (((hsm _ hp.1 _).continuousAt).comp continuousAt_fst)
  have hall : ∀ᶠ p : C × (EuclideanSpace ℝ (Fin d) × C) in 𝓝 (0, q₀, 0),
      (Lp.symm p ∈ O ∧ F (Lp.symm p) ∈ W ∧
        ∀ i, (x₀ i)⁻¹ * thickMap e σ s₀ p i ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).source) ∧
      (p.2.1 ∈ D ∧ pairingDensity 𝓘(ℝ, E) B c σ p.2.1 ≤ 4 * κ * (C₂ + 1) * h₀) ∧
      (HasFDerivAt φ (fderiv ℝ φ p.2) p.2 ∧
        ‖fderiv ℝ φ p.2 ∘L ContinuousLinearMap.inr ℝ _ C‖ ≤ L) ∧
      ContinuousAt (thickTuple e σ s₀) p.2 :=
    have t : Tendsto (Prod.snd : C × (EuclideanSpace ℝ (Fin d) × C) → _)
        (𝓝 (0, q₀, 0)) (𝓝 (q₀, 0)) := continuous_snd.tendsto _
    hbox.and ((((continuous_fst.tendsto _).comp t).eventually hsmall).and
      ((t.eventually hrel).and (t.eventually hcont)))
  obtain ⟨δ, hδ, hδall⟩ := nhds_basis_closedBall.mem_iff.1 hall
  have hin : ∀ (cc : C) (q : EuclideanSpace ℝ (Fin d)) (w : C), ‖cc‖ ≤ δ → q ∈ ball q₀ δ →
      ‖w‖ ≤ δ → (cc, q, w) ∈ closedBall ((0 : C), q₀, (0 : C)) δ := fun cc q w hcc hq hw => by
    rw [← closedBall_prod_same, ← closedBall_prod_same]
    exact ⟨mem_closedBall_zero_iff.2 hcc, mem_closedBall.2 (mem_ball.1 hq).le,
      mem_closedBall_zero_iff.2 hw⟩
  have h0δ : ‖(0 : C)‖ ≤ δ := by rw [norm_zero]; exact hδ.le
  refine ⟨ball q₀ δ, δ, thickTuple e σ s₀, isOpen_ball, mem_ball_self hδ,
    fun q hq => (hδall (hin 0 q 0 h0δ hq h0δ)).2.1.1, hδ, ?_,
    fun q _ => thickTuple_zero e s₀ q, fun q hq w hw => ?_,
    fun K hK hKm r ε hr hr1 hε hε1 => ?_⟩
  · rintro ⟨q, w⟩ ⟨hq, hw⟩
    exact (hδall (hin 0 q w h0δ hq (mem_closedBall_zero_iff.1 hw))).2.2.2.continuousWithinAt
  · rw [mem_adjointBall]
    have hmv := (convex_closedBall (0 : C) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun w => φ (q, w)) (f' := fun w => fderiv ℝ φ (q, w) ∘L ContinuousLinearMap.inr ℝ _ C)
      (C := L)
      (fun z hz => ((hδall (hin 0 q z h0δ hq (mem_closedBall_zero_iff.1 hz))).2.2.1.1.comp z
        ((hasFDerivAt_const q z).prodMk (hasFDerivAt_id z))).hasFDerivWithinAt.congr_fderiv
          (ContinuousLinearMap.ext fun u => by simp))
      (fun z hz => (hδall (hin 0 q z h0δ hq (mem_closedBall_zero_iff.1 hz))).2.2.1.2)
      (x := 0) (mem_closedBall_zero_iff.2 h0δ) (mem_closedBall_zero_iff.2 hw)
    simpa [φ, hR1] using hmv
  · set box := closedBall (0 : C) r ×ˢ (K ×ˢ closedBall (0 : C) ε)
    set S := Lp ⁻¹' box
    have hboxm : MeasurableSet box :=
      measurableSet_closedBall.prod (hKm.prod measurableSet_closedBall)
    have hin' : ∀ p ∈ box, (Lp.symm p ∈ O ∧ F (Lp.symm p) ∈ W ∧
        ∀ i, (x₀ i)⁻¹ * thickMap e σ s₀ p i ∈ (extChartAt 𝓘(ℝ, E) (1 : G)).source) ∧
        (p.2.1 ∈ D ∧ pairingDensity 𝓘(ℝ, E) B c σ p.2.1 ≤ 4 * κ * (C₂ + 1) * h₀) := fun p hp => by
      obtain ⟨hp1, hp2, hp3⟩ := hp
      have h := hδall (hin p.1 p.2.1 p.2.2 ((mem_closedBall_zero_iff.1 hp1).trans hr1) (hK hp2)
        ((mem_closedBall_zero_iff.1 hp3).trans hε1))
      exact ⟨h.1, h.2.1⟩
    have hSm : MeasurableSet S := Lp.continuous.measurable hboxm
    obtain ⟨hFS, hvol⟩ := hOimg O subset_rfl S (fun z hz => by simpa using (hin' _ hz).1.1) hSm
    have himg : (fun ζ i => x₀ i * param 𝓘(ℝ, E) G (ζ i)) '' (F '' S) ⊆
        thickening C (thickTuple e σ s₀) K r ε := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨Lp z, hz, funext fun i => ?_⟩
      show thickMap e σ s₀ (Lp z) i = x₀ i * param 𝓘(ℝ, E) G (F z i)
      rw [show param 𝓘(ℝ, E) G (F z i) = (x₀ i)⁻¹ * thickMap e σ s₀ (Lp z) i from
        (extChartAt 𝓘(ℝ, E) (1 : G)).left_inv ((hin' _ hz).1.2.2 i), mul_inv_cancel_left]
    have hνS : νI S = cP * (ENNReal.ofReal (r ^ k) * v *
        (volume K * (ENNReal.ofReal (ε ^ k) * v))) := by
      rw [← Measure.map_apply Lp.continuous.measurable hboxm, hcP, Measure.smul_apply,
        ENNReal.smul_def, smul_eq_mul, Measure.prod_prod, Measure.prod_prod, hball r hr,
        hball ε hε]
    have hlow : Y * (ENNReal.ofReal (h₀ / 2) *
        (ENNReal.ofReal (r ^ k * ε ^ k) * volume K)) ≤
        Measure.pi (fun _ : Fin g ⊕ Fin g => μ) (thickening C (thickTuple e σ s₀) K r ε) := by
      refine le_trans (le_trans (le_of_eq ?_) (mul_le_mul' le_rfl hvol))
        ((hchart x₀ _ hFS ?_).trans (measure_mono himg))
      · rw [hνS, hY, ENNReal.ofReal_mul (p := r ^ k) (by positivity)]
        ring
      · rintro _ ⟨z, hz, rfl⟩
        simpa using (hin' _ hz).1.2.1
    have hint : ∫⁻ q in K, ENNReal.ofReal (pairingDensity 𝓘(ℝ, E) B c σ q) ≤
        ENNReal.ofReal (4 * κ * (C₂ + 1) * h₀) * volume K := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' hKm fun q hq => ENNReal.ofReal_le_ofReal
        (hδall (hin 0 q 0 h0δ (hK hq) h0δ)).2.1.2
    refine le_trans (mul_le_mul' le_rfl hint) (le_trans (le_of_eq ?_) (mul_le_mul' le_rfl hlow))
    rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hY0)),
      mul_assoc (ENNReal.ofReal (8 * κ * (C₂ + 1))), ← mul_assoc Y⁻¹,
      ENNReal.inv_mul_cancel hY0 hY1, one_mul, ← mul_assoc (ENNReal.ofReal (8 * κ * (C₂ + 1))),
      ← ENNReal.ofReal_mul (by positivity),
      show 8 * κ * (C₂ + 1) * (h₀ / 2) = 4 * κ * (C₂ + 1) * h₀ by ring]
    ring

end Goldman

end
