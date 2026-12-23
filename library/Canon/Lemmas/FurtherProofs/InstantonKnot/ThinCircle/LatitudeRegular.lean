/-
Regularity of the solutions of low energy on sums of a cylinder and the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.OrbitKernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.SmoothKernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.FixedParameter
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.InnerForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.LatitudeIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.LatitudeVariation
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.OuterForm

/-!
# Regularity of the solutions of low energy

Let a solution of low energy on the family of sums along the circles of latitude be joined from an
irreducible critical connection and the solution on the plane.  Then the linearised equation, in
which the circle of latitude may move too, is injective.  A variation in its kernel is tangent to
the orbit of the gauge group on both sides.  The holonomy of the solution on the plane changes with
the circle of latitude and that of the critical connection does not, so the circle does not move.
Hence the variation is tangent to the orbit on the whole sum, and the gauge fixing shows that it
vanishes.

## Main result

* `FurtherProofs.InstantonKnot.LatitudeSum.IsThin.isRegular`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory Kirby
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A bound for the fourth powers gives one for the squares. -/
private theorem setIntegral_sq_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Continuous f) {S S' : Set X} (hS : S ⊆ S') {V K t : ℝ} (ht : 0 < t)
    (hV : μ.real S ≤ V) (hK : ∫ x in S', f x ^ 4 ∂μ ≤ K * t ^ 8) :
    ∫ x in S, f x ^ 2 ∂μ ≤ (V + K) * t ^ 4 := by
  have hi {g : X → ℝ} (hg : Continuous g) (S : Set X) : IntegrableOn g S μ :=
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have h4 : Continuous fun x => f x ^ 4 := by fun_prop
  have h1 : ∫ x in S, f x ^ 4 ∂μ ≤ K * t ^ 8 := (setIntegral_mono_set (hi h4 S')
    (.of_forall fun x => Even.pow_nonneg ⟨2, rfl⟩ _) hS.eventuallyLE).trans hK
  calc ∫ x in S, f x ^ 2 ∂μ
      ≤ ∫ x in S, (t ^ 4 + (t ^ 4)⁻¹ * f x ^ 4) ∂μ := by
        refine integral_mono (hi (hf.pow 2) S) (hi (by fun_prop) S) fun x => ?_
        have h2 : 0 ≤ (t ^ 2 - (t ^ 2)⁻¹ * f x ^ 2) ^ 2 + (t ^ 4 + (t ^ 4)⁻¹ * f x ^ 4) := by
          positivity
        have h3 : (t ^ 2 - (t ^ 2)⁻¹ * f x ^ 2) ^ 2 =
            t ^ 4 + (t ^ 4)⁻¹ * f x ^ 4 - 2 * f x ^ 2 := by
          field_simp
          ring
        show f x ^ 2 ≤ t ^ 4 + (t ^ 4)⁻¹ * f x ^ 4
        linarith
    _ = μ.real S * t ^ 4 + (t ^ 4)⁻¹ * ∫ x in S, f x ^ 4 ∂μ := by
        rw [integral_add (integrable_const _) ((hi h4 S).const_mul _), integral_const,
          integral_const_mul, measureReal_restrict_apply_univ, smul_eq_mul]
    _ ≤ V * t ^ 4 + (t ^ 4)⁻¹ * (K * t ^ 8) := by gcongr
    _ = (V + K) * t ^ 4 := by
        field_simp

section Tube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {ℓ c σ ρ r R : ℝ} {A A' : M → FormSpace}
  {v : ℝ × EuclideanSpace ℝ (Fin 3)}

/-- The volume of a part of a flat tube. -/
private theorem FlatTube.volume_image_eq (U : FlatTube T ℓ c σ ρ) (hℓ : 0 < ℓ) (hc : 0 < c)
    (hσ : σ < r) (hR : R < ρ) : T.volume.real (U.map '' tubeDomain r R) =
      c ^ 4 * (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 3))).real
        (Ioc 0 ℓ ×ˢ {y | r < ‖y‖ ∧ ‖y‖ < R}) := by
  obtain ⟨g, -, -, -, h1, h2⟩ := U.exists_integral_slices hℓ hc hσ hR
    (continuous_const (y := (1 : ℝ))) fun _ => zero_le_one
  have h3 := (h2 0 ℓ hℓ.le).2.trans h1
  simpa [mul_comm] using h3.symm

omit [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The holonomy depends on the connection along the circle. -/
private theorem FlatTube.holonomy_congr (U : FlatTube T ℓ c σ ρ) (hv : v ∈ tubeDomain σ ρ)
    (h : ∀ t, A (U.map (t, v.2)) = A' (U.map (t, v.2))) :
    U.holonomy F A (U.map v) = U.holonomy F A' (U.map v) := by
  rw [U.holonomy_map hv, U.holonomy_map hv]
  refine congrArg (PropertyP.transport · ℓ) (funext fun t => ?_)
  rw [U.alongCurve_eq hv, U.alongCurve_eq hv, MetricBundle.read, MetricBundle.read, h]

end Tube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {N : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}

namespace LatitudeSum

private theorem cut_pos {r : ℝ} (hr : 0 < r) (s : ℝ) :
    0 < min r (Real.sin (Real.pi * s.sigmoid) / 2) := by
  have hπ := Real.pi_pos
  refine lt_min hr (half_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ (Real.sigmoid_pos s)) ?_))
  exact mul_lt_of_lt_one_right hπ (Real.sigmoid_lt_one s)

variable [I.Boundaryless] [T2Space M] [MeasurableSpace ProjectivePlane] [BorelSpace ProjectivePlane]

/-- The connection `A` is a solution of low energy for the parameter `s`.  It is joined from the
critical connection `B` and the solution `B' s` on the plane, which it equals off a tube.  For each
parameter the connection `B' t` is the only solution on the plane. -/
private structure IsGlued (D : LatitudeSum W) (r r₁ η C σ s : ℝ) (A : M → FormSpace)
    (B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (B' : ℝ → ProjectivePlane → FormSpace) :
    Prop where
  pos : 0 < r
  lt_sin : r < Real.sin (Real.pi * s.sigmoid) / 2
  radius_lt : D.sum.radius 0 < r₁
  le_radius : 16 * r₁ ≤ σ
  lt_radius : σ < D.sum.radius 1
  eta_pos : 0 < η
  le_thinRatio : r₁ ≤ thinRatio (𝓡 4) ProjectivePlane η C * (D.width / 4)
  isLow : D.IsLow r (s, A)
  isCritical : N.term.IsCritical B
  isOnlySolution (t : ℝ) : (D.tube t).IsOnlySolution (D.side t)
    (D.sideTerm (min r (Real.sin (Real.pi * t.sigmoid) / 2)) t) (B' t) (D.width / 4) r₁ η C
      (Real.pi * t.sigmoid)
  components_eq : ∀ p ∉ (D.tube s).core σ, (D.metric s).components A (D.sum.inner p) = B' s p
  outer : N.bundle.cylinder.IsGaugeEquivalentOn D.sum.outerPart (A ∘ D.sum.outer)
    fun q => liftForm (B q.2)

namespace IsGlued

variable {D : LatitudeSum W} {r r₁ η C σ s : ℝ} {A : M → FormSpace}
  {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {B' : ℝ → ProjectivePlane → FormSpace}
  (h : D.IsGlued r r₁ η C σ s A B B')
include h

omit [I.Boundaryless] [T2Space M] in
/-- Near the parameter the terms have the same cut-off. -/
private theorem eventually_isOnlySolution : ∀ᶠ t in 𝓝 s, (D.tube t).IsOnlySolution (D.side t)
    (D.sideTerm r t) (B' t) (D.width / 4) r₁ η C (Real.pi * t.sigmoid) := by
  have h1 : Continuous fun t : ℝ => Real.sin (Real.pi * t.sigmoid) / 2 := by
    have := continuous_sigmoid
    fun_prop
  filter_upwards [(h1.tendsto s).eventually_const_lt h.lt_sin] with t ht
  have h2 := h.isOnlySolution t
  rwa [min_eq_left ht.le] at h2

/-- The curvature of the solution. -/
private theorem curvature_eq_zero :
    (∀ q ∈ D.sum.outer.source, ∀ i : Fin 3, F.curvature A 0 i.succ (D.sum.outer q) = 0) ∧
      ∀ x ∉ D.sum.cylinderPart ∪ D.sum.inner '' ((D.tube s).core (D.width / 4))ᶜ, ∀ i j,
        F.curvature A i j x = 0 := by
  have hw := D.radius_lt
  have h0 := D.sum.radius_pos
  have h1 := h.radius_lt
  have h3 := h.le_radius
  have h2 : 0 < D.sum.radius 2 := h0.trans (D.sum.strictMono_radius (by decide))
  exact (D.isSplit h.pos s).curvature_eq_zero (D.map_tube s) Real.pi_pos
    h.eventually_isOnlySolution.self_of_nhds.toIsRigid (by linarith) h.lt_radius hw.le (by linarith)
      h.isLow.isSolution.isField.1 h.components_eq h.isCritical h.outer

/-- **Variations on the side of the cylinder** come from gauge transformations, and on the side of
the plane they are near the solutions there. -/
private theorem exists_outer (hB : N.bundle.IsIrreducible B) {l : ℝ}
    {L : ℝ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : ((D.family r).problem fun _ _ => ()).IsLinearization (s, A) L)
    {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4} (hJ : F.imaginaryForms.IsJet J.1 w)
    (hLJ : (L (l, J)).1 = 0) :
    (∃ η : ℝ × N.Slice → ℍ[ℝ],
      (∀ q ∉ tubeBox D.sum.tube (D.sum.size 1), N.bundle.cylinder.IsSmoothAt η q ∧ (η q).re = 0 ∧
        N.bundle.cylinder.covForm (A ∘ D.sum.outer) η q = toForm (w (D.sum.outer q))) ∧
      MemLp ({q | D.sum.size 1 < |q.1|}.indicator η) 2 N.frame.cylinder.volume) ∧
    ∃ K, ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ X, (D.side (s + h * l)).IsConnection X ∧
      (∀ p ∉ (D.tube (s + h * l)).core r₁, X p =
        (D.metric (s + h * l)).components (A + h • fun y => toForm (w y)) (D.sum.inner p)) ∧
        ∃ g ∈ (D.side (s + h * l)).gaugeGroup,
          ∫ p in ((D.tube (s + h * l)).core (16 * r₁))ᶜ,
            ‖(D.side (s + h * l)).gaugeTransform g X p - B' (s + h * l) p‖ ^ 4
              ∂(D.frame.stretch (D.planeMetric (s + h * l))).volume ≤ K * h ^ 8 := by
  have hw := D.radius_lt
  have h01 := h.radius_lt
  have h02 := h.lt_radius
  have h03 := h.le_radius
  have h00 := D.sum.radius_pos
  have h12 : D.sum.radius 1 < D.sum.radius 2 := D.sum.strictMono_radius (by decide)
  have ha : F.IsConnection fun y => toForm (w y) := QuaternionBundle.isConnection_toForm hJ.isSmooth
  have hA := h.isLow.isSolution.isField.1
  obtain ⟨h1, h2⟩ := h.curvature_eq_zero
  obtain ⟨K, hK⟩ := h.isLow.exists_eventually_le h01 (by linarith) h.eta_pos h.le_thinRatio h.pos
    (h.eventually_isOnlySolution.mono fun t ht => ⟨ht.toIsRigid, ht.integral_chargeDensity⟩)
    h2 hL hJ hLJ
  refine ⟨?_, K, hK.mono fun h hh => hh.2⟩
  have h3 (q) (hq : q ∈ D.sum.outer.source) (i : Fin 3) :=
    (D.isSplit h.pos s).covExtDeriv_eq_zero (D.map_tube s) Real.pi_pos hw.le (by linarith) hA ha h1
      h2 (hK.mono fun h hh => hh.1) hq i
  refine (D.isSplit h.pos s).exists_covForm_outer_eq hA ha ?_ hB h.outer
    (fun q hq i => ⟨h1 q hq i, h3 q hq i⟩) fun q hq hq' i j => h2 _ ?_ i j
  · exact toForm.toContinuousLinearMap.comp_memLp'
      ((memLp_congr_ae hJ.fst_ae_eq).1 (Lp.memLp J.1.fst))
  · rintro (⟨q', hq₁, hqq⟩ | ⟨p, hp, hpq⟩)
    · exact hq₁ (D.sum.outer.injOn (D.sum.compl_tubeBox_subset hq₁) hq hqq ▸ hq')
    · refine D.sum.inner_notMem (fun h3 => hp ?_) (hpq ▸ D.sum.outer.map_source hq)
      rw [D.core_eq]
      exact image_mono (fun v hv => le_trans hv hw.le) h3

omit [I.Boundaryless] [T2Space M] in
/-- The holonomies of the varied connections. -/
private theorem holonomy_eq {s' t : ℝ} {a : M → FormSpace} {X : ProjectivePlane → FormSpace}
    {ζ : ProjectivePlane → ℍ[ℝ]} {v : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ tubeDomain σ (D.sum.radius 1))
    (hX : ∀ p ∉ (D.tube s').core r₁, X p = (D.metric s').components (A + t • a) (D.sum.inner p))
    (hζ : ∀ x, (D.side s).covForm (B' s) ζ ((D.tube s).map (x, v.2)) =
      (D.metric s).components a (D.sum.inner ((D.tube s).map (x, v.2)))) :
    (D.tube s').holonomy (D.side s') X ((D.tube s').map v) =
      (D.tube s).holonomy (D.side s) (B' s + t • (D.side s).covForm (B' s) ζ)
        ((D.tube s).map v) := by
  have hw := D.radius_lt
  have h01 := h.radius_lt
  have h02 := h.lt_radius
  have h03 := h.le_radius
  have h00 := D.sum.radius_pos
  have h12 : D.sum.radius 1 < D.sum.radius 2 := D.sum.strictMono_radius (by decide)
  have hv' : v ∈ tubeDomain (-1) (2 * D.width) :=
    ⟨neg_one_lt_zero.trans_le (norm_nonneg _), by linarith [hv.2]⟩
  have h1 {s σ' : ℝ} (hσ : σ' ≤ σ) (x : ℝ) : (D.tube s).map (x, v.2) ∉ (D.tube s).core σ' := by
    rw [(D.tube s).map_mem_core_iff (v := (x, v.2)) neg_one_lt_zero (by linarith) hv']
    exact not_le.2 (hσ.trans_lt hv.1)
  have h2 (s : ℝ) : (D.tube s).map v = latitudeMap (1 / 2) v := congrFun (D.map_tube s) v
  calc (D.tube s').holonomy (D.side s') X ((D.tube s').map v)
      = (D.tube s').holonomy (D.side s') ((D.metric s').components (A + t • a) ∘ D.sum.inner)
          ((D.tube s').map v) :=
        (D.tube s').holonomy_congr hv' fun x => hX _ (h1 (by linarith) x)
    _ = (D.tube s).holonomy (D.side s) ((D.metric s).components (A + t • a) ∘ D.sum.inner)
          ((D.tube s).map v) := by
        rw [h2, h2, D.holonomy_components_eq ⟨by linarith [hv.1], hv.2⟩ s' s]
    _ = _ := (D.tube s).holonomy_congr hv' fun x => by
        rw [Function.comp_apply, (D.metric s).components_add, (D.metric s).components_smul,
          Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hζ,
          h.components_eq _ (h1 le_rfl x)]

/-- **The parameter does not move** along a variation in the kernel. -/
private theorem parameter_eq_zero (hB : N.bundle.IsIrreducible B) {l : ℝ}
    {L : ℝ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : ((D.family r).problem fun _ _ => ()).IsLinearization (s, A) L)
    {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4} (hJ : F.imaginaryForms.IsJet J.1 w)
    (hLJ : (L (l, J)).1 = 0) : l = 0 := by
  have hw := D.radius_lt
  have h01 := h.radius_lt
  have h02 := h.lt_radius
  have h03 := h.le_radius
  have h00 := D.sum.radius_pos
  have h12 : D.sum.radius 1 < D.sum.radius 2 := D.sum.strictMono_radius (by decide)
  obtain ⟨⟨η, hη, -⟩, K, hK⟩ := h.exists_outer hB hL hJ hLJ
  set σ₀ := (2 * σ + D.sum.radius 1) / 3 with hσ₀
  set σ₁ := (σ + 2 * D.sum.radius 1) / 3 with hσ₁
  obtain ⟨ζ, hζ, hζ0, hζa⟩ := (D.isSplit h.pos s).exists_covForm_inner_eq
    (a := fun y => toForm (w y)) (D.map_tube s) Real.pi_pos one_ne_zero (by linarith)
      (by linarith : σ < σ₀) (by linarith : σ₁ < D.sum.radius 1) (by linarith)
        h.components_eq hη
  set V : ℝ := 1 ^ 4 * (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 3))).real
    (Ioc 0 Real.pi ×ˢ {y | σ₀ < ‖y‖ ∧ ‖y‖ < D.sum.radius 1})
  have hV : 0 ≤ V := by positivity
  refine FlatTube.parameter_eq_zero (U := D.tube) (B := B') (r := σ₀) (r' := σ₁) (K := V + |K|)
    (c := fun t => Real.cos (Real.pi * t.sigmoid)) Real.pi_pos (by linarith) (by linarith)
      (by linarith) (fun t => (h.isOnlySolution t).isConnection) hζ hζ0 (fun t v hv => ?_)
        (((Real.hasDerivAt_sigmoid s).const_mul Real.pi).cos) ?_ ?_
  · rw [(h.isOnlySolution t).re_holonomy (by linarith [hv.2])]
  · have h1 := h.pos.trans h.lt_sin
    have h2 : s.sigmoid < 1 := Real.sigmoid_lt_one s
    have h3 := Real.sigmoid_pos s
    have h4 := Real.pi_pos
    exact mul_ne_zero (neg_ne_zero.2 (by linarith : 0 < Real.sin (Real.pi * s.sigmoid)).ne')
      (mul_pos h4 (mul_pos h3 (sub_pos.2 h2))).ne'
  · filter_upwards [hK, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)]
      with t ⟨X, hX, hXA, g, hg, hint⟩ ht ht1
    have ht : 0 < t := ht
    refine ⟨X, hX, fun v hv => ?_, g, hg, ?_⟩
    · rw [h.holonomy_eq ⟨by linarith [hv.1], by linarith [hv.2]⟩ hXA fun x => hζa (x, v.2) hv.1.le
        hv.2.le]
    · refine (setIntegral_sq_le ((hX.gaugeTransform hg).1.sub
        (h.isOnlySolution (s + t * l)).isConnection.1).continuous_norm
          (S' := ((D.tube (s + t * l)).core (16 * r₁))ᶜ) ?_ ht (V := V) ?_
            (hint.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)))).trans ?_
      · exact fun p hp hp' => hp.2 ((D.tube _).core_mono (by linarith : 16 * r₁ ≤ σ₀) hp')
      · refine le_trans (measureReal_mono ?_) ((D.tube (s + t * l)).volume_image_eq Real.pi_pos
          one_pos (r := σ₀) (R := D.sum.radius 1) (by linarith) (by linarith)).le
        rintro _ ⟨⟨v, hv, rfl⟩, hp⟩
        exact ⟨v, ⟨not_le.1 fun hv' => hp ⟨v, hv', rfl⟩,
          lt_of_le_of_lt hv (by linarith : σ₁ < D.sum.radius 1)⟩, rfl⟩
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le (le_of_lt ht1) (by norm_num))
          (by positivity)

/-- **Variations in the kernel** are tangent to the orbit of the gauge group. -/
private theorem exists_covForm_eq (hB : N.bundle.IsIrreducible B)
    {L : ℝ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : ((D.family r).problem fun _ _ => ()).IsLinearization (s, A) L)
    {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4} (hJ : F.imaginaryForms.IsJet J.1 w)
    (hLJ : (L (0, J)).1 = 0) : ∃ f, F.IsSmooth f ∧ (∀ x, (f x).re = 0) ∧
      (F.covForm A f = fun y => toForm (w y)) ∧ MemLp f 2 T.volume := by
  have hw := D.radius_lt
  have h01 := h.radius_lt
  have h02 := h.lt_radius
  have h03 := h.le_radius
  have h00 := D.sum.radius_pos
  have h12 : D.sum.radius 1 < D.sum.radius 2 := D.sum.strictMono_radius (by decide)
  have hB' := h.eventually_isOnlySolution.self_of_nhds
  obtain ⟨⟨η, hη, hη'⟩, -⟩ := h.exists_outer hB hL hJ hLJ
  have : SigmaCompactSpace M := W.isEndSystem.sigmaCompactSpace
  obtain ⟨C₀, hC₀⟩ : ∃ C, F.imaginaryForms.IsEmbedded C :=
    let ⟨_, h⟩ := W.isEndSystem.exists_isSobolevPiece_univ
    ⟨_, F.imaginaryForms.isEmbedded h⟩
  obtain ⟨K, hK⟩ := (D.family r).exists_integral_equation_le
    (F.theory.isCondition_of_subsingleton fun (_ : ℝ) _ => ()) h.isLow.isSolution hC₀ hL (l := 0)
      (J := J) (by
        rw [hLJ]
        filter_upwards [Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x hx i
        rw [hx]
        exact congrArg (fun a : FormSpace => a i.succ) (map_zero toForm))
  refine (D.isSplit h.pos s).exists_covForm_eq (D.map_tube s) Real.pi_pos one_pos hB'.toIsRigid
    h.eta_pos (by linarith) (by linarith : σ < (σ + D.sum.radius 1) / 2) (by linarith)
      hw.le (by linarith) (fun w => hB'.exists_extension (by linarith) (by linarith) (by linarith))
        h.isLow.isSolution.isField.1 h.components_eq
          (QuaternionBundle.isConnection_toForm hJ.isSmooth) hη hη' (K := K) ?_
  filter_upwards [hK, self_mem_nhdsWithin] with t ht ht0
  have h1 := ht J w hJ (by simpa using (le_of_lt ht0))
  rw [smul_zero, add_zero] at h1
  rw [← D.metric_family r]
  exact h1

/-- **The linearised problem is injective.** -/
private theorem eq_zero_of_apply_eq_zero (hB : N.bundle.IsIrreducible B)
    {L : ℝ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : ((D.family r).problem fun _ _ => ()).IsLinearization (s, A) L)
    {y : ℝ × F.imaginaryForms.jets} (hy : L y = 0) : y = 0 := by
  obtain ⟨l, J⟩ := y
  have : SigmaCompactSpace M := W.isEndSystem.sigmaCompactSpace
  obtain ⟨C₀, hC₀⟩ : ∃ C, F.imaginaryForms.IsEmbedded C :=
    let ⟨_, h⟩ := W.isEndSystem.exists_isSobolevPiece_univ
    ⟨_, F.imaginaryForms.isEmbedded h⟩
  have hLJ : (L (l, J)).1 = 0 := congrArg Prod.fst hy
  obtain ⟨w, hJ⟩ := (D.family r).exists_isJet_of_apply_eq_zero h.isLow.isSolution.isField hC₀ hL hLJ
  obtain rfl := h.parameter_eq_zero hB hL hJ hLJ
  obtain ⟨f, hf, hf0, hfa, hf2⟩ := h.exists_covForm_eq hB hL hJ hLJ
  exact Prod.ext rfl (Family.eq_zero_of_covForm_eq W.isEndSystem.isExhaustion
    h.isLow.isSolution.isField.1 hL hJ hLJ hf hf0 hf2 hfa)

end IsGlued

/-- **Solutions of low energy are regular** if the critical connection at the ends is irreducible
and the critical connections are non-degenerate. -/
theorem IsThin.isRegular [ConnectedSpace N.Slice] {D : LatitudeSum W} (hD : D.IsThin)
    (hN : N.term.IsRegular) (B : {B // N.term.IsCritical B}) (hB : N.bundle.IsIrreducible B.1)
    {r : ℝ} (hr : 0 < r) {z : ℝ × (M → FormSpace)} (hz : D.IsLow r z)
    (hrz : r < Real.sin (Real.pi * z.1.sigmoid) / 2) {y : N.CriticalClass}
    (hy : z.2 ∈ W.between (fun _ => (⟦B⟧ : N.CriticalClass)) fun _ => y) :
    ((D.family r).problem fun _ _ => ()).IsRegular z := by
  obtain ⟨d, hd0, hd⟩ := hD.exists_hasDimension hN hr hz hrz.le hy
  obtain ⟨s, A⟩ := z
  obtain ⟨r₁, hr₁, hr₁', η, hη, C, hκ, hD⟩ := hD
  have hw := D.radius_lt
  have h00 := D.sum.radius_pos
  have h12 : D.sum.radius 1 < D.sum.radius 2 := D.sum.strictMono_radius (by decide)
  choose B' hB' using fun t : ℝ => hD t (min r (Real.sin (Real.pi * t.sigmoid) / 2))
    ⟨cut_pos hr t, min_le_right _ _⟩
  have hB₀ := hB' s
  rw [min_eq_left hrz.le] at hB₀
  obtain ⟨-, h1⟩ := hz.isJoined hr hr₁ hr₁' hB₀ hy
  set σ := (16 * r₁ + D.sum.radius 1) / 2 with hσ
  have h2 := h1.isGaugeEquivalentOn (D.isSplit hr s) (D.map_tube s) (by linarith) (by linarith)
  obtain ⟨A₂, -, h3, -, h4, h5, -⟩ := exists_isLow hr hB₀ (by linarith)
    (by linarith : 16 * r₁ < σ) (by linarith) (by rw [D.map_tube]; exact h2)
  have h6 : F.IsGaugeEquivalent A₂ A := by
    have h7 : {v : ℝ × EuclideanSpace ℝ (Fin 3) | ‖v.2‖ ≤ 16 * r₁} ⊆ {v | ‖v.2‖ ≤ σ} :=
      fun v hv => le_trans hv (by linarith : 16 * r₁ ≤ σ)
    exact h4.isGaugeEquivalent (D.isSplit hr s) (D.map_tube s) Real.pi_pos (by linarith)
      (by linarith) (by linarith) (fun w => hB₀.exists_extension (by linarith) (by linarith)
        (by linarith)) ⟨h1.outer, h1.inner.mono (compl_subset_compl.2 (image_mono h7))⟩ (.refl _)
  have h7 := (D.family r).isGaugeInvariant_problem
    (F.theory.isCondition_of_subsingleton fun (_ : ℝ) _ => ())
  refine Problem.IsRegular.of_isGaugeEquivalent h7 h3.isSolution.isField hz.isSolution.isField h6 ?_
  obtain ⟨L, hL, hf, hi⟩ := hd.of_isGaugeEquivalent h7 hz.isSolution.isField h3.isSolution.isField
    h6.symm
  have h8 : D.IsGlued r r₁ η C σ s A₂ B.1 B' := ⟨hr, hrz, hr₁, by linarith, by linarith, hη, hκ, h3,
    B.2, hB', h5, h4.outer⟩
  have h9 : L.ker = ⊥ := LinearMap.ker_eq_bot'.2 fun y hy => h8.eq_zero_of_apply_eq_zero hB hL hy
  have h10 : L.range = ⊤ := by
    have : Module.Finite ℝ ((Lp (ImaginaryForm 4) 2 T.volume × Unit) ⧸ L.range) := hf.finite_coker
    rw [LinearMap.index_of_injective (LinearMap.ker_eq_bot.1 h9)] at hi
    exact Submodule.Quotient.subsingleton_iff.1
      ((Module.finrank_eq_zero_iff_of_free ℝ _).1 (by omega))
  exact ⟨L, hL, .ofBijective _ h9 h10, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

end LatitudeSum

end FurtherProofs.InstantonKnot
