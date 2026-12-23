/-
Slice terms in a collar which detect the cokernel of the linearised equation of anti-self-duality.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Collar.NeckPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Collar.Obstructions

/-!
# Detection in a collar of a neck

On a neck of a four-orbifold let the equation of anti-self-duality have two slice terms, whose
weights depend on the time.  The secondary one acts in a collar, the other one only later.  Let a
form be orthogonal to the range of the linearised equation at a solution, and to further slice terms
with the weight of the secondary one.  It is zero on the neck if these slice terms detect the
obstructions in the collar, and if the solution is in general position there.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.DependsOn.ae_eq_zero_of_collar`: the theorem.
* `FurtherProofs.Orbifold.QuaternionBundle.End.ae_eq_zero_of_collar`: the case of an end.
-/

open scoped Manifold ContDiff NNReal Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot
  (ImaginaryForm headForm isDiracSymbol_imaginarySymbol timeSlice toForm)
open FurtherProofs.InstantonKnot.QuaternionBundle (conjForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

open QuaternionBundle (isParallelSymbol_imaginarySymbol)

/-- A smooth function which is one near a collar. -/
private theorem exists_bump {ε α δ : ℝ} (hε : ε * ε = 1) (h : α ≤ δ) {O : Set ℝ} (hO : IsOpen O)
    (hαδ : {r | ε * r ∈ Icc α δ} ⊆ O) : ∃ (c : ℝ) (χ : ContDiffBump c),
      Metric.closedBall c χ.rOut ⊆ O ∧ {r | ε * r ∈ Icc α δ} ⊆ Metric.ball c χ.rIn := by
  have h1 (r : ℝ) : r ∈ Metric.closedBall (ε * ((α + δ) / 2)) ((δ - α) / 2) ↔ ε * r ∈ Icc α δ := by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le, mem_Icc]
    rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;>
      exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩
  obtain ⟨ρ, hρ, hρO⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open hO
    (fun r hr => hαδ ((h1 r).1 hr))
  rw [cthickening_closedBall hρ.le (by linarith)] at hρO
  refine ⟨ε * ((α + δ) / 2), ⟨ρ / 2 + (δ - α) / 2, ρ + (δ - α) / 2, by linarith, by linarith⟩, hρO,
    fun r hr => Metric.mem_ball.2 ((Metric.mem_closedBall.1 ((h1 r).2 hr)).trans_lt ?_)⟩
  simpa using hρ

section Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {P Q : SliceTerm F} {ε α β : ℝ} {a a' : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {u : ℝ → N → ℍ[ℝ]}

/-- **General position** does not change under gauge transformations. -/
theorem QuaternionBundle.IsGeneralInCollar.gaugeTransform (h : F.IsGeneralInCollar P Q ε α β a)
    (hε : ε * ε = 1) (hαβ : α < β) (ha : ∀ t, ε * t ∈ Ico α β → F.IsConnection (a t))
    (hu : ∀ t, ε * t ∈ Ico α β → u t ∈ F.gaugeGroup)
    (ha' : ∀ t, ε * t ∈ Ico α β → a' t = F.gaugeTransform (u t) (a t)) :
    F.IsGeneralInCollar P Q ε α β a' := by
  have hu0 {t : ℝ} (ht : ε * t ∈ Ico α β) := ne_zero_of_mem_gaugeGroup (hu t ht)
  let L (u : N → ℍ[ℝ]) :
      (N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →ₗ[ℝ] N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
    { toFun := conjForm u
      map_add' := fun b c => funext fun x => PiLp.ext fun i => by simp [conjForm, mul_add, add_mul]
      map_smul' := InstantonKnot.QuaternionBundle.conjForm_smul u }
  have hL {t : ℝ} (ht : ε * t ∈ Ico α β) : Function.Injective (L (u t)) := fun b c h =>
    funext fun x => PiLp.ext fun i => mul_left_cancel₀ (inv_ne_zero (hu0 ht x))
      (mul_right_cancel₀ (hu0 ht x) (congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i)
        (congrFun h x)))
  have hS (S : SliceTerm F) {t : ℝ} (ht : ε * t ∈ Ico α β) :
      S.toFun (a' t) = L (u t) (S.toFun (a t)) := funext fun x => PiLp.ext fun i => by
    rw [ha' t ht, S.toFun_gaugeTransform (ha t ht) (hu t ht)]
    rfl
  have hG {t : ℝ} (ht : ε * t ∈ Ico α β) :
      F.starCurvature (a' t) = L (u t) (F.starCurvature (a t)) := by
    rw [ha' t ht]
    exact funext fun x => PiLp.ext fun i => curvature_gaugeTransform ((ha t ht).1.isDiffAt x)
      ((hu t ht).1.isSmoothAt x) (hu0 ht x) _ _
  have hA {t : ℝ} (ht : ε * t ∈ Ioo α β) : ∀ᶠ s in 𝓝 t, ε * s ∈ Ioo α β :=
    (continuous_const.mul continuous_id).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ht)
  refine ⟨fun t ht => ((h.frequently_starCurvature t ht).and_eventually (hA ht)).mono
    fun s ⟨h1, hs⟩ h2 => h1 ?_, fun t ht => ((h.frequently_toFun t ht).and_eventually (hA ht)).mono
      fun s ⟨h1, hs⟩ h2 => h1 ?_, fun h1 => ?_⟩
  · replace hs := Ioo_subset_Ico_self hs
    rw [hS P hs, hG hs, ← image_singleton, ← Submodule.map_span] at h2
    exact (hL hs).mem_set_image.1 h2
  · replace hs := Ioo_subset_Ico_self hs
    rw [hS P hs, hS Q hs, hG hs, ← image_pair, ← Submodule.map_span] at h2
    exact (hL hs).mem_set_image.1 h2
  · have hα : ε * (ε * α) ∈ Ico α β := by
      rw [← mul_assoc, hε, one_mul]
      exact ⟨le_rfl, hαβ⟩
    obtain ⟨x, i, h2⟩ := h.exists_covExtDeriv_ne_zero
      (hL hα ((hG hα).symm.trans (h1.trans (map_zero _).symm)))
    refine ⟨x, i, fun h3 => h2 ?_⟩
    rw [hS Q hα, ha' _ hα] at h3
    have h4 := (covExtDeriv_gaugeTransform (A := a (ε * α))
      ((Q.isConnection (ha _ hα)).1.isDiffAt x) ((hu _ hα).1.isSmoothAt x) (hu0 hα x)
        (i + 1) (i + 2)).symm.trans h3
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right (hu0 hα x))).resolve_left
      (inv_ne_zero (hu0 hα x))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] in
/-- Gauge transforms of irreducible connections are irreducible. -/
private theorem eq_zero_of_covForm [CompactSpace N] {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm A f = 0 → f = 0) {u : N → ℍ[ℝ]}
    (hu : u ∈ F.gaugeGroup) {f : N → ℍ[ℝ]} (hf : F.IsSmooth f) (hr : ∀ x, (f x).re = 0)
    (h0 : F.covForm (F.gaugeTransform u A) f = 0) : f = 0 := by
  have hu0 := QuaternionBundle.ne_zero_of_mem_gaugeGroup hu
  have hψ := (show F.IsTest f from ⟨hf, .of_compactSpace _, hr⟩).conj
    (QuaternionBundle.inv_mem_gaugeGroup hu)
  set ψ : N → ℍ[ℝ] := fun x => ((u x)⁻¹)⁻¹ * f x * (u x)⁻¹ with hψ'
  have h1 : (fun x => (u x)⁻¹ * ψ x * u x) = f := funext fun x => by
    simp [hψ', mul_assoc, hu0 x]
  have h2 : ψ = 0 := h ψ hψ.isSmooth hψ.re_eq_zero (funext fun x => PiLp.ext fun i => by
    have h3 := QuaternionBundle.covForm_gaugeTransform (A := A) (hu.1.isSmoothAt x) (hu0 x)
      (hψ.isSmooth.isDiffAt x) i
    rw [h1, h0] at h3
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h3.symm).resolve_right (hu0 x))).resolve_left
      (inv_ne_zero (hu0 x)))
  exact h1.symm.trans (funext fun x => by simp [h2])

end Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A ψ : M → FormSpace} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {p : Lp (ImaginaryForm 4) 2 T.volume}

section Neck

variable [T2Space M] {N : Type*} [TopologicalSpace N] [OrbifoldSpace J N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {T' : MetricFrame J N 3} {G : QuaternionBundle T'}
  {j : OpenPartialHomeomorph (ℝ × N) M} {O : Set ℝ}

omit [T2Space M] [CompactSpace N] in
/-- **Products with a weighted slice term** as integrals over the slices. -/
private theorem integral_mul_integral_inner (hj : T'.cylinder.IsIdentification T j)
    (hO : j.source = O ×ˢ univ) (hψ : F.values.IsSmooth ψ) {S : SliceTerm G} {b : ℝ → ℝ}
    (hb : ∀ r, b r ≠ 0 → r ∈ O) {q : M → FormSpace} (hq : F.values.IsSmooth q)
    (hqc : HasCompactSupport q) (hq0 : ∀ x ∉ j.target, q x = 0)
    (hqS : ∀ r ∈ O, ∀ y, q (j (r, y)) = b r • liftForm (S.toFun (timeSlice (A ∘ j) r) y))
    (hψp : ∀ᵐ x ∂T.volume, q x ≠ 0 → ψ x = toForm (p x)) :
    ∫ r, b r * ∫ y, ⟪S.toFun (timeSlice (A ∘ j) r) y, timeSlice (ψ ∘ j) r y⟫ ∂T'.volume =
      ∫ x, ⟪toForm (p x), q x⟫ ∂T.volume := by
  have h1 : ∫ x, ⟪toForm (p x), q x⟫ ∂T.volume = ∫ x, ⟪ψ x, q x⟫ ∂T.volume :=
    integral_congr_ae (hψp.mono fun x hx => by
      by_cases h : q x = 0
      · simp only [h, inner_zero_right]
      · simp only [hx h])
  rw [h1, hj.integral_eq ((hψ.contMDiff_inner hq).continuous.integrable_of_hasCompactSupport
    (hqc.mono fun x hx h => hx (by simp only [h, inner_zero_right]))) fun x hx => by
      rw [hq0 x hx, inner_zero_right]]
  refine congrArg _ (funext fun r => ?_)
  rw [← integral_const_mul]
  refine congrArg _ (funext fun y => ?_)
  by_cases hr : r ∈ O
  · rw [indicator_of_mem (hO ▸ ⟨hr, mem_univ y⟩), Function.comp_apply, hqS r hr, inner_smul_right,
      real_inner_comm (liftForm _), QuaternionBundle.End.inner_liftForm]
    rfl
  · rw [indicator_of_notMem fun h => hr (hO ▸ h).1, not_ne_iff.1 fun h => hr (hb r h), zero_mul]

variable {C : ℝ≥0} {t τ : M → ℝ} {L : Set M} {J' : Set ℝ} {Z : M → Set M} {P : Perturbation F}
  {R : ℝ} {φ b : ℝ → ℝ} {ε α β γ δ : ℝ} {S S' : SliceTerm G} {𝓣 : Set (SliceTerm G)}

/-- **Detection in a collar.**  At a solution in general position a form which is orthogonal to the
range of the linearised equation, and to the slice terms in `𝓣` with the weight of the secondary
perturbation, is zero on the neck, if the slice terms in `𝓣` detect the obstructions in the
collar. -/
theorem QuaternionBundle.DependsOn.ae_eq_zero_of_collar [T2Space N] (hP : F.DependsOn Z P.toFun)
    (hL : T.IsProduct t L J')
    (hZ : ∀ x, ∀ y ∈ Z x, x ∈ L ∨ y ∈ L → x ∈ L ∧ y ∈ L ∧ t y = t x)
    (hj : G.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j)
    (hO : j.source = O ×ˢ univ) (hk : L = j.target) (htk : ∀ q ∈ j.source, t (j q) = q.1)
    (hτ : T.IsExhaustion τ) (hR : F.imaginaryValues.IsCurvatureBound R)
    (hA : F.IsSolution P.toFun A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C)
    (hp : ∀ K, ⟪p, P.sliceDeriv hA.isConnection hb hC 0 K⟫ = 0)
    (hp0 : ∀ᵐ x ∂T.volume, toForm (p x) 0 = 0) (hPL : P.IsSymmetricOn L)
    (hφ : IsCollarWeight φ b α β γ δ) (hε : ε * ε = 1) (hαδ : {r | ε * r ∈ Icc α δ} ⊆ O)
    (hS : ∀ B, F.IsConnection B → ∀ r ∈ O, ∀ y, P.toFun B (j (r, y)) =
      liftForm ((φ (ε * r) • S + b (ε * r) • S').toFun (timeSlice (B ∘ j) r) y))
    (hi : ∀ r, ε * r ∈ Icc α δ → ∀ f, G.IsSmooth f → (∀ y, (f y).re = 0) →
      G.covForm (timeSlice (A ∘ j) r) f = 0 → f = 0)
    (hg : G.IsGeneralInCollar S S' ε α β (timeSlice (A ∘ j))) (h𝓣 : SliceTerm.DetectsInCollar 𝓣)
    (h0 : ∀ S ∈ 𝓣, ∃ q : M → FormSpace, F.values.IsSmooth q ∧ HasCompactSupport q ∧
      (∀ x ∉ j.target, q x = 0) ∧ (∀ r ∈ O, ∀ y, q (j (r, y)) =
        b (ε * r) • liftForm (S.toFun (timeSlice (A ∘ j) r) y)) ∧
          ∫ x, ⟪toForm (p x), q x⟫ ∂T.volume = 0) :
    ∀ᵐ x ∂T.volume, x ∈ L → p x = 0 := by
  cases isEmpty_or_nonempty N with
  | inl _ => exact .of_forall fun x hx => isEmptyElim (j.symm x).2
  | inr hN =>
  have := secondCountableTopology_quotient J N
  have hs {r : ℝ} (hr : r ∈ O) (y : N) : (r, y) ∈ j.source := hO ▸ ⟨hr, mem_univ y⟩
  have hOo : IsOpen O := by
    have h1 : O = (fun t => (t, Classical.arbitrary N)) ⁻¹' j.source := by ext t; simp [hO]
    exact h1 ▸ j.open_source.preimage (Continuous.prodMk_left _)
  have hOJ : O ⊆ J' := fun r hr => by
    have h1 := hs hr (Classical.arbitrary N)
    have h2 := hL.mapsTo (hk.superset (j.map_source h1))
    rwa [htk _ h1] at h2
  obtain ⟨c, χ, hχO, hχ⟩ := exists_bump hε (hφ.lt.le.trans hφ.le) hOo hαδ
  have : Nonempty M := ⟨j (ε * α, Classical.arbitrary N)⟩
  -- the form as a path of forms on the slices
  obtain ⟨ψ, hψ, hψs, hψ0, hψp⟩ := hP.exists_isConnection_indicator hL hZ hj.toIsIdentification hk
    htk hA.isConnection hb hC hp hp0 hPL χ.contDiff χ.hasCompactSupport
      (χ.tsupport_eq.trans_subset (hχO.trans hOJ))
  set K := Metric.closedBall c χ.rIn
  have hKO : K ⊆ O := (Metric.closedBall_subset_closedBall χ.rIn_lt_rOut.le).trans hχO
  obtain ⟨u, a, w, h⟩ := QuaternionBundle.exists_isNeckPath (G := G) hj hO hA.isConnection hψ hψ0
    (K := K) Metric.isClosed_closedBall hKO
  have hCK {r : ℝ} (hr : ε * r ∈ Icc α δ) : r ∈ K := Metric.ball_subset_closedBall (hχ hr)
  have hβδ {r : ℝ} (hr : ε * r ∈ Ico α β) : ε * r ∈ Icc α δ := ⟨hr.1, hr.2.le.trans hφ.le⟩
  have hu (r : ℝ) := QuaternionBundle.slice_mem_gaugeGroup h.mem_gaugeGroup r
  have hψp' : ∀ᵐ x ∂T.volume, x ∈ j '' (Prod.fst ⁻¹' K) → ψ x = toForm (p x) := by
    filter_upwards [hψp] with x hx
    rintro ⟨q, hq, rfl⟩
    have hqs := hs (hKO hq) q.2
    rw [hx, indicator_of_mem (hk.superset (j.map_source hqs)), htk q hqs,
      χ.one_of_mem_closedBall hq, one_smul]
  set s := Metric.ball c χ.rIn ∩ {r | ε * r < β}
  have hso : IsOpen s :=
    Metric.isOpen_ball.inter (isOpen_Iio.preimage (continuous_const_mul ε))
  have hsK : s ⊆ K := inter_subset_left.trans Metric.ball_subset_closedBall
  have hd {r : ℝ} (hr : ε * r ∈ Ico α β) := h.hasDerivAt hP hZ hj hO hk htk (hsK.trans hKO)
    (φ := fun r => b (ε * r)) (S := S') (fun B hB r hr y => by
      rw [hS B hB r (hKO (hsK hr)), hφ.early_eq_zero _ hr.2]
      refine (congrArg liftForm ?_).trans (map_smul (headForm 3 ℍ[ℝ]) _ _)
      exact (congrArg (· + _) (zero_smul ℝ (S.toFun (timeSlice (B ∘ j) r) y))).trans (zero_add _))
    hA.isConnection hb hC hp hψs
    (hψp'.mono fun x hx h1 => hx (image_mono (preimage_mono hsK) h1)) hso hsK
      (hφ.contDiff.comp (contDiff_const.mul contDiff_id)) (r := r) ⟨hχ (hβδ hr), hr.2⟩
  have ho : G.IsCollarObstruction S S' φ b ε α β δ a w :=
    { isConnectionPath := h.isConnectionPath
      isConnectionPath_form := h.isConnectionPath_form
      velocity_eq r y hr := h.velocity_eq (hCK hr) hj hA (hs (hαδ hr))
        (hS A hA.isConnection r (hαδ hr)) y
      hasDerivAt r y hr := (hd hr).2 y
      covDivergence_eq_zero r hr := (hd (Ioo_subset_Ico_self hr)).1
      eq_zero_of_covForm r hr f hf hf0 h1 := eq_zero_of_covForm (hi r hr) (hu r) hf hf0 (by
        rwa [← h.eq_gaugeTransform (hCK hr)]) }
  have hbα {r : ℝ} (hr : b (ε * r) ≠ 0) : ε * r ∈ Icc α δ :=
    Ioo_subset_Icc_self (by_contra fun h => hr (hφ.eq_zero _ h))
  have hw := h𝓣 hφ hε ho (hg.gaugeTransform hε hφ.lt (fun r hr =>
    QuaternionBundle.isConnection_slice hj (hs (hαδ (hβδ hr))) hA.isConnection) (fun r _ => hu r)
      fun r hr => h.eq_gaugeTransform (hCK (hβδ hr))) fun S hS => by
    obtain ⟨q, hq, hqc, hq0, hqS, h1⟩ := h0 S hS
    refine Eq.trans (integral_congr_ae (.of_forall fun r => ?_)) ((integral_mul_integral_inner
      hj.toIsIdentification hO hψs (fun r hr => hαδ (hbα hr)) hq hqc hq0 hqS
        (hψp'.mono fun x hx hqx => hx ?_)).trans h1)
    · by_cases hr : b (ε * r) = 0
      · simp only [hr, zero_mul]
      have hrK := hCK (hbα hr)
      refine congrArg (b (ε * r) * ·) (integral_congr_ae (.of_forall fun y => ?_))
      beta_reduce
      rw [h.eq_gaugeTransform hrK, h.eq_conjForm hrK]
      refine Eq.trans (congrArg (⟪·, _⟫) (PiLp.ext fun i => ?_))
        (QuaternionBundle.inner_conjForm (u := fun y => u (r, y)) ((hu r).2 y)
          (S.toFun (timeSlice (A ∘ j) r)) _)
      exact S.toFun_gaugeTransform (QuaternionBundle.isConnection_slice hj (hs (hKO hrK))
        hA.isConnection) (hu r) y i
    · have hx' : x ∈ j.target := by_contra fun h => hqx (hq0 x h)
      refine ⟨j.symm x, hCK (hbα fun h2 => hqx ?_), j.right_inv hx'⟩
      have h3 := hqS _ (hO.subset (j.map_target hx')).1 (j.symm x).2
      rwa [Prod.mk.eta, j.right_inv hx', h2, zero_smul] at h3
  -- so the form is zero at the beginning of the collar
  obtain ⟨g, hg⟩ := hP.exists_isSolutionAlong hA.isConnection hC hτ hR hb hp
  obtain ⟨m, hm⟩ := exists_between hφ.lt
  have hm' : ε * (ε * m) ∈ Ioo α β := by rwa [← mul_assoc, hε, one_mul]
  refine hg.ae_eq_zero_of_isProduct isParallelSymbol_imaginarySymbol.adjoint
    isDiracSymbol_imaginarySymbol.adjoint hL hZ (O := {r | ε * r ∈ Ioo α β})
      (isOpen_Ioo.preimage (continuous_const_mul ε))
        ⟨ε * m, hOJ (hαδ (hβδ (Ioo_subset_Ico_self hm'))), hm'⟩ ?_
  filter_upwards [hψp'] with x h1 hx hxB
  obtain ⟨q, hq, rfl⟩ := (j.image_source_eq_target.trans hk.symm).superset hx
  rw [htk q hq] at hxB
  have hqB : ε * q.1 ∈ Ico α β := Ioo_subset_Ico_self hxB
  have hqK := hCK (hβδ hqB)
  have h2 := h.eq_conjForm hqK
  rw [hw q.1 hqB] at h2
  refine toForm.injective ((h1 ⟨q, hqK, rfl⟩).symm.trans (Eq.trans (PiLp.ext fun i => ?_)
    (map_zero toForm).symm))
  refine Fin.cases (hψ0 _) (fun i => ?_) i
  have h3 := congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i) (congrFun h2 q.2)
  have hu0 := QuaternionBundle.ne_zero_of_mem_gaugeGroup h.mem_gaugeGroup q
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h3.symm).resolve_right hu0)).resolve_left (inv_ne_zero hu0)

end Neck

variable [T2Space M] {C : ℝ≥0} {τ : M → ℝ} {R : ℝ} {φ b : ℝ → ℝ} {α β γ δ : ℝ}

/-- **Detection in a collar of an end.** -/
theorem QuaternionBundle.End.ae_eq_zero_of_collar (e : F.End J) {Z : M → Set M}
    (hZ : ∀ x, ∀ y ∈ Z x, x ∈ e.toEnd.map.target ∨ y ∈ e.toEnd.map.target →
      x ∈ e.toEnd.map.target ∧ y ∈ e.toEnd.map.target ∧
        (e.toEnd.map.symm y).1 = (e.toEnd.map.symm x).1)
    {P : Perturbation F} (hP : F.DependsOn Z P.toFun) (hτ : T.IsExhaustion τ)
    (hR : F.imaginaryValues.IsCurvatureBound R)
    (hM : ∀ S : Set M, IsClopen S → S.Nonempty → T.volume S = ⊤) (hA : F.IsSolution P.toFun A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C)
    (hp : ∀ K, ⟪p, P.sliceDeriv hA.isConnection hb hC 0 K⟫ = 0)
    (hPe : P.IsSymmetricOn e.toEnd.map.target) (hφ : IsCollarWeight φ b α β γ δ) (hα : 0 < α)
    {S S' : SliceTerm e.bundle}
    (hS : ∀ B, F.IsConnection B → ∀ t, 0 < e.toEnd.sign * t → ∀ y, P.toFun B (e.toEnd.map (t, y)) =
      liftForm ((φ (e.toEnd.sign * t) • S + b (e.toEnd.sign * t) • S').toFun (e.slice B t) y))
    (hi : ∀ t, e.toEnd.sign * t ∈ Icc α δ → ∀ f, e.bundle.IsSmooth f → (∀ y, (f y).re = 0) →
      e.bundle.covForm (e.slice A t) f = 0 → f = 0)
    (hg : e.bundle.IsGeneralInCollar S S' e.toEnd.sign α β (e.slice A))
    {𝓣 : Set (SliceTerm e.bundle)} (h𝓣 : SliceTerm.DetectsInCollar 𝓣)
    (h0 : ∀ S ∈ 𝓣, ∃ q : M → FormSpace, F.values.IsSmooth q ∧ HasCompactSupport q ∧
      (∀ x ∉ e.toEnd.map.target, q x = 0) ∧ (∀ t, 0 < e.toEnd.sign * t → ∀ y,
        q (e.toEnd.map (t, y)) = b (e.toEnd.sign * t) • liftForm (S.toFun (e.slice A t) y)) ∧
          ∫ x, ⟪toForm (p x), q x⟫ ∂T.volume = 0) :
    ∀ᵐ x ∂T.volume, x ∈ e.toEnd.map.target → p x = 0 :=
  hP.ae_eq_zero_of_collar e.toEnd.isProduct hZ e.isIdentification
    (O := {t | 0 < e.toEnd.sign * t}) (by ext q; simp [e.toEnd.mem_source_map]) rfl
    (fun q hq => congrArg Prod.fst (e.toEnd.map.left_inv hq)) hτ hR hA hb hC hp
    (hA.ae_apply_zero_eq_zero hb hC hτ hR hp hM) hPe hφ e.toEnd.sign_mul_self
    (fun t ht => hα.trans_le ht.1) hS hi hg h𝓣 h0

end FurtherProofs.Orbifold
