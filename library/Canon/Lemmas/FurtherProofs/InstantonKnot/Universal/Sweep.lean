/-
The difference of a closed form on connections over the slices at two times is exact.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Restriction
import Canon.Lemmas.Analysis.TranslationPrimitive
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.IntegralForm

/-!
# Forms on the slices at different times

A family of slices in a manifold restricts the sections of a bundle to the slices.  So a form on the
sections over the slices is for each time a form on the sections over the manifold.  If it is
closed, the forms at two times differ by an exact form: the primitive is the integral over the times
between them, with the velocity of the section in the first place.

## Main definitions

* `FurtherProofs.InstantonKnot.restriction φ τ`: the restriction of sections along the map `φ`.
* `FurtherProofs.InstantonKnot.MetricBundle.IsSliceFamily`: families of slices.
* `FurtherProofs.InstantonKnot.SectionForm.sweep`: the primitive.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.IsExtDeriv.sweep`: the homotopy formula.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory ConvexPrimitive

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

section Line

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {J : Set ℝ} {U : Set P} {k : ℕ}

/-- The homotopy formula on the product of a line with a space of parameters. -/
private theorem extDeriv_primitive_line (hJ : IsOpen J) (hJ' : Convex ℝ J) (hU : IsOpen U)
    {β : ℝ × P → (ℝ × P) [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hβ : ContDiffOn ℝ ∞ β (J ×ˢ U))
    (hd : ∀ z ∈ J ×ˢ U, extDeriv β z = 0) {s c : ℝ} (hs : s ∈ J) (hc : ∀ t ∈ J, t + c ∈ J) {p : P}
    (hp : p ∈ U) :
    let κ := fun q => (translationPrimitive (c, (0 : P)) β (s, q)).compContinuousLinearMap
      (ContinuousLinearMap.inr ℝ ℝ P)
    ContDiffAt ℝ ∞ κ p ∧ extDeriv κ p =
      (β (s + c, p)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ P) -
        (β (s, p)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ P) := by
  intro κ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU p hp
  set S : Set (ℝ × P) := J ×ˢ Metric.ball p r with hS
  have hSo : IsOpen S := hJ.prod Metric.isOpen_ball
  have hSc : Convex ℝ S := hJ'.prod (convex_ball p r)
  have hSU : S ⊆ J ×ˢ U := prod_mono Subset.rfl hball
  have hw : ∀ z ∈ S, z + (c, (0 : P)) ∈ S := fun z hz =>
    ⟨hc _ hz.1, by simpa using hz.2⟩
  have hz : (s, p) ∈ S := ⟨hs, Metric.mem_ball_self hr⟩
  set κ' := translationPrimitive (c, (0 : P)) β
  have h1 : ContDiffAt ℝ ∞ κ' (s, p) :=
    (contDiffOn_translationPrimitive hSc hSo.uniqueDiffOn hw (hβ.mono hSU)).contDiffAt
      (hSo.mem_nhds hz)
  have h2 : extDeriv κ' (s, p) = β (s + c, p) - β (s, p) := by
    have h := extDerivWithin_translationPrimitive hSc hSo.uniqueDiffOn hw (hβ.mono hSU)
      (fun z hz => by
        rw [extDerivWithin, fderivWithin_of_isOpen hSo hz]
        exact hd z (hSU hz)) hz
    rw [extDerivWithin, fderivWithin_of_isOpen hSo hz] at h
    rw [_root_.extDeriv, h]
    simp
  have hf : ContDiff ℝ ∞ fun q : P => (s, q) := contDiff_const.prodMk contDiff_id
  have hf' (q : P) : fderiv ℝ (fun q : P => (s, q)) q = ContinuousLinearMap.inr ℝ ℝ P :=
    (hasFDerivAt_prodMk_right s q).fderiv
  let L : ((ℝ × P) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] P [⋀^Fin k]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ ℝ P)
  have h4 : ContDiffAt ℝ ∞ κ p := L.contDiff.contDiffAt.comp p (h1.comp p hf.contDiffAt)
  refine ⟨h4, ?_⟩
  have h3 := extDeriv_pullback (h1.differentiableAt (by simp)) hf.contDiffAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  simp only [hf', h2] at h3
  exact h3

end Line

variable {M V N W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {k : ℕ}

@[simp]
theorem restriction_apply (φ : N → M) (τ : V →ₗ[ℝ] W) (A : M → V) (y : N) :
    restriction φ τ A y = τ (A (φ y)) := rfl

namespace SectionForm

/-- The integral of the form `Ω` over the slices at the times from `s` to `s + c`, with the velocity
in the first place. -/
def sweep (φ : ℝ × N → M) (τ : V →ₗ[ℝ] W) (s c : ℝ) (Ω : SectionForm N W (k + 1)) :
    SectionForm M V k :=
  integral (volume.restrict (Ioc (0 : ℝ) 1)) fun r A =>
    ((Ω (restriction (fun y => φ (s + r * c, y)) τ A)).curryLeft
      fun y => c • deriv (fun t => τ (A (φ (t, y)))) (s + r * c)).compLinearMap
        (restriction (fun y => φ (s + r * c, y)) τ)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [FiniteDimensional ℝ V] {J : Set ℝ} {U : Set P} {B : P → M → V} {φ : ℝ × N → M} {τ : V →ₗ[ℝ] W}
  {s c : ℝ} {Ω : SectionForm N W (k + 1)}

omit [FiniteDimensional ℝ P] in
/-- The variation of the slices of a family in the directions of the parameters. -/
theorem variation_slice (hJ : IsOpen J) (hU : IsOpen U)
    (hB : ∀ x, DifferentiableOn ℝ (fun q => B q x) U)
    (hB' : ∀ y, DifferentiableOn ℝ (fun z : ℝ × P => τ (B z.2 (φ (z.1, y)))) (J ×ˢ U)) {t : ℝ}
    (ht : t ∈ J) {p : P} (hp : p ∈ U) (v : P) :
    variation (fun (z : ℝ × P) y => τ (B z.2 (φ (z.1, y)))) (t, p) (0, v) =
      restriction (fun y => φ (t, y)) τ (variation B p v) := funext fun y => by
  have h := ((hB' y).differentiableAt ((hJ.prod hU).mem_nhds ⟨ht, hp⟩)).hasFDerivAt.comp p
    ((hasFDerivAt_const t p).prodMk (hasFDerivAt_id p))
  have h4 := τ.toContinuousLinearMap.hasFDerivAt.comp p
    ((hB (φ (t, y))).differentiableAt (hU.mem_nhds hp)).hasFDerivAt
  exact congrArg (· v) (h.unique h4)

theorem pullback_sweep (hJ : IsOpen J) (hJ' : Convex ℝ J) (hU : IsOpen U)
    (hB : ∀ x, DifferentiableOn ℝ (fun q => B q x) U)
    (hB' : ∀ y, DifferentiableOn ℝ (fun z : ℝ × P => τ (B z.2 (φ (z.1, y)))) (J ×ˢ U))
    (hΩ : ContDiffOn ℝ ∞ (Ω.pullback fun (z : ℝ × P) y => τ (B z.2 (φ (z.1, y)))) (J ×ˢ U))
    (hs : s ∈ J) (hc : ∀ t ∈ J, t + c ∈ J) {p : P} (hp : p ∈ U) :
    (Ω.sweep φ τ s c).pullback B p =
      (translationPrimitive (c, (0 : P)) (Ω.pullback fun (z : ℝ × P) y => τ (B z.2 (φ (z.1, y))))
        (s, p)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ P) := by
  set B' : ℝ × P → N → W := fun z y => τ (B z.2 (φ (z.1, y)))
  have ht {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : s + r * c ∈ J := by
    have h := hJ'.add_smul_mem hs (hc s hs) hr
    rwa [smul_eq_mul] at h
  have h1 {t : ℝ} (ht : t ∈ J) (y : N) : DifferentiableAt ℝ (fun z => B' z y) (t, p) :=
    (hB' y).differentiableAt ((hJ.prod hU).mem_nhds ⟨ht, hp⟩)
  have h2 {t : ℝ} (ht : t ∈ J) : variation B' (t, p) (c, 0) =
      fun y => c • deriv (fun t => τ (B p (φ (t, y)))) t := funext fun y => by
    have h := (h1 ht y).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))
    have h3 : deriv (fun t => τ (B p (φ (t, y)))) t = fderiv ℝ (fun z => B' z y) (t, p) (1, 0) :=
      h.deriv
    rw [h3, ← map_smul]
    simp
  have hS : Convex ℝ (J ×ˢ ({p} : Set P)) := hJ'.prod (convex_singleton p)
  have hw : ∀ z ∈ J ×ˢ ({p} : Set P), z + (c, (0 : P)) ∈ J ×ˢ ({p} : Set P) := fun z hz =>
    ⟨hc _ hz.1, by simpa using hz.2⟩
  have hβ : ContDiffOn ℝ ∞ (Ω.pullback B') (J ×ˢ {p}) :=
    hΩ.mono (prod_mono Subset.rfl (singleton_subset_iff.2 hp))
  ext v
  have h5 {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
      ((Ω (restriction (fun y => φ (s + r * c, y)) τ (B p))).curryLeft
        fun y => c • deriv (fun t => τ (B p (φ (t, y)))) (s + r * c)).compLinearMap
          (restriction (fun y => φ (s + r * c, y)) τ) (fun i => variation B p (v i)) =
      Ω.pullback B' ((s, p) + r • (c, (0 : P)))
        (Matrix.vecCons (c, 0) fun i => ContinuousLinearMap.inr ℝ ℝ P (v i)) := by
    have e : (s, p) + r • (c, (0 : P)) = (s + r * c, p) := by simp
    rw [e, pullback_apply, ← h2 (ht hr)]
    refine congrArg (Ω (B' (s + r * c, p))) (funext fun i => ?_)
    refine Fin.cases rfl (fun i => ?_) i
    exact (variation_slice hJ hU hB hB' (ht hr) hp (v i)).symm
  have h6 := translationPrimitive_apply hS hw hβ (x := (s, p)) ⟨hs, rfl⟩
    fun i => ContinuousLinearMap.inr ℝ ℝ P (v i)
  refine Eq.trans ?_ h6.symm
  have h7 : ContinuousOn (fun r : ℝ => Ω.pullback B' ((s, p) + r • (c, (0 : P)))
        (Matrix.vecCons (c, 0) fun i => ContinuousLinearMap.inr ℝ ℝ P (v i))) (Icc 0 1) :=
    (ContinuousAlternatingMap.apply ℝ (ℝ × P) ℝ _).continuous.comp_continuousOn
      (hβ.continuousOn.comp (by fun_prop : Continuous fun r : ℝ => (s, p) + r • (c, (0 : P))
        ).continuousOn fun r hr => ⟨by simpa using ht hr, by simp⟩)
  rw [intervalIntegral.integral_of_le zero_le_one, pullback_apply, sweep, integral_apply]
  · exact setIntegral_congr_fun measurableSet_Ioc fun r hr => h5 (Ioc_subset_Icc_self hr)
  · exact (h7.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun r hr => (h5 (Ioc_subset_Icc_self hr)).symm) measurableSet_Ioc

omit [FiniteDimensional ℝ V] in
/-- Forms on the slices see only the slices. -/
theorem SeesOnly.comap_slice {l : ℕ} (Ω : SectionForm N W l) (ψ : N → M) :
    (Ω.comap (restriction ψ τ)).SeesOnly (range ψ) := fun A A' a a' hA ha => by
  have h1 : restriction ψ τ A = restriction ψ τ A' :=
    funext fun y => congrArg τ (hA (mem_range_self y))
  have h2 : (fun i => restriction ψ τ (a i)) = fun i => restriction ψ τ (a' i) :=
    funext fun i => funext fun y => congrArg τ (ha i (mem_range_self y))
  show Ω (restriction ψ τ A) (fun i => restriction ψ τ (a i)) =
    Ω (restriction ψ τ A') fun i => restriction ψ τ (a' i)
  rw [h1, h2]

omit [FiniteDimensional ℝ V] in
theorem SeesOnly.sweep (Ω : SectionForm N W (k + 1)) (hJ : IsOpen J)
    (hs : ∀ r ∈ Icc (0 : ℝ) 1, s + r * c ∈ J) : (Ω.sweep φ τ s c).SeesOnly (φ '' (J ×ˢ univ)) := by
  intro A A' a a' hA ha
  refine linearIntegral_congr ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr => ?_))
  have ht := hs r (Ioc_subset_Icc_self hr)
  have h1 {t : ℝ} (ht : t ∈ J) (y : N) : φ (t, y) ∈ φ '' (J ×ˢ univ) :=
    mem_image_of_mem φ ⟨ht, mem_univ y⟩
  have h2 : restriction (fun y => φ (s + r * c, y)) τ A =
      restriction (fun y => φ (s + r * c, y)) τ A' := funext fun y => congrArg τ (hA (h1 ht y))
  have h3 : (fun i => restriction (fun y => φ (s + r * c, y)) τ (a i)) =
      fun i => restriction (fun y => φ (s + r * c, y)) τ (a' i) :=
    funext fun i => funext fun y => congrArg τ (ha i (h1 ht y))
  have h4 : (fun y => c • deriv (fun t => τ (A (φ (t, y)))) (s + r * c)) =
      fun y => c • deriv (fun t => τ (A' (φ (t, y)))) (s + r * c) := funext fun y =>
    congrArg (c • ·) (Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hJ.mem_nhds ht)
      fun t ht => congrArg τ (hA (h1 ht y))))
  show (Ω (restriction (fun y => φ (s + r * c, y)) τ A)).curryLeft _
    (fun i => restriction (fun y => φ (s + r * c, y)) τ (a i)) =
      (Ω (restriction (fun y => φ (s + r * c, y)) τ A')).curryLeft _
        fun i => restriction (fun y => φ (s + r * c, y)) τ (a' i)
  rw [h2, h3, h4]

end SectionForm

namespace MetricBundle

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {m : ℕ}
  {T : MetricFrame I M m}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {n : ℕ} {T' : MetricFrame I' N n} {F : MetricBundle T V} {F' : MetricBundle T' W}
  {𝒟 : Set (M → V)} {𝒟' : Set (N → W)} {J : Set ℝ} {φ : ℝ × N → M} {τ : V →ₗ[ℝ] W}

/-- The slices at the times in `J` of the sections in `𝒟` are in `𝒟'`.  The slices of smooth
families depend smoothly on the time and the parameters. -/
structure IsSliceFamily (F : MetricBundle T V) (F' : MetricBundle T' W) (𝒟 : Set (M → V))
    (𝒟' : Set (N → W)) (J : Set ℝ) (φ : ℝ × N → M) (τ : V →ₗ[ℝ] W) : Prop where
  isOpen : IsOpen J
  convex : Convex ℝ J
  mem {A : M → V} {t : ℝ} : A ∈ 𝒟 → t ∈ J → restriction (fun y => φ (t, y)) τ A ∈ 𝒟'
  isSmoothFamily {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {U : Set P} {B : P → M → V} : IsOpen U → F.IsSmoothFamily U B →
      F'.IsSmoothFamily (J ×ˢ U) fun z y => τ (B z.2 (φ (z.1, y)))

theorem IsExtDeriv.comap_slice {Ω : SectionForm N W k} {Ω' : SectionForm N W (k + 1)}
    (h : F'.IsExtDeriv 𝒟' Ω Ω') (hφ : F.IsSliceFamily F' 𝒟 𝒟' J φ τ) {t : ℝ} (ht : t ∈ J) :
    F.IsExtDeriv 𝒟 (Ω.comap (restriction (fun y => φ (t, y)) τ))
      (Ω'.comap (restriction (fun y => φ (t, y)) τ)) := by
  refine h.comap fun {P _ _ _ U B} hU hB h𝒟 => ⟨?_, fun p hp => hφ.mem (h𝒟 hp) ht, fun p hp => ?_⟩
  · exact (hφ.isSmoothFamily hU hB).comp_param (φ := fun q => (t, q)) (by fun_prop)
      fun q hq => ⟨ht, hq⟩
  · refine LinearMap.ext fun v => funext fun y => ?_
    have h4 := τ.toContinuousLinearMap.hasFDerivAt.comp p
      (((hB.contDiffOn (φ (t, y))).contDiffAt (hU.mem_nhds hp)).differentiableAt
        (by simp)).hasFDerivAt
    exact congrArg (· v) h4.fderiv

/-- **The homotopy formula.** -/
theorem IsExtDeriv.sweep {Ω : SectionForm N W (k + 1)} (h : F'.IsExtDeriv 𝒟' Ω 0)
    (hφ : F.IsSliceFamily F' 𝒟 𝒟' J φ τ) {s c : ℝ} (hs : s ∈ J) (hc : ∀ t ∈ J, t + c ∈ J) :
    F.IsExtDeriv 𝒟 (Ω.sweep φ τ s c) (Ω.comap (restriction (fun y => φ (s + c, y)) τ) -
      Ω.comap (restriction (fun y => φ (s, y)) τ)) := by
  have key {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
      {B : P → M → V} (hU : IsOpen U) (hB : F.IsSmoothFamily U B) (h𝒟 : MapsTo B U 𝒟) {p : P}
      (hp : p ∈ U) : ContDiffAt ℝ ∞ ((Ω.sweep φ τ s c).pullback B) p ∧
        _root_.extDeriv ((Ω.sweep φ τ s c).pullback B) p =
          (Ω.comap (restriction (fun y => φ (s + c, y)) τ) -
            Ω.comap (restriction (fun y => φ (s, y)) τ)).pullback B p := by
    have hB1 := hφ.isSmoothFamily hU hB
    have hJU := hφ.isOpen.prod hU
    have h𝒟' : MapsTo (fun (z : ℝ × P) y => τ (B z.2 (φ (z.1, y)))) (J ×ˢ U) 𝒟' :=
      fun z hz => hφ.mem (h𝒟 hz.2) hz.1
    have hβ := h.contDiffOn hJU hB1 h𝒟'
    have hd1 (x : M) : DifferentiableOn ℝ (fun q => B q x) U :=
      (hB.contDiffOn x).differentiableOn (by simp)
    have hd2 (y : N) : DifferentiableOn ℝ (fun z : ℝ × P => τ (B z.2 (φ (z.1, y)))) (J ×ˢ U) :=
      (hB1.contDiffOn y).differentiableOn (by simp)
    have h1 := extDeriv_primitive_line hφ.isOpen hφ.convex hU hβ
      (fun z hz => h.extDeriv_eq hJU hB1 h𝒟' z hz) hs hc hp
    have h2 : (Ω.sweep φ τ s c).pullback B =ᶠ[𝓝 p] _ :=
      Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq =>
        SectionForm.pullback_sweep hφ.isOpen hφ.convex hU hd1 hd2 hβ hs hc hq
    refine ⟨h1.1.congr_of_eventuallyEq h2, (h2.extDeriv_eq).trans (h1.2.trans ?_)⟩
    have h3 {t : ℝ} (ht : t ∈ J) : ((Ω.pullback fun (z : ℝ × P) y => τ (B z.2 (φ (z.1, y))))
        (t, p)).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ P) =
          (Ω.comap (restriction (fun y => φ (t, y)) τ)).pullback B p := by
      ext v
      refine congrArg (Ω _) (funext fun i => ?_)
      exact SectionForm.variation_slice hφ.isOpen hU hd1 hd2 ht hp (v i)
    rw [h3 hs, h3 (hc s hs)]
    rfl
  exact ⟨fun hU hB h𝒟 p hp => (key hU hB h𝒟 hp).1.contDiffWithinAt,
    fun hU hB h𝒟 p hp => (key hU hB h𝒟 hp).2⟩

end MetricBundle

end FurtherProofs.InstantonKnot
