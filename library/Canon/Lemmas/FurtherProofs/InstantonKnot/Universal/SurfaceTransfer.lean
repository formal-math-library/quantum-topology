/-
Surfaces are moved from one end of a four-manifold to others.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.EndSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.EndTrivector
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SurfaceForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.TimeAverage
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.TrivectorPrimitive

/-!
# Surfaces on the ends of a four-manifold

A map to the circle on a four-manifold with ends is dual to a hypersurface, whose boundary consists
of surfaces in the slices of the ends.  The sum of the two-forms of these surfaces is the exterior
derivative of a basic form on the connections.  So surfaces may be moved from some ends to others.

The primitive is a sum over the ends, of averages over times, and of the form which belongs to the
hypersurface.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.irreducibleOn`: the connections with
  irreducible slices.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isExtDeriv_surfaceForm`: the sum of
  the forms of the surfaces is exact.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace SectionForm

variable {M V N W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {k : ℕ} {φ : ℝ × N → M} {τ : V →ₗ[ℝ] W} {ρ : ℝ → ℝ}

/-- The values of an average. -/
theorem average_apply {Ω : SectionForm N W k} {A : M → V} {a : Fin k → M → V} {g : ℝ → ℝ}
    {J : Set ℝ} (hρ : Continuous ρ) (hρ' : HasCompactSupport ρ) (hJ : IsOpen J)
    (hρJ : tsupport ρ ⊆ J) (hg : ContinuousOn g J)
    (h : ∀ t ∈ J, Ω.comap (restriction (fun y => φ (t, y)) τ) A a = g t) :
    Ω.average φ τ ρ A a = ∫ t, ρ t * g t := by
  have h1 : Continuous fun t => ρ t * g t := continuous_of_tsupport fun t ht =>
    hρ.continuousAt.mul (hg.continuousAt (hJ.mem_nhds (hρJ (tsupport_mul_subset_left ht))))
  refine Eq.trans (congrArg (linearIntegral volume) (funext fun t => ?_))
    (linearIntegral_apply (h1.integrable_of_hasCompactSupport hρ'.mul_right))
  by_cases ht : t ∈ J
  · exact congrArg (ρ t * ·) (h t ht)
  · have h0 : ρ t = 0 := image_eq_zero_of_notMem_tsupport fun h' => ht (hρJ h')
    show ρ t * _ = ρ t * _
    rw [h0, zero_mul, zero_mul]

/-- Averages are linear in the form. -/
theorem average_add_smul (Ω Ω' : SectionForm N W k) (c : ℝ) : (Ω + c • Ω').average φ τ ρ =
    Ω.average φ τ ρ + c • Ω'.average φ τ ρ := by
  funext A
  ext a
  let g (Ω : SectionForm N W k) (t : ℝ) : ℝ :=
    ρ t * Ω.comap (restriction (fun y => φ (t, y)) τ) A a
  have h1 : g (Ω + c • Ω') = g Ω + c • g Ω' := funext fun t =>
    (mul_add _ _ _).trans (congrArg (_ + ·) (mul_left_comm _ _ _))
  have h2 := congrArg (linearIntegral volume) h1
  rwa [map_add, map_smul] at h2

end SectionForm

namespace QuaternionBundle

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} [I.Boundaryless] [T2Space M] [T.HasGreen]
  (hβ : IsClosedBivector T β) (hA : A ∈ F.irreducibles)
include hβ hA

/-- The primitive of the form of a surface is invariant under gauge transformations. -/
theorem gaugePrimitive_gaugeTransform {u : M → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup)
    {b : Fin 1 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hb : F.IsConnection (b 0)) :
    F.gaugePrimitive β (F.gaugeTransform u A) (fun i => conjForm u (b i)) =
      F.gaugePrimitive β A b := by
  have h0 := ne_zero_of_mem_gaugeGroup hu
  refine (gaugePrimitive_apply hβ (mem_irreducibles_gaugeTransform hA hu) _).trans
    (Eq.trans ?_ (gaugePrimitive_apply hβ hA _).symm)
  rw [gaugeMap_apply (mem_irreducibles_gaugeTransform hA hu), gaugeMap_apply hA,
    smoothPart_apply (hb.conjForm hu), smoothPart_apply hb,
    gaugePart_gaugeTransform hA.1 hA.2 hu hb]
  simp only [curvature_gaugeTransform (hA.1.1.isDiffAt _) (hu.1.isSmoothAt _) (h0 _),
    inner_conj (h0 _)]

/-- The primitive of the form of a surface on covariant derivatives. -/
theorem gaugePrimitive_covForm {ξ : M → ℍ[ℝ]} (hξ : F.IsSmooth ξ) (hξ' : ∀ x, (ξ x).re = 0)
    {b : Fin 1 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hb : b 0 = F.covForm A ξ) :
    F.gaugePrimitive β A b = ∫ x, ∑ i, ∑ j, β x i j * ⟪ξ x, F.curvature A i j x⟫ ∂T.volume := by
  refine (gaugePrimitive_apply hβ hA _).trans ?_
  rw [gaugeMap_apply hA, hb, smoothPart_apply (isConnection_covForm hA.1 hξ hξ'),
    gaugePart_covForm hA.1 hA.2 hξ hξ']

end Slice

section End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {T : MetricFrame I M 4} {S : MetricFrame I' N 3} {F : QuaternionBundle T}
  {G : QuaternionBundle S} {j : OpenPartialHomeomorph (ℝ × N) M} {J : Set ℝ} {ρ : ℝ → ℝ}
  {A : M → FormSpace} {ξ : M → ℍ[ℝ]}
  {β : N → PiLp 2 fun _ : Fin 3 => PiLp 2 fun _ : Fin 3 => ℝ}

variable (h : G.cylinder.IsIdentification F.toMetricBundle j) (hj : J ×ˢ univ ⊆ j.source)
include h hj

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The slices of a smooth section form a smooth family. -/
theorem isSmoothFamily_slice (hξ : F.IsSmooth ξ) :
    G.IsSmoothFamily J fun t y => ξ (j (t, y)) := fun l => by
  have h1 := h.contMDiffOn_read (hξ.isSmoothFamily (P := ℝ) (U := univ)) l
  exact h1.comp (s := J ×ˢ S.source l) (contMDiff_const.prodMk contMDiff_id :
    ContMDiff (𝓘(ℝ, ℝ).prod I') (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I')) ∞
      fun z : ℝ × N => ((0 : ℝ), z)).contMDiffOn fun z hz =>
        ⟨mem_univ _, hj ⟨hz.1, mem_univ _⟩, hz.2⟩

variable [MeasurableSpace E'] [BorelSpace E'] [I'.Boundaryless] [CompactSpace N] [T2Space N]
  [MeasurableSpace N] [BorelSpace N] (hJ : IsOpen J) (hJ' : Convex ℝ J) (hρ : Continuous ρ)
  (hρ' : HasCompactSupport ρ) (hρJ : tsupport ρ ⊆ J) (hβ : IsClosedBivector S β)
include hJ hJ' hρ hρ' hρJ hβ

omit [CompactSpace N] in
/-- The average of the pairing of two smooth forms. -/
theorem average_pairForm {b c : M → FormSpace} (hb : F.forms.IsSmooth b) (hc : F.forms.IsSmooth c) :
    (pairForm S β).average j (tailForm 3 ℍ[ℝ]) ρ A ![b, c] = ∫ t, ρ t * ∫ y, ∑ i, ∑ k, β y i k *
      ⟪b (j (t, y)) i.succ, c (j (t, y)) k.succ⟫ ∂S.volume := by
  have h1 {b : M → FormSpace} (hb : F.forms.IsSmooth b) :
      G.forms.IsSmoothFamily J fun t => sliceForm j t b :=
    ((h.isSliced hJ hJ' hj univ).isSmoothFamily isOpen_univ
      (hb.isSmoothFamily (P := ℝ) (U := univ))).comp_param (φ := fun t => (t, 0)) (by fun_prop)
        fun t ht => ⟨ht, mem_univ _⟩
  refine SectionForm.average_apply hρ hρ' hJ hρJ
    (contDiffOn_integral_pair hβ hJ (h1 hb) (h1 hc)).continuousOn fun t ht => ?_
  refine Eq.trans (congrArg (pairForm S β (sliceForm j t A)) (funext fun i => ?_))
    (pairForm_apply hβ ((h1 hb).isSmooth ht) ((h1 hc).isSmooth ht) _)
  fin_cases i <;> rfl

/-- The average of the primitives of the forms of a surface, on covariant derivatives. -/
theorem average_gaugePrimitive_covForm [BoundarylessManifold I M]
    (hA : ∀ t ∈ J, sliceForm j t A ∈ G.irreducibles) (hA' : F.IsConnection A) (hξ : F.IsSmooth ξ)
    (hξ' : ∀ x, (ξ x).re = 0) {a : Fin 1 → M → FormSpace} (ha : a 0 = F.covForm A ξ) :
    (G.gaugePrimitive β).average j (tailForm 3 ℍ[ℝ]) ρ A a = ∫ t, ρ t * ∫ y, ∑ i, ∑ k, β y i k *
      ⟪ξ (j (t, y)), F.curvature A i.succ k.succ (j (t, y))⟫ ∂S.volume := by
  have h1 : G.forms.IsSmoothFamily J fun t => sliceForm j t A :=
    ((h.isSliced hJ hJ' hj univ).isSmoothFamily isOpen_univ
      (hA'.1.isSmoothFamily (P := ℝ) (U := univ))).comp_param (φ := fun t => (t, 0)) (by fun_prop)
        fun t ht => ⟨ht, mem_univ _⟩
  have h2 {t : ℝ} (ht : t ∈ J) (y : N) (i k : Fin 3) :
      G.curvature (sliceForm j t A) i k y = F.curvature A i.succ k.succ (j (t, y)) := by
    have hy : (t, y) ∈ j.source := hj ⟨ht, mem_univ y⟩
    have h3 := hA'.1.isDiffAt (j (t, y))
    rw [← curvature_comp h hy h3,
      curvature_cylinder_succ ((h.forms.isDiffAt_comp_iff hy).2 h3)]
    rfl
  have h3 := ((G.isParallelPairing_innerForm.forms.isSmoothFamily (isSmoothFamily_slice h hj hξ)
    (isSmoothFamily_curvatureForm hJ h1)).contDiffOn_integral_inner hJ hβ.isSmooth
      hβ.hasCompactSupport).continuousOn
  simp only [inner_eq_sum_mul] at h3
  refine SectionForm.average_apply hρ hρ' hJ hρJ (h3.congr fun t ht => ?_) fun t ht => ?_
  · simp only [← h2 ht]
    rfl
  · have hy y : (t, y) ∈ j.source := hj ⟨ht, mem_univ y⟩
    have h4 : sliceForm j t (a 0) = G.covForm (sliceForm j t A) fun y => ξ (j (t, y)) :=
      (congrArg _ ha).trans (sliceForm_covForm h hy hξ A)
    simp only [← h2 ht]
    exact gaugePrimitive_covForm (b := fun i => sliceForm j t (a i)) hβ (hA t ht)
      (isSmooth_slice h hy hξ) (fun _ => hξ' _) h4

omit hJ hJ' hρ hρ' in
/-- The average of the primitives is invariant under gauge transformations. -/
theorem average_gaugePrimitive_gaugeTransform {u : M → ℍ[ℝ]} {a : Fin 1 → M → FormSpace}
    (hA : ∀ t ∈ J, sliceForm j t A ∈ G.irreducibles) (hu : u ∈ F.gaugeGroup)
    (ha : ∀ i, F.IsConnection (a i)) : (G.gaugePrimitive β).average j (tailForm 3 ℍ[ℝ]) ρ
      (F.gaugeTransform u A) (fun i => conjForm u (a i)) =
        (G.gaugePrimitive β).average j (tailForm 3 ℍ[ℝ]) ρ A a := by
  refine congrArg (linearIntegral (volume : Measure ℝ)) (funext fun t => ?_)
  by_cases ht : t ∈ J
  · have hy y : (t, y) ∈ j.source := hj ⟨ht, mem_univ y⟩
    have h1 := gaugePrimitive_gaugeTransform (b := fun i => sliceForm j t (a i)) hβ (hA t ht)
      (mem_gaugeGroup_slice h hy hu) (isConnection_slice h hy (ha 0))
    rw [← sliceForm_gaugeTransform h hy hu.1] at h1
    exact congrArg (ρ t * ·) h1
  · have h0 : ρ t = 0 := image_eq_zero_of_notMem_tsupport fun h' => ht (hρJ h')
    show ρ t * _ = ρ t * _
    rw [h0, zero_mul, zero_mul]

variable (j β ρ) in
/-- The part of the primitive which belongs to one end. -/
def endPrimitive (G : QuaternionBundle S) (s : ℝ) : SectionForm M FormSpace 1 :=
  (G.gaugePrimitive β).average j (tailForm 3 ℍ[ℝ]) ρ + (-1 : ℝ) •
    .integral volume fun t => ρ t • (G.surfaceForm β).sweep j (tailForm 3 ℍ[ℝ]) s (t - s)

omit hρ in
/-- The exterior derivative of the part of one end. -/
theorem isExtDeriv_endPrimitive (hρ : ContDiff ℝ ∞ ρ) (hρ1 : ∫ t, ρ t = 1) {s : ℝ} (hs : s ∈ J) :
    F.forms.IsExtDeriv {A | ∀ t ∈ J, sliceForm j t A ∈ G.irreducibles} (endPrimitive j ρ β G s)
      ((G.surfaceForm β).comap (sliceForm j s) +
        (2 : ℝ) • (pairForm S β).average j (tailForm 3 ℍ[ℝ]) ρ) := by
  have hφ := h.isSliced hJ hJ' hj G.irreducibles
  have h1 := (isExtDeriv_gaugePrimitive (F := G) hβ).average hφ hρ hρ' hρJ
  have h2 := (isExtDeriv_surfaceForm (F := G) hβ).average_sub hφ hρ hρ' hρJ hs
  have h3 := h1.add (h2.const_smul (-1))
  rw [hρ1, SectionForm.average_add_smul] at h3
  have h4 (x y z : SectionForm M FormSpace 2) :
      x + (2 : ℝ) • y + (-1 : ℝ) • (x - (1 : ℝ) • z) = z + (2 : ℝ) • y := by module
  rwa [h4] at h3

omit h hj hβ hρ hρ' [I'.Boundaryless] [CompactSpace N] [T2Space N] in
/-- The part of one end sees only the end. -/
theorem seesOnly_endPrimitive {s : ℝ} (hs : s ∈ J) {K : Set M} (hK : ∀ t ∈ J, ∀ y, j (t, y) ∈ K) :
    (endPrimitive j ρ β G s).SeesOnly K := by
  have key {k : ℕ} {Ω : ℝ → SectionForm M FormSpace k} (hΩ : ∀ t ∈ J, (Ω t).SeesOnly K) :
      (SectionForm.integral volume fun t => ρ t • Ω t).SeesOnly K :=
    SectionForm.SeesOnly.integral volume fun t A A' a a' hA ha => by
      by_cases ht : t ∈ J
      · exact congrArg (ρ t * ·) (hΩ t ht hA ha)
      · have h0 : ρ t = 0 := image_eq_zero_of_notMem_tsupport fun h' => ht (hρJ h')
        show ρ t * _ = ρ t * _
        rw [h0, zero_mul, zero_mul]
  refine .add (key fun t ht => (SectionForm.SeesOnly.comap_slice _ _).mono
    (range_subset_iff.2 (hK t ht))) (.const_smul (key fun t ht => (SectionForm.SeesOnly.sweep _ hJ
      fun r hr => ?_).mono ?_) (-1))
  · have h1 := hJ'.add_smul_sub_mem hs ht hr
    rwa [smul_eq_mul] at h1
  · rintro _ ⟨p, hp, rfl⟩
    exact hK p.1 hp.1 p.2

variable [BoundarylessManifold I M] [T2Space M]

omit hJ hρ hρ' in
/-- The forms which compare the form of a surface at different times are basic. -/
theorem isBasic_average_sweep {s : ℝ} (hs : s ∈ J) :
    F.IsBasic {A | ∀ t ∈ J, sliceForm j t A ∈ G.irreducibles} (.integral volume fun t =>
      ρ t • (G.surfaceForm β).sweep j (tailForm 3 ℍ[ℝ]) s (t - s)) := by
  refine .integral volume fun t => ?_
  by_cases ht : t ∈ J
  · have h1 {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : s + r * (t - s) ∈ J := by
      have h2 := hJ'.add_smul_sub_mem hs ht hr
      rwa [smul_eq_mul] at h2
    have h2 := (isBasic_surfaceForm hβ).sweep (fun A hA u hu =>
      mem_irreducibles_gaugeTransform hA hu) h fun r hr y => hj ⟨h1 hr, mem_univ y⟩
    exact (h2.mono fun A (hA : ∀ t ∈ J, sliceForm j t A ∈ G.irreducibles) r hr =>
      hA _ (h1 hr)).const_smul _
  · have h0 : ρ t = 0 := image_eq_zero_of_notMem_tsupport fun h' => ht (hρJ h')
    refine ⟨fun _ _ _ _ => ?_, fun _ _ _ _ _ => ?_⟩
    · show ρ t * _ = ρ t * _
      rw [h0, zero_mul, zero_mul]
    · show ρ t * _ = 0
      rw [h0, zero_mul]

omit hJ hρ hρ' in
/-- The part of one end is invariant under gauge transformations. -/
theorem endPrimitive_gaugeTransform {s : ℝ} (hs : s ∈ J) {u : M → ℍ[ℝ]}
    {a : Fin 1 → M → FormSpace} (hA : ∀ t ∈ J, sliceForm j t A ∈ G.irreducibles)
    (hA' : F.IsConnection A) (hu : u ∈ F.gaugeGroup) (ha : ∀ i, F.IsConnection (a i)) :
    endPrimitive j ρ β G s (F.gaugeTransform u A) (fun i => conjForm u (a i)) =
      endPrimitive j ρ β G s A a :=
  congrArg₂ (· + ·) (average_gaugePrimitive_gaugeTransform h hj hρJ hβ hA hu ha)
    (congrArg ((-1 : ℝ) * ·) ((isBasic_average_sweep h hj hJ' hρJ hβ hs).apply_gaugeTransform
      hA hA' hu ha))

/-- The part of one end on covariant derivatives. -/
theorem endPrimitive_covForm {s : ℝ} (hs : s ∈ J) (hA : ∀ t ∈ J, sliceForm j t A ∈ G.irreducibles)
    (hA' : F.IsConnection A) (hξ : F.IsSmooth ξ) (hξ' : ∀ x, (ξ x).re = 0)
    {a : Fin 1 → M → FormSpace} (ha : a 0 = F.covForm A ξ) :
    endPrimitive j ρ β G s A a = ∫ t, ρ t * ∫ y, ∑ i, ∑ k, β y i k *
      ⟪ξ (j (t, y)), F.curvature A i.succ k.succ (j (t, y))⟫ ∂S.volume := by
  have h1 := (isBasic_average_sweep h hj hJ' hρJ hβ hs).apply_eq_zero (i := 0) hA hA' hξ hξ' ha
  refine (congrArg₂ (· + ·) (average_gaugePrimitive_covForm h hj hJ hJ' hρ hρ' hρJ hβ hA hA' hξ hξ'
    ha) (congrArg ((-1 : ℝ) * ·) h1)).trans ?_
  rw [mul_zero, add_zero]

end End

namespace Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ}

/-- The connections whose slices on the ends are irreducible at the times in `S`. -/
def irreducibleOn (W : F.Ends N ε) (S : Set ℝ) : Set (M → FormSpace) :=
  {A | ∀ k, ∀ t ∈ S, sliceForm (W.endAt k).map (ε k * t) A ∈ (N k).bundle.irreducibles}

/-- **Surfaces may be moved from some ends to the others.**  For a map to the circle on `M` the sum
of the forms on the slices is the exterior derivative of a basic form. -/
theorem exists_isExtDeriv_surfaceForm [Fintype κ] (W : F.Ends N ε) {θ : M → ℂ}
    {f : ∀ k, (N k).Slice → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ' : ∀ x, ‖θ x‖ = 1) {a b s : ℝ}
    (ha : 0 ≤ a) (hs : s ∈ Ioo a b)
    (hf : ∀ k (p : ℝ × (N k).Slice), a < ε k * p.1 → θ ((W.endAt k).map p) = f k p.2) :
    ∃ β : SectionForm M FormSpace 1,
      F.forms.IsExtDeriv (W.irreducibleOn (Icc a b)) β (∑ k, ε k • ((N k).bundle.surfaceForm
        fun y => dualForm ((N k).frame.formComponents (angularForm J (f k)) y)).comap
          (sliceForm (W.endAt k).map (ε k * s))) ∧
      F.IsBasic (W.irreducibleOn (Icc a b)) β ∧ β.SeesOnly {x | W.time x ≤ b} := by
  have : SigmaCompactSpace M := ⟨⟨fun m => {x | W.time x ≤ m},
    fun m => W.isEndSystem.isCompact_le m,
    eq_univ_of_forall fun x => mem_iUnion.2 (exists_nat_ge (W.time x))⟩⟩
  -- the weight
  obtain ⟨ρ, hρ, hρ', hρab, hρ1⟩ : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      tsupport ρ ⊆ Ioo a b ∧ ∫ t, ρ t = 1 := by
    have h0 : 0 < min (s - a) (b - s) := lt_min (sub_pos.2 hs.1) (sub_pos.2 hs.2)
    let B : ContDiffBump s := ⟨min (s - a) (b - s) / 4, min (s - a) (b - s) / 2, by positivity,
      by linarith⟩
    refine ⟨B.normed volume, B.contDiff_normed, B.hasCompactSupport_normed, ?_, B.integral_normed⟩
    have h1 : B.rOut = min (s - a) (b - s) / 2 := rfl
    rw [B.tsupport_normed_eq, Real.closedBall_eq_Icc, h1]
    exact Icc_subset_Ioo (by linarith [min_le_left (s - a) (b - s)])
      (by linarith [min_le_right (s - a) (b - s)])
  obtain ⟨ζ, hζ, hζb, hζd⟩ := W.exists_isTrivector hθ hθ' ha hf hρ hρ'
    (hρab.trans Ioo_subset_Ioi_self) hρ1
  -- the ends
  have hε k : ε k * ε k = 1 := W.sign_mul_self k
  have hεt k (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, hε, one_mul]
  let O k : Set ℝ := {t | ε k * t ∈ Ioo a b}
  have hO k : IsOpen (O k) := isOpen_Ioo.preimage (continuous_const_mul (ε k))
  have hO' k : Convex ℝ (O k) := (convex_Ioo a b).linear_preimage (LinearMap.mulLeft ℝ (ε k))
  have hj k : O k ×ˢ univ ⊆ (W.endAt k).map.source := fun p hp =>
    ((W.endAt k).mem_source_map p).2 (ha.trans_lt hp.1.1)
  have hρO k : tsupport (fun t => ρ (ε k * t)) ⊆ O k :=
    (tsupport_comp_subset_preimage ρ (continuous_const_mul (ε k))).trans (preimage_mono hρab)
  have hρk k : ContDiff ℝ ∞ fun t => ρ (ε k * t) := hρ.comp (contDiff_const.mul contDiff_id)
  have hρk' k : HasCompactSupport fun t => ρ (ε k * t) :=
    hρ'.comp_smul (c := ε k) fun h0 => by simpa [h0] using hε k
  have hρk1 k : ∫ t, ρ (ε k * t) = 1 := by
    have h1 : |(ε k)⁻¹| = 1 := by
      rcases mul_self_eq_one_iff.1 (hε k) with h1 | h1 <;> simp [h1]
    rw [Measure.integral_comp_mul_left, h1, one_smul, hρ1]
  have hsO k : ε k * s ∈ O k := by
    show ε k * (ε k * s) ∈ Ioo a b
    rwa [hεt]
  have hβ k : IsClosedBivector (N k).frame fun y =>
      dualForm ((N k).frame.formComponents (angularForm J (f k)) y) := by
    have h1 (y : (N k).Slice) : a < ε k * (ε k * (a + 1), y).1 := by
      rw [hεt]
      exact lt_add_one a
    refine isClosedBivector_angularForm (fun y => ?_) fun y => hf k _ (h1 y) ▸ hθ' _
    have h2 := ((hθ _).comp _ ((W.endAt k).isIdentification.contMDiffAt
      (((W.endAt k).mem_source_map _).2 (ha.trans_lt (h1 y))))).comp y
        (contMDiffAt_const.prodMk contMDiffAt_id)
    exact h2.congr_of_eventuallyEq (.of_forall fun y => (hf k _ (h1 y)).symm)
  have hA {A : M → FormSpace} (hA : A ∈ W.irreducibleOn (Icc a b)) k :
      ∀ t ∈ O k, sliceForm (W.endAt k).map t A ∈ (N k).bundle.irreducibles := fun t ht => by
    have h1 := hA k (ε k * t) (Ioo_subset_Icc_self ht)
    rwa [hεt] at h1
  let β k (y : (N k).Slice) := dualForm ((N k).frame.formComponents (angularForm J (f k)) y)
  let X k := endPrimitive (W.endAt k).map (fun t => ρ (ε k * t)) (β k) (N k).bundle (ε k * s)
  let Y k := (pairForm (N k).frame (β k)).average (W.endAt k).map (tailForm 3 ℍ[ℝ])
    fun t => ρ (ε k * t)
  have hX k := (isExtDeriv_endPrimitive (W.endAt k).isIdentification (hj k) (hO k) (hO' k) (hρk' k)
    (hρO k) (hβ k) (hρk k) (hρk1 k) (hsO k)).mono fun A hA' => hA hA' k
  have hsum {k : ℕ} (S : Finset κ) (Ω : κ → SectionForm M FormSpace k) (A : M → FormSpace)
      (a : Fin k → M → FormSpace) : (∑ k ∈ S, ε k • Ω k) A a = ∑ k ∈ S, ε k * Ω k A a :=
    map_sum (AddMonoidHom.mk' (fun Ω : SectionForm M FormSpace k => Ω A a) fun _ _ => rfl) _ _
  have hY := isExtDeriv_trivectorPrimitive (F := F) hζ (Ω := ∑ k, ε k • Y k) fun A b c _ hb hc => by
    rw [hsum]
    refine Eq.trans ?_ (hζd _ (F.isParallelPairing_innerForm.flip.forms.isSmooth hc hb)).symm
    exact Finset.sum_congr rfl fun k _ => congrArg (ε k * ·) (average_pairForm
      (W.endAt k).isIdentification (hj k) (hO k) (hO' k) (hρk k).continuous (hρk' k) (hρO k) (hβ k)
        hb hc)
  refine ⟨∑ k, ε k • X k + F.trivectorPrimitive ζ, ?_, ⟨?_, ?_⟩, ?_⟩
  · have h1 (S : Finset κ) : F.forms.IsExtDeriv (W.irreducibleOn (Icc a b))
        (∑ k ∈ S, ε k • X k + F.trivectorPrimitive ζ)
        (∑ k ∈ S, ε k • (((N k).bundle.surfaceForm (β k)).comap
          (sliceForm (W.endAt k).map (ε k * s)) + (2 : ℝ) • Y k) + (-2 : ℝ) • ∑ k, ε k • Y k) := by
      classical
      induction S using Finset.induction_on with
      | empty => simpa using hY.mono (subset_univ _)
      | insert k S hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk, add_assoc, add_assoc]
        exact ((hX k).const_smul (ε k)).add ih
    have h2 (x y : κ → SectionForm M FormSpace 2) :
        ∑ k, ε k • (x k + (2 : ℝ) • y k) + (-2 : ℝ) • ∑ k, ε k • y k = ∑ k, ε k • x k := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by module
    have h3 := h1 Finset.univ
    rwa [h2] at h3
  · intro A u a' hA₁ hA' hu ha'
    refine congrArg₂ (· + ·) ((hsum _ _ _ _).trans (Eq.trans ?_ (hsum _ _ _ _).symm))
      (trivectorPrimitive_gaugeTransform hA' hu)
    exact Finset.sum_congr rfl fun k _ => congrArg (ε k * ·) (endPrimitive_gaugeTransform
      (W.endAt k).isIdentification (hj k) (hO' k) (hρO k) (hβ k) (hsO k) (hA hA₁ k) hA' hu
        ha')
  · intro A ξ a' i hA₁ hA' hξ hξ' ha'
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h1 := hζd _ (F.isParallelPairing_innerForm.forms.isSmooth hξ
      (isSmooth_curvatureForm hA'.1))
    refine (congrArg₂ (· + ·) ((hsum _ _ _ _).trans (Eq.trans ?_ h1.symm))
      (trivectorPrimitive_covForm hζ hA' hξ ha')).trans (add_neg_cancel _)
    exact Finset.sum_congr rfl fun k _ => congrArg (ε k * ·) (endPrimitive_covForm
      (W.endAt k).isIdentification (hj k) (hO k) (hO' k) (hρk k).continuous (hρk' k) (hρO k) (hβ k)
        (hsO k) (hA hA₁ k) hA' hξ hξ' ha')
  · intro A A' a' a'' hA₁ ha'
    refine congrArg₂ (· + ·) ((hsum _ _ _ _).trans (Eq.trans ?_ (hsum _ _ _ _).symm))
      (seesOnly_trivectorPrimitive (F := F) ?_ hA₁ ha')
    · refine Finset.sum_congr rfl fun k _ => congrArg (ε k * ·) (seesOnly_endPrimitive
        (hO k) (hO' k) (hρO k) (hsO k) (fun t ht y => ?_) hA₁ ha')
      exact (W.isEndSystem.apply_map k (t, y) (hj k ⟨ht, mem_univ y⟩)).trans_le ht.2.le
    · exact interior_maximal (fun x (hx : W.time x < b) => hx.le) (isOpen_lt
        W.isEndSystem.contMDiff.continuous continuous_const) |>.trans' (hζb b
          (hρab.trans Ioo_subset_Iio_self))

end Ends

end QuaternionBundle

end FurtherProofs.InstantonKnot
