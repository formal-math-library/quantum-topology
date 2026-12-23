/-
The pushed forward weight of a cylinder function at each point, read on patches.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.PushBoundsBox
import Canon.Lemmas.GaugeAnalysis.CritFinite.Bootstrap

/-!
# The one-form of a weight on patches

Let boxes in patches cover the support of a cut-off function on a solid torus.  A one-form whose
inner products with test forms are the integrals of the cut-off pairings of a weight is, at each
point of each patch, a sum over the boxes of the weight there, carried to the frame of the patch,
times coefficients that depend neither on the bundle nor on the weight.  These are smooth and vanish
off the image of a compact part of the box.

## Main definitions

* `GaugeAnalysis.IsTorusWeight`: a smooth covariant skew weight along a map of a solid torus.
* `GaugeAnalysis.IsPushForm`: a one-form dual to a cut-off weight.
* `GaugeAnalysis.TorusBox.coeff`: the coefficient of a box on a patch.

## Main results

* `GaugeAnalysis.eq_of_forall_setIntegral_eq`: one-forms with the same inner products are equal.
* `GaugeAnalysis.exists_pushForm`: the one-form dual to a cut-off weight exists.
* `GaugeAnalysis.TorusBox.exists_piece`: the one-form of a weight cut off inside one box.
* `GaugeAnalysis.exists_pushFormula`: the formula.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {P : BifoldBundle A} {q : ℝ × Coord 2 → M}
  {O : Set (ℝ × Coord 2)} {Φ : ℝ × Coord 2 → A.Index → Coord 3 → End3}

/-- A weight along a map of a solid torus over the set `O`: skew endomorphisms in each frame, which
change like sections of the adjoint bundle and are smooth in smooth lifts. -/
structure IsTorusWeight (P : BifoldBundle A) (q : ℝ × Coord 2 → M) (O : Set (ℝ × Coord 2))
    (Φ : ℝ × Coord 2 → A.Index → Coord 3 → End3) : Prop where
  /-- The values are skew. -/
  skew : ∀ p ∈ O, ∀ i x, A.IsRegularPoint i x → A.chart i x = q p → star (Φ p i x) = -Φ p i x
  /-- They change with the frames by conjugation. -/
  change : ∀ p ∈ O, ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y → A.chart i x = q p →
    A.chart j y = q p →
      Φ p j y = P.transition i j x y * Φ p i x * star (P.transition i j x y)
  /-- They are smooth in smooth lifts. -/
  contDiffAt : ∀ (i : A.Index) (γ : ℝ × Coord 2 → Coord 3), ∀ p ∈ O, ContDiffAt ℝ ∞ γ p →
    (∀ᶠ r in 𝓝 p, A.IsRegularPoint i (γ r) ∧ A.chart i (γ r) = q r) →
      ContDiffAt ℝ ∞ (fun r => Φ r i (γ r)) p

/-- The one-form `ν` is dual to the weight `Φ` cut off by `ρ`: its inner product with each test
form is the integral of the cut-off pairing. -/
def IsPushForm (g : BifoldMetric A) (P : BifoldBundle A) (q : ℝ × Coord 2 → M)
    (ρ : ℝ × Coord 2 → ℝ) (Φ : ℝ × Coord 2 → A.Index → Coord 3 → End3) (ν : FrameOneForm A) :
    Prop :=
  P.IsOneForm ν ∧ ∀ (j : A.Index) (K : Set (Coord 3)), IsCompact K →
    (∀ x ∈ K, A.IsRegularPoint j x) → InjOn (A.chart j) K → ∀ β, P.IsOneForm β →
      (∀ k y, y ∈ A.domain k → A.chart k y ∉ A.chart j '' K → β k y = 0) →
        ∫ x in K, Perturbation.innerDensity g j ν β x =
          ∫ p, ρ p * loopPairing (fun t => q (t, p.2)) (Φ p) β p.1

variable [IsManifold I ∞ M]

/-- One-forms with the same inner products with all test forms are equal. -/
theorem eq_of_forall_setIntegral_eq [T2Space M] (g : BifoldMetric A) {ν ν' : FrameOneForm A}
    (hν : P.IsOneForm ν) (hν' : P.IsOneForm ν')
    (h : ∀ (j : A.Index) (K : Set (Coord 3)), IsCompact K → (∀ x ∈ K, A.IsRegularPoint j x) →
      InjOn (A.chart j) K → ∀ β, P.IsOneForm β →
        (∀ k y, y ∈ A.domain k → A.chart k y ∉ A.chart j '' K → β k y = 0) →
          ∫ x in K, Perturbation.innerDensity g j ν β x =
            ∫ x in K, Perturbation.innerDensity g j ν' β x) : ν = ν' := by
  refine sub_eq_zero.1 ?_
  have e : ν - ν' = ν + (-1 : ℝ) • ν' := by rw [neg_one_smul, sub_eq_add_neg]
  rw [e]
  refine eq_zero_of_forall_setIntegral_eq_zero g (isOneForm_add hν (isOneForm_smul _ hν'))
    fun j K hK hreg hinj β hβ hβ0 => ?_
  simp only [innerDensity_add_left, innerDensity_smul_left]
  have hi := fun {c : FrameOneForm A} (hc : P.IsOneForm c) =>
    integrableOn_innerDensity g hc hβ hK fun y hy => (hreg y hy).1
  rw [integral_add (hi hν) ((hi hν').const_mul _), integral_const_mul,
    h j K hK hreg hinj β hβ hβ0]
  ring

/-- The one-form dual to a cut-off weight along immersed points exists. -/
theorem exists_pushForm [T2Space M] (g : BifoldMetric A)
    (hq : ContMDiff 𝓘(ℝ, ℝ × Coord 2) I ∞ q) (hO : IsOpen O)
    (himm : ∀ p ∈ O, Function.Injective (mfderiv 𝓘(ℝ, ℝ × Coord 2) I q p))
    (hw : IsTorusWeight P q O Φ) {ρ : ℝ × Coord 2 → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρc : HasCompactSupport ρ) (hρO : tsupport ρ ⊆ O) :
    ∃ ν, IsPushForm g P q ρ Φ ν := by
  obtain ⟨ν, hν, -, hνi⟩ := exists_loopPush g P hq hO
    (fun p hp => ⟨id, himm p hp⟩) (Z := ℝ) (Z₀ := univ) (Φ := fun _ => Φ)
    (fun _ _ => hw.change) (fun _ _ => hw.skew)
    (fun i γ z _ p hp hγ hl => (hw.contDiffAt i γ p hp hγ hl).comp (z, p) contDiffAt_snd)
    hρ hρc hρO
  exact ⟨ν 0, hν 0 trivial, hνi 0 trivial⟩

/-- The pairing along the loops, in a lift of the solid torus. -/
theorem loopPairing_eq_fderiv {b : FrameOneForm A} (hb : P.IsOneForm b)
    (hw : IsTorusWeight P q O Φ) {p : ℝ × Coord 2} (hp : p ∈ O) {i : A.Index}
    {γ : ℝ × Coord 2 → Coord 3} (hγ : ContDiffAt ℝ ∞ γ p)
    (hl : ∀ᶠ r in 𝓝 p, A.IsRegularPoint i (γ r) ∧ A.chart i (γ r) = q r) :
    loopPairing (fun t => q (t, p.2)) (Φ p) b p.1 =
      ∑ μ, fderiv ℝ γ p (1, 0) μ * innerEnd (Φ p i (γ p)) (b i (γ p) μ) := by
  have hline : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : Coord 2)) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ _)
  rw [loopPairing_eq hb (hw.change p hp) (i := i) (δ := fun s => γ (s, p.2))
    ((hγ.of_le (by simp)).comp p.1 (contDiffAt_id.prodMk contDiffAt_const))
    ((hline.continuousAt.tendsto).eventually hl)]
  have hd : deriv (fun s : ℝ => γ (s, p.2)) p.1 = fderiv ℝ γ p (1, 0) :=
    ((hγ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1 hline).deriv
  rw [hd, formPotential_apply, innerEnd_sum_right]
  simp only [innerEnd_smul_right]

namespace Patch

variable (a b : Patch A)

omit [IsManifold I ∞ M] in
/-- The map of a patch to its chart takes open sets to open sets. -/
theorem isOpen_image_toFun {U : Set (Coord 3)} (hU : IsOpen U) (hUs : U ⊆ a.source) :
    IsOpen (a.toFun '' U) := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := hy
  exact WebAtlas.IsDiffeoAt.image_mem_nhds
    ⟨WebAtlas.SmoothNear.of_contDiffOn a.isOpen_source a.contDiffOn_toFun (hUs hx),
      a.bijective_fderiv x (hUs hx)⟩ (hU.mem_nhds hx)

/-- The change of charts from the chart of the patch `a` to the values of the patch `b`. -/
def changeLift (z : Coord 3) : Coord 3 :=
  b.toFun (b.pointInv (A.chart a.index z))

/-- It is a change of charts over the points of the patch `b`. -/
theorem isLift_changeLift {U : Set M} (hU : IsOpen U) (hUb : U ⊆ b.point '' b.source) :
    A.IsLift a.index b.index (A.domain a.index ∩ A.chart a.index ⁻¹' U) (a.changeLift b) := by
  have ho := (A.continuousOn_chart a.index).isOpen_inter_preimage (A.isOpen_domain a.index) hU
  refine ⟨ho, inter_subset_left, fun z hz => (b.mapsTo (b.point_pointInv (hUb hz.2)).1).1,
    fun z hz => ?_, fun z hz => (b.point_pointInv (hUb hz.2)).2⟩
  exact (contMDiffAt_iff_contDiffAt.1 ((b.section_.contMDiffOn_toFun.contMDiffAt
    (b.section_.isOpen_baseSet.mem_nhds (hUb hz.2))).comp z
      (A.contMDiffAt_chart a.index z hz.1
        (Marking.isFree_of_mem_domain hz.1)))).contDiffWithinAt

end Patch

namespace TorusBox

variable (b : TorusBox A q) (e : Coord 3 ≃L[ℝ] ℝ × Coord 2)

/-- The lift of the box to the chart of its patch, on three-space. -/
def chartMap (r : Coord 3) : Coord 3 :=
  b.patch.toFun (b.lift (e r))

/-- Its inverse. -/
def chartInv (y : Coord 3) : Coord 3 :=
  e.symm (b.inv (b.patch.pointInv (A.chart b.patch.index y)))

omit [IsManifold I ∞ M] in
/-- The lift to the chart is smooth. -/
theorem contDiffOn_chartMap : ContDiffOn ℝ ∞ (b.chartMap e) (e ⁻¹' b.set) :=
  b.patch.contDiffOn_toFun.comp (b.contDiffOn_lift.comp e.contDiff.contDiffOn fun _ hr => hr)
    fun _ hr => b.image_subset_source ⟨_, hr, rfl⟩

omit [IsManifold I ∞ M] in
/-- The values of the lift to the chart on a part of the box. -/
theorem image_chartMap (C : Set (ℝ × Coord 2)) :
    b.chartMap e '' (e ⁻¹' C) = b.patch.toFun '' (b.lift '' C) := by
  conv_rhs => rw [← Set.image_preimage_eq C e.surjective, image_image, image_image]
  rfl

omit [IsManifold I ∞ M] in
/-- The points over these values. -/
theorem chart_image_chartMap {C : Set (ℝ × Coord 2)} (hC : C ⊆ b.set) :
    A.chart b.patch.index '' (b.chartMap e '' (e ⁻¹' C)) = q '' C := by
  rw [image_chartMap, image_image, ← b.image_point hC]
  rfl

omit [IsManifold I ∞ M] in
/-- The image in the chart is open. -/
theorem isOpen_image_chartMap : IsOpen (b.chartMap e '' (e ⁻¹' b.set)) := by
  rw [image_chartMap]
  exact b.patch.isOpen_image_toFun b.isOpen_image b.image_subset_source

omit [IsManifold I ∞ M] in
/-- The inverse on the values of the lift. -/
theorem chartInv_toFun {p : ℝ × Coord 2} (hp : p ∈ b.set) :
    b.chartInv e (b.patch.toFun (b.lift p)) = e.symm p := by
  rw [chartInv, show A.chart b.patch.index (b.patch.toFun (b.lift p)) = b.patch.point (b.lift p)
    from rfl, b.patch.pointInv_point (b.image_subset_source ⟨p, hp, rfl⟩), b.inv_lift p hp]

/-- The inverse is smooth on the image. -/
theorem contDiffOn_chartInv :
    ContDiffOn ℝ ∞ (b.chartInv e) (b.chartMap e '' (e ⁻¹' b.set)) := by
  rw [image_chartMap]
  rintro _ ⟨x, hx, rfl⟩
  have hxs := b.image_subset_source hx
  have hpi : ContMDiffAt I 𝓘(ℝ, Coord 3) ∞ b.patch.pointInv
      (A.chart b.patch.index (b.patch.toFun x)) :=
    b.patch.contMDiffOn_pointInv.contMDiffAt
      ((b.patch.isOpen_image b.patch.isOpen_source subset_rfl).mem_nhds
        (mem_image_of_mem b.patch.point hxs))
  have h1 : ContDiffAt ℝ ∞ (fun y => b.patch.pointInv (A.chart b.patch.index y))
      (b.patch.toFun x) :=
    contMDiffAt_iff_contDiffAt.1 (hpi.comp (b.patch.toFun x)
      (A.contMDiffAt_chart _ _ (b.patch.mapsTo hxs).1 (b.patch.mapsTo hxs).2))
  have h2 : ContDiffAt ℝ ∞ b.inv (b.patch.pointInv (A.chart b.patch.index (b.patch.toFun x))) := by
    rw [show A.chart b.patch.index (b.patch.toFun x) = b.patch.point x from rfl,
      b.patch.pointInv_point hxs]
    exact b.contDiffOn_inv.contDiffAt (b.isOpen_image.mem_nhds hx)
  exact (e.symm.contDiff.contDiffAt.comp _ (h2.comp (b.patch.toFun x) (f := fun y =>
    b.patch.pointInv (A.chart b.patch.index y)) h1)).contDiffWithinAt

/-- The lift to the chart is a diffeomorphism onto regular points. -/
theorem chartMap_spec {r : Coord 3} (hr : r ∈ e ⁻¹' b.set) :
    A.IsRegularPoint b.patch.index (b.chartMap e r) ∧ b.chartInv e (b.chartMap e r) = r ∧
      (fderiv ℝ (b.chartMap e) r).det ≠ 0 := by
  have hinv : ∀ r' ∈ e ⁻¹' b.set, b.chartInv e (b.chartMap e r') = r' := fun r' hr' => by
    rw [chartMap, b.chartInv_toFun e hr', e.symm_apply_apply]
  refine ⟨b.patch.mapsTo (b.image_subset_source ⟨_, hr, rfl⟩), hinv r hr, ?_⟩
  have ho := b.isOpen_set.preimage e.continuous
  have h := (WebAtlas.IsDiffeoAt.of_leftInverse
    (WebAtlas.SmoothNear.of_contDiffOn ho (b.contDiffOn_chartMap e) hr)
    (((b.contDiffOn_chartInv e).contDiffAt ((b.isOpen_image_chartMap e).mem_nhds
      (mem_image_of_mem _ hr))).differentiableAt (by simp))
    (eventually_of_mem (ho.mem_nhds hr) hinv)).bij.1
  exact fun h0 => LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0 (LinearMap.ker_eq_bot.2 h)

/-- The coefficient of the box on the patch `a`, for the cut-off `χ`. -/
def coeff (g : BifoldMetric A) (χ : ℝ × Coord 2 → ℝ) (a : Patch A) (l : Fin 3) :
    Coord 3 → ℝ :=
  (a.point ⁻¹' (q '' b.set)).indicator fun x =>
    χ (b.inv (a.overlapMap b.patch x)) *
      ∑ κ, jacobian (a.changeLift b.patch) (a.toFun x) κ l *
        pushCoeff g b.patch.index (b.chartMap e) (b.chartInv e) (e.symm (1, 0)) κ
          (b.patch.toFun (a.overlapMap b.patch x))

omit [IsManifold I ∞ M] in
/-- Over the box the change of coordinates lands in the lift. -/
theorem overlapMap_mem {a : Patch A} {x : Coord 3} (hx : a.point x ∈ q '' b.set) :
    ∃ p ∈ b.set, a.point x = q p ∧ a.overlapMap b.patch x = b.lift p := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p, hp, hpx.symm, ?_⟩
  show b.patch.pointInv (a.point x) = _
  rw [← hpx, ← b.point_eq p hp, b.patch.pointInv_point (b.image_subset_source ⟨p, hp, rfl⟩)]

omit [IsManifold I ∞ M] in
/-- The points of the box form an open set. -/
theorem isOpen_image_map : IsOpen (q '' b.set) := by
  rw [← b.image_point subset_rfl]
  exact b.isOpen_image_point

omit [IsManifold I ∞ M] in
/-- The coefficient vanishes off the image of the support of the cut-off. -/
theorem coeff_eq_zero (g : BifoldMetric A) (χ : ℝ × Coord 2 → ℝ) (a : Patch A) (l : Fin 3)
    {x : Coord 3} (hx : a.point x ∉ q '' tsupport χ) : b.coeff e g χ a l x = 0 := by
  by_cases hb : a.point x ∈ q '' b.set
  · obtain ⟨p, hp, hpx, hmap⟩ := b.overlapMap_mem hb
    rw [coeff, indicator_of_mem (show x ∈ a.point ⁻¹' (q '' b.set) from hb), hmap,
      b.inv_lift p hp, image_eq_zero_of_notMem_tsupport fun h => hx ⟨p, h, hpx.symm⟩, zero_mul]
  · exact indicator_of_notMem (show x ∉ a.point ⁻¹' (q '' b.set) from hb) _

variable [T2Space M]

/-- The coefficient is smooth. -/
theorem contDiffOn_coeff (g : BifoldMetric A) {χ : ℝ × Coord 2 → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχb : tsupport χ ⊆ b.set) (a : Patch A) (l : Fin 3) :
    ContDiffOn ℝ ∞ (b.coeff e g χ a l) a.source := by
  intro x hx
  refine ContDiffAt.contDiffWithinAt ?_
  have hpt : ContinuousAt a.point x :=
    a.continuousOn_point.continuousAt (a.isOpen_source.mem_nhds hx)
  by_cases hb : a.point x ∈ q '' b.set
  · obtain ⟨p, hp, hpx, hmap⟩ := b.overlapMap_mem hb
    have hxd : x ∈ a.overlapDomain b.patch :=
      ⟨hx, b.lift p, b.image_subset_source ⟨p, hp, rfl⟩, (b.point_eq p hp).trans hpx.symm⟩
    have hov : ContDiffAt ℝ ∞ (a.overlapMap b.patch) x := (a.contDiffOn_overlapMap b.patch
      ).contDiffAt ((a.isOpen_overlapDomain b.patch).mem_nhds hxd)
    have hz : a.overlapMap b.patch x ∈ b.lift '' b.set := hmap ▸ mem_image_of_mem _ hp
    have hχ' : ContDiffAt ℝ ∞ (fun x' => χ (b.inv (a.overlapMap b.patch x'))) x :=
      hχ.contDiffAt.comp x
        ((b.contDiffOn_inv.contDiffAt (b.isOpen_image.mem_nhds hz)).comp x hov)
    have hto : ContDiffAt ℝ ∞ a.toFun x :=
      a.contDiffOn_toFun.contDiffAt (a.isOpen_source.mem_nhds hx)
    have hl := a.isLift_changeLift b.patch b.isOpen_image_point
      (image_mono b.image_subset_source)
    have hxV : a.toFun x ∈ A.domain a.index ∩
        A.chart a.index ⁻¹' (b.patch.point '' (b.lift '' b.set)) :=
      ⟨(a.mapsTo hx).1, by rw [mem_preimage, b.image_point subset_rfl]; exact hb⟩
    have hJ : ∀ κ, ContDiffAt ℝ ∞
        (fun x' => jacobian (a.changeLift b.patch) (a.toFun x') κ l) x := fun κ =>
      (contDiffAt_jacobian (hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hxV)) κ l).comp x hto
    have hc : ∀ κ, ContDiffAt ℝ ∞ (fun x' => pushCoeff g b.patch.index (b.chartMap e)
        (b.chartInv e) (e.symm (1, 0)) κ (b.patch.toFun (a.overlapMap b.patch x'))) x := fun κ => by
      have hm : b.patch.toFun (a.overlapMap b.patch x) ∈ b.chartMap e '' (e ⁻¹' b.set) := by
        rw [image_chartMap]
        exact mem_image_of_mem _ hz
      exact ((contDiffOn_pushCoeff g (b.isOpen_set.preimage e.continuous)
        (b.contDiffOn_chartMap e) (fun r hr => b.chartMap_spec e hr) (b.isOpen_image_chartMap e)
        (b.contDiffOn_chartInv e) (e.symm (1, 0)) κ).contDiffAt
          ((b.isOpen_image_chartMap e).mem_nhds hm)).comp x
        ((b.patch.contDiffOn_toFun.contDiffAt (b.patch.isOpen_source.mem_nhds
          (b.image_subset_source hz))).comp x hov)
    refine (hχ'.mul (ContDiffAt.sum (s := Finset.univ) fun κ _ =>
      (hJ κ).mul (hc κ))).congr_of_eventuallyEq ?_
    filter_upwards [hpt.preimage_mem_nhds (b.isOpen_image_map.mem_nhds hb)] with x' hx'
    exact indicator_of_mem (s := a.point ⁻¹' (q '' b.set)) hx' _
  · have hcl : IsClosed (q '' tsupport χ) := by
      rw [← b.image_point hχb]
      exact ((b.isCompact_image hχc hχb).image_of_continuousOn (b.patch.continuousOn_point.mono
        ((image_mono hχb).trans b.image_subset_source))).isClosed
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hpt.preimage_mem_nhds
      (hcl.isOpen_compl.mem_nhds fun h => hb (image_mono hχb h))] with x' hx'
    exact b.coeff_eq_zero e g χ a l hx'

omit [IsManifold I ∞ M] [T2Space M] in
/-- The lift of a box in the chart of its patch is smooth. -/
theorem contDiffOn_toFun_lift :
    ContDiffOn ℝ ∞ (fun p => b.patch.toFun (b.lift p)) b.set :=
  b.patch.contDiffOn_toFun.comp b.contDiffOn_lift
    fun p hp => b.image_subset_source ⟨p, hp, rfl⟩

omit [IsManifold I ∞ M] [T2Space M] in
/-- It takes regular points over the map. -/
theorem toFun_lift_spec {p : ℝ × Coord 2} (hp : p ∈ b.set) :
    A.IsRegularPoint b.patch.index (b.patch.toFun (b.lift p)) ∧
      A.chart b.patch.index (b.patch.toFun (b.lift p)) = q p :=
  ⟨b.patch.mapsTo (b.image_subset_source ⟨p, hp, rfl⟩), b.point_eq p hp⟩

omit [IsManifold I ∞ M] [T2Space M] in
/-- A weight is smooth along the lift of a box. -/
theorem contDiffOn_weight (hw : IsTorusWeight P q O Φ) (hbO : b.set ⊆ O) :
    ContDiffOn ℝ ∞ (fun p => Φ p b.patch.index (b.patch.toFun (b.lift p))) b.set := fun p hp =>
  (hw.contDiffAt _ _ p (hbO hp)
    (b.contDiffOn_toFun_lift.contDiffAt (b.isOpen_set.mem_nhds hp))
    (eventually_of_mem (b.isOpen_set.mem_nhds hp) fun _ hr =>
      b.toFun_lift_spec hr)).contDiffWithinAt

omit [T2Space M] in
/-- The cut-off pairing inside a box, in its lift. -/
theorem loopPairing_lift (hw : IsTorusWeight P q O Φ) (hbO : b.set ⊆ O) {β : FrameOneForm A}
    (hβ : P.IsOneForm β) {p : ℝ × Coord 2} (hp : p ∈ b.set) :
    loopPairing (fun t => q (t, p.2)) (Φ p) β p.1 =
      ∑ μ, fderiv ℝ (fun r => b.patch.toFun (b.lift r)) p (1, 0) μ *
        innerEnd (Φ p b.patch.index (b.patch.toFun (b.lift p)))
          (β b.patch.index (b.patch.toFun (b.lift p)) μ) :=
  loopPairing_eq_fderiv hβ hw (hbO hp)
    (b.contDiffOn_toFun_lift.contDiffAt (b.isOpen_set.mem_nhds hp))
    (eventually_of_mem (b.isOpen_set.mem_nhds hp) fun _ hr => b.toFun_lift_spec hr)

omit [T2Space M] in
/-- The cut-off pairings are integrable. -/
theorem integrable_cut {χ : ℝ × Coord 2 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχb : tsupport χ ⊆ b.set) (hw : IsTorusWeight P q O Φ) (hbO : b.set ⊆ O)
    {β : FrameOneForm A} (hβ : P.IsOneForm β) :
    Integrable (fun p => χ p * loopPairing (fun t => q (t, p.2)) (Φ p) β p.1) := by
  have hsupp : Function.support (fun p => χ p * loopPairing (fun t => q (t, p.2)) (Φ p) β p.1) ⊆
      tsupport χ := fun p hp => by_contra fun h =>
    hp (by simp [image_eq_zero_of_notMem_tsupport h])
  refine (integrableOn_iff_integrable_of_support_subset hsupp).1 ?_
  have hDc : ∀ μ, ContinuousOn
      (fun p => fderiv ℝ (fun r => b.patch.toFun (b.lift r)) p (1, 0) μ) b.set := fun μ =>
    (EuclideanSpace.proj (𝕜 := ℝ) μ).continuous.comp_continuousOn
      ((b.contDiffOn_toFun_lift.continuousOn_fderiv_of_isOpen b.isOpen_set (by simp)).clm_apply
        continuousOn_const)
  have hWc : ContinuousOn (fun p => Φ p b.patch.index (b.patch.toFun (b.lift p))) b.set :=
    (b.contDiffOn_weight hw hbO).continuousOn
  have hβc : ∀ μ, ContinuousOn (fun p => β b.patch.index (b.patch.toFun (b.lift p)) μ) b.set :=
    fun μ => ((hβ.1 b.patch.index μ).continuousOn.comp b.contDiffOn_toFun_lift.continuousOn
      fun p hp => (b.toFun_lift_spec hp).1.1 :)
  have hF : ContinuousOn (fun p => χ p * ∑ μ,
      fderiv ℝ (fun r => b.patch.toFun (b.lift r)) p (1, 0) μ *
        innerEnd (Φ p b.patch.index (b.patch.toFun (b.lift p)))
          (β b.patch.index (b.patch.toFun (b.lift p)) μ)) b.set := by
    exact hχ.continuous.continuousOn.mul (continuousOn_finsetSum _ fun μ _ =>
      (hDc μ).mul (continuous_innerEnd.comp_continuousOn (hWc.prodMk (hβc μ)) :))
  have hc : ContinuousOn (fun p => χ p * loopPairing (fun t => q (t, p.2)) (Φ p) β p.1)
      (tsupport χ) := (hF.mono hχb).congr fun p hp => by rw [b.loopPairing_lift hw hbO hβ (hχb hp)]
  exact hc.integrableOn_compact hχc

omit [T2Space M] in
/-- The integral of a cut-off pairing, on three-space. -/
theorem setIntegral_cut (he : MeasurePreserving e volume volume) {χ : ℝ × Coord 2 → ℝ}
    (hχc : HasCompactSupport χ) (hχb : tsupport χ ⊆ b.set) (hw : IsTorusWeight P q O Φ)
    (hbO : b.set ⊆ O) {β : FrameOneForm A} (hβ : P.IsOneForm β) :
    ∫ r in e ⁻¹' tsupport χ, ∑ μ, fderiv ℝ (b.chartMap e) r (e.symm (1, 0)) μ *
        innerEnd (χ (e r) • Φ (e r) b.patch.index (b.chartMap e r))
          (β b.patch.index (b.chartMap e r) μ) =
      ∫ p, χ p * loopPairing (fun t => q (t, p.2)) (Φ p) β p.1 := by
  set F : ℝ × Coord 2 → ℝ := fun p => χ p * loopPairing (fun t => q (t, p.2)) (Φ p) β p.1
  trans ∫ r in e ⁻¹' tsupport χ, F (e r)
  · refine setIntegral_congr_fun
      (e.toHomeomorph.isCompact_preimage.2 hχc).measurableSet fun r hr => ?_
    have hrb : e r ∈ b.set := hχb hr
    have hd : fderiv ℝ (b.chartMap e) r (e.symm (1, 0)) =
        fderiv ℝ (fun p => b.patch.toFun (b.lift p)) (e r) (1, 0) := by
      rw [show b.chartMap e = (fun p => b.patch.toFun (b.lift p)) ∘ e from rfl, fderiv_comp r
        ((b.contDiffOn_toFun_lift.contDiffAt (b.isOpen_set.mem_nhds hrb)).differentiableAt
          (by simp)) e.differentiableAt, e.fderiv]
      simp
    simp only [F, b.loopPairing_lift hw hbO hβ hrb, hd, Finset.mul_sum, innerEnd_smul_left,
      chartMap, mul_left_comm]
  · rw [he.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding F (tsupport χ)]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      simp [F, image_eq_zero_of_notMem_tsupport hp]

omit [T2Space M] in
/-- A one-form given in the chart of the box by the push, and zero off the box, read on a patch. -/
theorem piece_value (g : BifoldMetric A) {χ : ℝ × Coord 2 → ℝ} {ν : FrameOneForm A}
    (hν : P.IsOneForm ν)
    (hf : ∀ y ∈ b.chartMap e '' (e ⁻¹' b.set), ∀ μ, ν b.patch.index y μ =
      pushCoeff g b.patch.index (b.chartMap e) (b.chartInv e) (e.symm (1, 0)) μ y •
        (χ (e (b.chartInv e y)) • Φ (e (b.chartInv e y)) b.patch.index
          (b.chartMap e (b.chartInv e y))))
    (h0 : ∀ j y, y ∈ A.domain j → A.chart j y ∉ q '' b.set → ν j y = 0)
    (a : Patch A) {x : Coord 3} (hx : x ∈ a.source) (l : Fin 3) :
    ν a.index (a.toFun x) l = b.coeff e g χ a l x •
      (star (P.transition a.index b.patch.index (a.toFun x)
          (b.patch.toFun (a.overlapMap b.patch x))) *
        Φ (b.inv (a.overlapMap b.patch x)) b.patch.index
          (b.patch.toFun (a.overlapMap b.patch x)) *
        P.transition a.index b.patch.index (a.toFun x)
          (b.patch.toFun (a.overlapMap b.patch x))) := by
  have hxd := (a.mapsTo hx).1
  by_cases hb : a.point x ∈ q '' b.set
  · obtain ⟨p, hp, hpx, hmap⟩ := b.overlapMap_mem hb
    have hl := a.isLift_changeLift b.patch b.isOpen_image_point
      (image_mono b.image_subset_source)
    have hy : b.patch.toFun (b.lift p) ∈ b.chartMap e '' (e ⁻¹' b.set) := by
      rw [image_chartMap]
      exact mem_image_of_mem _ ⟨p, hp, rfl⟩
    have hxV : a.toFun x ∈ A.domain a.index ∩
        A.chart a.index ⁻¹' (b.patch.point '' (b.lift '' b.set)) :=
      ⟨hxd, by rw [mem_preimage, b.image_point subset_rfl]; exact hb⟩
    have hθ : e (b.chartInv e (b.patch.toFun (b.lift p))) = p := by
      rw [b.chartInv_toFun e hp, e.apply_symm_apply]
    have hγ : b.chartMap e (b.chartInv e (b.patch.toFun (b.lift p))) =
        b.patch.toFun (b.lift p) := by
      rw [chartMap, hθ]
    rw [oneForm_lift_eq hν hl hxV (a.mapsTo hx),
      show a.changeLift b.patch (a.toFun x) = b.patch.toFun (a.overlapMap b.patch x) from rfl,
      coeff, indicator_of_mem (show x ∈ a.point ⁻¹' (q '' b.set) from hb), hmap, b.inv_lift p hp]
    simp only [hf _ hy, hθ, hγ, smul_smul, ← Finset.sum_smul, mul_smul_comm, smul_mul_assoc]
    rw [Finset.mul_sum]
    exact congrArg (· • _) (Finset.sum_congr rfl fun κ _ => by ring)
  · rw [coeff, indicator_of_notMem (show x ∉ a.point ⁻¹' (q '' b.set) from hb), zero_smul_end3]
    exact congrFun (h0 a.index _ hxd hb) l

/-- **The one-form of a weight cut off inside a box.** -/
theorem exists_piece (g : BifoldMetric A) (he : MeasurePreserving e volume volume)
    {χ : ℝ × Coord 2 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχb : tsupport χ ⊆ b.set) (hw : IsTorusWeight P q O Φ) (hbO : b.set ⊆ O) :
    ∃ ν : FrameOneForm A, P.IsOneForm ν ∧
      (∀ (i : A.Index) (K : Set (Coord 3)), IsCompact K →
        (∀ x ∈ K, A.IsRegularPoint i x) → InjOn (A.chart i) K → ∀ β, P.IsOneForm β →
          (∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i '' K → β j y = 0) →
            ∫ x in K, Perturbation.innerDensity g i ν β x =
              ∫ p, χ p * loopPairing (fun t => q (t, p.2)) (Φ p) β p.1) ∧
      ∀ (a : Patch A), ∀ x ∈ a.source, ∀ l, ν a.index (a.toFun x) l = b.coeff e g χ a l x •
        (star (P.transition a.index b.patch.index (a.toFun x)
            (b.patch.toFun (a.overlapMap b.patch x))) *
          Φ (b.inv (a.overlapMap b.patch x)) b.patch.index
            (b.patch.toFun (a.overlapMap b.patch x)) *
          P.transition a.index b.patch.index (a.toFun x)
            (b.patch.toFun (a.overlapMap b.patch x))) := by
  have himo : IsOpen (A.chart b.patch.index '' (b.chartMap e '' (e ⁻¹' b.set))) := by
    rw [b.chart_image_chartMap e subset_rfl]
    exact b.isOpen_image_map
  have hbase : A.chart b.patch.index '' (b.chartMap e '' (e ⁻¹' b.set)) ⊆
      b.patch.section_.baseSet := by
    rw [b.chart_image_chartMap e subset_rfl, ← b.image_point subset_rfl]
    exact image_mono b.image_subset_source
  have hΨ : ContDiffOn ℝ ∞
      (fun z : ℝ × Coord 3 => χ (e z.2) • Φ (e z.2) b.patch.index (b.chartMap e z.2))
      ((univ : Set ℝ) ×ˢ (e ⁻¹' b.set)) :=
    ((hχ.comp e.contDiff).contDiffOn.comp contDiffOn_snd (mapsTo_univ _ _)).smul
      ((b.contDiffOn_weight hw hbO).comp (e.contDiff.comp contDiff_snd).contDiffOn
        fun z hz => hz.2)
  have hτ : ∀ y ∈ b.chartMap e '' (e ⁻¹' b.set),
      b.patch.section_.toFun (A.chart b.patch.index y) = y := by
    rintro _ ⟨r, hr, rfl⟩
    exact congrArg b.patch.toFun
      (b.patch.pointInv_point (b.image_subset_source ⟨e r, hr, rfl⟩))
  have hC : IsCompact (e ⁻¹' tsupport χ) := e.toHomeomorph.isCompact_preimage.2 hχc
  obtain ⟨ν, hν, -, hνi, hνf⟩ := exists_piecePush (X := ℝ) g P (i₀ := b.patch.index)
    (τ := b.patch.section_.toFun) (b.isOpen_set.preimage e.continuous)
    (b.contDiffOn_chartMap e) (fun r hr => b.chartMap_spec e hr) (b.isOpen_image_chartMap e)
    (b.contDiffOn_chartInv e) himo hτ (b.patch.section_.contMDiffOn_toFun.mono hbase)
    hC (preimage_mono hχb) (e.symm (1, 0)) (Z := univ)
    (Φ := fun _ r => χ (e r) • Φ (e r) b.patch.index (b.chartMap e r)) hΨ
    (fun s _ r hr => by
      rw [star_smul, star_trivial, hw.skew (e r) (hbO hr) b.patch.index (b.chartMap e r)
        (b.toFun_lift_spec hr).1 (b.toFun_lift_spec hr).2, smul_neg])
    (fun s _ r _ hrC => by
      rw [image_eq_zero_of_notMem_tsupport (show e r ∉ tsupport χ from hrC)]
      exact zero_smul ℝ _)
  refine ⟨ν 0, hν 0 trivial, fun i K hK hKreg hKinj β hβ hβ0 =>
    (hνi 0 trivial i K hK hKreg hKinj β hβ hβ0).trans (b.setIntegral_cut e he hχc hχb hw hbO hβ),
    fun a x hx l => b.piece_value e g (hν 0 trivial) (hνf 0 trivial).1 (fun j y hy hyq => ?_)
      a hx l⟩
  refine (hνf 0 trivial).2 j y hy ?_
  rw [b.chart_image_chartMap e hχb]
  exact fun h => hyq (image_mono hχb h)

end TorusBox

variable [T2Space M]

/-- **The pointwise formula.**  Boxes cover the support of the cut-off; their coefficients serve
every bundle, weight and one-form with the integral identity. -/
theorem exists_pushFormula (g : BifoldMetric A) {ι : Type*} [Fintype ι] (b : ι → TorusBox A q)
    {ρ : ℝ × Coord 2 → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hcover : tsupport ρ ⊆ ⋃ i, (b i).set) :
    ∃ (C : ι → Set (ℝ × Coord 2)) (c : ι → Patch A → Fin 3 → Coord 3 → ℝ),
      (∀ i, IsCompact (C i) ∧ C i ⊆ (b i).set) ∧
      (∀ i a l, ContDiffOn ℝ ∞ (c i a l) a.source ∧
        ∀ x, a.point x ∉ q '' C i → c i a l x = 0) ∧
      ∀ (P : BifoldBundle A) (O : Set (ℝ × Coord 2))
        (Φ : ℝ × Coord 2 → A.Index → Coord 3 → End3), IsTorusWeight P q O Φ →
        (∀ i, (b i).set ⊆ O) → ∀ ν : FrameOneForm A, IsPushForm g P q ρ Φ ν →
        ∀ (a : Patch A), ∀ x ∈ a.source, ∀ l, ν a.index (a.toFun x) l =
          ∑ i, c i a l x •
            (star (P.transition a.index (b i).patch.index (a.toFun x)
                ((b i).patch.toFun (a.overlapMap (b i).patch x))) *
              Φ ((b i).inv (a.overlapMap (b i).patch x)) (b i).patch.index
                ((b i).patch.toFun (a.overlapMap (b i).patch x)) *
              P.transition a.index (b i).patch.index (a.toFun x)
                ((b i).patch.toFun (a.overlapMap (b i).patch x))) := by
  classical
  obtain ⟨e, he⟩ := exists_coordProd
  obtain ⟨ξ, hξ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℝ × Coord 2)
    (isClosed_tsupport ρ) (fun i => (b i).set) (fun i => (b i).isOpen_set) hcover
  set χ : ι → ℝ × Coord 2 → ℝ := fun i p => ξ i p * ρ p
  have hχ : ∀ i, ContDiff ℝ ∞ (χ i) := fun i => (contMDiff_iff_contDiff.1 (ξ i).contMDiff).mul hρ
  have hχc : ∀ i, HasCompactSupport (χ i) := fun i => hρc.mul_left
  have hχb : ∀ i, tsupport (χ i) ⊆ (b i).set := fun i => tsupport_mul_subset_left.trans (hξ i)
  refine ⟨fun i => tsupport (χ i), fun i => (b i).coeff e g (χ i), fun i => ⟨hχc i, hχb i⟩,
    fun i a l => ⟨(b i).contDiffOn_coeff e g (hχ i) (hχc i) (hχb i) a l,
      fun x hx => (b i).coeff_eq_zero e g (χ i) a l hx⟩,
    fun P O Φ hw hbO ν hν a x hx l => ?_⟩
  choose η hη hηid hηf using fun i =>
    (b i).exists_piece e g he (hχ i) (hχc i) (hχb i) hw (hbO i)
  have hη' := isOneForm_sum (P := P) (a := η) Finset.univ fun i _ => hη i
  have hνη : ν = ∑ i, η i := by
    refine eq_of_forall_setIntegral_eq g hν.1 hη' fun j K hK hreg hinj β hβ hβ0 => ?_
    have hi := fun {c : FrameOneForm A} (hc : P.IsOneForm c) =>
      integrableOn_innerDensity g hc hβ hK fun y hy => (hreg y hy).1
    have hlin : ∀ y, Perturbation.innerDensity g j (∑ i, η i) β y =
        ∑ i, Perturbation.innerDensity g j (η i) β y := fun y => by
      simp only [Perturbation.innerDensity, Finset.sum_apply, innerEnd_sum_left, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun μ _ => Finset.sum_comm, Finset.sum_comm]
    rw [hν.2 j K hK hreg hinj β hβ hβ0]
    simp only [hlin]
    rw [integral_finsetSum _ fun i _ => hi (hη i),
      Finset.sum_congr rfl fun i _ => hηid i j K hK hreg hinj β hβ hβ0,
      ← integral_finsetSum _ fun i _ =>
        (b i).integrable_cut (hχ i) (hχc i) (hχb i) hw (hbO i) hβ]
    have hsum : ∀ p : ℝ × Coord 2, ∑ i, χ i p * loopPairing (fun t => q (t, p.2)) (Φ p) β p.1 =
        ρ p * loopPairing (fun t => q (t, p.2)) (Φ p) β p.1 := fun p => by
      rw [← Finset.sum_mul]
      by_cases hp : p ∈ tsupport ρ
      · rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, ξ.sum_eq_one hp, one_mul]
      · simp [χ, image_eq_zero_of_notMem_tsupport hp]
    simp only [hsum]
  rw [hνη]
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hηf i a x hx l

end GaugeAnalysis

end
