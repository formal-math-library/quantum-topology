/-
Parallel sections along maps from simply connected spaces.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LocallyConstantCocycle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FlatSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Stabilizer
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.Connected

/-!
# Parallel sections along maps

Let `F` be a bundle over `M` whose curvature vanishes on the range of a map `f : X → M`.  If `X` is
simply connected, there is a parallel section along `f` with a given value at one point.  If `f` is
open and the section takes one value on each fibre of `f`, it comes from a parallel section on the
range.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.IsParallelAt`: parallel sections at a point.
* `FurtherProofs.InstantonKnot.MetricBundle.IsParallelAlong`: parallel sections along a map.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_isParallelAlong`: existence.
* `FurtherProofs.InstantonKnot.MetricBundle.IsParallelAlong.ext`: uniqueness.
* `FurtherProofs.InstantonKnot.MetricBundle.IsParallelAlong.exists_section`: sections on the
  range.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V} {X : Type*} [TopologicalSpace X] {f : X → M}
  {u v : X → V} {s t : M → V} {y : M}

variable (F) in
/-- The section `s` is smooth and parallel at `y`. -/
def IsParallelAt (s : M → V) (y : M) : Prop := F.IsSmoothAt s y ∧ F.gradient s y = 0

variable (F) in
/-- Near each point the function `u` is a parallel section along the map `f`. -/
def IsParallelAlong (f : X → M) (u : X → V) : Prop :=
  ∀ x, ∃ s : M → V, (∀ᶠ y in 𝓝 (f x), F.IsParallelAt s y) ∧ ∀ᶠ z in 𝓝 x, u z = s (f z)

theorem IsParallelAt.congr_of_eventuallyEq (hs : F.IsParallelAt s y) (h : t =ᶠ[𝓝 y] s) :
    F.IsParallelAt t y :=
  ⟨hs.1.congr_of_eventuallyEq h, (PiLp.ext fun i => deriv_congr_of_eventuallyEq h i).trans hs.2⟩

/-- Parallel sections along a map are carried along maps of the source. -/
theorem IsParallelAlong.comp {Z : Type*} [TopologicalSpace Z] {g : Z → X}
    (hu : F.IsParallelAlong f u) (hg : Continuous g) : F.IsParallelAlong (f ∘ g) (u ∘ g) :=
  fun z => (hu (g z)).imp fun _ hs => ⟨hs.1, hg.continuousAt.eventually hs.2⟩

theorem IsParallelAt.add (hs : F.IsParallelAt s y) (ht : F.IsParallelAt t y) :
    F.IsParallelAt (fun z => s z + t z) y :=
  ⟨hs.1.add ht.1, by rw [gradient_add hs.1.isDiffAt ht.1.isDiffAt, hs.2, ht.2, add_zero]⟩

/-- **Parallel sections on the range** of an open map. -/
theorem IsParallelAlong.exists_section (hu : F.IsParallelAlong f u) (hf : IsOpenMap f)
    (h : ∀ x z, f x = f z → u x = u z) :
    ∃ s : M → V, (∀ x, F.IsParallelAt s (f x)) ∧ ∀ x, s (f x) = u x := by
  have h1 (x : X) : Function.extend f u 0 (f x) = u x :=
    Function.FactorsThrough.extend_apply (fun x z hxz => h x z hxz) 0 x
  refine ⟨Function.extend f u 0, fun x => ?_, h1⟩
  obtain ⟨s, hs, hus⟩ := hu x
  refine hs.self_of_nhds.congr_of_eventuallyEq ?_
  filter_upwards [hf.image_mem_nhds hus]
  rintro _ ⟨z, hz, rfl⟩
  exact (h1 z).trans hz

variable (I) in
omit [IsManifold I ∞ M] in
/-- Near each point there is a connected open set where a local property holds. -/
private theorem exists_isPreconnected [BoundarylessManifold I M] {p : M → Prop}
    (hp : ∀ᶠ z in 𝓝 y, p z) :
    ∃ O : Set M, IsOpen O ∧ IsPreconnected O ∧ y ∈ O ∧ ∀ z ∈ O, p z := by
  obtain ⟨O, hO, h1, h2, h3⟩ := PropertyP.exists_isOpen_isPreconnected (I := I) hp
  exact ⟨O, h1, h3, h2, hO⟩

variable [FiniteDimensional ℝ V]

theorem IsParallelAt.const_smul (hs : F.IsParallelAt s y) (a : ℝ) :
    F.IsParallelAt (fun z => a • s z) y :=
  ⟨hs.1.smul contMDiffAt_const, by rw [gradient_const_smul hs.1.isDiffAt, hs.2, smul_zero]⟩

theorem IsParallelAt.sum_smul {ι : Type*} {s : ι → M → V} (hs : ∀ i, F.IsParallelAt (s i) y)
    (a : ι → ℝ) (S : Finset ι) : F.IsParallelAt (fun z => ∑ i ∈ S, a i • s i z) y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨isSmooth_zero.isSmoothAt y, gradient_eq_zero_of_notMem_tsupport (by simp [tsupport])⟩
  | insert i S hi h =>
    simp only [Finset.sum_insert hi]
    exact ((hs i).const_smul (a i)).add h

/-- Parallel sections which agree at a point of a connected open set agree there. -/
theorem eqOn_of_isParallelAt {O : Set M} (hO : IsOpen O) (hOc : IsPreconnected O)
    (hs : ∀ z ∈ O, F.IsParallelAt s z) (ht : ∀ z ∈ O, F.IsParallelAt t z) (hy : y ∈ O)
    (h : s y = t y) : EqOn s t O := fun z hz => by
  have h1 (z : M) (hz : z ∈ O) := (hs z hz).add ((ht z hz).const_smul (-1))
  have h2 := norm_eq_of_deriv_eq_zero hO hOc (fun z hz => (h1 z hz).1.isDiffAt)
    (fun z hz i => congrArg (fun a : PiLp 2 fun _ : Fin n => V => a i) (h1 z hz).2) hz hy
  rw [h, neg_one_smul, neg_one_smul, add_neg_cancel, norm_zero, norm_eq_zero] at h2
  exact eq_of_sub_eq_zero (sub_eq_add_neg (s z) (t z) ▸ h2)

variable [BoundarylessManifold I M]

/-- **Parallel sections along a map are unique.** -/
theorem IsParallelAlong.ext [PreconnectedSpace X] (hu : F.IsParallelAlong f u)
    (hv : F.IsParallelAlong f v) (hf : Continuous f) {x : X} (h : u x = v x) : u = v := by
  have h1 : IsLocallyConstant fun x => u x = v x := (IsLocallyConstant.iff_eventually_eq _).2
    fun x => by
      obtain ⟨s, hs, hus⟩ := hu x
      obtain ⟨t, ht, hvt⟩ := hv x
      obtain ⟨O, hO, hOc, hxO, h⟩ := exists_isPreconnected I (hs.and ht)
      filter_upwards [hus, hvt, hf.continuousAt.preimage_mem_nhds (hO.mem_nhds hxO)]
        with z h1 h2 hzO
      have h3 {y z : M} (hy : y ∈ O) (hz : z ∈ O) (h4 : s y = t y) : s z = t z :=
        eqOn_of_isParallelAt hO hOc (fun z hz => (h z hz).1) (fun z hz => (h z hz).2) hy h4 hz
      rw [h1, h2, hus.self_of_nhds, hvt.self_of_nhds]
      exact propext ⟨h3 hzO hxO, h3 hxO hzO⟩
  exact funext fun z => (h1.apply_eq_of_preconnectedSpace x z).mp h

variable [FiniteDimensional ℝ E]

/-- **Parallel frames near a point** of a bundle without curvature. -/
theorem exists_parallelFrame (h : ∀ᶠ z in 𝓝 y, ∀ i j, F.curvatureMap i j z = 0) :
    ∃ (O : Set M) (P : M → V ≃ₗᵢ[ℝ] V), IsOpen O ∧ y ∈ O ∧
      ∀ q, ∀ z ∈ O, F.IsParallelAt (fun z => P z q) z := by
  set b := stdOrthonormalBasis ℝ V
  choose s hs0 hs using fun i => exists_gradient_eq_zero (F := F) h (b i)
  obtain ⟨O, hO, hOc, hyO, hO'⟩ := exists_isPreconnected I (eventually_all.2 hs)
  have h1 (q : V) (z : M) (hz : z ∈ O) :
      F.IsParallelAt (fun z => ∑ i, b.repr q i • s i z) z :=
    IsParallelAt.sum_smul (fun i => hO' z hz i) _ _
  have h2 (q : V) (z : M) (hz : z ∈ O) : ‖∑ i, b.repr q i • s i z‖ = ‖q‖ := by
    refine (norm_eq_of_deriv_eq_zero hO hOc (fun z hz => (h1 q z hz).1.isDiffAt)
      (fun z hz i => congrArg (fun a : PiLp 2 fun _ : Fin n => V => a i) (h1 q z hz).2) hz
        hyO).trans ?_
    simp only [hs0, b.sum_repr]
  let L (z : M) : V →ₗ[ℝ] V := ∑ i, (b.toBasis.coord i).smulRight (s i z)
  have hL (z : M) (q : V) : L z q = ∑ i, b.repr q i • s i z := by simp [L]
  classical
  refine ⟨O, fun z => if hz : z ∈ O then LinearIsometry.toLinearIsometryEquiv
    ⟨L z, fun q => by rw [hL, h2 q z hz]⟩ rfl else LinearIsometryEquiv.refl ℝ V, hO, hyO,
    fun q z hz => (h1 q z hz).congr_of_eventuallyEq ?_⟩
  filter_upwards [hO.mem_nhds hz] with w hw
  rw [dif_pos hw]
  exact hL w q

/-- **Parallel sections along maps from simply connected spaces.** -/
theorem exists_isParallelAlong [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hf : Continuous f) (h : ∀ x, ∀ᶠ y in 𝓝 (f x), ∀ i j, F.curvatureMap i j y = 0) (x : X)
    (q : V) : ∃ u, F.IsParallelAlong f u ∧ u x = q := by
  let ι := {p : Set M × (M → V ≃ₗᵢ[ℝ] V) //
    IsOpen p.1 ∧ ∀ q, ∀ z ∈ p.1, F.IsParallelAt (fun z => p.2 z q) z}
  have hι (x : X) : ∃ p : ι, f x ∈ p.1.1 := by
    obtain ⟨O, P, hO, hx, hP⟩ := exists_parallelFrame (h x)
    exact ⟨⟨(O, P), hO, hP⟩, hx⟩
  obtain ⟨c, hc, hgc⟩ := FurtherTheory.FloerNaturality.exists_mul_eq_of_cocycle
    (U := fun p : ι => f ⁻¹' p.1.1) (fun p => p.2.1.preimage hf) hι
    (g := fun p p' x => (p'.1.2 (f x))⁻¹ * p.1.2 (f x)) (fun p p' x hx => by
      obtain ⟨O, hO, hOc, hxO, hO'⟩ := exists_isPreconnected I
        (eventually_of_mem ((p.2.1.inter p'.2.1).mem_nhds hx) fun _ => id)
      filter_upwards [hf.continuousAt.preimage_mem_nhds (hO.mem_nhds hxO)] with z hz
      refine LinearIsometryEquiv.ext fun q => (p'.1.2 (f z)).symm_apply_eq.2 ?_
      exact eqOn_of_isParallelAt hO hOc (fun y hy => p.2.2 q y (hO' y hy).1)
        (fun y hy => p'.2.2 _ y (hO' y hy).2) hxO
        ((p'.1.2 (f x)).apply_symm_apply (p.1.2 (f x) q)).symm hz)
    fun p p' p'' x _ => by group
  choose k hk using hι
  have h1 (x : X) (p p' : ι) (hp : f x ∈ p.1.1) (hp' : f x ∈ p'.1.1) (q : V) :
      p'.1.2 (f x) (c p' x q) = p.1.2 (f x) (c p x q) := by
    rw [← hgc p p' x ⟨hp, hp'⟩]
    exact (p'.1.2 (f x)).apply_symm_apply _
  refine ⟨fun z => (k z).1.2 (f z) (c (k z) z ((c (k x) x).symm (((k x).1.2 (f x)).symm q))),
    fun z => ⟨fun y => (k z).1.2 y (c (k z) z ((c (k x) x).symm (((k x).1.2 (f x)).symm q))),
      eventually_of_mem ((k z).2.1.mem_nhds (hk z)) fun y hy => (k z).2.2 _ y hy, ?_⟩, by simp⟩
  filter_upwards [hc (k z) z (hk z), hf.continuousAt.preimage_mem_nhds
    ((k z).2.1.mem_nhds (hk z))] with w hw hwk
  rw [h1 w (k z) (k w) hwk (hk w), hw]

end FurtherProofs.InstantonKnot.MetricBundle
