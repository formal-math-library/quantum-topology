/-
Primitives of one-forms along maps from simply connected spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Monodromy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Primitive

/-!
# Primitives along maps

Let `F` be a bundle over `M` whose curvature vanishes on the range of a map `f : X → M`, and let `a`
be a one-form with values in `F` which is closed there.  If `X` is simply connected, there is a
primitive of `a` along `f` with a given value at one point.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.IsPrimitiveAlong`: primitives along a map.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_isPrimitiveAlong`: existence.
* `FurtherProofs.InstantonKnot.MetricBundle.IsPrimitiveAlong.ext`: uniqueness.
* `FurtherProofs.InstantonKnot.MetricBundle.IsPrimitiveAlong.exists_section`: primitives on the
  range.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V} {X : Type*} [TopologicalSpace X] {f : X → M}
  {a b : M → PiLp 2 fun _ : Fin n => V} {u v : X → V} {s t : M → V} {y : M}

variable (F) in
/-- Near each point the function `u` is a primitive of the one-form `a` along the map `f`. -/
def IsPrimitiveAlong (a : M → PiLp 2 fun _ : Fin n => V) (f : X → M) (u : X → V) : Prop :=
  ∀ x, ∃ s : M → V, (∀ᶠ y in 𝓝 (f x), F.IsSmoothAt s y ∧ F.gradient s y = a y) ∧
    ∀ᶠ z in 𝓝 x, u z = s (f z)

namespace IsPrimitiveAlong

/-- Primitives along a map are carried along maps of the source. -/
theorem comp {Z : Type*} [TopologicalSpace Z] {g : Z → X} (hu : F.IsPrimitiveAlong a f u)
    (hg : Continuous g) : F.IsPrimitiveAlong a (f ∘ g) (u ∘ g) :=
  fun z => (hu (g z)).imp fun _ hs => ⟨hs.1, hg.continuousAt.eventually hs.2⟩

theorem add (hu : F.IsPrimitiveAlong a f u) (hv : F.IsPrimitiveAlong b f v) :
    F.IsPrimitiveAlong (fun y => a y + b y) f fun x => u x + v x := fun x => by
  obtain ⟨s, hs, hus⟩ := hu x
  obtain ⟨t, ht, hvt⟩ := hv x
  refine ⟨fun y => s y + t y, ?_, ?_⟩
  · filter_upwards [hs, ht] with y hs ht
    exact ⟨hs.1.add ht.1, by rw [gradient_add hs.1.isDiffAt ht.1.isDiffAt, hs.2, ht.2]⟩
  · filter_upwards [hus, hvt] with z hz hz'
    rw [hz, hz']

/-- **Primitives on the range** of an open map. -/
theorem exists_section (hu : F.IsPrimitiveAlong a f u) (hf : IsOpenMap f)
    (h : ∀ x z, f x = f z → u x = u z) :
    ∃ s : M → V, (∀ x, F.IsSmoothAt s (f x) ∧ F.gradient s (f x) = a (f x)) ∧
      ∀ x, s (f x) = u x := by
  have h1 (x : X) : Function.extend f u 0 (f x) = u x :=
    Function.FactorsThrough.extend_apply (fun x z hxz => h x z hxz) 0 x
  refine ⟨Function.extend f u 0, fun x => ?_, h1⟩
  obtain ⟨s, hs, hus⟩ := hu x
  have h2 : Function.extend f u 0 =ᶠ[𝓝 (f x)] s := by
    filter_upwards [hf.image_mem_nhds hus]
    rintro _ ⟨z, hz, rfl⟩
    exact (h1 z).trans hz
  exact ⟨hs.self_of_nhds.1.congr_of_eventuallyEq h2,
    (PiLp.ext fun i => deriv_congr_of_eventuallyEq h2 i).trans hs.self_of_nhds.2⟩

variable [FiniteDimensional ℝ V]

theorem const_smul (hu : F.IsPrimitiveAlong a f u) (c : ℝ) :
    F.IsPrimitiveAlong (fun y => c • a y) f fun x => c • u x := fun x => by
  obtain ⟨s, hs, hus⟩ := hu x
  refine ⟨fun y => c • s y, hs.mono fun y hs => ⟨hs.1.smul contMDiffAt_const, ?_⟩,
    hus.mono fun z hz => congrArg (c • ·) hz⟩
  rw [gradient_const_smul hs.1.isDiffAt, hs.2]

variable [BoundarylessManifold I M]

/-- **Primitives along a map are unique.** -/
theorem ext [PreconnectedSpace X] (hu : F.IsPrimitiveAlong a f u) (hv : F.IsPrimitiveAlong a f v)
    (hf : Continuous f) {x : X} (h : u x = v x) : u = v := by
  have h1 : F.IsPrimitiveAlong (fun _ => 0) f fun x => u x + (-1 : ℝ) • v x := by
    simpa using hu.add (hv.const_smul (-1))
  have h2 : F.IsParallelAlong f fun _ => (0 : V) := fun x =>
    ⟨0, .of_forall fun y => ⟨isSmooth_zero.isSmoothAt y,
      gradient_eq_zero_of_notMem_tsupport (by simp [tsupport])⟩, .of_forall fun _ => rfl⟩
  have h3 := IsParallelAlong.ext h1 h2 hf (x := x) (by simp [h])
  exact funext fun z => by simpa [← sub_eq_add_neg, sub_eq_zero] using congrFun h3 z

end IsPrimitiveAlong

variable [FiniteDimensional ℝ V]

/-- Primitives which agree at a point of a connected open set agree there. -/
private theorem eqOn_of_gradient_eq {O : Set M} (hO : IsOpen O) (hOc : IsPreconnected O)
    (hs : ∀ z ∈ O, F.IsSmoothAt s z ∧ F.gradient s z = a z)
    (ht : ∀ z ∈ O, F.IsSmoothAt t z ∧ F.gradient t z = a z) (hy : y ∈ O) (h : s y = t y) :
    EqOn s t O := fun z hz => by
  have h1 := norm_eq_of_deriv_eq_zero (F := F) (f := fun z => s z - t z) hO hOc
    (fun z hz => (hs z hz).1.isDiffAt.sub (ht z hz).1.isDiffAt) (fun z hz i => by
      rw [deriv_sub (hs z hz).1.isDiffAt (ht z hz).1.isDiffAt, ← gradient_apply, ← gradient_apply,
        (hs z hz).2, (ht z hz).2, sub_self]) hz hy
  rw [h, sub_self, norm_zero, norm_eq_zero] at h1
  exact sub_eq_zero.1 h1

variable [BoundarylessManifold I M] [FiniteDimensional ℝ E]

/-- **Affine frames near a point**: all primitives of a closed one-form. -/
private theorem exists_affineFrame (ha : F.forms.IsSmooth a)
    (h : ∀ᶠ z in 𝓝 y, ∀ i j, F.curvatureMap i j z = 0)
    (hd : ∀ᶠ z in 𝓝 y, ∀ i j, F.extDeriv a i j z = 0) :
    ∃ (O : Set M) (P : M → V ≃ᵃⁱ[ℝ] V), IsOpen O ∧ y ∈ O ∧
      ∀ q, ∀ z ∈ O, F.IsSmoothAt (fun z => P z q) z ∧ F.gradient (fun z => P z q) z = a z := by
  obtain ⟨O, P, hO, hy, hP⟩ := exists_parallelFrame h
  obtain ⟨s, -, hs⟩ := exists_gradient_eq ha h hd 0
  obtain ⟨O', hO', hO'o, hy'⟩ := eventually_nhds_iff.1 hs
  refine ⟨O ∩ O', fun z => (P z).toAffineIsometryEquiv.trans (.constVAdd ℝ V (s z)), hO.inter hO'o,
    ⟨hy, hy'⟩, fun q z hz => ?_⟩
  have h1 := hP q z hz.1
  have h2 := hO' z hz.2
  refine ⟨h2.1.add h1.1, ?_⟩
  exact (gradient_add h2.1.isDiffAt h1.1.isDiffAt).trans (by rw [h2.2, h1.2, add_zero])

/-- **Primitives along maps from simply connected spaces.** -/
theorem exists_isPrimitiveAlong [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (ha : F.forms.IsSmooth a) (hf : Continuous f)
    (h : ∀ x, ∀ᶠ y in 𝓝 (f x), ∀ i j, F.curvatureMap i j y = 0)
    (hd : ∀ x, ∀ᶠ y in 𝓝 (f x), ∀ i j, F.extDeriv a i j y = 0) (x : X) (q : V) :
    ∃ u, F.IsPrimitiveAlong a f u ∧ u x = q := by
  let ι := {p : Set M × (M → V ≃ᵃⁱ[ℝ] V) // IsOpen p.1 ∧
    ∀ q, ∀ z ∈ p.1, F.IsSmoothAt (fun z => p.2 z q) z ∧ F.gradient (fun z => p.2 z q) z = a z}
  have hι (x : X) : ∃ p : ι, f x ∈ p.1.1 := by
    obtain ⟨O, P, hO, hx, hP⟩ := exists_affineFrame ha (h x) (hd x)
    exact ⟨⟨(O, P), hO, hP⟩, hx⟩
  obtain ⟨c, hc, hgc⟩ := FurtherTheory.FloerNaturality.exists_mul_eq_of_cocycle
    (U := fun p : ι => f ⁻¹' p.1.1) (fun p => p.2.1.preimage hf) hι
    (g := fun p p' x => (p'.1.2 (f x))⁻¹ * p.1.2 (f x)) (fun p p' x hx => by
      obtain ⟨O, hO', hO, hxO, hOc⟩ := PropertyP.exists_isOpen_isPreconnected (I := I)
        ((p.2.1.inter p'.2.1).mem_nhds hx)
      filter_upwards [hf.continuousAt.preimage_mem_nhds (hO.mem_nhds hxO)] with z hz
      refine AffineIsometryEquiv.ext fun q => (p'.1.2 (f z)).symm_apply_eq.2 ?_
      exact eqOn_of_gradient_eq hO hOc (fun y hy => p.2.2 q y (hO' hy).1)
        (fun y hy => p'.2.2 _ y (hO' hy).2) hxO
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
