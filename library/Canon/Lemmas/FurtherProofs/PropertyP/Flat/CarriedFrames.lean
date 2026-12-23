/-
Isomorphisms of flat connections along maps.
-/
import Canon.Lemmas.FurtherProofs.Manifold.FrameDerivLocal
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.TwistedFrame

/-!
# Isomorphisms of flat connections along maps

A flat connection `A` on a framed manifold is locally `h⁻¹ dh`.  Its frames along a map `f` are the
compositions of `f` with such functions `h`.  A function `u` with values in the unit quaternions
carries the connection `A` along `f` to the connection `B` along `g` if the products of the frames
with `u` are frames.  Gauge transformations are the case in which both maps are the identity.

## Main definitions

* `FurtherProofs.PropertyP.IsFlatFrameAt I e A f y v`: near `y` the function `v` is a frame.
* `FurtherProofs.PropertyP.CarriesFrames`: frames are carried to frames.

## Main results

* `FurtherProofs.PropertyP.exists_carriesFrames_of_homotopy`: the transport along a homotopy.
* `FurtherProofs.PropertyP.CarriesFrames.gaugeTransform_eq`,
  `FurtherProofs.PropertyP.carriesFrames_gaugeTransform`: gauge transformations.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {G : Type*} [Group G] {q : G → ℍ[ℝ]}

section Carried

private theorem inv_mul_eq {a b : unitary ℍ[ℝ]} {x : ℍ[ℝ]} (h : (a : ℍ[ℝ]) * x = x * b) :
    ((a⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) * x = x * (b⁻¹ : unitary ℍ[ℝ]) := by
  rw [Unitary.coe_inv, Unitary.coe_inv]
  exact (SemiconjBy.inv_right₀ h.symm).symm

variable {Y : Type*} [MulAction G Y] {𝓕 𝓖 𝓗 : Y → (Y → unitary ℍ[ℝ]) → Prop} {S S' : Set Y}
  {u v : Y → unitary ℍ[ℝ]}

/-- On the set `S` the multiplication by the twisted function `u` carries the frames `𝓕` to frames
`𝓖`. -/
structure CarriesFrames (q : G → ℍ[ℝ]) (𝓕 𝓖 : Y → (Y → unitary ℍ[ℝ]) → Prop) (S : Set Y)
    (u : Y → unitary ℍ[ℝ]) : Prop where
  frame_mul : ∀ y ∈ S, ∀ v, 𝓕 y v → 𝓖 y fun z => v z * u z
  smul_eq (g : G) : ∀ y ∈ S, (u (g • y) : ℍ[ℝ]) * q g = q g * u y

namespace CarriesFrames

theorem mono (h : CarriesFrames q 𝓕 𝓖 S u) (hS : S' ⊆ S) : CarriesFrames q 𝓕 𝓖 S' u :=
  ⟨fun y hy => h.frame_mul y (hS hy), fun g y hy => h.smul_eq g y (hS hy)⟩

theorem trans (h : CarriesFrames q 𝓕 𝓖 S u) (h' : CarriesFrames q 𝓖 𝓗 S v) :
    CarriesFrames q 𝓕 𝓗 S fun z => u z * v z where
  frame_mul y hy w hw := by simpa only [mul_assoc] using h'.frame_mul y hy _ (h.frame_mul y hy w hw)
  smul_eq g y hy := by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, mul_assoc, h'.smul_eq g y hy, ← mul_assoc,
      h.smul_eq g y hy, mul_assoc]

theorem union (h : CarriesFrames q 𝓕 𝓖 S u) (h' : CarriesFrames q 𝓕 𝓖 S' u) :
    CarriesFrames q 𝓕 𝓖 (S ∪ S') u :=
  ⟨fun y hy => hy.elim (h.frame_mul y) (h'.frame_mul y),
    fun g y hy => hy.elim (h.smul_eq g y) (h'.smul_eq g y)⟩

end CarriesFrames

end Carried

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {A B : ι → M → ℍ[ℝ]}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {ι' : Type*} {e' : ι' → (x : M') → TangentSpace I' x} {A' : ι' → M' → ℍ[ℝ]}
  {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
  {f : Y → M} {f' : Y → M'} {S S' : Set Y} {y : Y} {u v w : Y → unitary ℍ[ℝ]}

variable (I) in
/-- Near the point `y` the function `v` is the composition of `f` and a pure gauge of `A`. -/
def IsFlatFrameAt (e : ι → (x : M) → TangentSpace I x) (A : ι → M → ℍ[ℝ]) (f : Y → M) (y : Y)
    (v : Y → unitary ℍ[ℝ]) : Prop :=
  ∃ V h, IsOpen V ∧ f y ∈ V ∧ IsPureGauge I e A V h ∧ ∀ᶠ z in 𝓝 y, v z = h (f z)

namespace IsFlatFrameAt

theorem congr (h : IsFlatFrameAt I e A f y v) (hv : w =ᶠ[𝓝 y] v) : IsFlatFrameAt I e A f y w := by
  obtain ⟨V, k, hV, hyV, hk, h⟩ := h
  exact ⟨V, k, hV, hyV, hk, by filter_upwards [h, hv] with z hz hz' using hz'.trans hz⟩

theorem const_mul (h : IsFlatFrameAt I e A f y v) (c : unitary ℍ[ℝ]) :
    IsFlatFrameAt I e A f y fun z => c * v z := by
  obtain ⟨V, k, hV, hyV, hk, h⟩ := h
  exact ⟨V, _, hV, hyV, hk.const_mul hV c, h.mono fun z hz => congrArg (c * ·) hz⟩

/-- Frames along a composition. -/
theorem comp (h : IsFlatFrameAt I e A f y v) {k : Z → Y} {z : Z} (hk : ContinuousAt k z)
    (hz : k z = y) : IsFlatFrameAt I e A (f ∘ k) z (v ∘ k) := by
  subst hz
  obtain ⟨V, u, hV, hyV, hu, h⟩ := h
  exact ⟨V, u, hV, hyV, hu, hk.eventually h⟩

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [Fintype ι]

/-- Flat connections have frames. -/
theorem exists_of_flat [MulAction G M] {he : IsLocalFrameOn I E ∞ e univ} (hA : IsConnection I q A)
    (hflat : ∀ᶠ x in 𝓝 (f y), ∀ i j, curvature he A i j x = 0) :
    ∃ v, IsFlatFrameAt I e A f y v := by
  obtain ⟨V, h, -, hV, hyV, -, hh⟩ := exists_isPureGauge (fun i => (hA i).1)
    (fun i => (hA i).2.1) hflat fun x hx => hx
  exact ⟨h ∘ f, V, h, hV, hyV, hh, .of_forall fun _ => rfl⟩

/-- Two frames differ by a constant. -/
theorem eventually_eq (h : IsFlatFrameAt I e A f y v) (h' : IsFlatFrameAt I e A f y w)
    (he : IsLocalFrameOn I E ∞ e univ) (hA : ∀ i x, (A i x).re = 0) (hf : ContinuousAt f y) :
    ∀ᶠ z in 𝓝 y, w z = w y * (v y)⁻¹ * v z := by
  obtain ⟨V, k, hV, hyV, hk, h⟩ := h
  obtain ⟨V', k', hV', hyV', hk', h'⟩ := h'
  filter_upwards [h, h', hf.eventually (hk.eventually_eq he hA hV hV' hk' ⟨hyV, hyV'⟩)]
    with z hz hz' hzk
  rw [hz, hz', h.self_of_nhds, h'.self_of_nhds, ← hzk, inv_mul_cancel_right]

end IsFlatFrameAt

section Maps

variable [MulAction G Y] [MulAction G Z]

namespace CarriesFrames

theorem congr (h : CarriesFrames q (IsFlatFrameAt I e A f) (IsFlatFrameAt I' e' A' f') S u)
    (hS : IsOpen S) (hg : ∀ (g : G), ∀ y ∈ S, g • y ∈ S) (hv : EqOn v u S) :
    CarriesFrames q (IsFlatFrameAt I e A f) (IsFlatFrameAt I' e' A' f') S v where
  frame_mul y hy w hw := (h.frame_mul y hy w hw).congr (by
    filter_upwards [hS.mem_nhds hy] with z hz using congrArg (w z * ·) (hv hz))
  smul_eq g y hy := by rw [hv hy, hv (hg g y hy), h.smul_eq g y hy]

theorem neg (h : CarriesFrames q (IsFlatFrameAt I e A f) (IsFlatFrameAt I' e' A' f') S u) :
    CarriesFrames q (IsFlatFrameAt I e A f) (IsFlatFrameAt I' e' A' f') S fun y => -u y where
  frame_mul y hy w hw := ((h.frame_mul y hy w hw).const_mul (-1)).congr
    (.of_forall fun _ => (mul_neg _ _).trans (neg_one_mul _).symm)
  smul_eq g y hy := by rw [Unitary.coe_neg, Unitary.coe_neg, neg_mul, h.smul_eq g y hy, mul_neg]

/-- The composition with an equivariant map. -/
theorem comp
    (h : CarriesFrames q (IsFlatFrameAt I e A f) (IsFlatFrameAt I' e' A' f') S u) {k : Z → Y}
    {R : Set Z} (hk : ∀ z ∈ R, ContinuousAt k z) (hR : MapsTo k R S)
    (hg : ∀ (g : G), ∀ z ∈ R, k (g • z) = g • k z) :
    CarriesFrames q (IsFlatFrameAt I e A (f ∘ k)) (IsFlatFrameAt I' e' A' (f' ∘ k)) R (u ∘ k) where
  frame_mul z hz w hw := by
    obtain ⟨V, v, hV, hzV, hv, hw⟩ := hw
    exact ((h.frame_mul (k z) (hR hz) (v ∘ f) ⟨V, v, hV, hzV, hv, .of_forall fun _ => rfl⟩).comp
      (hk z hz) rfl).congr (hw.mono fun x hx => congrArg (· * u (k x)) hx)
  smul_eq g z hz := by
    rw [Function.comp_apply, hg g z hz]
    exact h.smul_eq g _ (hR hz)

/-- The inverse. -/
theorem symm [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ M']
    [Fintype ι'] (h : CarriesFrames q (IsFlatFrameAt I e A f) (IsFlatFrameAt I' e' A' f') S u)
    (he' : IsLocalFrameOn I' E' ∞ e' univ) (hA' : ∀ i x, (A' i x).re = 0)
    (hf' : ∀ y ∈ S, ContinuousAt f' y) (hA : ∀ y ∈ S, ∃ v, IsFlatFrameAt I e A f y v) :
    CarriesFrames q (IsFlatFrameAt I' e' A' f') (IsFlatFrameAt I e A f) S fun y => (u y)⁻¹ where
  frame_mul y hy w hw := by
    obtain ⟨v, hv⟩ := hA y hy
    refine (hv.const_mul (w y * (v y * u y)⁻¹)).congr ?_
    filter_upwards [(h.frame_mul y hy v hv).eventually_eq hw he' hA' (hf' y hy)] with z hz
    rw [hz]
    group
  smul_eq g y hy := inv_mul_eq (h.smul_eq g y hy)

end CarriesFrames

/-- Connections which agree near the image of the map have the same frames. -/
theorem carriesFrames_one_of_eqOn {V : Set M} (hV : IsOpen V) (hf : MapsTo f S V)
    (hAB : ∀ i, EqOn (A i) (B i) V) :
    CarriesFrames q (IsFlatFrameAt I e A f) (IsFlatFrameAt I e B f) S 1 := by
  refine ⟨?_, fun g y _ => by simp⟩
  rintro y hy v ⟨W, h, hW, hyW, hh, hv⟩
  refine ⟨V ∩ W, h, hV.inter hW, ⟨hf hy, hyW⟩, ⟨hh.contMDiffOn.mono inter_subset_right,
    fun i x hx => ?_⟩, hv.mono fun z hz => (mul_one _).trans hz⟩
  rw [hh.frameDeriv_eq i x hx.2, hAB i hx.1]

/-- Frames along maps to a second manifold with the pull-back of the connection. -/
theorem carriesFrames_one_of_pullback [Fintype ι] {φ : M' → M} {R : Set M'} (hR : IsOpen R)
    (hφ : ContMDiffOn I' I ∞ φ R) (hf' : MapsTo f' S R)
    (h : ∀ x ∈ R, ∀ i, ∃ c : ι → ℝ, mfderiv I' I φ x (e' i x) = ∑ k, c k • e k (φ x) ∧
      A' i x = ∑ k, c k • A k (φ x)) :
    CarriesFrames q (IsFlatFrameAt I e A (φ ∘ f')) (IsFlatFrameAt I' e' A' f') S 1 := by
  refine ⟨?_, fun g y _ => by simp⟩
  rintro y hy v ⟨V, k, hV, hyV, hk, hv⟩
  refine ⟨R ∩ φ ⁻¹' V, k ∘ φ, hφ.continuousOn.isOpen_inter_preimage hR hV, ⟨hf' hy, hyV⟩,
    ⟨hk.contMDiffOn.comp (hφ.mono inter_subset_left) fun x hx => hx.2, fun i x hx => ?_⟩,
    hv.mono fun z hz => (mul_one _).trans hz⟩
  obtain ⟨c, hc, hcA⟩ := h x hx.1 i
  refine (mfderiv_comp_apply x (hk.mdifferentiableAt hV hx.2)
    ((hφ.contMDiffAt (hR.mem_nhds hx.1)).mdifferentiableAt (by simp)) _).trans ?_
  rw [hc, map_sum, hcA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, mul_smul_comm]
  exact congrArg (c l • ·) (hk.frameDeriv_eq l _ hx.2)

end Maps

section Gauge

variable [MulAction G M] {B : ι → M → ℍ[ℝ]} {S : Set M} {u : M → unitary ℍ[ℝ]}

/-- Gauge transformations carry frames to frames. -/
theorem carriesFrames_gaugeTransform (hS : IsOpen S)
    (hu : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => (u x : ℍ[ℝ])) S)
    (hB : ∀ x ∈ S, ∀ i, B i x = gaugeTransform e (fun x => (u x : ℍ[ℝ])) A i x)
    (hg : ∀ (g : G), ∀ x ∈ S, (u (g • x) : ℍ[ℝ]) * q g = q g * u x) :
    CarriesFrames q (IsFlatFrameAt I e A id) (IsFlatFrameAt I e B id) S u := by
  refine ⟨?_, hg⟩
  rintro y hy v ⟨W, h, hW, hyW, hh, hv⟩
  refine ⟨S ∩ W, fun x => h x * u x, hS.inter hW, ⟨hy, hyW⟩, ⟨?_, fun i x hx => ?_⟩,
    hv.mono fun z hz => congrArg (· * u z) hz⟩
  · exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).contMDiff.comp_contMDiffOn
      ((hh.contMDiffOn.mono inter_subset_right).prodMk_space (hu.mono inter_subset_left))
  · have h1 : (u x : ℍ[ℝ]) ≠ 0 := norm_ne_zero_iff.1 (by simp)
    refine (frameDeriv_fun_mul e i (hh.mdifferentiableAt hW hx.2)
      ((hu.contMDiffAt (hS.mem_nhds hx.1)).mdifferentiableAt (by simp))).trans ?_
    rw [hh.frameDeriv_eq i x hx.2, hB x hx.1, gaugeTransform, Submonoid.coe_mul, add_comm]
    simp only [mul_add, mul_assoc, mul_inv_cancel_left₀ h1]

/-- A function which carries frames to frames is a gauge transformation. -/
theorem CarriesFrames.gaugeTransform_eq
    (h : CarriesFrames q (IsFlatFrameAt I e A id) (IsFlatFrameAt I e B id) S u) {x : M} (hx : x ∈ S)
    (hA : ∃ v, IsFlatFrameAt I e A id x v) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => (u x : ℍ[ℝ])) x ∧
      ∀ i, B i x = gaugeTransform e (fun x => (u x : ℍ[ℝ])) A i x := by
  obtain ⟨v, hv⟩ := hA
  obtain ⟨W', h', hW', hxW', hh', hv'⟩ := h.frame_mul x hx v hv
  obtain ⟨W, k, hW, hxW, hk, hv⟩ := hv
  have h1 : (fun y => (u y : ℍ[ℝ])) =ᶠ[𝓝 x] fun y => star (k y : ℍ[ℝ]) * h' y := by
    filter_upwards [hv, hv'] with y hy hy'
    rw [id] at hy hy'
    rw [← hy', hy]
    simp [← mul_assoc]
  have h2 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => (u x : ℍ[ℝ])) x :=
    ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).contMDiff.contMDiffAt.comp x
      ((conjugation.contDiff.contMDiff.contMDiffAt.comp x (hk.contMDiffOn.contMDiffAt
        (hW.mem_nhds hxW))).prodMk_space (hh'.contMDiffOn.contMDiffAt
          (hW'.mem_nhds hxW')))).congr_of_eventuallyEq h1
  refine ⟨h2, fun i => ?_⟩
  have h3 : (fun y => (h' y : ℍ[ℝ])) =ᶠ[𝓝 x] fun y => (k y : ℍ[ℝ]) * u y := by
    filter_upwards [hv, hv'] with y hy hy'
    rw [id] at hy hy'
    rw [← hy', hy, Submonoid.coe_mul]
  have h4 := (frameDeriv_eq_of_eventuallyEq h3 i).trans (frameDeriv_fun_mul e i
    (hk.mdifferentiableAt hW hxW) (h2.mdifferentiableAt (by simp)))
  rw [hh'.frameDeriv_eq i x hxW', hk.frameDeriv_eq i x hxW,
    show (h' x : ℍ[ℝ]) = k x * u x from h3.self_of_nhds, mul_assoc, mul_assoc, ← mul_add] at h4
  rw [gaugeTransform, mul_assoc, ← mul_add, eq_inv_mul_iff_mul_eq₀ (norm_ne_zero_iff.1 (by simp)),
    add_comm]
  exact mul_left_cancel₀ (norm_ne_zero_iff.1 (by simp)) h4

/-- Functions which carry frames to frames everywhere give equivalent connections. -/
theorem CarriesFrames.isGaugeEquivalent
    (h : CarriesFrames q (IsFlatFrameAt I e A id) (IsFlatFrameAt I e B id) univ u)
    (hA : ∀ x, ∃ v, IsFlatFrameAt I e A id x v) : IsGaugeEquivalent e q A B :=
  ⟨fun x => (u x : ℍ[ℝ]), ⟨fun x => (h.gaugeTransform_eq (mem_univ x) (hA x)).1,
    fun x => CStarRing.norm_coe_unitary (u x), fun g x => h.smul_eq g x trivial⟩,
    funext₂ fun i x => ((h.gaugeTransform_eq (mem_univ x) (hA x)).2 i).symm⟩

/-- Equivalent connections have frames which are carried to each other. -/
theorem exists_carriesFrames_of_isGaugeEquivalent (h : IsGaugeEquivalent e q A B) :
    ∃ u, CarriesFrames q (IsFlatFrameAt I e A id) (IsFlatFrameAt I e B id) univ u := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨fun x => ⟨u x, mem_unitary_of_norm (hu.2.1 x)⟩, carriesFrames_gaugeTransform isOpen_univ
    hu.1.contMDiffOn (fun _ _ _ => rfl) fun g x _ => hu.2.2 g x⟩

end Gauge

section Homotopy

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [Fintype ι] [MulAction G M]
  [MulAction G Y]

/-- **The transport along a homotopy** carries the frames along one of the maps to the frames along
the other one. -/
theorem exists_carriesFrames_of_homotopy [LocallyPathConnectedSpace Y] [ContinuousConstSMul G Y]
    {he : IsLocalFrameOn I E ∞ e univ} {F : ℝ × Y → M} (ht : IsTwist e q) (hA : IsConnection I q A)
    (hS : IsOpen S) (hSG : ∀ (g : G), ∀ y ∈ S, g • y ∈ S) (hF : ContinuousOn F (Icc 0 1 ×ˢ S))
    (hFG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (g : G), ∀ y ∈ S, F (s, g • y) = g • F (s, y))
    (hflat : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ S, ∀ᶠ x in 𝓝 (F (s, y)), ∀ i j, curvature he A i j x = 0) :
    ∃ c, CarriesFrames q (IsFlatFrameAt I e A fun y => F (1, y))
      (IsFlatFrameAt I e A fun y => F (0, y)) S c := by
  obtain ⟨c, hcG, hc⟩ := exists_transport_of_homotopy ht hA hS hSG hF hFG hflat
  refine ⟨c, fun y hy v ⟨V, h, hV, hyV, hh, hv⟩ => ?_, hcG⟩
  obtain ⟨V', h', hV', hyV', hh', h1⟩ := hc y hy V h hV hyV hh
  exact ⟨V', h', hV', hyV', hh', by filter_upwards [hv, h1] with z hz hz1 using by rw [hz, hz1]⟩

end Homotopy

namespace IsTwistedFrame

variable [MulAction G Y]

/-- The frames which are carried to other ones. -/
theorem mul (hv : IsTwistedFrame I e q A f S v)
    (h : CarriesFrames q (IsFlatFrameAt I e A f) (IsFlatFrameAt I' e' A' f') S u) :
    IsTwistedFrame I' e' q A' f' S fun y => v y * u y where
  exists_isPureGauge y hy := h.frame_mul y hy v (hv.exists_isPureGauge y hy)
  smul_eq g y hy := by
    push_cast
    rw [mul_assoc, h.smul_eq g y hy, ← mul_assoc, hv.smul_eq g y hy, mul_assoc]

/-- Two twisted frames give a function which carries frames to frames. -/
theorem carriesFrames [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [Fintype ι]
    (hv : IsTwistedFrame I e q A f S v) (hw : IsTwistedFrame I' e' q A' f' S w)
    (he : IsLocalFrameOn I E ∞ e univ) (hA : ∀ i x, (A i x).re = 0)
    (hf : ∀ y ∈ S, ContinuousAt f y) :
    CarriesFrames q (IsFlatFrameAt I e A f) (IsFlatFrameAt I' e' A' f') S
      fun y => (v y)⁻¹ * w y where
  frame_mul y hy k hk := by
    have h1 : IsFlatFrameAt I e A f y v := hv.exists_isPureGauge y hy
    have h2 : IsFlatFrameAt I' e' A' f' y w := hw.exists_isPureGauge y hy
    refine (h2.const_mul (k y * (v y)⁻¹)).congr ?_
    filter_upwards [h1.eventually_eq hk he hA (hf y hy)] with z hz
    rw [hz]
    group
  smul_eq g y hy := by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, mul_assoc, hw.smul_eq g y hy, ← mul_assoc,
      inv_mul_eq (hv.smul_eq g y hy), mul_assoc]

end IsTwistedFrame

end FurtherProofs.PropertyP
