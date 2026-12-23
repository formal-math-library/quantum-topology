/-
Frames of flat connections along maps.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ProductFrame

/-!
# Frames of flat connections along maps

A frame of a flat connection along a map is a function on the domain of the map which is locally
the composition of the map and a pure gauge.  Twisted frames are unique up to sign on connected
invariant sets, and they can be carried along homotopies.

## Main definition

* `FurtherProofs.PropertyP.IsTwistedFrame I e q A f S u`: the twisted frames along the map `f`.

## Main results

* `FurtherProofs.PropertyP.IsTwistedFrame.eq_or_eq_neg`: uniqueness.
* `FurtherProofs.PropertyP.exists_transport_of_homotopy`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {A : ι → M → ℍ[ℝ]}
  {G : Type*} [Group G] {q : G → ℍ[ℝ]} {Y Z : Type*} [TopologicalSpace Y] [MulAction G Y]
  [TopologicalSpace Z] [MulAction G Z] {f f' : Y → M} {S S' : Set Y} {u u' : Y → unitary ℍ[ℝ]}

variable (I) in
/-- On the set `S` the function `u` is a twisted frame of the flat connection `A` along the map `f`:
near every point it is the composition of `f` and a pure gauge. -/
structure IsTwistedFrame (e : ι → (x : M) → TangentSpace I x) (q : G → ℍ[ℝ]) (A : ι → M → ℍ[ℝ])
    (f : Y → M) (S : Set Y) (u : Y → unitary ℍ[ℝ]) : Prop where
  exists_isPureGauge : ∀ y ∈ S, ∃ V h, IsOpen V ∧ f y ∈ V ∧ IsPureGauge I e A V h ∧
    ∀ᶠ z in 𝓝 y, u z = h (f z)
  smul_eq (g : G) : ∀ y ∈ S, (u (g • y) : ℍ[ℝ]) * q g = q g * u y

namespace IsTwistedFrame

theorem mono (hu : IsTwistedFrame I e q A f S u) (hS : S' ⊆ S) : IsTwistedFrame I e q A f S' u :=
  ⟨fun y hy => hu.exists_isPureGauge y (hS hy), fun g y hy => hu.smul_eq g y (hS hy)⟩

theorem union (hu : IsTwistedFrame I e q A f S u) (hu' : IsTwistedFrame I e q A f S' u) :
    IsTwistedFrame I e q A f (S ∪ S') u :=
  ⟨fun y hy => hy.elim (hu.exists_isPureGauge y) (hu'.exists_isPureGauge y),
    fun g y hy => hy.elim (hu.smul_eq g y) (hu'.smul_eq g y)⟩

theorem neg (hu : IsTwistedFrame I e q A f S u) : IsTwistedFrame I e q A f S fun y => -u y := by
  refine ⟨fun y hy => ?_, fun g y hy => ?_⟩
  · obtain ⟨V, h, hV, hyV, hh, hu⟩ := hu.exists_isPureGauge y hy
    refine ⟨V, _, hV, hyV, hh.const_mul hV (-1), hu.mono fun z hz => ?_⟩
    rw [hz, neg_one_mul]
  · have h1 := hu.smul_eq g y hy
    push_cast
    rw [neg_mul, h1, mul_neg]

/-- Twisted frames along equal maps. -/
theorem congr (hu : IsTwistedFrame I e q A f S u) (hS : IsOpen S)
    (hSG : ∀ (g : G), ∀ y ∈ S, g • y ∈ S) (hf : EqOn f' f S) (hu' : EqOn u' u S) :
    IsTwistedFrame I e q A f' S u' := by
  refine ⟨fun y hy => ?_, fun g y hy => ?_⟩
  · obtain ⟨V, h, hV, hyV, hh, hu⟩ := hu.exists_isPureGauge y hy
    refine ⟨V, h, hV, hf hy ▸ hyV, hh, ?_⟩
    filter_upwards [hu, hS.mem_nhds hy] with z hz hzS
    rw [hu' hzS, hf hzS, hz]
  · rw [hu' hy, hu' (hSG g y hy), hu.smul_eq g y hy]

/-- Twisted frames along a composition. -/
theorem comp (hu : IsTwistedFrame I e q A f S u) {k : Z → Y} {R : Set Z}
    (hk : ∀ z ∈ R, ContinuousAt k z) (hkS : MapsTo k R S)
    (hkG : ∀ (g : G), ∀ z ∈ R, k (g • z) = g • k z) :
    IsTwistedFrame I e q A (f ∘ k) R (u ∘ k) := by
  refine ⟨fun z hz => ?_, fun g z hz => ?_⟩
  · obtain ⟨V, h, hV, hzV, hh, hu⟩ := hu.exists_isPureGauge (k z) (hkS hz)
    exact ⟨V, h, hV, hzV, hh, (hk z hz).eventually hu⟩
  · show (u (k (g • z)) : ℍ[ℝ]) * q g = q g * u (k z)
    rw [hkG g z hz, hu.smul_eq g _ (hkS hz)]

/-- A frame along a composition with an open embedding is a frame on its image. -/
theorem exists_image {k : Y → Z} {f : Z → M} (hu : IsTwistedFrame I e q A (f ∘ k) S u)
    (hS : IsOpen S) (hSG : ∀ (g : G), ∀ y ∈ S, g • y ∈ S) (hk : InjOn k S)
    (hkS : ∀ y ∈ S, 𝓝 (k y) ≤ map k (𝓝 y)) (hkG : ∀ (g : G), ∀ y ∈ S, k (g • y) = g • k y) :
    ∃ v, IsTwistedFrame I e q A f (k '' S) v ∧ ∀ y ∈ S, v (k y) = u y := by
  classical
  let v : Z → unitary ℍ[ℝ] := fun x => if hx : ∃ y ∈ S, k y = x then u hx.choose else 1
  have hv : ∀ y ∈ S, v (k y) = u y := fun y hy => by
    have h1 : ∃ y' ∈ S, k y' = k y := ⟨y, hy, rfl⟩
    simp only [v, dif_pos h1]
    rw [hk h1.choose_spec.1 hy h1.choose_spec.2]
  refine ⟨v, ⟨?_, ?_⟩, hv⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨V, h, hV, hyV, hh, hu⟩ := hu.exists_isPureGauge y hy
    refine ⟨V, h, hV, hyV, hh, hkS y hy (eventually_map.2 ?_)⟩
    filter_upwards [hu, hS.mem_nhds hy] with z hz hzS
    exact (hv z hzS).trans hz
  · rintro g _ ⟨y, hy, rfl⟩
    rw [← hkG g y hy, hv y hy, hv _ (hSG g y hy), hu.smul_eq g y hy]

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [Fintype ι]

/-- Two twisted frames along one map on a connected set differ by a constant. -/
theorem mul_inv_eq (he : IsLocalFrameOn I E ∞ e univ) (hA : ∀ i x, (A i x).re = 0)
    (hu : IsTwistedFrame I e q A f S u) (hu' : IsTwistedFrame I e q A f S u')
    (hf : ContinuousOn f S) (hS : IsPreconnected S) {y z : Y} (hy : y ∈ S) (hz : z ∈ S) :
    u' z * (u z)⁻¹ = u' y * (u y)⁻¹ := by
  have := Subtype.preconnectedSpace hS
  have h1 : IsLocallyConstant fun x : S => u' x * (u x)⁻¹ :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      obtain ⟨V, h, hV, hxV, hh, hu⟩ := hu.exists_isPureGauge x x.2
      obtain ⟨V', h', hV', hxV', hh', hu'⟩ := hu'.exists_isPureGauge x x.2
      have hc : ContinuousAt (fun y : S => f y) x := hf.domRestrict.continuousAt
      filter_upwards [hc.eventually (hh.eventually_eq he hA hV hV' hh' ⟨hxV, hxV'⟩),
        continuous_subtype_val.continuousAt.eventually hu,
        continuous_subtype_val.continuousAt.eventually hu'] with y hy hy1 hy2
      rw [hy1, hy2, hy, hu.self_of_nhds, hu'.self_of_nhds]
  exact h1.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨y, hy⟩

/-- **Uniqueness**: two twisted frames along one map on an invariant connected set are equal up to
sign. -/
theorem eq_or_eq_neg (he : IsLocalFrameOn I E ∞ e univ) (hA : ∀ i x, (A i x).re = 0)
    {a : Fin 2 → G} (ha : IsUnitPair fun k => q (a k)) (hu : IsTwistedFrame I e q A f S u)
    (hu' : IsTwistedFrame I e q A f S u') (hf : ContinuousOn f S) (hS : IsPreconnected S)
    (hSG : ∀ (g : G), ∀ y ∈ S, g • y ∈ S) : EqOn u' u S ∨ EqOn u' (fun y => -u y) S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp
  obtain ⟨c, hc⟩ : ∃ c : unitary ℍ[ℝ], ∀ z ∈ S, u' z = c * u z := ⟨u' y * (u y)⁻¹, fun z hz => by
    rw [← hu.mul_inv_eq he hA hu' hf hS hy hz, inv_mul_cancel_right]⟩
  have h1 : ∀ k, (c : ℍ[ℝ]) * q (a k) = q (a k) * c := fun k => by
    have h2 := hu'.smul_eq (a k) y hy
    rw [hc y hy, hc _ (hSG _ y hy), Submonoid.coe_mul, Submonoid.coe_mul, mul_assoc,
      hu.smul_eq (a k) y hy, ← mul_assoc, ← mul_assoc] at h2
    exact mul_right_cancel₀ (norm_ne_zero_iff.1 (by simp)) h2
  refine (ha.eq_one_or_of_commute (CStarRing.norm_coe_unitary c) h1).imp (fun h z hz => ?_)
    fun h z hz => ?_
  · rw [hc z hz, show c = 1 from Subtype.ext h, one_mul]
  · rw [hc z hz, show c = -1 from Subtype.ext h, neg_one_mul]

end IsTwistedFrame

section Homotopy

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [Fintype ι] [MulAction G M]
  [LocallyPathConnectedSpace Y] [ContinuousConstSMul G Y] {he : IsLocalFrameOn I E ∞ e univ}
  {F : ℝ × Y → M}

/-- **The transport along a homotopy** of maps is twisted, and it carries the frames along one of
the maps to frames along the other one. -/
theorem exists_transport_of_homotopy (ht : IsTwist e q) (hA : IsConnection I q A) (hS : IsOpen S)
    (hSG : ∀ (g : G), ∀ y ∈ S, g • y ∈ S) (hF : ContinuousOn F (Icc 0 1 ×ˢ S))
    (hFG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (g : G), ∀ y ∈ S, F (s, g • y) = g • F (s, y))
    (hflat : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ S, ∀ᶠ x in 𝓝 (F (s, y)), ∀ i j, curvature he A i j x = 0) :
    ∃ c : Y → unitary ℍ[ℝ], (∀ (g : G), ∀ y ∈ S, (c (g • y) : ℍ[ℝ]) * q g = q g * c y) ∧
      ∀ y ∈ S, ∀ V h, IsOpen V → F (1, y) ∈ V → IsPureGauge I e A V h →
        ∃ V' h', IsOpen V' ∧ F (0, y) ∈ V' ∧ IsPureGauge I e A V' h' ∧
          ∀ᶠ z in 𝓝 y, h (F (1, z)) * c z = h' (F (0, z)) := by
  classical
  have := hS.locallyPathConnectedSpace
  let Φ : unitInterval × S → M := fun p => F (p.1, p.2)
  have hΦ : Continuous Φ := hF.comp_continuous (by fun_prop) fun p => ⟨p.1.2, p.2.2⟩
  have hΦ' (p : unitInterval × S) : ∀ᶠ x in 𝓝 (Φ p), ∀ i j, curvature he A i j x = 0 :=
    hflat _ p.1.2 _ p.2.2
  obtain ⟨τ, hτ⟩ := exists_pathTransport (he := he) hΦ (fun i => (hA i).1) (fun i => (hA i).2.1) hΦ'
  let f (t : unitInterval) : C(S, unitInterval × S) := ⟨fun y => (t, y), by fun_prop⟩
  let K : (f 0).Homotopy (f 1) := ⟨.id _, fun _ => rfl, fun _ => rfl⟩
  have hK {a b : S} (γ : Path a b) : τ.toFun (γ.map (f 1).continuous) =
      (τ.toFun (K.evalAt a))⁻¹ * τ.toFun (γ.map (f 0).continuous) * τ.toFun (K.evalAt b) :=
    congrArg (fun σ : PathTransport S (unitary ℍ[ℝ]) => σ.toFun γ) (τ.comap_eq_gauge_of_homotopy K)
  let c (y : Y) : unitary ℍ[ℝ] := if hy : y ∈ S then (τ.toFun (K.evalAt ⟨y, hy⟩))⁻¹ else 1
  have hcS (y : S) : c y = (τ.toFun (K.evalAt y))⁻¹ := dif_pos y.2
  refine ⟨c, fun g y hy => ?_, fun y hy V h hV hyV hh => ?_⟩
  · let Q : unitary ℍ[ℝ] := ⟨q g, mem_unitary_of_norm (ht.norm_eq_one g)⟩
    have h1 : τ.toFun (K.evalAt ⟨g • y, hSG g y hy⟩) = Q * τ.toFun (K.evalAt ⟨y, hy⟩) * Q⁻¹ :=
      (τ.toFun_congr _ _ fun t => rfl).trans (transport_map_eq hΦ ht hA hΦ' hτ
        (f := fun p => (p.1, ⟨g • p.2, hSG g _ p.2.2⟩)) (by fun_prop)
        (fun p => hFG _ p.1.2 g _ p.2.2) (Q := Q) rfl (K.evalAt ⟨y, hy⟩))
    refine congrArg Subtype.val (?_ : c (g • y) * Q = Q * c y)
    rw [hcS ⟨y, hy⟩, hcS ⟨g • y, hSG g y hy⟩, h1]
    group
  · obtain ⟨V', h', -, hV', hyV', -, hh'⟩ := exists_isPureGauge (fun i => (hA i).1)
      (fun i => (hA i).2.1) (hΦ' (0, ⟨y, hy⟩)) fun x hx => hx
    have hΦt (t : unitInterval) : Continuous fun z : S => Φ (t, z) := by fun_prop
    have hN : ∀ᶠ z : S in 𝓝 ⟨y, hy⟩, Φ (1, z) ∈ V ∧ Φ (0, z) ∈ V' :=
      ((hΦt 1).continuousAt.eventually (hV.mem_nhds hyV)).and
        ((hΦt 0).continuousAt.eventually (hV'.mem_nhds hyV'))
    refine ⟨V', _, hV', hyV', hh'.const_mul hV' (h (Φ (1, ⟨y, hy⟩)) *
      (τ.toFun (K.evalAt ⟨y, hy⟩))⁻¹ * (h' (Φ (0, ⟨y, hy⟩)))⁻¹), ?_⟩
    rw [← map_nhds_subtype_coe_eq_nhds hy (hS.mem_nhds hy), eventually_map]
    filter_upwards [pathComponentIn_mem_nhds hN] with z hz
    obtain ⟨γ, hγ⟩ : JoinedIn _ _ _ := hz
    have h1 := hτ V h hV hh (γ.map (f 1).continuous) fun t => (hγ t).1
    have h0 := hτ V' h' hV' hh' (γ.map (f 0).continuous) fun t => (hγ t).2
    have h2 : (τ.toFun (K.evalAt z))⁻¹ = (τ.toFun (γ.map (f 1).continuous))⁻¹ *
        (τ.toFun (K.evalAt ⟨y, hy⟩))⁻¹ * τ.toFun (γ.map (f 0).continuous) := by
      rw [hK]
      group
    rw [hcS, h2, h0, h1]
    show h (Φ (1, z)) * _ = _ * h' (Φ (0, z))
    simp only [Function.comp_apply, ContinuousMap.coe_mk, f]
    group

/-- **Twisted frames along homotopic maps.** -/
theorem IsTwistedFrame.exists_of_homotopy (ht : IsTwist e q) (hA : IsConnection I q A)
    (hS : IsOpen S) (hSG : ∀ (g : G), ∀ y ∈ S, g • y ∈ S) (hF : ContinuousOn F (Icc 0 1 ×ˢ S))
    (hFG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (g : G), ∀ y ∈ S, F (s, g • y) = g • F (s, y))
    (hflat : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ S, ∀ᶠ x in 𝓝 (F (s, y)), ∀ i j, curvature he A i j x = 0)
    (hu : IsTwistedFrame I e q A (fun y => F (1, y)) S u) :
    ∃ v, IsTwistedFrame I e q A (fun y => F (0, y)) S v := by
  obtain ⟨c, hcG, hc⟩ := exists_transport_of_homotopy ht hA hS hSG hF hFG hflat
  refine ⟨fun y => u y * c y, fun y hy => ?_, fun g y hy => ?_⟩
  · obtain ⟨V, h, hV, hyV, hh, hu⟩ := hu.exists_isPureGauge y hy
    obtain ⟨V', h', hV', hyV', hh', h1⟩ := hc y hy V h hV hyV hh
    refine ⟨V', h', hV', hyV', hh', ?_⟩
    filter_upwards [hu, h1] with z hz hz1
    rw [hz, hz1]
  · push_cast
    rw [mul_assoc, hcG g y hy, ← mul_assoc, hu.smul_eq g y hy, mul_assoc]

end Homotopy

end FurtherProofs.PropertyP
