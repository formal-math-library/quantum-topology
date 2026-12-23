/-
The closed surface of a characteristic sublink is flat in the 2-handlebody.
-/
import Canon.Lemmas.Lasagna.CoreFilling.HandleMaps
import Canon.Lemmas.FurtherNotions.SpinSurface.Setting
import Canon.Lemmas.SimplyConnectedFour.Position.PlaneRemoval
import Canon.Lemmas.TopManifold.SmoothLink

/-!
# Flat charts of the capped cores of a 2-handlebody

Let `W` be the 2-handlebody of a framed link in `S³ = ∂B⁴`.  The cores of the handles attached along
some of the components, together with a surface `S` in the ball which these components bound, form
a closed surface `F` in `W`.  On both sides of the link the surface is a coordinate plane, in a
chart of the ball and in the handle, but these coordinates need not fit together smoothly.  Here
they are fitted together topologically: every point of `F` has an open neighbourhood with a
homeomorphism onto `ℂ × ℝ²` that carries `F` onto `0 × ℝ²`.

The same holds for the surface in `ℝ⁴` that consists of `S` and of the rays from the points of the
link to infinity.

## Main definitions

* `FurtherNotions.SpinSurface.raySurface`: the surface `S` with the rays.

## Main results

* `FurtherNotions.SpinSurface.exists_planeChart`: the flat charts.
* `FurtherNotions.SpinSurface.isCompact_closedSurface`,
  `FurtherNotions.SpinSurface.closedSurface_subset_interior`: the surface is compact and lies in the
  interior.
* `FurtherNotions.SpinSurface.exists_planeChart_raySurface`: the flat charts of the surface with rays.
-/

open scoped Manifold ContDiff
open Metric Set Function Topology SimplyConnectedFour

noncomputable section

namespace FurtherNotions.SpinSurface

/-- A space embeds in any ball about its origin. -/
theorem exists_shrink (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ε : ℝ}
    (hε : 0 < ε) : ∃ β : V → V, Continuous β ∧ Injective β ∧ β 0 = 0 ∧ ∀ x, ‖β x‖ < ε := by
  refine ⟨OpenPartialHomeomorph.univBall (0 : V) ε, ?_, ?_, ?_, fun x => ?_⟩
  · exact OpenPartialHomeomorph.continuous_univBall 0 ε
  · have h := (OpenPartialHomeomorph.univBall (0 : V) ε).injOn
    rwa [OpenPartialHomeomorph.univBall_source, injOn_univ] at h
  · exact OpenPartialHomeomorph.univBall_apply_zero 0 ε
  · have h := (OpenPartialHomeomorph.univBall (0 : V) ε).map_source (x := x) (by simp)
    rwa [OpenPartialHomeomorph.univBall_target 0 hε, mem_ball_zero_iff] at h

section Charts

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H)
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {F : Set X}

include I in
/-- A continuous injective map of `ℂ × ℝ²` into a 4-manifold is an open embedding. -/
theorem isOpenEmbedding_of_injective {b : ℂ × ℝ × ℝ → X} (hb : Continuous b) (hinj : Injective b) :
    IsOpenEmbedding b := by
  refine .of_continuous_injective_isOpenMap hb hinj
    (Brouwer.isOpenMap_of_continuous_of_injective (E := ℂ × ℝ × ℝ)
      (F := EuclideanSpace ℝ (Fin 4)) ?_ I.continuous I.injective
      (fun p => ⟨OpenPartialHomeomorph.refl _, mem_univ p⟩)
      (fun q => ⟨chartAt H q, mem_chart_source H q⟩) hb hinj)
  simp [Module.finrank_prod, Complex.finrank_real_complex]

include I in
/-- A continuous injective map of `ℂ × ℝ²` into a 4-manifold that carries `0 × ℝ²`, and only these
points, into `F` is the inverse of a flat chart of `F`. -/
theorem exists_planeChart_of_injective {b : ℂ × ℝ × ℝ → X} (hb : Continuous b)
    (hinj : Injective b) (hmem : ∀ q, b q ∈ F ↔ q.1 = 0) :
    ∃ c : PlaneChart (ℝ × ℝ) X F, range b = c.source := by
  have hemb := isOpenEmbedding_of_injective I hb hinj
  refine ⟨{ source := range b
            isOpen_source := hemb.isOpen_range
            toHomeomorph := hemb.isEmbedding.toHomeomorph.symm
            mem_iff := ?_ }, rfl⟩
  rintro ⟨_, q, rfl⟩
  rw [hmem, show hemb.isEmbedding.toHomeomorph.symm ⟨b q, mem_range_self q⟩ = q from
    hemb.isEmbedding.toHomeomorph.symm_apply_apply q]

include I in
/-- A map of a neighbourhood of the origin of `ℂ × ℝ²` into a 4-manifold that is continuous,
injective and carries the points with first coordinate zero, and only these, into `F` gives a flat
chart of `F` about the image of the origin. -/
theorem exists_planeChart_of_injOn {U : Set (ℂ × ℝ × ℝ)} (hU : U ∈ 𝓝 0) {f : ℂ × ℝ × ℝ → X}
    (hf : ContinuousOn f U) (hinj : InjOn f U) (hmem : ∀ q ∈ U, f q ∈ F ↔ q.1 = 0) :
    ∃ c : PlaneChart (ℝ × ℝ) X F, f 0 ∈ c.source := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨β, hβ, hβi, hβ0, hβε⟩ := exists_shrink ℂ hε
  obtain ⟨γ, hγ, hγi, hγ0, hγε⟩ := exists_shrink ℝ hε
  let κ : ℂ × ℝ × ℝ → ℂ × ℝ × ℝ := fun q => (β q.1, γ q.2.1, γ q.2.2)
  have hκ : Continuous κ := by fun_prop
  have hκU : ∀ q, κ q ∈ U := fun q => hεU (by
    simp only [mem_ball_zero_iff, κ, Prod.norm_mk, max_lt_iff]
    exact ⟨hβε _, hγε _, hγε _⟩)
  obtain ⟨c, hc⟩ := exists_planeChart_of_injective I (F := F) (b := f ∘ κ)
    (hf.comp_continuous hκ hκU) (fun q q' h => by
      have h1 := hinj (hκU q) (hκU q') h
      simp only [κ, Prod.mk.injEq] at h1
      exact Prod.ext (hβi h1.1) (Prod.ext (hγi h1.2.1) (hγi h1.2.2)))
    fun q => by
      rw [comp_apply, hmem _ (hκU q)]
      exact ⟨fun h => hβi (h.trans hβ0.symm), fun h => by simp only [κ, h, hβ0]⟩
  refine ⟨c, hc ▸ ⟨0, ?_⟩⟩
  simp only [comp_apply, κ, Prod.fst_zero, Prod.snd_zero, hβ0, hγ0]
  rfl

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {C : Finset (Fin m)} {S : Set (EuclideanSpace ℝ (Fin 4))}

/-- A capping surface lies in the ball. -/
theorem IsCappingSurface.subset_closedBall (hS : IsCappingSurface L C S) : S ⊆ closedBall 0 1 :=
  TopManifold.subset_closedBall_of_adapted fun p hp => by
    obtain ⟨φ, h1, -, -, h2, h3⟩ := hS.exists_chart p hp
    exact ⟨φ, h1, h2, h3⟩

/-- The points of a capping surface on the sphere are those of the components in `C`. -/
theorem apply_mem_cappingSurface_iff (hS : IsCappingSurface L C S) (T : Knot.Tube L) {i : Fin m}
    {t : ℝ} {w : ℂ} : (T i (t, w) : EuclideanSpace ℝ (Fin 4)) ∈ S ↔ i ∈ C ∧ w = 0 := by
  have h := Set.ext_iff.1 hS.inter_sphere (T i (t, w) : EuclideanSpace ℝ (Fin 4))
  simp only [mem_inter_iff, Subtype.coe_prop, and_true, mem_iUnion, mem_range, exists_prop] at h
  rw [h]
  constructor
  · rintro ⟨k, hk, s, hs⟩
    rw [← T.core] at hs
    obtain ⟨rfl, hw, -⟩ := T.injective (Subtype.ext hs)
    exact ⟨hk, hw.symm⟩
  · rintro ⟨hi, rfl⟩
    exact ⟨i, hi, t, by rw [T.core]⟩

/-- On less than one turn the points of a tube have different coordinates. -/
theorem eq_and_eq_of_tube_eq (T : Knot.Tube L) {i : Fin m} {t s s' : ℝ} {z z' : ℂ}
    (hs : |s| < Real.pi) (hs' : |s'| < Real.pi) (h : T i (t + s, z) = T i (t + s', z')) :
    z = z' ∧ s = s' := by
  obtain ⟨-, h2, k, hk⟩ := T.injective h
  refine ⟨h2, ?_⟩
  have hk0 : k = 0 := by
    have h3 : |(k : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
      rw [← hk, add_sub_add_left_eq_sub]
      exact (abs_sub _ _).trans_lt (by linarith)
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at h3
    have h4 : |(k : ℝ)| < 1 := by
      by_contra h5
      nlinarith [Real.two_pi_pos, not_lt.1 h5]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
  rw [hk0, Int.cast_zero, zero_mul] at hk
  linarith

variable {g : EuclideanSpace ℝ (Fin 4) → X}

include I in
/-- If a map of the ball into a 4-manifold is continuous and injective and carries the points of a
capping surface, and only these, into `F`, then `F` has flat charts at the images of the points
inside the ball. -/
theorem exists_planeChart_of_norm_lt (hS : IsCappingSurface L C S)
    (hg : ContinuousOn g (closedBall 0 1)) (hgi : InjOn g (closedBall 0 1))
    (hF : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, g x ∈ F ↔ x ∈ S)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ S) (hx1 : ‖x‖ < 1) :
    ∃ c : PlaneChart (ℝ × ℝ) X F, g x ∈ c.source := by
  obtain ⟨ψ, hxψ, -, -, hball, hSψ⟩ := hS.exists_chart x hx
  have hmem : ∀ {y}, y ∈ ψ.target → (ψ.symm y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔
      0 ≤ y 0) := fun hy => by
    rw [TopManifold.mem_iff_of_image_source_inter_eq ψ hball (ψ.map_target hy), ψ.right_inv hy]
    rfl
  have hmemS : ∀ {y}, y ∈ ψ.target → (ψ.symm y ∈ S ↔ 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0) := fun hy => by
    rw [TopManifold.mem_iff_of_image_source_inter_eq ψ hSψ (ψ.map_target hy), ψ.right_inv hy]
    rfl
  have hxb := hS.subset_closedBall hx
  obtain ⟨hx0, hx2, hx3⟩ := (TopManifold.mem_iff_of_image_source_inter_eq ψ hSψ hxψ).1 hx
  have hpos : 0 < ψ x 0 := lt_of_le_of_ne hx0 fun h0 =>
    hx1.ne ((TopManifold.norm_eq_one_iff_of_adapted hball hxψ hxb).2 h0.symm)
  let v : ℂ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun q =>
    ψ x + !₂[q.2.1, q.2.2, q.1.re, q.1.im]
  have hv : Continuous v := by
    refine continuous_const.add ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k <;> simp <;> fun_prop
  have hv0 : v 0 = ψ x := by
    ext k
    fin_cases k <;> simp [v]
  have hU : {q | v q ∈ ψ.target ∧ 0 < v q 0} ∈ 𝓝 (0 : ℂ × ℝ × ℝ) :=
    ((ψ.open_target.preimage hv).inter ((isOpen_lt continuous_const
      (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin 4) => y 0)).preimage hv)).mem_nhds
      (show v 0 ∈ ψ.target ∧ 0 < v 0 0 by rw [hv0]; exact ⟨ψ.map_source hxψ, hpos⟩)
  obtain ⟨c, hc⟩ := exists_planeChart_of_injOn I (F := F) hU (f := fun q => g (ψ.symm (v q)))
    (hg.comp (ψ.continuousOn_symm.comp hv.continuousOn fun q hq => hq.1)
      fun q hq => (hmem hq.1).2 hq.2.le)
    (fun q hq q' hq' hqq' => by
      have h1 := ψ.symm.injOn hq.1 hq'.1
        (hgi ((hmem hq.1).2 hq.2.le) ((hmem hq'.1).2 hq'.2.le) hqq')
      have h2 : !₂[q.2.1, q.2.2, q.1.re, q.1.im] = !₂[q'.2.1, q'.2.2, q'.1.re, q'.1.im] :=
        add_left_cancel h1
      have h3 := fun k => congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y k) h2
      exact Prod.ext (Complex.ext (by simpa using h3 2) (by simpa using h3 3))
        (Prod.ext (by simpa using h3 0) (by simpa using h3 1)))
    fun q hq => by
      rw [hF _ ((hmem hq.1).2 hq.2.le), hmemS hq.1, and_iff_right hq.2.le]
      simp [v, hx2, hx3, Complex.ext_iff]
  refine ⟨c, ?_⟩
  rwa [hv0, ψ.left_inv hxψ] at hc

include I in
/-- Let a map `g` of the ball into a 4-manifold be continuous and injective and carry the points of
a capping surface, and only these, into `F`.  Let `u` be a continuous injective map of a half box
that continues the map `g` across the sphere, by means of the coordinates of the tube, and carries
the points with first coordinate zero, and only these, into `F`.  Then `F` has a flat chart at the
image of the point of the link. -/
theorem exists_planeChart_of_seam (hS : IsCappingSurface L C S) (T : Knot.Tube L)
    (hg : ContinuousOn g (closedBall 0 1)) (hgi : InjOn g (closedBall 0 1))
    (hF : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, g x ∈ F ↔ x ∈ S)
    {i : Fin m} (hi : i ∈ C) (t : ℝ) {u : ℂ × ℝ × ℝ → X} {B : Set (ℂ × ℝ × ℝ)}
    (hB : B = {q | (‖q.1‖ < 1 ∧ |q.2.1| < Real.pi ∧ |q.2.2| < 1) ∧ q.2.2 ≤ 0})
    (hu : ContinuousOn u B) (hui : InjOn u B) (huF : ∀ q ∈ B, u q ∈ F ↔ q.1 = 0)
    (hseam : ∀ q ∈ B, q.2.2 = 0 → u q = g (T i (t + q.2.1, q.1)))
    (hoff : ∀ q ∈ B, ∀ x : EuclideanSpace ℝ (Fin 4), ‖x‖ < 1 → u q ≠ g x) :
    ∃ c : PlaneChart (ℝ × ℝ) X F, g (T i (t, 0)) ∈ c.source := by
  have hx : (T i (t, 0) : EuclideanSpace ℝ (Fin 4)) ∈ S :=
    (apply_mem_cappingSurface_iff hS T).2 ⟨hi, rfl⟩
  obtain ⟨ψ, hxψ, -, -, hball, hSψ⟩ := hS.exists_chart _ hx
  have hmem : ∀ {y}, y ∈ ψ.target → (ψ.symm y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔
      0 ≤ y 0) := fun hy => by
    rw [TopManifold.mem_iff_of_image_source_inter_eq ψ hball (ψ.map_target hy), ψ.right_inv hy]
    rfl
  have hmemS : ∀ {y}, y ∈ ψ.target → (ψ.symm y ∈ S ↔ 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0) := fun hy => by
    rw [TopManifold.mem_iff_of_image_source_inter_eq ψ hSψ (ψ.map_target hy), ψ.right_inv hy]
    rfl
  -- the points of the sphere have first coordinate zero
  have hzero : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (x : EuclideanSpace ℝ (Fin 4)) ∈ ψ.source → ψ x 0 = 0 := fun x hx =>
    (TopManifold.norm_eq_one_iff_of_adapted hball hx (sphere_subset_closedBall x.2)).1
      (norm_eq_of_mem_sphere x)
  let a : ℂ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun q => T i (t + q.2.1, q.1)
  let v : ℂ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun q =>
    ψ (a q) + EuclideanSpace.single 0 q.2.2
  have ha : Continuous a := continuous_subtype_val.comp ((T.continuous i).comp (by fun_prop))
  have ha0 : a 0 = T i (t, 0) := by simp [a]
  have hv0 : v 0 = ψ (T i (t, 0)) := by simp [v, ha0]
  have hsingle : Continuous fun q : ℂ × ℝ × ℝ =>
      (EuclideanSpace.single 0 q.2.2 : EuclideanSpace ℝ (Fin 4)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k <;> simp <;> fun_prop
  let U : Set (ℂ × ℝ × ℝ) :=
    {q | (‖q.1‖ < 1 ∧ |q.2.1| < Real.pi ∧ |q.2.2| < 1) ∧ a q ∈ ψ.source ∧ v q ∈ ψ.target}
  have hUB : ∀ q ∈ U, q.2.2 ≤ 0 → q ∈ B := fun q hq hr => hB ▸ ⟨hq.1, hr⟩
  have hvc : ContinuousOn v U :=
    (ψ.continuousOn.comp ha.continuousOn fun q hq => hq.2.1).add hsingle.continuousOn
  have hU : U ∈ 𝓝 (0 : ℂ × ℝ × ℝ) := by
    refine Filter.inter_mem ?_ (Filter.inter_mem ?_ ?_)
    · have h1 : IsOpen {q : ℂ × ℝ × ℝ | ‖q.1‖ < 1 ∧ |q.2.1| < Real.pi ∧ |q.2.2| < 1} := by
        refine IsOpen.and ?_ (IsOpen.and ?_ ?_) <;> exact isOpen_lt (by fun_prop) (by fun_prop)
      exact h1.mem_nhds (by simp [Real.pi_pos])
    · exact ha.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds (by rwa [ha0]))
    · have h1 : ContinuousAt v 0 := ContinuousAt.add (ContinuousAt.comp (g := ψ) (f := a)
        (ψ.continuousAt (by rwa [ha0])) ha.continuousAt) hsingle.continuousAt
      exact h1.preimage_mem_nhds (ψ.open_target.mem_nhds (by rw [hv0]; exact ψ.map_source hxψ))
  have hv_zero : ∀ q ∈ U, v q 0 = q.2.2 := fun q hq => by
    show ψ (T i (t + q.2.1, q.1)) 0 + EuclideanSpace.single (0 : Fin 4) q.2.2 0 = q.2.2
    rw [hzero _ hq.2.1]
    simp
  have hvD : ∀ q ∈ U, 0 ≤ q.2.2 → ψ.symm (v q) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun q hq hr => (hmem hq.2.2).2 (by rwa [hv_zero q hq])
  -- the two maps agree on the sphere and have different values off it
  have hseam' : ∀ q ∈ U, q.2.2 = 0 → u q = g (ψ.symm (v q)) := fun q hq hr => by
    have h1 : v q = ψ (a q) := by simp [v, hr]
    rw [h1, ψ.left_inv hq.2.1, hseam q (hUB q hq hr.le) hr]
  have hoff' : ∀ q ∈ U, ∀ q' ∈ U, q.2.2 ≤ 0 → 0 < q'.2.2 → u q ≠ g (ψ.symm (v q')) :=
    fun q hq q' hq' hr hr' => by
      refine hoff q (hUB q hq hr) _ (lt_of_le_of_ne (mem_closedBall_zero_iff.1 (hvD q' hq' hr'.le))
        fun h1 => hr'.ne' ?_)
      have h2 := (TopManifold.norm_eq_one_iff_of_adapted hball (ψ.map_target hq'.2.2)
        (hvD q' hq' hr'.le)).1 h1
      rwa [ψ.right_inv hq'.2.2, hv_zero q' hq'] at h2
  let f : ℂ × ℝ × ℝ → X := fun q => if q.2.2 ≤ 0 then u q else g (ψ.symm (v q))
  have hf : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_if_le (by fun_prop) continuous_const ?_ ?_ fun q hq => hseam' q q.2 hq
    · exact hu.comp continuous_subtype_val.continuousOn fun q hq => hUB q q.2 hq
    · exact (hg.comp (s := {q ∈ U | 0 ≤ q.2.2}) (f := fun q => ψ.symm (v q))
        (ψ.continuousOn_symm.comp (hvc.mono fun q hq => hq.1) fun q hq => hq.1.2.2)
          fun q hq => hvD q hq.1 hq.2).comp continuous_subtype_val.continuousOn
            fun q hq => ⟨q.2, hq⟩
  have hinj : InjOn f U := by
    intro q hq q' hq' hqq'
    simp only [f] at hqq'
    split_ifs at hqq' with h1 h2 h2
    · exact hui (hUB q hq h1) (hUB q' hq' h2) hqq'
    · exact (hoff' q hq q' hq' h1 (not_le.1 h2) hqq').elim
    · exact (hoff' q' hq' q hq h2 (not_le.1 h1) hqq'.symm).elim
    · have h3 := ψ.symm.injOn hq.2.2 hq'.2.2 (hgi (hvD q hq (not_le.1 h1).le)
        (hvD q' hq' (not_le.1 h2).le) hqq')
      have hr : q.2.2 = q'.2.2 := by rw [← hv_zero q hq, h3, hv_zero q' hq']
      have h4 : ψ (a q) = ψ (a q') := by
        have h5 : ψ (a q) + EuclideanSpace.single 0 q.2.2 =
          ψ (a q') + EuclideanSpace.single 0 q'.2.2 := h3
        rwa [hr, add_left_inj] at h5
      obtain ⟨h7, h8⟩ := eq_and_eq_of_tube_eq T hq.1.2.1 hq'.1.2.1
        (Subtype.ext (ψ.injOn hq.2.1 hq'.2.1 h4))
      exact Prod.ext h7 (Prod.ext h8 hr)
  obtain ⟨c, hc⟩ := exists_planeChart_of_injOn I (F := F) hU hf hinj fun q hq => by
    simp only [f]
    split_ifs with hr
    · exact huF q (hUB q hq hr)
    · rw [hF _ (hvD q hq (not_le.1 hr).le), hmemS hq.2.2,
        and_iff_right (by rw [hv_zero q hq]; exact (not_le.1 hr).le)]
      have h1 := (TopManifold.mem_iff_of_image_source_inter_eq ψ hSψ hq.2.1).symm.trans
        (apply_mem_cappingSurface_iff hS T)
      rw [and_iff_right hi] at h1
      rw [← h1]
      have h2 : 0 ≤ ψ (a q) 0 := (hzero (T i _) hq.2.1).ge
      simp [v, h2]
  refine ⟨c, ?_⟩
  have h0 : f 0 = g (T i (t, 0)) := by
    simp only [f, Prod.snd_zero, le_refl, if_true]
    rw [hseam' 0 (mem_of_mem_nhds hU) rfl, hv0, ψ.left_inv hxψ]
  rwa [h0] at hc

end Charts

section Rays

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {C : Finset (Fin m)} {S : Set (EuclideanSpace ℝ (Fin 4))}

/-- The surface `S` in the ball together with the rays from its points on the sphere to infinity. -/
def raySurface (S : Set (EuclideanSpace ℝ (Fin 4))) : Set (EuclideanSpace ℝ (Fin 4)) :=
  (fun x => (max 1 ‖x‖)⁻¹ • x) ⁻¹' S

/-- In the ball the surface with the rays is the given surface. -/
theorem mem_raySurface_iff {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ ≤ 1) :
    x ∈ raySurface S ↔ x ∈ S := by
  rw [raySurface, mem_preimage, max_eq_left hx, inv_one, one_smul]

/-- Outside the ball the surface consists of rays. -/
theorem smul_mem_raySurface_iff {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) {r : ℝ}
    (hr : 1 ≤ r) : r • x ∈ raySurface S ↔ x ∈ S := by
  have hr0 : 0 < r := one_pos.trans_le hr
  rw [raySurface, mem_preimage, norm_smul, hx, mul_one, Real.norm_of_nonneg hr0.le,
    max_eq_right hr, inv_smul_smul₀ hr0.ne']

/-- The surface with the rays is closed. -/
theorem isClosed_raySurface (hS : IsClosed S) : IsClosed (raySurface S) := by
  have h : Continuous fun x : EuclideanSpace ℝ (Fin 4) => max 1 ‖x‖ := by fun_prop
  exact hS.preimage ((h.inv₀ fun x => (one_pos.trans_le (le_max_left _ _)).ne').smul continuous_id)

/-- Polar coordinates of a tube. -/
theorem eq_of_smul_tube_eq (T : Knot.Tube L) {i : Fin m} {t r r' s s' : ℝ} {z z' : ℂ}
    (hr : 0 < r) (hr' : 0 < r') (hs : |s| < Real.pi) (hs' : |s'| < Real.pi)
    (h : r • (T i (t + s, z) : EuclideanSpace ℝ (Fin 4)) =
      r' • (T i (t + s', z') : EuclideanSpace ℝ (Fin 4))) :
    r = r' ∧ z = z' ∧ s = s' := by
  have h1 : r = r' := by
    have h2 := congrArg norm h
    rwa [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
      Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hr'.le] at h2
  rw [← h1] at h
  exact ⟨h1, eq_and_eq_of_tube_eq T hs hs' (Subtype.ext (smul_right_injective _ hr.ne' h))⟩

/-- **The surface with the rays is flat in `ℝ⁴`**. -/
theorem exists_planeChart_raySurface (hS : IsCappingSurface L C S) (T : Knot.Tube L)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ raySurface S) :
    ∃ c : PlaneChart (ℝ × ℝ) (EuclideanSpace ℝ (Fin 4)) (raySurface S), x ∈ c.source := by
  have hF : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, id x ∈ raySurface S ↔ x ∈ S :=
    fun x hx => mem_raySurface_iff (mem_closedBall_zero_iff.1 hx)
  rcases lt_or_ge ‖x‖ 1 with hx1 | hx1
  · exact exists_planeChart_of_norm_lt (𝓡 4) hS continuousOn_id (injOn_id _) hF
      ((mem_raySurface_iff hx1.le).1 hx) hx1
  -- the point lies on the ray of a point of the link
  have hx0 : 0 < ‖x‖ := one_pos.trans_le hx1
  have hnorm : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
  have hxr : ‖x‖ • ‖x‖⁻¹ • x = x := smul_inv_smul₀ hx0.ne' x
  have hxS : ‖x‖⁻¹ • x ∈ S := by
    rwa [← hxr, smul_mem_raySurface_iff hnorm hx1] at hx
  obtain ⟨i, hi, t, ht⟩ := mem_iUnion₂.1 (hS.inter_sphere.subset
    ⟨hxS, mem_sphere_zero_iff_norm.2 hnorm⟩)
  simp only at ht
  rw [← T.core] at ht
  have hmem : ∀ {r s : ℝ} {z : ℂ}, 1 ≤ r →
      (r • (T i (s, z) : EuclideanSpace ℝ (Fin 4)) ∈ raySurface S ↔ z = 0) := fun hr => by
    rw [smul_mem_raySurface_iff (norm_eq_of_mem_sphere _) hr, apply_mem_cappingSurface_iff hS T,
      and_iff_right hi]
  have hT : ∀ ρ : ℂ × ℝ × ℝ → ℝ, Continuous ρ → Continuous fun q : ℂ × ℝ × ℝ =>
      ρ q • (T i (t + q.2.1, q.1) : EuclideanSpace ℝ (Fin 4)) := fun ρ hρ =>
    hρ.smul (continuous_subtype_val.comp ((T.continuous i).comp (by fun_prop)))
  rcases hx1.eq_or_lt with hx1 | hx1
  · rw [← hxr, ← ht, ← hx1, one_smul]
    refine exists_planeChart_of_seam (𝓡 4) (g := id) hS T continuousOn_id (injOn_id _) hF hi t
      (u := fun q => (1 - q.2.2) • (T i (t + q.2.1, q.1) : EuclideanSpace ℝ (Fin 4))) rfl
      (hT _ (by fun_prop)).continuousOn ?_ ?_ ?_ ?_
    · rintro q ⟨⟨-, hq, -⟩, hq0⟩ q' ⟨⟨-, hq', -⟩, hq0'⟩ h
      obtain ⟨h1, h2, h3⟩ := eq_of_smul_tube_eq T (by linarith) (by linarith) hq hq' h
      exact Prod.ext h2 (Prod.ext h3 (by linarith))
    · rintro q ⟨-, hq0⟩
      exact hmem (by linarith)
    · rintro q - hq
      rw [hq, sub_zero, one_smul, id]
    · rintro q ⟨-, hq0⟩ y hy hqy
      rw [← id_eq y, ← hqy, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (by linarith)] at hy
      linarith
  · have hU : {q : ℂ × ℝ × ℝ | |q.2.1| < Real.pi ∧ 1 < ‖x‖ + q.2.2} ∈ 𝓝 0 := by
      refine IsOpen.mem_nhds (IsOpen.and ?_ ?_) (by simpa [Real.pi_pos] using hx1) <;>
        exact isOpen_lt (by fun_prop) (by fun_prop)
    obtain ⟨c, hc⟩ := exists_planeChart_of_injOn (𝓡 4) (F := raySurface S) hU
      (hT (fun q => ‖x‖ + q.2.2) (by fun_prop)).continuousOn
      (fun q hq q' hq' h => by
        obtain ⟨h1, h2, h3⟩ := eq_of_smul_tube_eq T (one_pos.trans hq.2) (one_pos.trans hq'.2)
          hq.1 hq'.1 h
        exact Prod.ext h2 (Prod.ext h3 (by linarith)))
      fun q hq => hmem hq.2.le
    refine ⟨c, ?_⟩
    simpa only [Prod.snd_zero, Prod.fst_zero, add_zero, ht, hxr] using hc

end Rays

section Handles

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {T : Knot.Tube L} {b : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W} {C : Finset (Fin m)} {S : Set (EuclideanSpace ℝ (Fin 4))}

/-- A point of a handle lies on the closed surface exactly when it lies on the core of a handle
attached along a component in `C`. -/
theorem handle_mem_closedSurface_iff (h : Lasagna.IsHandleMaps oW T b η)
    (hS : IsCappingSurface L C S) {i : Fin m} {p : ℂ × ℂ}
    (hp : p ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) :
    η i p ∈ closedSurface b η C S ↔ i ∈ C ∧ p.2 = 0 := by
  have hSb := hS.subset_closedBall
  constructor
  · rintro (⟨x, hx, hxp⟩ | hu)
    · obtain ⟨-, rfl⟩ := (h.ball_eq_handle_iff (mem_closedBall_zero_iff.1 (hSb hx)) hp).1 hxp
      exact (apply_mem_cappingSurface_iff hS T).1 hx
    · obtain ⟨k, hk, w, hw, hwp⟩ := mem_iUnion₂.1 hu
      obtain ⟨rfl, rfl⟩ := (h.handle_eq_handle_iff ⟨hw, by simp⟩ hp).1 hwp
      exact ⟨hk, rfl⟩
  · obtain ⟨p, q⟩ := p
    rintro ⟨hi, rfl : q = 0⟩
    exact Or.inr (mem_iUnion₂.2 ⟨i, hi, p, hp.1, rfl⟩)

/-- A point of the ball lies on the closed surface exactly when it lies on the capping surface. -/
theorem ball_mem_closedSurface_iff (h : Lasagna.IsHandleMaps oW T b η)
    (hS : IsCappingSurface L C S) {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ closedBall 0 1) :
    b x ∈ closedSurface b η C S ↔ x ∈ S := by
  have hSb := hS.subset_closedBall
  refine ⟨?_, fun hxS => Or.inl (mem_image_of_mem b hxS)⟩
  rintro (⟨y, hy, hyx⟩ | hu)
  · rwa [← h.injOn_ball (hSb hy) hx hyx]
  · obtain ⟨k, hk, w, hw, hwx⟩ := mem_iUnion₂.1 hu
    obtain ⟨-, rfl⟩ := (h.ball_eq_handle_iff (mem_closedBall_zero_iff.1 hx)
      ⟨hw, by simp⟩).1 hwx.symm
    exact (apply_mem_cappingSurface_iff hS T).2 ⟨hk, rfl⟩

/-- Flat charts at the points of the capping surface inside the ball. -/
theorem exists_planeChart_ball (h : Lasagna.IsHandleMaps oW T b η)
    (hS : IsCappingSurface L C S) {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ S) (hx1 : ‖x‖ < 1) :
    ∃ c : PlaneChart (ℝ × ℝ) W (closedSurface b η C S), b x ∈ c.source :=
  exists_planeChart_of_norm_lt (𝓡∂ 4) hS h.continuousOn_ball h.injOn_ball
    (fun _ => ball_mem_closedSurface_iff h hS) hx hx1

/-- Flat charts at the points of the cores inside the handles. -/
theorem exists_planeChart_core (h : Lasagna.IsHandleMaps oW T b η)
    (hS : IsCappingSurface L C S) {i : Fin m} (hi : i ∈ C) {w : ℂ} (hw : ‖w‖ < 1) :
    ∃ c : PlaneChart (ℝ × ℝ) W (closedSurface b η C S), η i (w, 0) ∈ c.source := by
  let v : ℂ × ℝ × ℝ → ℂ × ℂ := fun q => (w + (q.2.1 + q.2.2 * Complex.I), q.1)
  have hv : Continuous v := by fun_prop
  have hv0 : v 0 = (w, 0) := by simp [v]
  have hU : {q | v q ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1} ∈ 𝓝 (0 : ℂ × ℝ × ℝ) :=
    ((isOpen_ball.prod isOpen_ball).preimage hv).mem_nhds (by simpa [hv0] using hw)
  have hsub : ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 ⊆ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    prod_mono ball_subset_closedBall ball_subset_closedBall
  obtain ⟨c, hc⟩ := exists_planeChart_of_injOn (𝓡∂ 4) (F := closedSurface b η C S) hU
    (f := fun q => η i (v q))
    ((h.continuousOn_handle i).comp hv.continuousOn fun q hq => hsub hq)
    (fun q hq q' hq' hqq' => by
      obtain ⟨-, h1⟩ := (h.handle_eq_handle_iff (hsub hq) (hsub hq')).1 hqq'
      have h2 := add_left_cancel (congrArg Prod.fst h1)
      have h3 := congrArg Complex.re h2
      have h4 := congrArg Complex.im h2
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero,
        add_zero, mul_one, zero_add] at h3 h4
      exact Prod.ext (congrArg Prod.snd h1) (Prod.ext h3 h4))
    fun q hq => by
      rw [handle_mem_closedSurface_iff h hS (hsub hq)]
      exact and_iff_right hi
  exact ⟨c, by rwa [hv0] at hc⟩

/-- Flat charts at the points of the link. -/
theorem exists_planeChart_link (h : Lasagna.IsHandleMaps oW T b η)
    (hS : IsCappingSurface L C S) {i : Fin m} (hi : i ∈ C) (t : ℝ) :
    ∃ c : PlaneChart (ℝ × ℝ) W (closedSurface b η C S), b (T i (t, 0)) ∈ c.source := by
  let p : ℂ × ℝ × ℝ → ℂ × ℂ := fun q =>
    ((1 + q.2.2 : ℝ) * Complex.exp ((t + q.2.1 : ℝ) * Complex.I), q.1)
  let B : Set (ℂ × ℝ × ℝ) := {q | (‖q.1‖ < 1 ∧ |q.2.1| < Real.pi ∧ |q.2.2| < 1) ∧ q.2.2 ≤ 0}
  have hp : Continuous p := by fun_prop
  have hpnorm : ∀ q ∈ B, ‖(p q).1‖ = 1 + q.2.2 := fun q hq => by
    simp only [p]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [(abs_lt.1 hq.1.2.2).1])]
  have hpD : ∀ q ∈ B, p q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    fun q hq => ⟨by rw [mem_closedBall_zero_iff, hpnorm q hq]; linarith [hq.2],
      mem_closedBall_zero_iff.2 hq.1.1.le⟩
  have hp1 : ∀ q, (p q).1 = (1 + q.2.2 : ℝ) * (Circle.exp (t + q.2.1) : ℂ) := fun q => by
    rw [Circle.coe_exp]
  refine exists_planeChart_of_seam (𝓡∂ 4) (u := fun q => η i (p q)) (B := B) hS T
    h.continuousOn_ball h.injOn_ball (fun _ => ball_mem_closedSurface_iff h hS) hi t rfl
    ((h.continuousOn_handle i).comp hp.continuousOn hpD) ?_ ?_ ?_ ?_
  · intro q hq q' hq' hqq'
    obtain ⟨-, h3⟩ := (h.handle_eq_handle_iff (hpD q hq) (hpD q' hq')).1 hqq'
    have hr : q.2.2 = q'.2.2 := by
      have h4 := congrArg (fun z : ℂ × ℂ => ‖z.1‖) h3
      simp only [hpnorm q hq, hpnorm q' hq'] at h4
      linarith
    have hne : ((1 + q.2.2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith [(abs_lt.1 hq.1.2.2).1] : 0 < 1 + q.2.2).ne'
    have h4 := congrArg Prod.fst h3
    rw [hp1, hp1, ← hr] at h4
    have h5 : Circle.exp (t + q.2.1) = Circle.exp (t + q'.2.1) :=
      Circle.ext (mul_left_cancel₀ hne h4)
    obtain ⟨h7, h8⟩ := eq_and_eq_of_tube_eq T (i := i) (t := t) (z := q.1) (z' := q'.1)
      hq.1.2.1 hq'.1.2.1 (by
        rw [← T.apply_arg_exp i (t + q.2.1), h5, T.apply_arg_exp,
          show q.1 = q'.1 from congrArg Prod.snd h3])
    exact Prod.ext h7 (Prod.ext h8 hr)
  · intro q hq
    rw [handle_mem_closedSurface_iff h hS (hpD q hq)]
    exact and_iff_right hi
  · intro q hq hr
    refine ((h.ball_eq_handle_iff (norm_eq_of_mem_sphere (T i _)).le (hpD q hq)).2
      ⟨by rw [hpnorm q hq, hr, add_zero], ?_⟩).symm
    rw [hp1, hr, add_zero, Complex.ofReal_one, one_mul, T.apply_arg_exp]
  · intro q hq x hx hqx
    have h1 := ((h.ball_eq_handle_iff hx.le (hpD q hq)).1 hqx.symm).2
    exact hx.ne (h1 ▸ norm_eq_of_mem_sphere (T i _))

/-- **The closed surface is flat**: each of its points has an open neighbourhood in the 2-handlebody
with a homeomorphism onto `ℂ × ℝ²` that carries the surface onto `0 × ℝ²`. -/
theorem exists_planeChart (h : Lasagna.IsHandleMaps oW T b η) (hS : IsCappingSurface L C S) {x : W}
    (hx : x ∈ closedSurface b η C S) :
    ∃ c : PlaneChart (ℝ × ℝ) W (closedSurface b η C S), x ∈ c.source := by
  have hlink : ∀ i ∈ C, ∀ w : ℂ, ‖w‖ ≤ 1 →
      ∃ c : PlaneChart (ℝ × ℝ) W (closedSurface b η C S), η i (w, 0) ∈ c.source := by
    intro i hi w hw
    rcases hw.lt_or_eq with hw | hw
    · exact exists_planeChart_core h hS hi hw
    · rw [← (h.ball_eq_handle_iff (norm_eq_of_mem_sphere (T i (Complex.arg w, 0))).le
        ⟨mem_closedBall_zero_iff.2 hw.le, by simp⟩).2 ⟨hw, rfl⟩]
      exact exists_planeChart_link h hS hi _
  rcases hx with ⟨y, hy, rfl⟩ | hx
  · rcases (mem_closedBall_zero_iff.1 (hS.subset_closedBall hy)).lt_or_eq with hy1 | hy1
    · exact exists_planeChart_ball h hS hy hy1
    · obtain ⟨i, hi, t, ht⟩ := mem_iUnion₂.1
        (hS.inter_sphere.subset ⟨hy, mem_sphere_zero_iff_norm.2 hy1⟩)
      simp only at ht
      rw [← ht, ← T.core]
      exact exists_planeChart_link h hS hi t
  · obtain ⟨i, hi, w, hw, rfl⟩ := mem_iUnion₂.1 hx
    exact hlink i hi w (mem_closedBall_zero_iff.1 hw)

/-- The closed surface is compact. -/
theorem isCompact_closedSurface (h : Lasagna.IsHandleMaps oW T b η) (hS : IsCappingSurface L C S) :
    IsCompact (closedSurface b η C S) :=
  (hS.isCompact.image_of_continuousOn (h.continuousOn_ball.mono hS.subset_closedBall)).union
    (C.isCompact_biUnion fun i _ => (isCompact_closedBall 0 1).image_of_continuousOn
      ((h.continuousOn_handle i).comp (by fun_prop) fun w hw => ⟨hw, by simp⟩))

/-- The closed surface lies in the interior of the 2-handlebody. -/
theorem closedSurface_subset_interior (h : Lasagna.IsHandleMaps oW T b η)
    (hS : IsCappingSurface L C S) : closedSurface b η C S ⊆ (𝓡∂ 4).interior W := by
  intro x hx
  obtain ⟨c, hc⟩ := exists_planeChart h hS hx
  let e : (ℂ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Module.finrank_prod, Complex.finrank_real_complex])
  have hemb : IsOpenEmbedding fun q => (c.toHomeomorph.symm q : W) :=
    c.isOpen_source.isOpenEmbedding_subtypeVal.comp c.toHomeomorph.symm.isOpenEmbedding
  refine (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph (𝓡∂ 4) x).2
    ⟨(hemb.toOpenPartialHomeomorph _).symm.trans e.toHomeomorph.toOpenPartialHomeomorph, ?_⟩
  have hx' : x ∈ range fun q => (c.toHomeomorph.symm q : W) :=
    ⟨c.toHomeomorph ⟨x, hc⟩, congrArg Subtype.val (c.toHomeomorph.symm_apply_apply _)⟩
  simpa using hx'

end Handles

end FurtherNotions.SpinSurface

end
