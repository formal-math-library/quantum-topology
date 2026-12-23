/-
Maps of small spheres: the notions of the proofs and the official index of a vector field.
-/
import Canon.Lemmas.Links2.VectorField.Homotopic
import Canon.Lemmas.Links2.VectorField.IndexInvariance
import Canon.Lemmas.Port.Manifold.LocalDegree
import Canon.Lemmas.Topology.LocalDegreeDichotomy
import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree
import Canon.Published2.VectorField.Homotopic

/-!
# Maps of small spheres

The proofs study a map `f` of `ℝⁿ` to itself near a point `p` through the differences `f - f p` on
the small spheres around `p`: their homotopy class as maps to the complement of the origin, or their
direction. The differences form a vector field, and a map `c` of the unit sphere to the complement
of the origin is one on the unit sphere, which is continued along the rays from `p`.

## Main results

* `Published2.Links.LocalIndex.hasLocalClass_iff`, `port_hasLocalClass_iff`: the map `c` is the
  class of the small spheres of `f` at `p` exactly when on every small sphere the two vector fields
  are homotopic without zeros, in the official sense.
* `Published2.Links.LocalIndex.hasIndexAt_iff`: then the official index of `f - f p` at `p` is the
  one of the continuation of `c`.
* `Published2.Links.LocalIndex.isSphereDir_iff`: the direction map on one sphere.
-/

noncomputable section

open Metric Filter Set Topology
open Published2.VectorField
open scoped Manifold

namespace Published2.VectorField

variable {n : ℕ} {v u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {p : EuclideanSpace ℝ (Fin n)} {k : ℤ} {U : Set (EuclideanSpace ℝ (Fin n))}

/-- The homotopies of vector fields on a normed space are families of maps to this space. -/
theorem homotopicOn_modelSpace_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E}
    {v u : E → E} : HomotopicOn 𝓘(ℝ, E) A v u ↔ ∃ F : ℝ → E → E,
      ContinuousOn (fun z : ℝ × E => F z.1 z.2) (Icc 0 1 ×ˢ A) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, F t x ≠ 0) ∧ ∀ x ∈ A, F 0 x = v x ∧ F 1 x = u x :=
  exists_congr fun _ => and_congr_left fun _ =>
    Manifold.continuousOn_tangent_modelSpace_iff.trans (and_iff_right continuousOn_snd)

/-- The field `‖x - p‖ v / ‖v‖` is continuous at `p`, and where `v` is continuous without zeros. -/
theorem continuousOn_norm_smul_direction {X : Type*} [TopologicalSpace X] {A : Set X}
    {q : X → EuclideanSpace ℝ (Fin n)} {w : X → EuclideanSpace ℝ (Fin n)} (hq : Continuous q)
    (hw : ContinuousOn w (A ∩ {x | q x ≠ p})) (h0 : ∀ x ∈ A, q x ≠ p → w x ≠ 0) :
    ContinuousOn (fun x => ‖q x - p‖ • ‖w x‖⁻¹ • w x) A := by
  intro x hx
  by_cases hp : q x = p
  · have h1 : Tendsto (fun y => ‖q y - p‖) (𝓝[A] x) (𝓝 0) := by
      have h : Continuous fun y => ‖q y - p‖ := by fun_prop
      have h1 : Tendsto (fun y => ‖q y - p‖) (𝓝[A] x) (𝓝 ‖q x - p‖) := h.continuousWithinAt
      rwa [hp, sub_self, norm_zero] at h1
    rw [ContinuousWithinAt, hp, sub_self, norm_zero, zero_smul]
    refine squeeze_zero_norm (fun y => ?_) h1
    rw [norm_smul, norm_norm, norm_smul, norm_inv, norm_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) (inv_mul_le_one (a := ‖w y‖))
  · have hU : {y | q y ≠ p} ∈ 𝓝 x := (isOpen_ne.preimage hq).mem_nhds hp
    have h1 : ContinuousWithinAt w A x := (continuousWithinAt_inter hU).1 (hw x ⟨hx, hp⟩)
    exact (hq.sub continuous_const).norm.continuousWithinAt.smul
      ((h1.norm.inv₀ (norm_ne_zero_iff.2 (h0 x hx hp))).smul h1)

/-- Vector fields which are continuous near `p`, and homotopic without zeros on a neighbourhood of
`p` without `p`, have the same index at `p`. -/
theorem HomotopicOn.hasIndexAt (h : HomotopicOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (U \ {p}) v u)
    (hU : U ∈ 𝓝 p) (hv : ContinuousOn v U) (hu : ContinuousOn u U) (hk : HasIndexAt v p k) :
    HasIndexAt u p k := by
  obtain ⟨F, hF, hF0, hFvu⟩ := homotopicOn_modelSpace_iff.1 h
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hv0 : ∀ x ∈ U, x ≠ p → v x ≠ 0 := fun x hx hp => (hFvu x ⟨hx, hp⟩).1 ▸ hF0 0 h01 x ⟨hx, hp⟩
  have hu0 : ∀ x ∈ U, x ≠ p → u x ≠ 0 := fun x hx hp => (hFvu x ⟨hx, hp⟩).2 ▸ hF0 1 h11 x ⟨hx, hp⟩
  -- a field and the field of its directions, multiplied by the distance from `p`
  have key : ∀ w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContinuousOn w U →
      (∀ x ∈ U, x ≠ p → w x ≠ 0) → ∀ s : ℝ → ℝ, Continuous s →
      (∀ t ∈ Icc (0 : ℝ) 1, s t ∈ Icc 0 1) →
      ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin n) => (1 - s z.1) • w z.2 +
        s z.1 • ‖z.2 - p‖ • ‖w z.2‖⁻¹ • w z.2) (Icc 0 1 ×ˢ U) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U,
        (1 - s t) • w x + s t • ‖x - p‖ • ‖w x‖⁻¹ • w x = 0 → x = p := by
    intro w hw hw0 s hs hs01
    constructor
    · have h1 : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin n) => w z.2) (Icc 0 1 ×ˢ U) :=
        hw.comp continuousOn_snd fun z hz => hz.2
      have h2 : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
          ‖z.2 - p‖ • ‖w z.2‖⁻¹ • w z.2) (Icc 0 1 ×ˢ U) :=
        continuousOn_norm_smul_direction continuous_snd (h1.mono inter_subset_left)
          fun z hz => hw0 z.2 hz.2
      have h3 : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin n) => s z.1) (Icc 0 1 ×ˢ U) :=
        (hs.comp continuous_fst).continuousOn
      exact ((continuousOn_const.sub h3).smul h1).add (h3.smul h2)
    · intro t ht x hx h0
      by_contra hp
      rw [smul_smul, smul_smul, ← add_smul] at h0
      refine smul_ne_zero ?_ (hw0 x hx hp) h0
      have h1 : 0 < ‖x - p‖ * ‖w x‖⁻¹ :=
        mul_pos (norm_pos_iff.2 (sub_ne_zero.2 hp)) (inv_pos.2 (norm_pos_iff.2 (hw0 x hx hp)))
      rcases (hs01 t ht).1.eq_or_lt with h2 | h2
      · simp [← h2]
      · rw [mul_assoc]
        exact (add_pos_of_nonneg_of_pos (sub_nonneg.2 (hs01 t ht).2) (mul_pos h2 h1)).ne'
  have h1 : HasIndexAt (fun x => ‖x - p‖ • ‖v x‖⁻¹ • v x) p k := by
    obtain ⟨h1, h2⟩ := key v hv hv0 id continuous_id fun _ => id
    exact hk.of_homotopy hU h1 (fun x _ => by simp) (fun x _ => by simp) h2
  have h2 : HasIndexAt (fun x => ‖x - p‖ • ‖u x‖⁻¹ • u x) p k := by
    refine h1.of_homotopy hU (K := fun z => ‖z.2 - p‖ • ‖F z.1 z.2‖⁻¹ • F z.1 z.2) ?_
      (fun x hx => ?_) (fun x hx => ?_) fun t ht x hx h0 => ?_
    · exact continuousOn_norm_smul_direction continuous_snd
        (hF.mono fun z hz => ⟨hz.1.1, hz.1.2, hz.2⟩)
        fun z hz hp => hF0 z.1 hz.1 z.2 ⟨hz.2, hp⟩
    · rcases eq_or_ne x p with rfl | hp
      · simp
      · exact congrArg (fun y : EuclideanSpace ℝ (Fin n) => ‖x - p‖ • ‖y‖⁻¹ • y) (hFvu x ⟨hx, hp⟩).1
    · rcases eq_or_ne x p with rfl | hp
      · simp
      · exact congrArg (fun y : EuclideanSpace ℝ (Fin n) => ‖x - p‖ • ‖y‖⁻¹ • y) (hFvu x ⟨hx, hp⟩).2
    · by_contra hp
      have h3 := hF0 t ht x ⟨hx, hp⟩
      exact smul_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hp))
        (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 h3)) h3) h0
  obtain ⟨h3, h4⟩ := key u hu hu0 (fun t => 1 - t) (by fun_prop) fun t ht =>
    ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  exact h2.of_homotopy hU h3 (fun x _ => by simp) (fun x _ => by simp) h4

end Published2.VectorField

namespace Published2.Links.LocalIndex

section RayField

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Classical in
/-- The vector field which continues a map `c` of the unit sphere to the complement of the origin
along the rays from `p`: it has the value `r c u` at the point `p + r u`. -/
def rayField (p : E) (c : C(sphere (0 : E) 1, {v : E // v ≠ 0})) (x : E) : E :=
  if h : x - p = 0 then 0 else ‖x - p‖ • (c (LocalDegree.direction ⟨x - p, h⟩) : E)

variable {p : E} {c : C(sphere (0 : E) 1, {v : E // v ≠ 0})}

/-- The values on the rays. -/
theorem rayField_add_smul {r : ℝ} (hr : 0 ≤ r) (u : sphere (0 : E) 1) :
    rayField p c (p + r • (u : E)) = r • (c u : E) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [rayField]
  · have h0 : p + r • (u : E) - p ≠ 0 := by
      rw [add_sub_cancel_left]
      exact smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere u)
    rw [rayField, dif_neg h0, LocalDegree.coe_direction_eq hr (add_sub_cancel_left _ _),
      add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le]

/-- The continued field has no zeros other than `p`. -/
theorem rayField_ne_zero {x : E} (hx : x ≠ p) : rayField p c x ≠ 0 := by
  rw [rayField, dif_neg (sub_ne_zero.2 hx)]
  exact smul_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hx)) (c _).2

/-- The continued field is continuous. -/
theorem continuous_rayField [FiniteDimensional ℝ E] : Continuous (rayField p c) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_range (continuous_subtype_val.comp c.continuous)).isBounded.exists_norm_le
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x p with rfl | hp
  · have h1 : Tendsto (fun y => ‖y - x‖ * C) (𝓝 x) (𝓝 0) := by
      have h : Continuous fun y => ‖y - x‖ * C := by fun_prop
      have h1 : Tendsto (fun y => ‖y - x‖ * C) (𝓝 x) (𝓝 (‖x - x‖ * C)) := h.continuousAt
      rwa [sub_self, norm_zero, zero_mul] at h1
    rw [ContinuousAt, show rayField x c x = 0 from dif_pos (sub_self x)]
    refine squeeze_zero_norm (fun y => ?_) h1
    by_cases h : y - x = 0
    · simp [rayField, h]
    · rw [rayField, dif_neg h, norm_smul, norm_norm]
      exact mul_le_mul_of_nonneg_left (hC _ ⟨_, rfl⟩) (norm_nonneg _)
  · have hU : IsOpen {y : E | y - p ≠ 0} := isOpen_ne.preimage (continuous_id.sub continuous_const)
    refine ContinuousOn.continuousAt ?_ (hU.mem_nhds (sub_ne_zero.2 hp))
    rw [continuousOn_iff_continuous_domRestrict]
    have h : {y : E | y - p ≠ 0}.domRestrict (rayField p c) = fun y : {y : E | y - p ≠ 0} =>
        ‖(y : E) - p‖ • (c (LocalDegree.direction ⟨y - p, y.2⟩) : E) := funext fun y => dif_neg y.2
    rw [h]
    fun_prop

/-- On the sphere of radius `r` around `p` the vector field `f - f p` is homotopic without zeros to
the continuation of `c` exactly when it defines a map of the unit sphere that is homotopic to
`c`. -/
theorem homotopicOn_sphere_iff {f : E → E} {r : ℝ} (hr : 0 < r) :
    HomotopicOn 𝓘(ℝ, E) (sphere p r) (fun x => f x - f p) (rayField p c) ↔
      ∃ d : C(sphere (0 : E) 1, {v : E // v ≠ 0}),
        (∀ u : sphere (0 : E) 1, (d u : E) = f (p + r • (u : E)) - f p) ∧ d.Homotopic c := by
  have hmem : ∀ u : sphere (0 : E) 1, p + r • (u : E) ∈ sphere p r := fun u => by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg hr.le]
  rw [homotopicOn_modelSpace_iff]
  constructor
  · rintro ⟨F, hF, hF0, hF1⟩
    have hc : Continuous fun z : unitInterval × sphere (0 : E) 1 => F z.1 (p + r • (z.2 : E)) :=
      hF.comp_continuous (f := fun z : unitInterval × sphere (0 : E) 1 =>
        ((z.1 : ℝ), p + r • (z.2 : E))) (by fun_prop) fun z => ⟨z.1.2, hmem z.2⟩
    have hs : ∀ t : unitInterval, (1 - (t : ℝ)) + t * r⁻¹ ≠ 0 := fun t => by
      rcases t.2.1.eq_or_lt with h | h
      · simp [← h]
      · exact (add_pos_of_nonneg_of_pos (sub_nonneg.2 t.2.2) (mul_pos h (inv_pos.2 hr))).ne'
    have h0 : ∀ u : sphere (0 : E) 1, F 0 (p + r • (u : E)) = f (p + r • (u : E)) - f p :=
      fun u => (hF1 _ (hmem u)).1
    refine ⟨⟨fun u => ⟨F 0 (p + r • (u : E)), hF0 0 ⟨le_rfl, zero_le_one⟩ _ (hmem u)⟩,
      Continuous.subtype_mk (hc.comp (f := fun u => (0, u)) (by fun_prop)) _⟩, h0,
      ⟨⟨⟨fun z => ⟨((1 - (z.1 : ℝ)) + z.1 * r⁻¹) • F z.1 (p + r • (z.2 : E)),
        smul_ne_zero (hs z.1) (hF0 z.1 z.1.2 _ (hmem z.2))⟩, Continuous.subtype_mk
          (Continuous.smul (by fun_prop) hc) _⟩, fun u => Subtype.ext ?_, fun u => Subtype.ext ?_⟩⟩⟩
    · simp
    · change ((1 - (1 : ℝ)) + 1 * r⁻¹) • F 1 (p + r • (u : E)) = c u
      rw [(hF1 _ (hmem u)).2, rayField_add_smul hr.le, sub_self, zero_add, one_mul, smul_smul,
        inv_mul_cancel₀ hr.ne', one_smul]
  · rintro ⟨d, hd, ⟨H⟩⟩
    classical
    have hs : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) + t * r ≠ 0 := fun t ht => by
      rcases ht.1.eq_or_lt with h | h
      · simp [← h]
      · exact (add_pos_of_nonneg_of_pos (sub_nonneg.2 ht.2) (mul_pos h hr)).ne'
    have hx : ∀ x ∈ sphere p r, x - p ≠ 0 := fun x hx h => by
      rw [mem_sphere_iff_norm, h, norm_zero] at hx
      exact hr.ne hx
    have hdir : ∀ x (h : x ∈ sphere p r),
        x = p + r • (LocalDegree.direction ⟨x - p, hx x h⟩ : E) := fun x h => by
      rw [LocalDegree.coe_direction, (mem_sphere_iff_norm.1 h : ‖x - p‖ = r), smul_smul,
        mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
    let F : ℝ → E → E := fun t x => if h : x - p = 0 then 0 else ((1 - t) + t * r) •
      (H (projIcc 0 1 zero_le_one t, LocalDegree.direction ⟨x - p, h⟩) : E)
    have hF : ∀ t x (h : x ∈ sphere p r), F t x = ((1 - t) + t * r) •
        (H (projIcc 0 1 zero_le_one t, LocalDegree.direction ⟨x - p, hx x h⟩) : E) :=
      fun t x h => dif_neg (hx x h)
    refine ⟨F, ?_, fun t ht x h => ?_, fun x h => ⟨?_, ?_⟩⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have h : (Icc (0 : ℝ) 1 ×ˢ sphere p r).domRestrict (fun z : ℝ × E => F z.1 z.2) =
          fun z : (Icc (0 : ℝ) 1 ×ˢ sphere p r : Set (ℝ × E)) => ((1 - z.1.1) + z.1.1 * r) •
            (H (projIcc 0 1 zero_le_one z.1.1,
              LocalDegree.direction ⟨z.1.2 - p, hx _ z.2.2⟩) : E) := funext fun z => hF _ _ z.2.2
      rw [h]
      refine Continuous.smul (by fun_prop) (continuous_subtype_val.comp (H.continuous.comp ?_))
      exact (continuous_projIcc.comp (by fun_prop)).prodMk (LocalDegree.direction.continuous.comp
        (Continuous.subtype_mk (by fun_prop) _))
    · rw [hF t x h]
      exact smul_ne_zero (hs t ht) (H _).2
    · rw [hF 0 x h, projIcc_left]
      conv_rhs => rw [hdir x h]
      rw [← hd]
      simp
    · rw [hF 1 x h, projIcc_right]
      conv_rhs => rw [hdir x h]
      rw [rayField_add_smul hr.le]
      simp

/-- A continuous map of the unit sphere is the direction of `f` on the sphere of radius `r` around
`p` exactly when `f - f p` has no zeros there and lies on the rays through its values. -/
theorem isSphereDir_iff {f : E → E} {r : ℝ} {φ : C(sphere (0 : E) 1, sphere (0 : E) 1)} :
    LocalDegree.IsSphereDir f p r φ ↔ ∀ u : sphere (0 : E) 1,
      f (p + r • (u : E)) - f p ≠ 0 ∧ SameRay ℝ (φ u : E) (f (p + r • (u : E)) - f p) := by
  refine forall_congr' fun u => ?_
  have hφ : ‖(φ u : E)‖ = 1 := norm_eq_of_mem_sphere _
  constructor
  · intro h
    have h0 : f (p + r • (u : E)) - f p ≠ 0 := fun h0 => by
      rw [h0, smul_zero] at h
      exact ne_zero_of_mem_unit_sphere _ h
    refine ⟨h0, ?_⟩
    rw [h]
    exact SameRay.sameRay_pos_smul_left _ (inv_pos.2 (norm_pos_iff.2 h0))
  · rintro ⟨h0, h⟩
    have h1 := sameRay_iff_norm_smul_eq.1 h
    rw [hφ, one_smul] at h1
    exact (eq_inv_smul_iff₀ (norm_ne_zero_iff.2 h0)).2 h1.symm

end RayField

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {p : EuclideanSpace ℝ (Fin n)}
  {c : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0})}

/-- A map `c` of the unit sphere to the complement of the origin is the class of the small spheres
of `f` at `p` exactly when on all small spheres around `p` the vector field `f - f p` is homotopic,
without zeros, to the continuation of `c` along the rays from `p`. -/
theorem port_hasLocalClass_iff : Port.HasLocalClass f p c ↔
    ∀ᶠ r : ℝ in 𝓝[>] 0, HomotopicOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (sphere p r)
      (fun x => f x - f p) (rayField p c) :=
  eventually_congr (eventually_mem_nhdsWithin.mono fun _ hr => (homotopicOn_sphere_iff hr).symm)

/-- The same for the second copy of the notion. -/
theorem hasLocalClass_iff : Canon.HasLocalClass f p c ↔
    ∀ᶠ r : ℝ in 𝓝[>] 0, HomotopicOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (sphere p r)
      (fun x => f x - f p) (rayField p c) :=
  port_hasLocalClass_iff

/-- The point at the distance `s` from `p` on the ray of a point depends continuously on both. -/
theorem continuousOn_add_div_smul {s : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hs : Continuous s)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin n) => p + (s z / ‖z.2 - p‖) • (z.2 - p))
      (Icc 0 1 ×ˢ (A \ {p})) := by
  have h1 : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin n) => z.2 - p := by fun_prop
  exact continuousOn_const.add ((hs.continuousOn.div h1.norm.continuousOn fun z hz =>
    norm_ne_zero_iff.2 (sub_ne_zero.2 hz.2.2)).smul h1.continuousOn)

/-- The distance of this point from `p`. -/
theorem norm_div_smul {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ p) {s : ℝ} (hs : 0 ≤ s) :
    ‖p + (s / ‖x - p‖) • (x - p) - p‖ = s := by
  have h := norm_pos_iff.2 (sub_ne_zero.2 hx)
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hs h.le),
    div_mul_cancel₀ _ h.ne']

/-- A vector field without zeros on a ball around `p` without `p` is homotopic to the field that has
on each ray from `p` its value on the sphere of radius `r`. -/
theorem homotopicOn_ray {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {r ε : ℝ}
    (hv : ContinuousOn v (ball p ε)) (h0 : ∀ x ∈ ball p ε, x ≠ p → v x ≠ 0) (hr : 0 < r)
    (hrε : r < ε) : HomotopicOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ball p ε \ {p}) v
      fun x => v (p + (r / ‖x - p‖) • (x - p)) := by
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ ball p ε \ {p},
      0 < (1 - t) * ‖x - p‖ + t * r ∧ (1 - t) * ‖x - p‖ + t * r < ε := by
    intro t ht x hx
    have h1 := norm_pos_iff.2 (sub_ne_zero.2 hx.2)
    have h2 := mem_ball_iff_norm.1 hx.1
    rcases ht.1.eq_or_lt with rfl | h
    · simpa only [sub_zero, one_mul, zero_mul, add_zero] using ⟨h1, h2⟩
    · constructor <;> nlinarith [ht.2, mul_nonneg (sub_nonneg.2 ht.2) h1.le]
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ ball p ε \ {p},
      p + (((1 - t) * ‖x - p‖ + t * r) / ‖x - p‖) • (x - p) ∈ ball p ε \ {p} := by
    intro t ht x hx
    have h1 := norm_div_smul hx.2 (hs t ht x hx).1.le
    refine ⟨mem_ball_iff_norm.2 (h1.trans_lt (hs t ht x hx).2), fun h => ?_⟩
    rw [mem_singleton_iff.1 h, sub_self, norm_zero] at h1
    exact (hs t ht x hx).1.ne h1
  refine homotopicOn_modelSpace_iff.2 ⟨fun t x =>
    v (p + (((1 - t) * ‖x - p‖ + t * r) / ‖x - p‖) • (x - p)), ?_,
    fun t ht x hx => h0 _ (hm t ht x hx).1 (hm t ht x hx).2, fun x hx => ?_⟩
  · exact hv.comp (continuousOn_add_div_smul (by fun_prop) _) fun z hz => (hm z.1 hz.1 z.2 hz.2).1
  · have h := norm_ne_zero_iff.2 (sub_ne_zero.2 hx.2)
    simp [h]

/-- Vector fields without zeros on a ball around `p` without `p` are homotopic there if they are on
one sphere around `p`. -/
theorem homotopicOn_of_sphere {v u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {r ε : ℝ}
    (h : HomotopicOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (sphere p r) v u)
    (hv : ContinuousOn v (ball p ε)) (hv0 : ∀ x ∈ ball p ε, x ≠ p → v x ≠ 0)
    (hu : ContinuousOn u (ball p ε)) (hu0 : ∀ x ∈ ball p ε, x ≠ p → u x ≠ 0) (hr : 0 < r)
    (hrε : r < ε) : HomotopicOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ball p ε \ {p}) v u := by
  obtain ⟨F, hF, hF0, hF1⟩ := homotopicOn_modelSpace_iff.1 h
  have hm : ∀ x ∈ ball p ε \ {p}, p + (r / ‖x - p‖) • (x - p) ∈ sphere p r := fun x hx =>
    mem_sphere_iff_norm.2 (norm_div_smul hx.2 hr.le)
  have h1 : HomotopicOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ball p ε \ {p})
      (fun x => v (p + (r / ‖x - p‖) • (x - p))) fun x => u (p + (r / ‖x - p‖) • (x - p)) :=
    homotopicOn_modelSpace_iff.2 ⟨fun t x => F t (p + (r / ‖x - p‖) • (x - p)),
      hF.comp (continuousOn_fst.prodMk (continuousOn_add_div_smul continuous_const _))
        fun z hz => ⟨hz.1, hm _ hz.2⟩,
      fun t ht x hx => hF0 t ht _ (hm x hx), fun x hx => hF1 _ (hm x hx)⟩
  exact exists_homotopy_trans (exists_homotopy_trans (homotopicOn_ray hv hv0 hr hrε) h1)
    (exists_homotopy_symm (homotopicOn_ray hu hu0 hr hrε))

/-- Let `f` be continuous near `p`, with the value `f p` only at `p`, and let `c` be the class of
its small spheres at `p`.  Then the index of `f - f p` at `p`, the local degree of `f`, is the index
of the continuation of `c`. -/
theorem hasIndexAt_iff (h : Canon.HasLocalClass f p c) (hf : ∀ᶠ x in 𝓝 p, ContinuousAt f x)
    (h0 : ∀ᶠ x in 𝓝[≠] p, f x ≠ f p) (k : ℤ) :
    HasIndexAt (fun x => f x - f p) p k ↔ HasIndexAt (rayField p c) p k := by
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hf.and (eventually_nhdsWithin_iff.1 h0))
  obtain ⟨r, hr, hr0, hrε⟩ := ((hasLocalClass_iff.1 h).and (Ioo_mem_nhdsGT hε)).exists
  have hfc : ContinuousOn (fun x => f x - f p) (ball p ε) := fun x hx =>
    ((hb x hx).1.sub continuousAt_const).continuousWithinAt
  have key : ∀ m, HasIndexAt (fun x => f x - f p) p m → HasIndexAt (rayField p c) p m := fun m =>
    (homotopicOn_of_sphere hr hfc (fun x hx hp => sub_ne_zero.2 ((hb x hx).2 hp))
      continuous_rayField.continuousOn (fun x _ hx => rayField_ne_zero hx) hr0 hrε).hasIndexAt
        (ball_mem_nhds p hε) hfc continuous_rayField.continuousOn
  obtain ⟨m, hm⟩ := exists_hasIndexAt (v := fun x => f x - f p) (p := p)
    (hf.mono fun x hx => hx.sub continuousAt_const) (h0.mono fun x hx => sub_ne_zero.2 hx)
  exact ⟨key k, fun hk => (key m hm).unique hk ▸ hm⟩

end Published2.Links.LocalIndex
