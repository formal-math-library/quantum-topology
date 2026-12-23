/-
Surfaces made by turning planar curves around the components of a tubed link.
-/
import Canon.Lemmas.Knot.Cobordism.Charts
import Canon.Knot.Tube
import Canon.Lemmas.Knot.ProductCurve
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Rotated planar curves

A finite family of disjoint regular proper curves in the strip `(s, τ)`, each turned around a
component of a link framed by a tube, sweeps out an oriented surface in space times time.  It is
covered by positive charts, and its part in a bounded slab of times is compact.  So it is a link
cobordism as soon as its two ends are cylinders.
-/

open scoped Manifold ContDiff Topology
open Filter Set

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A tube in space is smooth in the sense of calculus. -/
theorem contDiff_tube (T : Knot.Tube L) (i : Fin n) : ContDiff ℝ ∞ (T i) := by
  have h := T.contMDiff i
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiff

/-- The derivative of a tube in space is injective. -/
theorem fderiv_tube_injective (T : Knot.Tube L) (i : Fin n) (p : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (T i) p) := by
  have h := T.mfderiv_injective i p
  rw [Knot.Tube.mfderiv_eq_fderiv_of_euclidean] at h
  exact h

/-- A family of planar curves above the components of a tubed link: for each member a component,
a direction, and a curve `u ↦ (place, time)`. -/
structure RotatedCurves (T : Knot.Tube L) (X : Type) where
  /-- The component of a member. -/
  comp : X → Fin n
  /-- The direction of turning. -/
  dir : X → ℝ
  /-- The place of a point of a curve in the disc. -/
  place : X → ℝ → ℝ
  /-- The time of a point of a curve. -/
  time : X → ℝ → ℝ
  /-- Directions are signs. -/
  dir_sq : ∀ x, dir x * dir x = 1
  /-- The places are smooth. -/
  contDiff_place : ∀ x, ContDiff ℝ ∞ (place x)
  /-- The times are smooth. -/
  contDiff_time : ∀ x, ContDiff ℝ ∞ (time x)
  /-- The curves are regular. -/
  regular : ∀ x u, deriv (place x) u ≠ 0 ∨ deriv (time x) u ≠ 0
  /-- The curves of one component are embedded and disjoint. -/
  injective : ∀ x y u v, comp x = comp y → place x u = place y v → time x u = time y v →
    x = y ∧ u = v
  /-- The curves leave every bounded interval of times. -/
  proper : ∀ x, Tendsto (fun u => |time x u|) (cocompact ℝ) atTop

namespace RotatedCurves

variable {T : Knot.Tube L} {X : Type} (C : RotatedCurves T X)

/-- The map of the turning of one curve. -/
def map (x : X) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  (T (C.comp x) (C.dir x * q.1, (C.place x q.2 : ℂ)), C.time x q.2)

/-- The surface swept out by the family. -/
def carrier : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := {p | ∃ x q, C.map x q = p}

/-- The turning of a curve is smooth. -/
theorem contDiff_map (x : X) : ContDiff ℝ ∞ (C.map x) :=
  ((contDiff_tube T (C.comp x)).comp ((contDiff_const.mul contDiff_fst).prodMk
    (Complex.ofRealCLM.contDiff.comp ((C.contDiff_place x).comp contDiff_snd)))).prodMk
    ((C.contDiff_time x).comp contDiff_snd)

/-- A direction is `1` or `-1`. -/
theorem dir_eq (x : X) : C.dir x = 1 ∨ C.dir x = -1 := mul_self_eq_one_iff.1 (C.dir_sq x)

/-- The turning has period `2π` in the angle. -/
theorem map_add_period (x : X) (q : ℝ × ℝ) : C.map x (q.1 + 2 * Real.pi, q.2) = C.map x q := by
  have h : Function.Periodic (fun t : ℝ => T (C.comp x) (t, (C.place x q.2 : ℂ))) (2 * Real.pi) :=
    fun t => T.periodic _ t _
  rcases C.dir_eq x with e | e <;> simp only [map, e, Prod.mk.injEq, and_true]
  · simpa using h q.1
  · simpa [sub_eq_add_neg, add_comm] using h.sub_eq (-q.1)

/-- Two turned points agree only as points of one curve whose angles differ by whole turns. -/
theorem map_eq_map {x y : X} {q r : ℝ × ℝ} (h : C.map x q = C.map y r) :
    x = y ∧ q.2 = r.2 ∧ ∃ z : ℤ, q.1 - r.1 = z * (2 * Real.pi) := by
  obtain ⟨hc, hw, z, hz⟩ := T.injective (congrArg Prod.fst h)
  obtain ⟨rfl, hu⟩ := C.injective x y q.2 r.2 hc (Complex.ofReal_injective hw)
    (congrArg Prod.snd h)
  refine ⟨rfl, hu, ?_⟩
  rcases C.dir_eq x with e | e <;> rw [e] at hz
  · exact ⟨z, by linarith⟩
  · exact ⟨-z, by push_cast; linarith⟩

/-- The domain of the family: for each member a circle and a line. -/
abbrev Dom (X : Type) : Type := Σ _ : X, AddCircle (2 * Real.pi) × ℝ

/-- The angle and the parameter as a point of the domain. -/
def domMk (x : X) (q : ℝ × ℝ) : Dom X := ⟨x, ((q.1 : AddCircle (2 * Real.pi)), q.2)⟩

/-- Every point of the domain comes from an angle and a parameter. -/
theorem exists_domMk (p : Dom X) : ∃ x q, domMk x q = p := by
  obtain ⟨x, a, u⟩ := p
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective a
  exact ⟨x, (t, u), rfl⟩

/-- The map of the family on its domain. -/
def lift (p : Dom X) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  Function.Periodic.lift (f := fun t => C.map p.1 (t, p.2.2))
    (fun t => C.map_add_period p.1 (t, p.2.2)) p.2.1

/-- The map on the domain at an angle and a parameter. -/
@[simp] theorem lift_domMk (x : X) (q : ℝ × ℝ) : C.lift (domMk x q) = C.map x q := rfl

/-- The surface is the range of the map on the domain. -/
theorem carrier_eq : C.carrier = range C.lift := by
  ext p
  constructor
  · rintro ⟨x, q, rfl⟩; exact ⟨domMk x q, rfl⟩
  · rintro ⟨d, rfl⟩
    obtain ⟨x, q, rfl⟩ := exists_domMk d
    exact ⟨x, q, rfl⟩

/-- The angle and parameter map to the domain is open. -/
theorem isOpenQuotientMap_angle :
    IsOpenQuotientMap (Prod.map ((↑) : ℝ → AddCircle (2 * Real.pi)) (id : ℝ → ℝ)) :=
  QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id

/-- The map on the domain is continuous. -/
theorem continuous_lift : Continuous C.lift := by
  refine continuous_sigma fun x => ?_
  rw [← isOpenQuotientMap_angle.continuous_comp_iff]
  exact (C.contDiff_map x).continuous

/-- The map on the domain is injective. -/
theorem injective_lift : Function.Injective C.lift := by
  intro a b h
  obtain ⟨x, q, rfl⟩ := exists_domMk a
  obtain ⟨y, r, rfl⟩ := exists_domMk b
  obtain ⟨rfl, hu, z, hz⟩ := C.map_eq_map (by simpa using h)
  refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ hu))
  refine (QuotientAddGroup.eq).2 ?_
  exact AddSubgroup.mem_zmultiples_iff.2 ⟨-z, by push_cast [zsmul_eq_mul]; linarith⟩

variable [Finite X]

/-- The parameters of bounded time form a bounded set. -/
theorem exists_bound (M : ℝ) : ∃ R : ℝ, ∀ x u, |C.time x u| ≤ M → |u| ≤ R := by
  cases nonempty_fintype X
  have h : ∀ x, ∃ R : ℝ, ∀ u, |C.time x u| ≤ M → |u| ≤ R := by
    intro x
    have := (C.proper x).eventually (eventually_gt_atTop M)
    rw [Filter.Eventually, mem_cocompact] at this
    obtain ⟨K, hK, hsub⟩ := this
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨R, fun u hu => ?_⟩
    by_contra hne
    have : u ∈ Kᶜ := fun huK => hne (by simpa using hR huK)
    exact absurd hu (not_le.2 (hsub this))
  choose R hR using h
  refine ⟨∑ x, |R x|, fun x u hu => (hR x u hu).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun x => |R x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)

/-- The map on the domain is closed, since the times of the curves go to infinity. -/
theorem isProperMap_lift : IsProperMap C.lift := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨C.continuous_lift, fun K hK => ?_⟩
  obtain ⟨M, hM⟩ := (hK.image continuous_snd).isBounded.subset_closedBall 0
  obtain ⟨R, hR⟩ := C.exists_bound M
  have hc : IsCompact (⋃ x : X, Sigma.mk x ''
      ((univ : Set (AddCircle (2 * Real.pi))) ×ˢ Icc (-R) R)) := by
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    exact isCompact_iUnion fun x => (isCompact_univ.prod isCompact_Icc).image continuous_sigmaMk
  refine hc.of_isClosed_subset (hK.isClosed.preimage C.continuous_lift) ?_
  intro d hd
  obtain ⟨x, q, rfl⟩ := exists_domMk d
  refine mem_iUnion.2 ⟨x, _, ⟨mem_univ _, abs_le.1 (hR x q.2 ?_)⟩, rfl⟩
  simpa [map] using hM ⟨C.map x q, by simpa using hd, rfl⟩

/-- The part of the surface in a bounded slab of times is compact. -/
theorem isCompact_carrier_inter :
    IsCompact (C.carrier ∩ {p : EuclideanSpace ℝ (Fin 3) × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1}) := by
  obtain ⟨R, hR⟩ := C.exists_bound 1
  have hc : IsCompact (⋃ x : X, C.map x '' (Icc (-(2 * Real.pi)) (2 * Real.pi) ×ˢ Icc (-R) R)) :=
    isCompact_iUnion fun x => (isCompact_Icc.prod isCompact_Icc).image (C.contDiff_map x).continuous
  refine hc.of_isClosed_subset ?_ ?_
  · rw [C.carrier_eq]
    exact C.isProperMap_lift.isClosedMap.isClosed_range.inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  · rintro _ ⟨⟨x, q, rfl⟩, h0, h1⟩
    have hp : Function.Periodic (fun t => C.map x (t, q.2)) (2 * Real.pi) :=
      fun t => C.map_add_period x (t, q.2)
    obtain ⟨t, ht, hteq⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos q.1
    refine mem_iUnion.2 ⟨x, (t, q.2), ⟨⟨?_, ht.2.le⟩, abs_le.1 (hR x q.2 ?_)⟩, hteq.symm⟩
    · exact neg_le_iff_add_nonneg.2 (add_nonneg ht.1 Real.two_pi_pos.le)
    · simp only [map] at h0 h1
      exact abs_le.2 ⟨le_trans (by norm_num) h0, h1⟩

omit [Finite X] in
/-- A strip of angles narrower than a turn maps injectively. -/
theorem injOn_map (x : X) (t₀ : ℝ) :
    InjOn (C.map x) (Ioo (t₀ - Real.pi) (t₀ + Real.pi) ×ˢ univ) := by
  rintro q ⟨hq, -⟩ r ⟨hr, -⟩ h
  obtain ⟨-, hu, z, hz⟩ := C.map_eq_map h
  have h1 : |(z : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
    rw [one_mul]
    have : |q.1 - r.1| < 2 * Real.pi := abs_lt.2 ⟨by linarith [hq.1, hr.2], by linarith [hq.2, hr.1]⟩
    rwa [hz, abs_mul, abs_of_pos Real.two_pi_pos] at this
  have h2 : |z| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
  rw [Int.abs_lt_one_iff.1 h2] at hz
  exact Prod.ext (by simpa [sub_eq_zero] using hz) hu

/-- Open sets of angles and parameters map onto relatively open parts of the surface. -/
theorem exists_isOpen_image (x : X) {V : Set (ℝ × ℝ)} (hV : IsOpen V) :
    ∃ U, IsOpen U ∧ C.map x '' V = C.carrier ∩ U := by
  have hop : IsOpen (domMk x '' V : Set (Dom X)) := by
    have : domMk x '' V =
        Sigma.mk x '' (Prod.map ((↑) : ℝ → AddCircle (2 * Real.pi)) (id : ℝ → ℝ) '' V) := by
      rw [image_image]; rfl
    rw [this]
    exact isOpenMap_sigmaMk _ (isOpenQuotientMap_angle.isOpenMap _ hV)
  have he : Topology.IsClosedEmbedding C.lift :=
    .of_continuous_injective_isClosedMap C.continuous_lift C.injective_lift
      C.isProperMap_lift.isClosedMap
  obtain ⟨U, hU, hUV⟩ := he.isInducing.isOpen_iff.1 hop
  refine ⟨U, hU, ?_⟩
  rw [C.carrier_eq]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨domMk x q, rfl⟩, by
      have : domMk x q ∈ C.lift ⁻¹' U := hUV.symm ▸ mem_image_of_mem _ hq
      simpa using this⟩
  · rintro ⟨⟨d, rfl⟩, hd⟩
    obtain ⟨q, hq, rfl⟩ : d ∈ domMk x '' V := hUV ▸ hd
    exact ⟨q, hq, rfl⟩

/-- The velocity in the angle. -/
def angleVel (x : X) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (T (C.comp x)) (C.dir x * q.1, (C.place x q.2 : ℂ)) (C.dir x, 0)

/-- The velocity in space along a curve. -/
def placeVel (x : X) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (T (C.comp x)) (C.dir x * q.1, (C.place x q.2 : ℂ))
    (0, ((deriv (C.place x) q.2 : ℝ) : ℂ))

omit [Finite X] in
/-- The differential of the turning. -/
theorem fderiv_map (x : X) (q : ℝ × ℝ) :
    fderiv ℝ (C.map x) q (1, 0) = (C.angleVel x q, 0) ∧
      fderiv ℝ (C.map x) q (0, 1) = (C.placeVel x q, deriv (C.time x) q.2) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => (C.dir x * p.1, (C.place x p.2 : ℂ)))
      ((C.dir x • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (Complex.ofRealCLM.comp
        (((ContinuousLinearMap.toSpanSingleton ℝ (deriv (C.place x) q.2))).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)))) q :=
    ((hasFDerivAt_fst.const_mul (C.dir x)).prodMk (Complex.ofRealCLM.hasFDerivAt.comp q
      ((((C.contDiff_place x).differentiable (by simp)) q.2).hasDerivAt.hasFDerivAt.comp q
        hasFDerivAt_snd)))
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => C.time x p.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (C.time x) q.2)).comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    (((C.contDiff_time x).differentiable (by simp)) q.2).hasDerivAt.hasFDerivAt.comp q
      hasFDerivAt_snd
  have h : HasFDerivAt (C.map x) _ q :=
    ((((contDiff_tube T (C.comp x)).differentiable (by simp)) _).hasFDerivAt.comp q h1).prodMk h2
  rw [h.fderiv]
  exact ⟨by simp [angleVel], by simp [placeVel]⟩

omit [Finite X] in
/-- The turning is an immersion: the two velocities are independent. -/
theorem velocities_independent (x : X) (q : ℝ × ℝ) (a b : ℝ)
    (h : a • fderiv ℝ (C.map x) q (1, 0) + b • fderiv ℝ (C.map x) q (0, 1) = 0) :
    a = 0 ∧ b = 0 := by
  obtain ⟨e1, e2⟩ := C.fderiv_map x q
  rw [e1, e2] at h
  have hs : b * deriv (C.time x) q.2 = 0 := by simpa using congrArg Prod.snd h
  have hf : a • C.angleVel x q + b • C.placeVel x q = 0 := by simpa using congrArg Prod.fst h
  rw [angleVel, placeVel, ← map_smul, ← map_smul, ← map_add] at hf
  have h0 : a • ((C.dir x, 0) : ℝ × ℂ) + b • ((0, ((deriv (C.place x) q.2 : ℝ) : ℂ)) : ℝ × ℂ) = 0 :=
    fderiv_tube_injective T _ _ (hf.trans (map_zero _).symm)
  have ha : a * C.dir x = 0 := by simpa using congrArg Prod.fst h0
  have hb : b * deriv (C.place x) q.2 = 0 := by
    have h' := congrArg (fun p : ℝ × ℂ => p.2.re) h0
    simpa using h'
  have hd : C.dir x ≠ 0 := by
    intro h; simpa [h] using C.dir_sq x
  refine ⟨(mul_eq_zero.1 ha).resolve_right hd, ?_⟩
  rcases C.regular x q.2 with hr | hr
  · exact (mul_eq_zero.1 hb).resolve_right hr
  · exact (mul_eq_zero.1 hs).resolve_right hr

/-- The form `v ↦ ⟪a, v.1⟫ + b * v.2` of a pair. -/
def pairForm (a : EuclideanSpace ℝ (Fin 3)) (b : ℝ) :
    (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ :=
  (innerSL ℝ a).coprod (b • ContinuousLinearMap.id ℝ ℝ)

/-- The forms that orient the turning at an angle and a parameter; both are negated where time
runs backwards, so that over a vertical piece they are the forms of a collar. -/
def formsAt (x : X) (q : ℝ × ℝ) : ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) ×
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) :=
  if deriv (C.time x) q.2 < 0 then
    (pairForm (-C.angleVel x q) 0, pairForm (-C.placeVel x q) (-deriv (C.time x) q.2))
  else (pairForm (C.angleVel x q) 0, pairForm (C.placeVel x q) (deriv (C.time x) q.2))

open Classical in
/-- The coframe of the surface, at each point that of some angle and parameter over it. -/
def coframe (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) :=
  if h : ∃ d : X × (ℝ × ℝ), C.map d.1 d.2 = p then C.formsAt h.choose.1 h.choose.2 else (0, 0)

omit [Finite X] in
/-- The coframe over an angle and a parameter is that of this angle and parameter. -/
theorem coframe_map (x : X) (q : ℝ × ℝ) : C.coframe (C.map x q) = C.formsAt x q := by
  have h : ∃ d : X × (ℝ × ℝ), C.map d.1 d.2 = C.map x q := ⟨(x, q), rfl⟩
  simp only [coframe, dif_pos h]
  obtain ⟨hx, hu, z, hz⟩ := C.map_eq_map h.choose_spec
  generalize h.choose = d at hx hu hz ⊢
  obtain ⟨y, r⟩ := d
  dsimp only at hx hu hz ⊢
  subst hx
  have hper : ∀ w, fderiv ℝ (T (C.comp y)) (C.dir y * r.1, w) =
      fderiv ℝ (T (C.comp y)) (C.dir y * q.1, w) := by
    intro w
    obtain ⟨m, hm⟩ : ∃ m : ℤ, C.dir y * r.1 = C.dir y * q.1 + m * (2 * Real.pi) := by
      rcases C.dir_eq y with e | e <;> rw [e]
      · exact ⟨z, by linarith⟩
      · exact ⟨-z, by push_cast; linarith⟩
    rw [hm]
    have hper' : (fun p : ℝ × ℂ => T (C.comp y) (p + ((m : ℝ) * (2 * Real.pi), 0))) =
        T (C.comp y) := funext fun p => by
      have hp : Function.Periodic (fun t => T (C.comp y) (t, p.2)) (2 * Real.pi) :=
        fun t => T.periodic _ t _
      show T (C.comp y) (p.1 + (m : ℝ) * (2 * Real.pi), p.2 + 0) = _
      rw [add_zero]
      exact hp.int_mul m p.1
    have := congrArg (fun f => fderiv ℝ f (C.dir y * q.1, w)) hper'
    simp only [fderiv_comp_add_right] at this
    simpa using this
  simp only [formsAt, angleVel, placeVel, ← hu, hper]

omit [Finite X] in
/-- The coframe is positive on every turning. -/
theorem wedge_coframe_pos (x : X) (q : ℝ × ℝ) :
    0 < Knot.wedge (C.coframe (C.map x q))
      (fderiv ℝ (C.map x) q (1, 0)) (fderiv ℝ (C.map x) q (0, 1)) := by
  obtain ⟨e1, e2⟩ := C.fderiv_map x q
  have hind := C.velocities_independent x q
  rw [C.coframe_map, e1, e2]
  rw [e1, e2] at hind
  set a := C.angleVel x q
  set b := C.placeVel x q
  set s := deriv (C.time x) q.2
  suffices 0 < inner ℝ a a * (inner ℝ b b + s * s) - inner ℝ a b * inner ℝ a b by
    rw [formsAt]
    split_ifs <;>
      simpa [Knot.wedge, pairForm, a, b, s, inner_neg_left, real_inner_comm b a, mul_add, mul_neg,
        neg_mul] using this
  have ha : a ≠ 0 := fun h => by simpa using (hind 1 0 (by simp [h])).1
  have haa : 0 < inner ℝ a a := real_inner_self_pos.2 ha
  set r := inner ℝ a b / inner ℝ a a
  have key : inner ℝ a a * (inner ℝ b b + s * s) - inner ℝ a b * inner ℝ a b =
      inner ℝ a a * (inner ℝ (b - r • a) (b - r • a) + s * s) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm a b, r]
    field_simp
    ring
  rw [key]
  refine mul_pos haa ?_
  by_cases hs : s = 0
  · have hb : b - r • a ≠ 0 := fun h => by
      have := hind (-r) 1 (Prod.ext (by simpa [sub_eq_add_neg, add_comm] using h) (by simp [hs]))
      simpa using this.2
    have := real_inner_self_pos.2 hb
    positivity
  · exact add_pos_of_nonneg_of_pos real_inner_self_nonneg (mul_self_pos.2 hs)

/-- Every point of the surface lies in a positive chart. -/
theorem exists_chart : ∀ p ∈ C.carrier, ∃ V φ,
    Knot.IsPositiveChart C.carrier C.coframe V φ ∧ p ∈ φ '' V := by
  rintro _ ⟨x, q, rfl⟩
  refine ⟨Ioo (q.1 - Real.pi) (q.1 + Real.pi) ×ˢ univ, C.map x,
    ⟨isOpen_Ioo.prod isOpen_univ, (C.contDiff_map x).contDiffOn, C.injOn_map x q.1,
      fun V' _ hV' => C.exists_isOpen_image x hV', fun r _ => C.wedge_coframe_pos x r⟩,
    q, ⟨⟨sub_lt_self _ Real.pi_pos, lt_add_of_pos_right _ Real.pi_pos⟩, mem_univ _⟩, rfl⟩

omit [Finite X] in
/-- Over a vertical piece of a curve the coframe is that of a collar. -/
theorem coframe_vertical (x : X) (q : ℝ × ℝ) (hp : deriv (C.place x) q.2 = 0)
    (ht : deriv (C.time x) q.2 = 1 ∨ deriv (C.time x) q.2 = -1) :
    C.coframe (C.map x q) = Knot.collarCoframe (deriv (C.time x) q.2 • C.angleVel x q) := by
  have hb : C.placeVel x q = 0 := by
    rw [placeVel, hp, Complex.ofReal_zero]
    exact map_zero _
  rw [C.coframe_map, formsAt, hb]
  rcases ht with h | h <;> simp [h, pairForm, Knot.collarCoframe]

end RotatedCurves

end FoamCat.KirbyColour

end
