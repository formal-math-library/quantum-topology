/-
Motions of the sphere that respect the gluing of two circles, on the torus.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.Gluing
import Canon.Lemmas.FurtherTheory.SMoveTorus.HalfTurn.Plane

/-!
# The motion of the torus

The motion which exchanges the two glued holes of the sphere respects the gluing, so it descends
to a motion of the torus.

## Main results

* `FurtherTheory.SMoveTorus.sphereMove`: the motion of the sphere, about the point `3`.
* `FurtherTheory.SMoveTorus.exists_torusMove`: the motion of the torus.
-/

open Set Function Metric Topology Filter
open scoped unitInterval ComplexConjugate
open BordismPresentation.ModularFunctor

noncomputable section

namespace FurtherTheory.SMoveTorus

/-- A family of homeomorphisms of the plane which keeps the distance from `0` far out is continuous
on the sphere. -/
theorem continuous_onePoint_family {F : I → ℂ ≃ₜ ℂ} (hF : Continuous fun p : I × ℂ => F p.1 p.2)
    {R : ℝ} (hR : ∀ t z, R ≤ ‖z‖ → ‖F t z‖ = ‖z‖) :
    Continuous fun p : I × OnePoint ℂ => (F p.1).onePointCongr p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s, x⟩
  induction x using OnePoint.rec with
  | infty =>
    refine (OnePoint.hasBasis_nhds_infty (X := ℂ)).tendsto_right_iff.2 fun K hK => ?_
    obtain ⟨r, hr⟩ := hK.2.isBounded.subset_closedBall 0
    have hN : {x : OnePoint ℂ | x ∉ ((↑) '' closedBall (0 : ℂ) (max r R) : Set (OnePoint ℂ))} ∈
        𝓝 (OnePoint.infty : OnePoint ℂ) :=
      (OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_closedBall,
        isCompact_closedBall _ _⟩).mem_nhds OnePoint.infty_notMem_image_coe
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hN] with p hp
    obtain ⟨s', y⟩ := p
    induction y using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe z =>
      have hz : max r R < ‖z‖ := by
        by_contra h
        exact hp ⟨z, mem_closedBall_zero_iff.2 (not_lt.1 h), rfl⟩
      refine Or.inl ⟨F s' z, fun h => ?_, by simp⟩
      have h1 := mem_closedBall_zero_iff.1 (hr h)
      rw [hR s' z ((le_max_right _ _).trans hz.le)] at h1
      exact absurd ((le_max_left _ _).trans_lt hz) (not_lt.2 h1)
  | coe z =>
    have hopen : Topology.IsOpenEmbedding (Prod.map id (↑) : I × ℂ → I × OnePoint ℂ) :=
      Topology.IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    refine (hopen.continuousAt_iff (x := (s, z))).1 ?_
    exact (OnePoint.continuous_coe.comp hF).continuousAt.congr
      (Eventually.of_forall fun p => by simp)

/-- A homeomorphism of the plane moved to the point `3`. -/
def aboutThree (h : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ :=
  ((Homeomorph.subRight (3 : ℂ)).trans h).trans (Homeomorph.addRight (3 : ℂ))

/-- The moved homeomorphism at a point. -/
theorem aboutThree_apply (h : ℂ ≃ₜ ℂ) (z : ℂ) : aboutThree h z = h (z - 3) + 3 :=
  rfl

/-- The motion on the sphere. -/
def sphereMove (t : I) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (aboutThree (holeMove t)).onePointCongr

/-- The motion at a finite point. -/
@[simp]
theorem sphereMove_coe (t : I) (z : ℂ) :
    sphereMove t (z : OnePoint ℂ) = ((holeMove t (z - 3) + 3 : ℂ) : OnePoint ℂ) :=
  rfl

/-- The motion fixes the point at infinity. -/
@[simp]
theorem sphereMove_infty (t : I) : sphereMove t OnePoint.infty = OnePoint.infty :=
  rfl

/-- The motion of the sphere is continuous in time and space. -/
theorem continuous_sphereMove : Continuous fun p : I × OnePoint ℂ => sphereMove p.1 p.2 := by
  have hc : Continuous fun p : I × ℂ => holeMove (p.1 : ℝ) p.2 :=
    continuous_holeMove.comp (f := fun p : I × ℂ => ((p.1 : ℝ), p.2)) (by fun_prop)
  have h := continuous_onePoint_family (F := fun t : I => holeMove t) (R := 2) hc
    fun t z hz => norm_holeMove t hz
  have e : (fun p : I × OnePoint ℂ => sphereMove p.1 p.2) = fun p =>
      (Homeomorph.addRight (3 : ℂ)).onePointCongr
        ((holeMove p.1).onePointCongr ((Homeomorph.subRight (3 : ℂ)).onePointCongr p.2)) := by
    funext ⟨t, x⟩
    induction x using OnePoint.rec <;> rfl
  rw [e]
  exact (Homeomorph.continuous _).comp (h.comp
    (continuous_fst.prodMk ((Homeomorph.continuous _).comp continuous_snd)))

/-- The rotation of a hole by the motion. -/
def moveTurn (t : ℝ) : ℂ :=
  Complex.exp (((1 - t) * Real.pi : ℝ) * Complex.I)

/-- It has norm one. -/
theorem norm_moveTurn (t : ℝ) : ‖moveTurn t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Its conjugate is the opposite rotation. -/
theorem conj_moveTurn (t : ℝ) :
    conj (moveTurn t) = Complex.exp ((-((1 - t) * Real.pi) : ℝ) * Complex.I) := by
  rw [moveTurn, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring_nf

/-- Its conjugate is its inverse. -/
theorem moveTurn_mul_conj (t : ℝ) : moveTurn t * conj (moveTurn t) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_moveTurn]
  norm_num

/-- The motion carries the disc about `2` onto the disc about `4`. -/
theorem sphereMove_two (t : I) {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    sphereMove t ((2 + u : ℂ) : OnePoint ℂ) = ((4 - u * moveTurn t : ℂ) : OnePoint ℂ) := by
  rw [sphereMove_coe, show 2 + u - 3 = -1 + u by ring, holeMove_left t hu, moveTurn]
  congr 1
  ring

/-- The motion carries the disc about `4` onto the disc about `2`. -/
theorem sphereMove_four (t : I) {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    sphereMove t ((4 + u : ℂ) : OnePoint ℂ) = ((2 - u * conj (moveTurn t) : ℂ) : OnePoint ℂ) := by
  rw [sphereMove_coe, show 4 + u - 3 = 1 + u by ring, holeMove_right t hu, conj_moveTurn]
  congr 1
  ring

/-- The rotations of a hole keep the distance from its centre. -/
theorem norm_mul_moveTurn (t : ℝ) (u : ℂ) :
    ‖u * moveTurn t‖ = ‖u‖ ∧ ‖u * conj (moveTurn t)‖ = ‖u‖ := by
  simp [norm_moveTurn]

/-- The motion keeps the sphere without the two discs. -/
theorem sphereMove_mem_twoHoled (t : I) {x : OnePoint ℂ} :
    sphereMove t x ∈ twoHoled ↔ x ∈ twoHoled := by
  have h := norm_mul_moveTurn t
  have key : ∀ z : ℂ, z ∈ ball (2 : ℂ) (1 / 2) ∪ ball 4 (1 / 2) ↔
      ∃ u : ℂ, ‖u‖ < 1 / 2 ∧ (z = 2 + u ∨ z = 4 + u) := fun z => by
    simp only [mem_union, mem_ball, dist_eq_norm]
    constructor
    · rintro (hz | hz)
      · exact ⟨_, hz, Or.inl (by ring)⟩
      · exact ⟨_, hz, Or.inr (by ring)⟩
    · rintro ⟨u, hu, rfl | rfl⟩
      · exact Or.inl (by rwa [add_sub_cancel_left])
      · exact Or.inr (by rwa [add_sub_cancel_left])
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨z, hz, e⟩
    obtain ⟨u, hu, rfl | rfl⟩ := (key z).1 hz
    · refine ⟨4 + -(u * moveTurn t), (key _).2 ⟨_, by rwa [norm_neg, (h u).1], Or.inr rfl⟩,
        (sphereMove t).injective (Eq.trans ?_ e)⟩
      rw [sphereMove_four t (by rw [norm_neg, (h u).1]; exact hu.le), neg_mul, mul_assoc,
        moveTurn_mul_conj, mul_one, sub_neg_eq_add]
    · refine ⟨2 + -(u * conj (moveTurn t)), (key _).2 ⟨_, by rwa [norm_neg, (h u).2], Or.inl rfl⟩,
        (sphereMove t).injective (Eq.trans ?_ e)⟩
      rw [sphereMove_two t (by rw [norm_neg, (h u).2]; exact hu.le), neg_mul, mul_assoc,
        mul_comm (conj _), moveTurn_mul_conj, mul_one, sub_neg_eq_add]
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨u, hu, rfl | rfl⟩ := (key z).1 hz
    · exact ⟨_, (key _).2 ⟨-(u * moveTurn t), by rwa [norm_neg, (h u).1], Or.inr rfl⟩,
        (sphereMove_two t hu.le).symm⟩
    · exact ⟨_, (key _).2 ⟨-(u * conj (moveTurn t)), by rwa [norm_neg, (h u).2], Or.inl rfl⟩,
        (sphereMove_four t hu.le).symm⟩

/-- The motion respects the gluing and exchanges its two sides. -/
theorem isReflected_sphereMove (t : I) {x y : OnePoint ℂ} (h : IsReflected x y) :
    IsReflected (sphereMove t y) (sphereMove t x) := by
  obtain ⟨z, hz, rfl, rfl⟩ := h
  obtain ⟨u, rfl⟩ : ∃ u, z = 2 + u := ⟨z - 2, by ring⟩
  rw [add_sub_cancel_left] at hz
  have hu : ‖-conj u‖ ≤ 1 / 2 := by rw [norm_neg, Complex.norm_conj, hz]
  refine ⟨2 + conj (u * moveTurn t), ?_, ?_, ?_⟩
  · rw [add_sub_cancel_left, Complex.norm_conj, (norm_mul_moveTurn t u).1, hz]
  · rw [map_add, map_ofNat, show (6 : ℂ) - (2 + conj u) = 4 + -conj u by ring, sphereMove_four t hu,
      map_mul, neg_mul, sub_neg_eq_add]
  · rw [sphereMove_two t hz.le, map_add, map_ofNat, Complex.conj_conj]
    congr 1
    ring

/-- Conversely a pair which is glued after the motion was glued before. -/
theorem isReflected_of_sphereMove (t : I) {x y : OnePoint ℂ}
    (h : IsReflected (sphereMove t y) (sphereMove t x)) : IsReflected x y := by
  obtain ⟨z, hz, hy, hx⟩ := h
  obtain ⟨u, rfl⟩ : ∃ u, z = 2 + u := ⟨z - 2, by ring⟩
  rw [add_sub_cancel_left] at hz
  have hv : ‖conj (u * moveTurn t)‖ = 1 / 2 := by
    rw [Complex.norm_conj, (norm_mul_moveTurn t u).1, hz]
  have h0 : IsReflected ((2 + conj (u * moveTurn t) : ℂ) : OnePoint ℂ)
      ((6 - conj (2 + conj (u * moveTurn t)) : ℂ) : OnePoint ℂ) :=
    ⟨_, by rwa [add_sub_cancel_left], rfl, rfl⟩
  have e1 : x = ((2 + conj (u * moveTurn t) : ℂ) : OnePoint ℂ) := by
    refine (sphereMove t).injective (hx.trans ?_)
    rw [sphereMove_two t hv.le, map_mul, mul_assoc, mul_comm (conj (moveTurn _)),
      moveTurn_mul_conj, mul_one, map_add, map_ofNat]
    congr 1
    ring
  have e2 : y = ((6 - conj (2 + conj (u * moveTurn t)) : ℂ) : OnePoint ℂ) := by
    refine (sphereMove t).injective (hy.trans ?_)
    rw [map_add, map_ofNat, Complex.conj_conj,
      show (6 : ℂ) - (2 + u * moveTurn t) = 4 + -(u * moveTurn t) by ring,
      sphereMove_four t (by rw [norm_neg, (norm_mul_moveTurn t u).1, hz]), neg_mul, mul_assoc,
      moveTurn_mul_conj, mul_one, sub_neg_eq_add]
  rwa [e1, e2]

/-- Two points have the same image in the torus after the motion exactly when they had before. -/
theorem sphereTorus_sphereMove_eq_iff (t : I) {x y : OnePoint ℂ} (hx : x ∈ twoHoled)
    (hy : y ∈ twoHoled) : sphereTorus (sphereMove t x) = sphereTorus (sphereMove t y) ↔
      sphereTorus x = sphereTorus y := by
  rw [sphereTorus_eq_iff hx hy, sphereTorus_eq_iff ((sphereMove_mem_twoHoled t).2 hx)
    ((sphereMove_mem_twoHoled t).2 hy), (sphereMove t).injective.eq_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro (h | h)
    · exact Or.inr (isReflected_of_sphereMove t h)
    · exact Or.inl (isReflected_of_sphereMove t h)
  · rintro (h | h)
    · exact Or.inr (isReflected_sphereMove t h)
    · exact Or.inl (isReflected_sphereMove t h)

/-- The sphere without two discs in a family, on the family of tori. -/
theorem isQuotientMap_family : IsQuotientMap fun p : I × twoHoled =>
    ((p.1, sphereTorusMap p.2) : I × Manifold.FlatTorus 2) := by
  have : CompactSpace twoHoled := isCompact_iff_compactSpace.1 isClosed_twoHoled.isCompact
  have hc : Continuous fun p : I × twoHoled =>
      ((p.1, sphereTorusMap p.2) : I × Manifold.FlatTorus 2) :=
    continuous_fst.prodMk (sphereTorusMap.continuous.comp continuous_snd)
  refine hc.isClosedMap.isQuotientMap hc fun ⟨t, q⟩ => ?_
  obtain ⟨x, hx, rfl⟩ := surjOn_sphereTorus (mem_univ q)
  exact ⟨(t, ⟨x, hx⟩), rfl⟩

/-- The motion of the torus as a continuous map. -/
theorem exists_torusMoveMap : ∃ L : C(I × Manifold.FlatTorus 2, Manifold.FlatTorus 2),
    ∀ t, ∀ x ∈ twoHoled, L (t, sphereTorus x) = sphereTorus (sphereMove t x) := by
  have hs : Continuous fun p : I × twoHoled => sphereMove p.1 (p.2 : OnePoint ℂ) :=
    continuous_sphereMove.comp (f := fun p : I × twoHoled => (p.1, (p.2 : OnePoint ℂ)))
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hf : Continuous fun p : I × twoHoled => sphereTorus (sphereMove p.1 (p.2 : OnePoint ℂ)) :=
    continuousOn_sphereTorus.comp_continuous hs fun p => (sphereMove_mem_twoHoled p.1).2 p.2.2
  let f : C(I × twoHoled, Manifold.FlatTorus 2) := ⟨_, hf⟩
  let q : C(I × twoHoled, I × Manifold.FlatTorus 2) := ⟨_, isQuotientMap_family.continuous⟩
  have hq : IsQuotientMap q := isQuotientMap_family
  have hfac : Function.FactorsThrough f q := by
    rintro ⟨t, x⟩ ⟨t', x'⟩ h
    obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 h
    exact (sphereTorus_sphereMove_eq_iff t x.2 x'.2).2 h2
  exact ⟨hq.lift f hfac, fun t x hx => ContinuousMap.congr_fun (hq.lift_comp f hfac) (t, ⟨x, hx⟩)⟩

/-- **The motion of the torus** under the motion of the sphere. -/
theorem exists_torusMove : ∃ K : I → Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2,
    (Continuous fun p : I × Manifold.FlatTorus 2 => K p.1 p.2) ∧
      ∀ t, ∀ x ∈ twoHoled, K t (sphereTorus x) = sphereTorus (sphereMove t x) := by
  obtain ⟨L, hL⟩ := exists_torusMoveMap
  have hbij : ∀ t, Bijective fun p => L (t, p) := fun t => by
    refine ⟨fun p p' h => ?_, fun p => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := surjOn_sphereTorus (mem_univ p)
      obtain ⟨x', hx', rfl⟩ := surjOn_sphereTorus (mem_univ p')
      simp only [hL t x hx, hL t x' hx'] at h
      exact (sphereTorus_sphereMove_eq_iff t hx hx').1 h
    · obtain ⟨y, hy, rfl⟩ := surjOn_sphereTorus (mem_univ p)
      obtain ⟨x, rfl⟩ := (sphereMove t).surjective y
      exact ⟨sphereTorus x, hL t x ((sphereMove_mem_twoHoled t).1 hy)⟩
  have hc : ∀ t, Continuous (Equiv.ofBijective _ (hbij t)) := fun t =>
    L.continuous.comp (continuous_const.prodMk continuous_id)
  exact ⟨fun t => (hc t).homeoOfEquivCompactToT2, L.continuous, fun t x hx => hL t x hx⟩

end FurtherTheory.SMoveTorus

end
