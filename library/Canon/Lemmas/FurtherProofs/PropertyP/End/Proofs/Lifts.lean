/-
Lifts of the parts of the closed manifold of a knot to a covering that is trivial on the meridian.
-/
import Canon.DehnSurgery.PropertyP.Proofs.Pillowcase
import Canon.Lemmas.FurtherProofs.PropertyP.End.TorusSide
import Mathlib.Topology.Homotopy.Lifting

/-!
# Coordinates of a covering of the closed manifold of a knot

Let a covering of the closed manifold of a knot with group `G` be trivial on the meridian.  Then
the exterior of the knot lifts to the covering, and so do the two circles of the torus part times
the meridian and the part between them and the exterior, a rectangle times the meridian.  The lifts
fit together along the edges of the square up to the deck transformations of the two circles.

## Main definitions and results

* `FurtherProofs.PropertyP.IsOddCover`: the coverings that are trivial on the meridian and whose
  twists along the two circles anticommute.
* `FurtherProofs.PropertyP.IsCoordinates`: the lifts, with what they satisfy.
* `FurtherProofs.PropertyP.IsOddCover.exists_isCoordinates`: their existence.
-/

open Set Filter Topology GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

attribute [local instance] finrank_real_complex_fact'

section Covering

variable {N Y : Type*} [TopologicalSpace N] [TopologicalSpace Y] {G : Type*} [Group G]
  [MulAction G N] {p : N → Y}

/-- Lifts that differ by an element of the group at a point differ by it everywhere. -/
theorem eq_smul_of_map_eq (hp : IsQuotientCoveringMap p G) {A : Type*} [TopologicalSpace A]
    {S : Set A} (hS : IsPreconnected S) {L L' : A → N} (hL : ContinuousOn L S)
    (hL' : ContinuousOn L' S) (h : ∀ a ∈ S, p (L' a) = p (L a)) {g : G} {a₀ : A} (ha : a₀ ∈ S)
    (h₀ : L' a₀ = g • L a₀) {a : A} (has : a ∈ S) : L' a = g • L a := by
  have := hp.toContinuousConstSMul
  exact hp.isCoveringMap.eqOn_of_comp_eqOn hS hL' ((continuous_const_smul g).comp_continuousOn hL)
    (fun a ha => (h a ha).trans (hp.map_smul g).symm) ha h₀ has

end Covering

section Edge

/-- The edge of the square on the ray of angle `t`. -/
def edge (t : ℝ) : ℂ := squarePoint 1 (Circle.exp t)

/-- The edge of the square is a continuous curve. -/
theorem continuous_edge : Continuous edge := by
  have h : Continuous fun t : ℝ => squareRadius 1 (Circle.exp t) := by
    refine Real.continuous_sqrt.comp (Continuous.div (by fun_prop) (by fun_prop) fun t => ?_)
    positivity
  exact (Complex.continuous_ofReal.comp h).mul (by fun_prop)

private theorem sin_sq_le {s : ℝ} (hs : s ∈ Icc (-(Real.pi / 4)) (Real.pi / 4)) :
    Real.sin s ^ 2 ≤ Real.cos s ^ 2 ∧ 0 < Real.cos s := by
  have h := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := 2 * s) (by linarith [hs.1])
    (by linarith [hs.2])
  rw [Real.cos_two_mul'] at h
  exact ⟨by linarith, Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos],
    by linarith [hs.2, Real.pi_pos]⟩⟩

/-- The right side of the square. -/
theorem re_edge_right {t : ℝ} (ht : t ∈ Icc (-(Real.pi / 4)) (Real.pi / 4)) : (edge t).re = 1 :=
  (re_squarePoint_eq (sin_sq_le ht).1).1 (sin_sq_le ht).2

/-- The top of the square. -/
theorem im_edge_top {t : ℝ} (ht : t ∈ Icc (Real.pi / 4) (3 * Real.pi / 4)) : (edge t).im = 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + Real.pi / 2 := ⟨t - Real.pi / 2, by ring⟩
  have h := sin_sq_le (s := s) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine (im_squarePoint_eq ?_).1 ?_ <;>
    simp only [Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
  exacts [by simpa using h.1, h.2]

/-- The left side of the square. -/
theorem re_edge_left {t : ℝ} (ht : t ∈ Icc (3 * Real.pi / 4) (5 * Real.pi / 4)) :
    (edge t).re = -1 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + Real.pi := ⟨t - Real.pi, by ring⟩
  have h := sin_sq_le (s := s) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine (re_squarePoint_eq ?_).2 ?_ <;> simp only [Real.sin_add_pi, Real.cos_add_pi]
  exacts [by simpa using h.1, by linarith [h.2]]

/-- The bottom of the square. -/
theorem im_edge_bottom {t : ℝ} (ht : t ∈ Icc (-(3 * Real.pi / 4)) (-(Real.pi / 4))) :
    (edge t).im = -1 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s - Real.pi / 2 := ⟨t + Real.pi / 2, by ring⟩
  have h := sin_sq_le (s := s) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine (im_squarePoint_eq ?_).2 ?_ <;>
    simp only [Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]
  exacts [by simpa using h.1, by linarith [h.2]]

/-- The edge starts in the middle of the right side. -/
theorem edge_zero : edge 0 = ⟨1, 0⟩ := by
  refine Complex.ext (re_edge_right ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩) ?_
  rw [edge, im_squarePoint]
  simp

/-- The edge closes up. -/
theorem edge_add (t : ℝ) : edge (t + 2 * Real.pi) = edge t := by
  rw [edge, edge, Circle.exp_add, Circle.exp_two_pi, mul_one]

end Edge

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
  {N : Type} [TopologicalSpace N] {G : Type*} [Group G] [MulAction G N]

/-- The covering `π` is trivial on the meridian, and the values of `q` on the deck transformations
of the two circles of the torus part anticommute. -/
structure IsOddCover (π : N → Closed T) (q : G → ℍ[ℝ]) : Prop where
  isQuotientCoveringMap : IsQuotientCoveringMap π G
  apply_two_pi (c : C(ℝ, N)) :
    (∀ s, π (c s) = side T (squareInTorus (Circle.exp s) ⟨-1, -1⟩)) → c (2 * Real.pi) = c 0
  mul_eq_neg (c d : C(ℝ, N)) (g h : G) : (∀ s, π (c s) = side T (squareInTorus 1 ⟨s, -1⟩)) →
    (∀ s, π (d s) = side T (squareInTorus 1 ⟨-1, s⟩)) → c (-1) = d (-1) → c 3 = g • c (-1) →
    d 1 = h • d (-1) → q g * q h = -(q h * q g)


/-- The lifts of the first circle (`K₁`), the second circle (`K₂`) and the rectangle (`φ`), times
the meridian, and of the exterior (`R`). -/
structure IsCoordinates (π : N → Closed T) (g h : G) (K₁ K₂ : C(ℝ × ℝ, N))
    (φ : C(ℝ × EuclideanSpace ℝ (Fin 2), N)) (R : C(K.complement, N)) : Prop where
  map_fst (p s : ℝ) : π (K₁ (p, s)) = side T (squareInTorus (Circle.exp p) ⟨s, -1⟩)
  map_snd (p s : ℝ) : π (K₂ (p, s)) = side T (squareInTorus (Circle.exp p) ⟨-1, s⟩)
  map_rect (p : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    π (φ (p, w)) = side T (squareInTorus (Circle.exp p) ⟨2 - Real.cos (Real.pi * w 0), 2 * w 1⟩)
  map_ext (x : K.complement) : π (R x) = inclM (T.exteriorRetraction x : Shell T)
  fst_periodic (p s : ℝ) : K₁ (p + 2 * Real.pi, s) = K₁ (p, s)
  fst_add (p s : ℝ) : K₁ (p, s + 4) = g • K₁ (p, s)
  snd_periodic (p s : ℝ) : K₂ (p + 2 * Real.pi, s) = K₂ (p, s)
  snd_add (p s : ℝ) : K₂ (p, s + 2) = h • K₂ (p, s)
  rect_periodic (p : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : φ (p + 2 * Real.pi, w) = φ (p, w)
  fst_eq_snd (p : ℝ) : K₁ (p, -1) = K₂ (p, -1)
  rect_bottom (p r : ℝ) : φ (p, !₂[r, -(1 / 2)]) = K₁ (p, 2 - Real.cos (Real.pi * r))
  rect_top (p r : ℝ) : φ (p, !₂[r, 1 / 2]) = h • K₁ (p, 2 - Real.cos (Real.pi * r))
  rect_right (p s : ℝ) : φ (p, !₂[1, s]) = g • K₂ (p, 2 * s)
  ext_bottom (p t : ℝ) (ht : t ∈ Icc (-(3 * Real.pi / 4)) (-(Real.pi / 4))) (x : K.complement)
    (hx : x.1 = T 0 (t, Circle.exp p)) : R x = K₁ (p, (edge t).re)
  ext_right (p t : ℝ) (ht : t ∈ Icc (-(Real.pi / 4)) (Real.pi / 4)) (x : K.complement)
    (hx : x.1 = T 0 (t, Circle.exp p)) : R x = φ (p, !₂[0, (edge t).im / 2])
  ext_top (p t : ℝ) (ht : t ∈ Icc (Real.pi / 4) (3 * Real.pi / 4)) (x : K.complement)
    (hx : x.1 = T 0 (t, Circle.exp p)) : R x = h • K₁ (p, (edge t).re)
  ext_left (p t : ℝ) (ht : t ∈ Icc (3 * Real.pi / 4) (5 * Real.pi / 4)) (x : K.complement)
    (hx : x.1 = T 0 (t, Circle.exp p)) : R x = K₂ (p, (edge t).im)

/-- The points of the square depend continuously on its coordinates. -/
theorem continuous_squareInTorus {A : Type*} [TopologicalSpace A] {c : A → Circle} {a b : A → ℝ}
    (hc : Continuous c) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => squareInTorus (c x) ⟨a x, b x⟩ :=
  continuous_torusPoint.comp (f := fun x => (c x, Circle.exp (Real.pi / 2 * a x),
    Circle.exp (Real.pi * b x))) (by fun_prop)

/-- The coordinates of the square have the periods `4` and `2`. -/
theorem squareInTorus_add (c : Circle) (a b : ℝ) :
    squareInTorus c ⟨a + 4, b⟩ = squareInTorus c ⟨a, b⟩ ∧
      squareInTorus c ⟨a, b + 2⟩ = squareInTorus c ⟨a, b⟩ := by
  constructor
  · refine congrArg (fun x => torusPoint c x _) ?_
    rw [show Real.pi / 2 * (a + 4) = Real.pi / 2 * a + 2 * Real.pi by ring, Circle.exp_add,
      Circle.exp_two_pi, mul_one]
  · refine congrArg (fun x => torusPoint c _ x) ?_
    rw [show Real.pi * (b + 2) = Real.pi * b + 2 * Real.pi by ring, Circle.exp_add,
      Circle.exp_two_pi, mul_one]

variable {T}

/-- The retraction to the exterior at a point of its boundary. -/
theorem inclM_exteriorRetraction {t : ℝ} {c : Circle} {x : K.complement}
    (hx : x.1 = T 0 (t, (c : ℂ))) :
    inclM (T.exteriorRetraction x : Shell T) = side T (squareInTorus c (edge t)) := by
  have h : x = T.exteriorInclusion (boundaryPoint T t c (Circle.norm_coe c)) := Subtype.ext hx
  have h1 := inclM_boundaryPoint T t (Circle.norm_coe c)
  rw [phase, Circle.exp_arg] at h1
  rw [h]
  exact (congrArg (fun y : ↥T.exterior => inclM (y : Shell T))
    (T.exteriorRetraction_exteriorInclusion _)).trans h1

/-- The exterior lifts, if the meridian at a point of the boundary does. -/
theorem exists_lift_exterior {π : N → Closed T} (hp : IsQuotientCoveringMap π G) {c : C(ℝ, N)}
    (hc : ∀ s, π (c s) = side T (squareInTorus (Circle.exp s) ⟨1, 0⟩))
    (hper : c (2 * Real.pi) = c 0) :
    ∃ R : C(K.complement, N), R (T.basePoint 0) = c 0 ∧
      ∀ x, π (R x) = inclM (T.exteriorRetraction x : Shell T) := by
  have := K.pathConnectedSpace_complement_knot
  have : LocallyPathConnectedSpace K.complement :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) K.complement
  let f : C(K.complement, Closed T) := ⟨fun x => inclM (T.exteriorRetraction x : Shell T),
    continuous_inclM.comp T.exteriorRetraction.continuous⟩
  have hf : ∀ s : ℝ, ∀ x : K.complement, x.1 = T 0 (0, (Circle.exp s : ℂ)) → π (c s) = f x :=
    fun s x hx => by
      rw [hc, ← edge_zero]
      exact (inclM_exteriorRetraction hx).symm
  have he : π (c 0) = f (T.basePoint 0) := hf 0 _ (by simp [Knot.Tube.basePoint])
  have hker : ((hp.isCoveringMap.monodromyPerm (f (T.basePoint 0))).comp
      (FundamentalGroup.map f (T.basePoint 0))).ker = ⊤ := by
    refine eq_top_iff.2 ((LowDimensionalTopology.normalClosure_meridianClass T).ge.trans
      (Subgroup.normalClosure_le_normal (singleton_subset_iff.2 ?_)))
    let Γ : Path (c 0) (c 0) :=
      { toFun := fun s => c (2 * Real.pi * s)
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simpa using hper }
    suffices h : hp.isCoveringMap.monodromy
        (FundamentalGroup.map f (T.basePoint 0) (T.meridianClass 0)) = id from
      MonoidHom.mem_ker.2 (DFunLike.coe_injective h)
    refine (hp.monodromy_eq_id_iff ⟨c 0, he⟩).2
      (hp.isCoveringMap.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk Γ) ?_)
    show Path.Homotopic.Quotient.mk (Γ.map hp.continuous) = (Path.Homotopic.Quotient.mk
      ((T.torusLoop 0 1 0).map f.continuous)).cast he he
    rw [← Path.Homotopic.Quotient.mk_cast]
    refine congrArg _ (Path.ext (funext fun s => ?_))
    refine hf _ _ ((T.coe_torusLoop_one_zero 0 s).trans ?_)
    rw [Circle.coe_exp]
    push_cast
    rfl
  obtain ⟨R, ⟨h1, h2⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts_of_range_le he (by
    rintro _ ⟨γ, rfl⟩
    rw [← hp.ker_monodromyPerm ⟨c 0, he⟩]
    exact hker.ge (Subgroup.mem_top γ))
  exact ⟨R, h1, congrFun h2⟩

/-- **The coordinates of a covering.** -/
theorem IsOddCover.exists_isCoordinates {π : N → Closed T} {q : G → ℍ[ℝ]} (hπ : IsOddCover T π q) :
    ∃ (g h : G) (K₁ K₂ : C(ℝ × ℝ, N)) (φ : C(ℝ × EuclideanSpace ℝ (Fin 2), N))
      (R : C(K.complement, N)), IsCoordinates T π g h K₁ K₂ φ R ∧ q g * q h = -(q h * q g) := by
  have hp := hπ.isQuotientCoveringMap
  have hc := hp.isCoveringMap
  have lift : ∀ {A : Type} [TopologicalSpace A] [SimplyConnectedSpace A]
      [LocallyPathConnectedSpace A] (f : C(A, Closed T)) (a₀ : A) (e₀ : N), π e₀ = f a₀ →
      ∃ F : C(A, N), F a₀ = e₀ ∧ ∀ a, π (F a) = f a := fun f a₀ e₀ he => by
    obtain ⟨F, ⟨h0, h1⟩, -⟩ := hc.existsUnique_continuousMap_lifts f a₀ e₀ he
    exact ⟨F, h0, congrFun h1⟩
  have heq : ∀ {A : Type} [TopologicalSpace A] [PreconnectedSpace A] {L L' : A → N},
      Continuous L → Continuous L' → (∀ a, π (L' a) = π (L a)) → ∀ {g : G} {a₀ : A},
      L' a₀ = g • L a₀ → ∀ a, L' a = g • L a := fun hL hL' h _ _ h₀ _ =>
    eq_smul_of_map_eq hp isPreconnected_univ hL.continuousOn hL'.continuousOn
      (fun a _ => h a) (mem_univ _) h₀ (mem_univ _)
  have hexp : ∀ p : ℝ, Circle.exp (p + 2 * Real.pi) = Circle.exp p := fun p => by
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
  obtain ⟨x₀, hx₀⟩ := hp.surjective (side T (squareInTorus (Circle.exp 0) ⟨-1, -1⟩))
  have hcos : ∀ r : ℝ, Real.cos (Real.pi / 2 * (2 - Real.cos r)) ≤ 0 := fun r => by
    have h1 := Real.cos_le_one r
    have h2 := Real.neg_one_le_cos r
    refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_ <;> nlinarith [Real.pi_pos]
  -- the two circles
  obtain ⟨K₁, hK₁0, hK₁⟩ := lift
    ⟨fun z : ℝ × ℝ => side T (squareInTorus (Circle.exp z.1) ⟨z.2, -1⟩),
      continuous_side T (continuous_squareInTorus (by fun_prop) (by fun_prop) (by fun_prop))
        fun z => squareInTorus_mem_piece_of_im _ (Or.inl rfl)⟩ (0, -1) x₀ hx₀
  obtain ⟨K₂, hK₂0, hK₂⟩ := lift
    ⟨fun z : ℝ × ℝ => side T (squareInTorus (Circle.exp z.1) ⟨-1, z.2⟩),
      continuous_side T (continuous_squareInTorus (by fun_prop) (by fun_prop) (by fun_prop))
        fun z => squareInTorus_mem_piece_of_re _ (by simp)⟩ (0, -1) x₀ hx₀
  replace hK₁ : ∀ p s : ℝ, π (K₁ (p, s)) = side T (squareInTorus (Circle.exp p) ⟨s, -1⟩) :=
    fun p s => hK₁ (p, s)
  replace hK₂ : ∀ p s : ℝ, π (K₂ (p, s)) = side T (squareInTorus (Circle.exp p) ⟨-1, s⟩) :=
    fun p s => hK₂ (p, s)
  obtain ⟨g, hg⟩ : ∃ g : G, g • K₁ (0, -1) = K₁ (0, 3) := hp.apply_eq_iff_mem_orbit.1 (by
    have h1 := (squareInTorus_add (Circle.exp 0) (-1) (-1)).1
    rw [show (-1 : ℝ) + 4 = 3 by norm_num] at h1
    rw [hK₁, hK₁, h1])
  obtain ⟨h, hh⟩ : ∃ h : G, h • K₂ (0, -1) = K₂ (0, 1) := hp.apply_eq_iff_mem_orbit.1 (by
    have h1 := (squareInTorus_add (Circle.exp 0) (-1) (-1)).2
    rw [show (-1 : ℝ) + 2 = 1 by norm_num] at h1
    rw [hK₂, hK₂, h1])
  have h12 : ∀ p : ℝ, K₁ (p, -1) = K₂ (p, -1) := fun p => by
    simpa using heq (L := fun p : ℝ => K₂ (p, -1)) (L' := fun p : ℝ => K₁ (p, -1)) (by fun_prop)
      (by fun_prop) (fun p => by rw [hK₁, hK₂]) (g := 1) (a₀ := 0)
      (by rw [one_smul, hK₁0, hK₂0]) p
  have hper : K₁ (2 * Real.pi, -1) = K₁ (0, -1) :=
    hπ.apply_two_pi ⟨fun p : ℝ => K₁ (p, -1), by fun_prop⟩ fun p => hK₁ p (-1)
  have h1p : ∀ p s : ℝ, K₁ (p + 2 * Real.pi, s) = K₁ (p, s) := fun p s => by
    simpa using heq (L := K₁) (L' := fun z : ℝ × ℝ => K₁ (z.1 + 2 * Real.pi, z.2)) (by fun_prop)
      (by fun_prop) (fun z => by rw [hK₁, hK₁, hexp]) (g := 1) (a₀ := (0, -1))
      (by simpa using hper) (p, s)
  have h2p : ∀ p s : ℝ, K₂ (p + 2 * Real.pi, s) = K₂ (p, s) := fun p s => by
    simpa using heq (L := K₂) (L' := fun z : ℝ × ℝ => K₂ (z.1 + 2 * Real.pi, z.2)) (by fun_prop)
      (by fun_prop) (fun z => by rw [hK₂, hK₂, hexp]) (g := 1) (a₀ := (0, -1))
      (by simpa [← h12] using hper) (p, s)
  have h1a : ∀ p s : ℝ, K₁ (p, s + 4) = g • K₁ (p, s) := fun p s =>
    heq (L := K₁) (L' := fun z : ℝ × ℝ => K₁ (z.1, z.2 + 4)) (by fun_prop) (by fun_prop)
      (fun z => by rw [hK₁, hK₁, (squareInTorus_add _ _ _).1]) (a₀ := (0, -1))
      (by rw [hg]; norm_num) (p, s)
  have h2a : ∀ p s : ℝ, K₂ (p, s + 2) = h • K₂ (p, s) := fun p s =>
    heq (L := K₂) (L' := fun z : ℝ × ℝ => K₂ (z.1, z.2 + 2)) (by fun_prop) (by fun_prop)
      (fun z => by rw [hK₂, hK₂, (squareInTorus_add _ _ _).2]) (a₀ := (0, -1))
      (by rw [hh]; norm_num) (p, s)
  -- the rectangle
  obtain ⟨φ, hφ0, hφ⟩ := lift
    ⟨fun z : ℝ × EuclideanSpace ℝ (Fin 2) => side T (squareInTorus (Circle.exp z.1)
        ⟨2 - Real.cos (Real.pi * z.2 0), 2 * z.2 1⟩),
      continuous_side T (continuous_squareInTorus (by fun_prop) (by fun_prop) (by fun_prop))
        fun z => squareInTorus_mem_piece_of_re _ (hcos _)⟩ (0, !₂[0, -(1 / 2)]) (K₁ (0, 1))
      (by rw [hK₁]; norm_num)
  replace hφ : ∀ (p : ℝ) (w : EuclideanSpace ℝ (Fin 2)), π (φ (p, w)) =
      side T (squareInTorus (Circle.exp p) ⟨2 - Real.cos (Real.pi * w 0), 2 * w 1⟩) :=
    fun p w => hφ (p, w)
  have hpair : Continuous fun z : ℝ × ℝ => !₂[z.1, z.2] :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  have hφb : ∀ p r : ℝ, φ (p, !₂[r, -(1 / 2)]) = K₁ (p, 2 - Real.cos (Real.pi * r)) :=
    fun p r => by
    have hc' : Continuous fun z : ℝ × ℝ => φ (z.1, !₂[z.2, -(1 / 2)]) :=
      φ.continuous.comp
        (continuous_fst.prodMk (hpair.comp (continuous_snd.prodMk continuous_const)))
    simpa using heq (L := fun z : ℝ × ℝ => K₁ (z.1, 2 - Real.cos (Real.pi * z.2))) (by fun_prop) hc'
      (fun z => by rw [hφ, hK₁]; simp) (g := 1) (a₀ := (0, 0))
      (by simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hφ0) (p, r)
  have hφr : ∀ p s : ℝ, φ (p, !₂[1, s]) = g • K₂ (p, 2 * s) := fun p s => by
    have hc' : Continuous fun z : ℝ × ℝ => φ (z.1, !₂[1, z.2]) :=
      φ.continuous.comp
        (continuous_fst.prodMk (hpair.comp (continuous_const.prodMk continuous_snd)))
    refine heq (L := fun z : ℝ × ℝ => K₂ (z.1, 2 * z.2)) (by fun_prop) hc' (fun z => ?_)
      (a₀ := (0, -(1 / 2))) ?_ (p, s)
    · have h1 := (squareInTorus_add (Circle.exp z.1) (-1) (2 * z.2)).1
      rw [show (-1 : ℝ) + 4 = 3 by norm_num] at h1
      rw [hφ, hK₂, ← h1]
      norm_num
    · have h1 := h1a 0 (-1)
      rw [show (-1 : ℝ) + 4 = 3 by norm_num, h12] at h1
      simp only [hφb]
      norm_num [h1]
  have hφp : ∀ (p : ℝ) (w : EuclideanSpace ℝ (Fin 2)), φ (p + 2 * Real.pi, w) = φ (p, w) :=
    fun p w => by
    simpa using heq (L := φ) (L' := fun z : ℝ × EuclideanSpace ℝ (Fin 2) =>
      φ (z.1 + 2 * Real.pi, z.2)) (by fun_prop) (by fun_prop) (fun z => by rw [hφ, hφ, hexp])
      (g := 1) (a₀ := (0, !₂[0, -(1 / 2)])) (by simp only [hφb, h1p, one_smul]) (p, w)
  -- the exterior
  obtain ⟨R, hR0, hR⟩ := exists_lift_exterior hp (c := ⟨fun s => φ (s, !₂[0, 0]), by fun_prop⟩)
    (fun s => by
      show π (φ (s, _)) = _
      rw [hφ]
      norm_num) (by simpa using hφp 0 !₂[0, 0])
  let Q : ℝ × ℝ → N := fun z =>
    R ⟨T 0 (z.2, (Circle.exp z.1 : ℂ)), T.mem_complement 0 z.2 (Circle.coe_ne_zero _)⟩
  have hQc : Continuous Q := R.continuous.comp
    (((T.continuous 0).comp (by fun_prop)).subtype_mk _)
  have hQ : ∀ p t : ℝ, π (Q (p, t)) = side T (squareInTorus (Circle.exp p) (edge t)) :=
    fun p t => (hR _).trans (inclM_exteriorRetraction rfl)
  have hQx : ∀ (p t : ℝ) (x : K.complement), x.1 = T 0 (t, (Circle.exp p : ℂ)) → R x = Q (p, t) :=
    fun p t x hx => congrArg R (Subtype.ext hx)
  have hQ2 : ∀ p t : ℝ, Q (p, t + 2 * Real.pi) = Q (p, t) := fun p t =>
    (hQx p t _ (T.periodic 0 t _)).trans rfl
  have hon : ∀ {a b : ℝ} {L : ℝ × ℝ → N}, Continuous L →
      (∀ p, ∀ t ∈ Icc a b, π (Q (p, t)) = π (L (p, t))) → ∀ {g : G} {t₀ : ℝ}, t₀ ∈ Icc a b →
      Q (0, t₀) = g • L (0, t₀) → ∀ p, ∀ t ∈ Icc a b, Q (p, t) = g • L (p, t) :=
    fun hL h _ _ ht₀ h₀ p t ht => eq_smul_of_map_eq hp (isPreconnected_univ.prod isPreconnected_Icc)
      hL.continuousOn hQc.continuousOn (fun z hz => h z.1 z.2 hz.2) ⟨mem_univ _, ht₀⟩ h₀
      ⟨mem_univ p, ht⟩
  have hpi := Real.pi_pos
  have hec := continuous_edge
  have hre : Continuous fun t => (edge t).re := Complex.continuous_re.comp hec
  have him : Continuous fun t => (edge t).im := Complex.continuous_im.comp hec
  have hcK₁ : Continuous fun z : ℝ × ℝ => K₁ (z.1, (edge z.2).re) :=
    K₁.continuous.comp (continuous_fst.prodMk (hre.comp continuous_snd))
  have hcK₂ : Continuous fun z : ℝ × ℝ => K₂ (z.1, (edge z.2).im) :=
    K₂.continuous.comp (continuous_fst.prodMk (him.comp continuous_snd))
  have hr : ∀ p, ∀ t ∈ Icc (-(Real.pi / 4)) (Real.pi / 4),
      Q (p, t) = φ (p, !₂[0, (edge t).im / 2]) :=
    fun p t ht => by
    have hc' : Continuous fun z : ℝ × ℝ => φ (z.1, !₂[0, (edge z.2).im / 2]) :=
      φ.continuous.comp (continuous_fst.prodMk (hpair.comp
        (continuous_const.prodMk ((him.comp continuous_snd).div_const 2))))
    simpa using hon hc' (fun p t ht => by
      rw [hQ, hφ]
      refine congrArg (fun z => side T (squareInTorus _ z)) (Complex.ext ?_ ?_)
      · rw [re_edge_right ht]
        norm_num
      · simp
        ring) (g := 1) (t₀ := 0) ⟨by linarith, by linarith⟩ (by
        have h1 : Q (0, 0) = R (T.basePoint 0) :=
          (hQx 0 0 _ (by simp [Knot.Tube.basePoint])).symm
        rw [h1, hR0, edge_zero]
        simp) p t ht
  have hb : ∀ p, ∀ t ∈ Icc (-(3 * Real.pi / 4)) (-(Real.pi / 4)), Q (p, t) = K₁ (p, (edge t).re) :=
    fun p t ht => by
    have h4 : -(Real.pi / 4) ∈ Icc (-(3 * Real.pi / 4)) (-(Real.pi / 4)) := ⟨by linarith, le_rfl⟩
    have h4' : -(Real.pi / 4) ∈ Icc (-(Real.pi / 4)) (Real.pi / 4) := ⟨le_rfl, by linarith⟩
    simpa using hon hcK₁ (fun p t ht => by
      rw [hQ, hK₁]
      exact congrArg (fun z => side T (squareInTorus _ z)) (Complex.ext rfl (im_edge_bottom ht)))
      (g := 1) h4 (by
        have h1 := hφb 0 0
        rw [hr 0 _ h4', im_edge_bottom h4, re_edge_right h4', one_smul]
        norm_num at h1 ⊢
        exact h1) p t ht
  have hl : ∀ p, ∀ t ∈ Icc (3 * Real.pi / 4) (5 * Real.pi / 4), Q (p, t) = K₂ (p, (edge t).im) :=
    fun p t ht => by
    have h5 : 5 * Real.pi / 4 ∈ Icc (3 * Real.pi / 4) (5 * Real.pi / 4) := ⟨by linarith, le_rfl⟩
    have h3 : -(3 * Real.pi / 4) ∈ Icc (-(3 * Real.pi / 4)) (-(Real.pi / 4)) :=
      ⟨le_rfl, by linarith⟩
    have e5 : 5 * Real.pi / 4 = -(3 * Real.pi / 4) + 2 * Real.pi := by ring
    simpa using hon hcK₂ (fun p t ht => by
      rw [hQ, hK₂]
      exact congrArg (fun z => side T (squareInTorus _ z)) (Complex.ext (re_edge_left ht) rfl))
      (g := 1) h5 (by
        have h1 : (edge (-(3 * Real.pi / 4))).re = -1 := by rw [← edge_add, ← e5, re_edge_left h5]
        show Q (0, 5 * Real.pi / 4) = (1 : G) • K₂ (0, (edge (5 * Real.pi / 4)).im)
        rw [e5, hQ2, edge_add, hb 0 _ h3, im_edge_bottom h3, h1, one_smul, h12]) p t ht
  have ht : ∀ p, ∀ t ∈ Icc (Real.pi / 4) (3 * Real.pi / 4), Q (p, t) = h • K₁ (p, (edge t).re) :=
    fun p t ht => by
    have h3 : 3 * Real.pi / 4 ∈ Icc (Real.pi / 4) (3 * Real.pi / 4) := ⟨by linarith, le_rfl⟩
    have h3' : 3 * Real.pi / 4 ∈ Icc (3 * Real.pi / 4) (5 * Real.pi / 4) := ⟨le_rfl, by linarith⟩
    refine hon hcK₁ (fun p t ht => ?_)
      h3 ?_ p t ht
    · have h1 := (squareInTorus_add (Circle.exp p) (edge t).re (-1)).2
      rw [show (-1 : ℝ) + 2 = 1 by norm_num] at h1
      rw [hQ, hK₁, ← h1]
      exact congrArg (fun z => side T (squareInTorus _ z)) (Complex.ext rfl (im_edge_top ht))
    · have h1 := h2a 0 (-1)
      rw [show (-1 : ℝ) + 2 = 1 by norm_num] at h1
      rw [hl 0 _ h3', im_edge_top h3, re_edge_left h3', h1, h12]
  refine ⟨g, h, K₁, K₂, φ, R, ⟨hK₁, hK₂, hφ, hR, h1p, h1a, h2p, h2a, hφp, h12, hφb, fun p r => ?_,
    hφr, fun p t h x hx => (hQx p t x hx).trans (hb p t h),
    fun p t h x hx => (hQx p t x hx).trans (hr p t h),
    fun p t h x hx => (hQx p t x hx).trans (ht p t h),
    fun p t h x hx => (hQx p t x hx).trans (hl p t h)⟩, ?_⟩
  · have hc' : Continuous fun z : ℝ × ℝ => φ (z.1, !₂[z.2, 1 / 2]) :=
      φ.continuous.comp
        (continuous_fst.prodMk (hpair.comp (continuous_snd.prodMk continuous_const)))
    have h4 : Real.pi / 4 ∈ Icc (-(Real.pi / 4)) (Real.pi / 4) := ⟨by linarith, le_rfl⟩
    have h4' : Real.pi / 4 ∈ Icc (Real.pi / 4) (3 * Real.pi / 4) := ⟨le_rfl, by linarith⟩
    refine heq (L := fun z : ℝ × ℝ => K₁ (z.1, 2 - Real.cos (Real.pi * z.2))) (by fun_prop) hc'
      (fun z => ?_) (a₀ := (0, 0)) ?_ (p, r)
    · have h1 := (squareInTorus_add (Circle.exp z.1) (2 - Real.cos (Real.pi * z.2)) (-1)).2
      rw [show (-1 : ℝ) + 2 = 1 by norm_num] at h1
      rw [hφ, hK₁, ← h1]
      simp
    · have h1 := (hr 0 _ h4).symm.trans (ht 0 _ h4')
      rw [im_edge_top h4', re_edge_right h4] at h1
      norm_num at h1 ⊢
      exact h1
  · refine hπ.mul_eq_neg ⟨fun s => K₁ (0, s), by fun_prop⟩ ⟨fun s => K₂ (0, s), by fun_prop⟩ g h
      (fun s => ?_) (fun s => ?_) (h12 0) hg.symm hh.symm
    · rw [← Circle.exp_zero]
      exact hK₁ 0 s
    · rw [← Circle.exp_zero]
      exact hK₂ 0 s

end FurtherProofs.PropertyP

end
