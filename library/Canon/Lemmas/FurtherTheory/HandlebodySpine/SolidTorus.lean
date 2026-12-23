/-
The solid torus with its core.
-/
import Canon.DGGPR.DecoratedCobordism
import Canon.Lemmas.Bordism.CircleChart
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.RibbonGraph.RoundAnnulus
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# The solid torus with its core

The product of the disc and the circle, with the circle over the centre of the disc as its graph, as
a decorated cobordism from the empty surface to the flat torus.  The core is drawn as the round
annulus in the cube; a tube round the annulus goes into the solid torus by the position across it
and the direction round its axis.

## Main definitions and results

* `FurtherTheory.SolidTorus.solidTorus`: the cobordism.
* `FurtherTheory.SolidTorus.exists_homeomorph_compl`: off the core it is the torus times `[0, 1)`.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB CategoryTheory MonoidalCategory Set Function Filter Module

noncomputable section

universe v u

namespace FurtherTheory.SolidTorus

/-! ### The disc -/

/-- The embedding of the disc in the plane. -/
def val : disc.carrier → ℂ := disc_spec.choose

/-- It is the standard one. -/
theorem isStandardDisc_val : IsStandardDisc disc val := disc_spec.choose_spec

instance : Nonempty disc.carrier := connectedSpace_disc.toNonempty

/-- The point of the disc at a complex number. -/
def point : ℂ → disc.carrier := invFun val

/-- The points of the disc are the complex numbers of norm at most one. -/
theorem val_point {w : ℂ} (hw : ‖w‖ ≤ 1) : val (point w) = w :=
  invFun_eq (f := val) ((isStandardDisc_val.2.1.superset (by simpa using hw)) : w ∈ range val)

/-- A point of the disc is the point at its place. -/
theorem point_val (x : disc.carrier) : point (val x) = x :=
  leftInverse_invFun isStandardDisc_val.1.1 x

/-- The place of a point has norm at most one. -/
theorem norm_val_le (x : disc.carrier) : ‖val x‖ ≤ 1 := by
  simpa using isStandardDisc_val.2.1.subset (mem_range_self x)

/-! ### The tube round the circle in the cube -/

/-- The position of a point of space round the axis of the circle. -/
def around (p : ℝ × ℝ × ℝ) : ℂ := ((p.1 - 1 / 2 : ℝ) : ℂ) + ((p.2.1 - 1 / 2 : ℝ) : ℂ) * Complex.I

/-- The position of a point of space across the circle. -/
def across (p : ℝ × ℝ × ℝ) : ℂ :=
  ((4 * ‖around p‖ - 1 : ℝ) : ℂ) + ((1 / 2 - p.2.2 : ℝ) : ℂ) * Complex.I

/-- The tube round the circle. -/
def tube : Set (ℝ × ℝ × ℝ) := {p | ‖across p‖ < 1}

/-- The position round the axis is smooth. -/
theorem contDiff_around : ContDiff ℝ ∞ around :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_fst.sub contDiff_const)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.fst.sub contDiff_const)).mul contDiff_const)

/-- The position across the circle is continuous. -/
theorem continuous_across : Continuous across := by
  have := contDiff_around.continuous
  unfold across
  fun_prop

/-- The tube is open. -/
theorem isOpen_tube : IsOpen tube := isOpen_lt continuous_across.norm continuous_const

/-- The tube does not meet the axis. -/
theorem around_ne_zero {p : ℝ × ℝ × ℝ} (hp : p ∈ tube) : around p ≠ 0 := by
  intro h
  have h1 : |(across p).re| ≤ ‖across p‖ := Complex.abs_re_le_norm _
  have h2 : (across p).re = -1 := by simp [across, h]
  rw [h2, abs_neg, abs_one] at h1
  exact absurd hp (not_lt.2 h1)

/-- The position across the circle is smooth away from the axis. -/
theorem contDiffAt_across {p : ℝ × ℝ × ℝ} (hp : around p ≠ 0) : ContDiffAt ℝ ∞ across p :=
  (Complex.ofRealCLM.contDiff.contDiffAt.comp p ((contDiffAt_const.mul
    ((contDiffAt_norm ℝ hp).comp p contDiff_around.contDiffAt)).sub contDiffAt_const)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub
      contDiff_snd.snd)).contDiffAt.mul contDiffAt_const)

/-- The point of the tube at a position across and an angle round the circle. -/
def place (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + 1 / 4 * (1 + q.1) * Real.cos q.2.2, 1 / 2 + 1 / 4 * (1 + q.1) * Real.sin q.2.2,
    1 / 2 - q.2.1)

/-- The position round the axis of the point at a place. -/
theorem around_place (q : ℝ × ℝ × ℝ) :
    around (place q) = ((1 / 4 * (1 + q.1) : ℝ) : ℂ) * Circle.exp q.2.2 := by
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, around, place]
  push_cast
  ring

/-- The position across the circle of the point at a place. -/
theorem across_place {q : ℝ × ℝ × ℝ} (hq : -1 < q.1) :
    across (place q) = (q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I := by
  have h : ‖around (place q)‖ = 1 / 4 * (1 + q.1) := by
    rw [around_place, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  rw [across, h, place]
  push_cast
  ring

/-- The direction round the axis of the point at a place. -/
theorem dir_around_place {q : ℝ × ℝ × ℝ} (hq : -1 < q.1) :
    PlanarDomain.dir (around (place q)) = Circle.exp q.2.2 := by
  rw [around_place]
  exact PlanarDomain.dir_mul_coe (by linarith) _

/-- Every point of the tube is at a place. -/
theorem exists_place_eq {p : ℝ × ℝ × ℝ} (hp : p ∈ tube) : ∃ q, -1 < q.1 ∧ place q = p := by
  refine ⟨(4 * ‖around p‖ - 1, 1 / 2 - p.2.2, Complex.arg (around p)),
    by simpa using around_ne_zero hp, ?_⟩
  have h1 := Complex.norm_mul_cos_arg (around p)
  have h2 := Complex.norm_mul_sin_arg (around p)
  have h3 : (around p).re = p.1 - 1 / 2 := by simp [around]
  have h4 : (around p).im = p.2.1 - 1 / 2 := by simp [around]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [place] <;> linarith

/-- The map to the points of the tube is smooth. -/
theorem contDiff_place : ContDiff ℝ ∞ place := by
  unfold place
  fun_prop

/-- The map to the points of the tube preserves orientation. -/
theorem preservesAt_place {q : ℝ × ℝ × ℝ} (hq : -1 < q.1) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) place q := by
  refine preservesAt_space_of_det3_pos ?_
  let π₁ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let π₂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let π₃ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have h1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => 1 / 4 * (1 + x.1)) ((1 / 4 : ℝ) • π₁) q :=
    (π₁.hasFDerivAt.const_add 1).const_mul (1 / 4)
  have hc : HasFDerivAt (fun x : ℝ × ℝ × ℝ => Real.cos x.2.2) (-Real.sin q.2.2 • π₃) q :=
    (Real.hasDerivAt_cos _).comp_hasFDerivAt q π₃.hasFDerivAt
  have hs : HasFDerivAt (fun x : ℝ × ℝ × ℝ => Real.sin x.2.2) (Real.cos q.2.2 • π₃) q :=
    (Real.hasDerivAt_sin _).comp_hasFDerivAt q π₃.hasFDerivAt
  have hd : HasFDerivAt place _ q := ((h1.mul hc).const_add (1 / 2)).prodMk
    (((h1.mul hs).const_add (1 / 2)).prodMk ((π₂.hasFDerivAt (x := q)).const_sub (1 / 2)))
  rw [hd.fderiv]
  have hcs := Real.sin_sq_add_cos_sq q.2.2
  simp [det3, π₁, π₂, π₃]
  nlinarith

/-! ### Orientation -/

/-- The standard orientation of the line. -/
abbrev line : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
    (finCongr (finrank_self ℝ).symm)).orientation

/-- Space as the product of the plane and the line. -/
def spread : ℝ × ℝ × ℝ →L[ℝ] ℂ × ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (1 : ℂ) +
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
      Complex.I).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- The coordinates in the plane and on the line. -/
theorem spread_apply (q : ℝ × ℝ × ℝ) :
    spread q = ((q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I, q.2.2) := by
  simp [spread]

/-- Its derivative, the target being a product of manifolds. -/
theorem hasMFDerivAt_spread (q : ℝ × ℝ × ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) spread q spread := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact spread.hasFDerivAt.hasMFDerivAt

/-- The indices of the coordinates of the plane and of the line. -/
abbrev index : Fin 2 ⊕ Fin 1 ≃ Fin 3 := finSumFinEquiv

/-- The basis of the product of the plane and the line. -/
def planeLineBasis : Basis (Fin 3) ℝ (ℂ × ℝ) :=
  (Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)).reindex index

/-- The vectors of the basis. -/
theorem planeLineBasis_apply :
    planeLineBasis 0 = (1, 0) ∧ planeLineBasis 1 = (Complex.I, 0) ∧ planeLineBasis 2 = (0, 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [planeLineBasis, Basis.reindex_apply]
  · simp [show index.symm 0 = Sum.inl 0 from rfl]
  · simp [show index.symm 1 = Sum.inl 1 from rfl]
  · simp [show index.symm 2 = Sum.inr 0 from rfl]

/-- The dimension of the product of the plane and the line. -/
theorem finrank_planeLine : 3 = finrank ℝ (ℂ × ℝ) := by
  simp

/-- The product orientation is that of the basis. -/
theorem prod_line_toFun (p : ℂ × ℝ) :
    (PlanarDomain.planeOrientation.prod line).toFun p =
      (planeLineBasis.reindex (finCongr finrank_planeLine)).orientation := by
  have h := Orientation.prod_basis_orientation (R := ℝ)
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm))
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm))
  refine Eq.trans (congrArg (fun o : Orientation ℝ ℂ (Fin (finrank ℝ ℂ)) => Orientation.prod o
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)
    (PlanarDomain.planeOrientation_toFun p.1)) (h.trans ?_)
  congr 1
  apply Basis.eq_of_apply_eq
  intro k
  obtain ⟨s, rfl⟩ := (Orientation.finSumFinrankEquiv ℝ ℂ ℝ).surjective k
  rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.reindex_apply, planeLineBasis,
    Basis.reindex_apply]
  rcases s with i | j
  · have hi : index.symm ((finCongr finrank_planeLine).symm
        (Orientation.finSumFinrankEquiv ℝ ℂ ℝ (Sum.inl i))) =
        Sum.inl (finCongr Complex.finrank_real_complex i) :=
      (Equiv.symm_apply_eq _).2 (Fin.ext rfl)
    rw [hi]
    simp
  · have hj : index.symm ((finCongr finrank_planeLine).symm
        (Orientation.finSumFinrankEquiv ℝ ℂ ℝ (Sum.inr j))) =
        Sum.inr (finCongr (finrank_self ℝ) j) :=
      (Equiv.symm_apply_eq _).2 (Fin.ext (Eq.trans (by simp [Orientation.finSumFinrankEquiv])
        (rfl : 2 + (j : ℕ) = _)))
    rw [hj]
    simp

/-- Space is spread over the plane and the line with its orientation. -/
theorem preservesAt_spread (q : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (PlanarDomain.planeOrientation.prod line) spread q := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_space (by simp)
    (Basis.ofEquivFun spaceCoord) planeLineBasis rfl (prod_line_toFun _) ?_
  rw [(hasMFDerivAt_spread q).mfderiv]
  have h : (fun i => spread (Basis.ofEquivFun spaceCoord i)) = planeLineBasis := by
    obtain ⟨h0, h1, h2⟩ := spaceBasis_apply
    obtain ⟨k0, k1, k2⟩ := planeLineBasis_apply
    funext i
    fin_cases i
    · exact (congrArg spread h0).trans ((spread_apply _).trans (by simpa using k0.symm))
    · exact (congrArg spread h1).trans ((spread_apply _).trans (by simpa using k1.symm))
    · exact (congrArg spread h2).trans ((spread_apply _).trans (by simpa using k2.symm))
  exact one_pos.trans_eq ((planeLineBasis.det_self).symm.trans (congrArg planeLineBasis.det h.symm))

/-! ### The map of the tube -/

/-- Near a point inside the disc the map to the disc goes back. -/
theorem eventuallyEq_val_point {w : ℂ} (hw : ‖w‖ < 1) : val ∘ point =ᶠ[𝓝 w] id :=
  ((isOpen_lt continuous_norm continuous_const).eventually_mem hw).mono fun _ hz =>
    val_point (le_of_lt hz)

/-- The map to the disc is smooth inside. -/
theorem contMDiffAt_point {w : ℂ} (hw : ‖w‖ < 1) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ point w :=
  isStandardDisc_val.1.2.2.1 𝓘(ℝ, ℂ) point w
    (contMDiffAt_id.congr_of_eventuallyEq (eventuallyEq_val_point hw))

/-- The map to the disc preserves orientation inside. -/
theorem preservesAt_point {w : ℂ} (hw : ‖w‖ < 1) :
    PlanarDomain.planeOrientation.PreservesAt disc.orientation point w :=
  Manifold.Orientation.PreservesAt.of_comp_left (isStandardDisc_val.1.2.2.2 _)
    ((PlanarDomain.planeOrientation.preservesAt_id w).congr_of_eventuallyEq
      (eventuallyEq_val_point hw).symm)
    ((isStandardDisc_val.1.2.1 _).mdifferentiableAt (by simp))
    ((contMDiffAt_point hw).mdifferentiableAt (by simp))

/-- The solid torus: the product of the disc and the circle, with the flat torus as boundary. -/
abbrev solid : BordismB ExtendedSurface.empty.surface flatTorusExtended.surface :=
  (CircleChart.empty.bordism CircleChart.flat disc).toBordismB

/-- The solid torus as a product. -/
abbrev solidProd : solid.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 2).prod (𝓡 1)⟯ disc.carrier × Circle :=
  CircleBordism.toProd disc

/-- The map of the tube into the solid torus. -/
def chart (p : ℝ × ℝ × ℝ) : solid.carrier :=
  solidProd.symm (point (across p), PlanarDomain.dir (around p))

/-- The map of the tube is smooth. -/
theorem contMDiffAt_chart {p : ℝ × ℝ × ℝ} (hp : p ∈ tube) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ chart p := by
  have h0 := around_ne_zero hp
  exact (solidProd.symm.contMDiff _).comp p
    (((contMDiffAt_point hp).comp p (contDiffAt_across h0).contMDiffAt).prodMk
      ((PlanarDomain.contMDiffAt_dir h0).comp p contDiff_around.contDiffAt.contMDiffAt))

/-- The map of the tube is injective. -/
theorem injOn_chart : InjOn chart tube := by
  intro p hp q hq h
  have h' := solidProd.symm.injective h
  have h1 : across p = across q := by
    rw [← val_point (le_of_lt hp), ← val_point (le_of_lt hq)]
    exact congrArg (fun x => val x.1) h'
  have h2 : PlanarDomain.dir (around p) = PlanarDomain.dir (around q) := congrArg Prod.snd h'
  have h3 : ‖around p‖ = ‖around q‖ := by
    have := congrArg Complex.re h1
    simp only [across, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
      mul_zero, add_zero] at this
    linarith
  have h4 : around p = around q := by
    rw [← PlanarDomain.norm_mul_dir (around_ne_zero hp), h3, h2,
      PlanarDomain.norm_mul_dir (around_ne_zero hq)]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa [around] using congrArg Complex.re h4
  · simpa [around] using congrArg Complex.im h4
  · simpa [across] using congrArg Complex.im h1

/-- The map of the tube preserves orientation. -/
theorem preservesAt_chart {p : ℝ × ℝ × ℝ} (hp : p ∈ tube) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      solid.orientation chart p := by
  obtain ⟨q, hq, rfl⟩ := exists_place_eq hp
  have hw : ‖(spread q).1‖ < 1 := by
    rw [spread_apply, ← across_place hq]
    exact hp
  refine Manifold.Orientation.PreservesAt.of_comp_right (preservesAt_place hq) ?_
    ((contMDiffAt_chart hp).mdifferentiableAt (by simp))
    (contDiff_place.contMDiff.mdifferentiableAt (by simp))
  have hexp : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp := contMDiff_circleExp
  have hd : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod (𝓡 1))
      (Prod.map point Circle.exp) (spread q) :=
    ((contMDiffAt_point hw).mdifferentiableAt (by simp)).prodMap
      (hexp.mdifferentiableAt (by simp))
  refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq (f := solidProd.symm ∘
    Prod.map point Circle.exp ∘ spread) ?_ ?_
  · exact Manifold.Orientation.PreservesAt.comp
      ((CircleBordism.preserves_toProd disc).diffeomorph_symm _)
      (Manifold.Orientation.PreservesAt.comp (Manifold.Orientation.PreservesAt.prodMap
        (preservesAt_point hw) (Surface.preserves_circleExp _)
        ((contMDiffAt_point hw).mdifferentiableAt (by simp)) (hexp.mdifferentiableAt (by simp)))
        (preservesAt_spread q) hd (hasMFDerivAt_spread q).mdifferentiableAt)
      (solidProd.symm.mdifferentiable (by simp) _)
      (hd.comp q (hasMFDerivAt_spread q).mdifferentiableAt)
  · refine ((isOpen_lt continuous_const continuous_fst).eventually_mem hq).mono fun r hr => ?_
    show solidProd.symm (point (spread r).1, Circle.exp (spread r).2) = solidProd.symm _
    rw [spread_apply, across_place hr, dir_around_place hr]

/-! ### The cobordism -/

/-- The circle is over the centre of the disc. -/
theorem across_roundStrand (s : ℝ) : across (roundStrand s) = 0 := by
  have h : roundStrand s = place (0, 0, 2 * Real.pi * s) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [roundStrand, place]
  rw [h, across_place (by norm_num)]
  simp

/-- The circle runs once round the solid torus. -/
theorem dir_around_roundStrand (s : ℝ) :
    PlanarDomain.dir (around (roundStrand s)) = Circle.exp (2 * Real.pi * s) := by
  have h : roundStrand s = place (0, 0, 2 * Real.pi * s) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [roundStrand, place]
  rw [h, dir_around_place (by norm_num)]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The solid torus with its core, coloured by `X`, of weight `w`. -/
def solidTorus (X : C) (w : ℤ) :
    DGGPR.DecoratedCobordism (DGGPR.DecoratedSurface.empty : DGGPR.DecoratedSurface C)
      (DGGPR.DecoratedSurface.ofExtended flatTorusExtended) where
  toBordismB := solid
  graph :=
    { bottom := Boundary.empty
      top := Boundary.empty
      diagram := Diagram.roundAnnulus X true
      nhd := tube
      chart := fun _ => chart
      isOpen_nhd := isOpen_tube
      support_subset_nhd := by
        rintro p ⟨hp, -⟩
        rw [Diagram.roundAnnulus_support] at hp
        obtain ⟨s, rfl⟩ := hp
        simp [tube, across_roundStrand]
      contMDiffOn_chart := fun _ p hp => (contMDiffAt_chart hp).contMDiffWithinAt
      injOn_chart := fun _ => injOn_chart
      preservesAt_chart := fun _ p hp => preservesAt_chart hp
      bottom_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_bottom := fun p hp => (Set.notMem_empty p hp).elim
      top_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_top := fun p hp => (Set.notMem_empty p hp).elim }
  weight := w

/-- The graph is the circle over the centre of the disc. -/
theorem mem_support_solidTorus_iff (X : C) (w : ℤ) (x : solid.carrier) :
    x ∈ (solidTorus X w).graph.support ↔ val (solidProd x).1 = 0 := by
  constructor
  · rintro ((h | ⟨x, ⟨p, hp, -⟩, -⟩) | ⟨x, ⟨p, hp, -⟩, -⟩)
    · obtain ⟨h', p, ⟨hp, -⟩, rfl⟩ := mem_iUnion.1 h
      obtain ⟨s, rfl⟩ := (Diagram.roundAnnulus_support X true).subset hp
      show val (solidProd (solidProd.symm _)).1 = 0
      rw [solidProd.apply_symm_apply, across_roundStrand]
      exact val_point (by simp)
    · exact hp.elim
    · exact hp.elim
  · intro h
    obtain ⟨t, ht⟩ := Circle.exp_surjective (solidProd x).2
    have hs : roundStrand (t / (2 * Real.pi)) ∈
        (Diagram.roundAnnulus X true).support ∩ openCube :=
      ⟨(Diagram.roundAnnulus_support X true).superset (mem_range_self _),
        roundStrand_mem_openCube _⟩
    refine Or.inl (Or.inl (mem_iUnion.2 ⟨⟨_, (solidTorus X w).graph.support_subset_nhd hs⟩, _, hs,
      solidProd.injective ?_⟩))
    show solidProd (solidProd.symm _) = _
    rw [solidProd.apply_symm_apply, across_roundStrand, dir_around_roundStrand,
      mul_div_cancel₀ _ (by positivity), ht, ← h, point_val]
    rfl

/-- A continuous family of complex numbers of norm at most one is one of points of the disc. -/
theorem continuous_point_comp {Y : Type*} [TopologicalSpace Y] {f : Y → ℂ} (hf : Continuous f)
    (h : ∀ y, ‖f y‖ ≤ 1) : Continuous fun y => point (f y) :=
  isStandardDisc_val.1.isEmbedding.continuous_iff.2 (by
    rwa [show val ∘ (fun y => point (f y)) = f from funext fun y => val_point (h y)])

/-- The torus as the product of two circles. -/
abbrev torusProd : flatTorusExtended.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ Circle × Circle :=
  CircleChart.flat.prod

/-- Off the core the solid torus is the torus times `[0, 1)`. -/
theorem exists_homeomorph_compl (X : C) (w : ℤ) :
    ∃ h : {x : solid.carrier // x ∉ (solidTorus X w).graph.support} ≃ₜ
        {p : flatTorusExtended.surface.carrier // p ∉ DGGPR.MarkedPoint.pt ''
          (DGGPR.DecoratedSurface.ofExtended flatTorusExtended : DGGPR.DecoratedSurface C).marks} ×
            Ico (0 : ℝ) 1,
      ∀ x p, x.1 = solid.outEnd p.1 → h x = (p, ⟨0, le_rfl, zero_lt_one⟩) := by
  have hne : ∀ x : {x : solid.carrier // x ∉ (solidTorus X w).graph.support},
      val (solidProd x.1).1 ≠ 0 := fun x => fun h => x.2 ((mem_support_solidTorus_iff X w x.1).2 h)
  have hnorm : ∀ (c : Circle) (t : Ico (0 : ℝ) 1), ‖((1 - t.1 : ℝ) : ℂ) * c‖ = 1 - t.1 :=
    fun c t => by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [t.2.2])]
  have hle : ∀ (c : Circle) (t : Ico (0 : ℝ) 1), ‖((1 - t.1 : ℝ) : ℂ) * c‖ ≤ 1 := fun c t => by
    rw [hnorm]
    linarith [t.2.1]
  have hval : Continuous fun x : {x : solid.carrier // x ∉ (solidTorus X w).graph.support} =>
      val (solidProd x.1).1 :=
    isStandardDisc_val.1.continuous.comp (solidProd.continuous.comp continuous_subtype_val).fst
  refine ⟨{ toFun := fun x => (⟨torusProd.symm (PlanarDomain.dir (val (solidProd x.1).1),
                (solidProd x.1).2), fun h => by obtain ⟨p, hp, -⟩ := h; exact hp.elim⟩,
              ⟨1 - ‖val (solidProd x.1).1‖, by linarith [norm_val_le (solidProd x.1).1],
                by linarith [norm_pos_iff.2 (hne x)]⟩)
            invFun := fun y => ⟨solidProd.symm (point (((1 - y.2.1 : ℝ) : ℂ) * (torusProd y.1.1).1),
                (torusProd y.1.1).2), fun h => by
              rw [mem_support_solidTorus_iff, solidProd.apply_symm_apply, val_point (hle _ _),
                ← norm_eq_zero, hnorm] at h
              linarith [y.2.2.2]⟩
            left_inv := fun x => Subtype.ext (solidProd.injective ?_)
            right_inv := fun y => ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun x p hx => ?_⟩
  · show solidProd (solidProd.symm (point (((1 - (1 - ‖val (solidProd x.1).1‖) : ℝ) : ℂ) *
      (torusProd (torusProd.symm _)).1), (torusProd (torusProd.symm _)).2)) = solidProd x.1
    rw [solidProd.apply_symm_apply, torusProd.apply_symm_apply, sub_sub_cancel,
      PlanarDomain.norm_mul_dir (hne x), point_val]
  · obtain ⟨⟨p, hp⟩, t⟩ := y
    refine Prod.ext (Subtype.ext (torusProd.injective ?_)) (Subtype.ext ?_)
    · show torusProd (torusProd.symm (PlanarDomain.dir (val (solidProd (solidProd.symm _)).1),
        (solidProd (solidProd.symm _)).2)) = torusProd p
      rw [torusProd.apply_symm_apply, solidProd.apply_symm_apply, val_point (hle _ _),
        PlanarDomain.dir_mul_coe (by linarith [t.2.2])]
    · show 1 - ‖val (solidProd (solidProd.symm _)).1‖ = t.1
      rw [solidProd.apply_symm_apply, val_point (hle _ _), hnorm, sub_sub_cancel]
  · have hdir : Continuous fun x : {x : solid.carrier // x ∉ (solidTorus X w).graph.support} =>
        PlanarDomain.dir (val (solidProd x.1).1) := continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (f := fun x : {x : solid.carrier // x ∉ (solidTorus X w).graph.support} =>
        val (solidProd x.1).1) (PlanarDomain.contMDiffAt_dir (hne x)).continuousAt hval.continuousAt
    exact (Continuous.subtype_mk (torusProd.symm.continuous.comp
      (hdir.prodMk (solidProd.continuous.comp continuous_subtype_val).snd)) _).prodMk
      (Continuous.subtype_mk (continuous_const.sub hval.norm) _)
  · have hp : Continuous fun y : {p : flatTorusExtended.surface.carrier // p ∉
        DGGPR.MarkedPoint.pt '' (DGGPR.DecoratedSurface.ofExtended flatTorusExtended :
          DGGPR.DecoratedSurface C).marks} × Ico (0 : ℝ) 1 => torusProd y.1.1 :=
      torusProd.continuous.comp (continuous_subtype_val.comp continuous_fst)
    refine Continuous.subtype_mk (solidProd.symm.continuous.comp
      ((continuous_point_comp ?_ fun y => hle _ y.2).prodMk hp.snd)) _
    exact (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp
      continuous_snd))).mul (PlanarDomain.contMDiff_coe_circle.continuous.comp hp.fst)
  · have h0 : solidProd x.1 = (disc.outCollar (Manifold.halfLineMk 0, (torusProd p.1).1),
        (torusProd p.1).2) := by
      rw [hx]
      exact toProd_outCollar_prodCircleBordism disc CircleChart.empty.prod
        CircleChart.empty.isProd.1 CircleChart.flat.prod CircleChart.flat.isProd.1 _ _
    have h1 : val (solidProd x.1).1 = (torusProd p.1).1 := by
      rw [h0]
      refine (isStandardDisc_val.2.2 _).trans ?_
      simp [Manifold.halfLineMk]
    refine Prod.ext (Subtype.ext (torusProd.injective ?_)) (Subtype.ext ?_)
    · show torusProd (torusProd.symm (PlanarDomain.dir (val (solidProd x.1).1), _)) = _
      rw [torusProd.apply_symm_apply, h1, h0]
      refine Prod.ext ?_ rfl
      simpa using PlanarDomain.dir_mul_coe one_pos (torusProd p.1).1
    · show 1 - ‖val (solidProd x.1).1‖ = 0
      rw [h1, Circle.norm_coe, sub_self]

end FurtherTheory.SolidTorus

end
