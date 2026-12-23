/-
The Clifford torus is a non-integral surface for the singular flat bundle of the Hopf link.
-/
import Canon.Lemmas.InstantonFloer.CollarSurface
import Canon.Lemmas.InstantonFloer.HopfSingular.Sphere
import Canon.Lemmas.InstantonFloer.ThreeSphere
import Canon.Lemmas.InstantonFloer.TransverseSurface

/-!
# The Hopf link with its singular flat bundle

The singular flat bundle of the two complex coordinates of the three-sphere has no section over the
Clifford torus, on which both coordinates have the same absolute value: its holonomies along the two
circles of directions are half-turns about different axes.  So the bundle satisfies the non-integral
condition, and the three-sphere with the Hopf link and this bundle is an object of the category of
links with singular bundle data.

* `InstantonFloer.HopfSingular.cliffordTorus`: the Clifford torus.
* `InstantonFloer.HopfSingular.isTransverseSurface_cliffordTorus`: it is a closed surface off the
  link.
* `InstantonFloer.HopfSingular.not_exists_section`: the bundle has no section over it.
* `InstantonFloer.HopfSingular.nonIntegralCondition_hopfData`: the non-integral condition.
-/

open Metric Set Topology Filter

noncomputable section

namespace InstantonFloer.HopfSingular

/-! ### The Clifford torus -/

/-- The Clifford torus in the three-sphere: both complex coordinates have the same absolute
value. -/
def cliffordTorus : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  range fun p : Circle × Circle => solidTorus false (p.1, p.2)

/-- The collar of the Clifford torus: the quotient of the absolute values of the coordinates
varies. -/
def cliffordCollar (p : (Circle × Circle) × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  solidTorus false (p.1.1, (Real.exp p.2 : ℂ) * p.1.2)

/-- The collar is open in the sphere. -/
theorem isOpenEmbedding_cliffordCollar : IsOpenEmbedding cliffordCollar := by
  have h := isOpenEmbedding_polarCollar (ρ := Real.expOrderIso)
    Real.expOrderIso.toHomeomorph.isOpenEmbedding (Z := fun _ => 1) (W := fun _ => 1)
    continuous_const continuous_const
  refine (isOpenEmbedding_solidTorus false).comp (g := solidTorus false) ?_
  convert h using 2 with p
  simp

/-- The collar misses the zeros of the coordinates. -/
theorem cliffordCollar_notMem (p : (Circle × Circle) × ℝ) :
    cliffordCollar p ∉ hopfLink := by
  have hr : ((√(1 + ‖(Real.exp p.2 : ℂ) * p.1.2‖ ^ 2))⁻¹ : ℝ) ≠ 0 :=
    inv_ne_zero (sqrt_one_add_pos _).ne'
  intro hp
  obtain ⟨_ | _, h⟩ := (sphereCoordinates.mem_iff _).1 hp
  · refine absurd ((coord_solidTorus false _).symm.trans h) (mul_ne_zero ?_ (mul_ne_zero ?_ ?_))
    · exact Complex.ofReal_ne_zero.2 hr
    · exact Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)
    · exact p.1.2.coe_ne_zero
  · refine absurd ((coord_not_solidTorus false _).symm.trans h) (mul_ne_zero ?_ ?_)
    · exact Complex.ofReal_ne_zero.2 hr
    · exact p.1.1.coe_ne_zero

/-- The Clifford torus is the torus of the directions of the two coordinates. -/
def cliffordHomeo : Circle × Circle ≃ₜ cliffordTorus :=
  IsEmbedding.toHomeomorph (f := fun p : Circle × Circle => solidTorus false (p.1, p.2)) (by
    have h := isOpenEmbedding_cliffordCollar.isEmbedding.comp
      (isEmbedding_prodMkLeft (X := Circle × Circle) (0 : ℝ))
    convert h using 1
    funext p
    simp [cliffordCollar])

/-- **The Clifford torus is a closed surface off the Hopf link.** -/
theorem isTransverseSurface_cliffordTorus :
    IsTransverseSurface hopfLink cliffordTorus ∅ := by
  refine ⟨isCompact_range ?_, ?_, fun x => ?_,
    fun p => cliffordCollar (cliffordHomeo.symm p.1, p.2), ?_, fun x => ?_, ?_⟩
  · exact continuous_subtype_val.comp cliffordHomeo.continuous
  · exact nonempty_rOrientation_of_homeomorph (cliffordHomeo.symm.trans torusHomeo.symm)
      nonempty_rOrientation_torus
  · set p := cliffordHomeo.symm x
    refine ⟨cliffordHomeo ∘ Prod.map (fun t => p.1 * halfCircle t) (fun t => p.2 * halfCircle t) ∘
      Homeomorph.finTwoArrow ∘ EuclideanSpace.equiv (Fin 2) ℝ,
      cliffordHomeo.isOpenEmbedding.comp ((((Homeomorph.mulLeft p.1).isOpenEmbedding.comp
        isOpenEmbedding_halfCircle).prodMap ((Homeomorph.mulLeft p.2).isOpenEmbedding.comp
          isOpenEmbedding_halfCircle)).comp (Homeomorph.finTwoArrow.isOpenEmbedding.comp
            (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isOpenEmbedding)), 0, ?_⟩
    have h0 : halfCircle 0 = 1 := by rw [halfCircle, Real.arctan_zero, Circle.exp_zero]
    have h1 : (p.1 * halfCircle 0, p.2 * halfCircle 0) = p := by rw [h0, mul_one, mul_one]
    exact (congrArg cliffordHomeo h1).trans (cliffordHomeo.apply_symm_apply x)
  · exact isOpenEmbedding_cliffordCollar.comp
      (cliffordHomeo.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  · have h := congrArg Subtype.val (cliffordHomeo.apply_symm_apply x)
    refine Eq.trans ?_ h
    change solidTorus false (_, (Real.exp 0 : ℂ) * _) = solidTorus false (_, _)
    simp
  · rw [Finset.coe_empty, empty_prod]
    exact eq_empty_of_forall_notMem fun p hp => cliffordCollar_notMem _ hp

/-- The Clifford torus misses the zeros of the coordinates. -/
theorem notMem_link (x : cliffordTorus) : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉
    hopfLink := fun hx =>
  absurd ((isTransverseSurface_cliffordTorus.mem_iff x).2 hx) (Finset.notMem_empty x)

/-! ### There is no section over the torus -/

/-- The point of the Clifford torus whose coordinates have turned `x` and `y` times. -/
def torusPoint (q : ℝ × ℝ) : cliffordTorus :=
  cliffordHomeo (Circle.exp (2 * Real.pi * q.2), Circle.exp (2 * Real.pi * q.1))

/-- The point depends continuously on the numbers of turns. -/
theorem continuous_torusPoint : Continuous torusPoint := by
  unfold torusPoint
  fun_prop

/-- A full turn of the first coordinate gives the same point. -/
theorem torusPoint_add_one_left (x y : ℝ) : torusPoint (x + 1, y) = torusPoint (x, y) := by
  rw [torusPoint, torusPoint, mul_add, mul_one, Circle.exp_add_two_pi]

/-- A full turn of the second coordinate gives the same point. -/
theorem torusPoint_add_one_right (x y : ℝ) : torusPoint (x, y + 1) = torusPoint (x, y) := by
  rw [torusPoint, torusPoint, mul_add, mul_one, Circle.exp_add_two_pi]

/-- The square of the half turn. -/
theorem exp_pi_mul_sq (x : ℝ) : Circle.exp (Real.pi * x) ^ 2 = Circle.exp (2 * Real.pi * x) := by
  rw [← Circle.exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]

/-- Half a turn more gives the opposite point. -/
theorem exp_pi_mul_add_one (x : ℝ) :
    Circle.exp (Real.pi * (x + 1)) = -Circle.exp (Real.pi * x) := by
  refine Circle.ext ?_
  rw [mul_add, mul_one, Circle.exp_add, Circle.coe_neg, Circle.coe_mul, Circle.coe_exp Real.pi,
    Complex.exp_pi_mul_I, mul_neg_one]

/-- The direction of the first coordinate at the point of the torus. -/
theorem phase_torusPoint_false (q : ℝ × ℝ) :
    phase (sphereCoordinates.z false (torusPoint q)) = Circle.exp (Real.pi * q.1) ^ 2 := by
  rw [exp_pi_mul_sq]
  refine (congrArg phase (coord_solidTorus false _)).trans ?_
  rw [phase_ofReal_mul (inv_pos.2 (sqrt_one_add_pos _)), phase_coe]

/-- The direction of the second coordinate at the point of the torus. -/
theorem phase_torusPoint_true (q : ℝ × ℝ) :
    phase (sphereCoordinates.z true (torusPoint q)) = Circle.exp (Real.pi * q.2) ^ 2 := by
  rw [exp_pi_mul_sq]
  refine (congrArg phase (coord_not_solidTorus false _)).trans ?_
  rw [phase_ofReal_mul (inv_pos.2 (sqrt_one_add_pos _)), phase_coe]

/-- The quotient `±1` of the square root `e^{iπx}` of the first direction at a point of the torus by
its square root `half`, in terms of which the frames are given. -/
def signFalse (q : ℝ × ℝ) : Circle :=
  Circle.exp (Real.pi * q.1) * (half (phase (sphereCoordinates.z false (torusPoint q))))⁻¹

/-- The quotient `±1` of the square root `e^{iπy}` of the second direction by its square root
`half`. -/
def signTrue (q : ℝ × ℝ) : Circle :=
  Circle.exp (Real.pi * q.2) * (half (phase (sphereCoordinates.z true (torusPoint q))))⁻¹

/-- The section in the frame of the square roots that turn with the point. -/
def flatCoordinate (σ : cliffordTorus → sphereCoordinates.potentials.Total) (q : ℝ × ℝ) : SO3 :=
  axisRotation (signFalse q)⁻¹ *
    ((exchange * axisRotation (signTrue q) * exchange)⁻¹ * (σ (torusPoint q)).fr)

/-- A full turn of the first coordinate changes the frame by the half-turn about the first axis. -/
theorem flatCoordinate_add_one_left (σ : cliffordTorus → sphereCoordinates.potentials.Total)
    (x y : ℝ) : flatCoordinate σ (x + 1, y) = rotationPi * flatCoordinate σ (x, y) := by
  have h1 : signFalse (x + 1, y) = -1 * signFalse (x, y) := by
    simp only [signFalse, torusPoint_add_one_left, exp_pi_mul_add_one, neg_mul, one_mul]
  have h2 : signTrue (x + 1, y) = signTrue (x, y) := by
    simp only [signTrue, torusPoint_add_one_left]
  rw [flatCoordinate, h1, h2, torusPoint_add_one_left, mul_inv, axisRotation_mul, inv_neg, inv_one,
    axisRotation_neg_one, mul_assoc, flatCoordinate]

/-- A full turn of the second coordinate changes the frame by the half-turn about the second
axis. -/
theorem flatCoordinate_add_one_right (σ : cliffordTorus → sphereCoordinates.potentials.Total)
    (x y : ℝ) : flatCoordinate σ (x, y + 1) = TorusBundle.halfTurn * flatCoordinate σ (x, y) := by
  have h1 : signFalse (x, y + 1) = signFalse (x, y) := by
    simp only [signFalse, torusPoint_add_one_right]
  have h2 : signTrue (x, y + 1) = signTrue (x, y) * -1 := by
    simp only [signTrue, torusPoint_add_one_right, exp_pi_mul_add_one, neg_mul, mul_neg, mul_one]
  have h3 : exchange * axisRotation (signTrue (x, y) * -1) * exchange =
      exchange * axisRotation (signTrue (x, y)) * exchange * TorusBundle.halfTurn := by
    rw [axisRotation_mul, axisRotation_neg_one, ← exchange_mul_rotationPi_mul_exchange]
    simp only [mul_assoc]
    rw [← mul_assoc exchange exchange, exchange_mul_exchange, one_mul]
  have hε : signFalse (x, y) = 1 ∨ signFalse (x, y) = -1 :=
    mul_inv_eq_one_or (by rw [half_sq, phase_torusPoint_false])
  have h4 : axisRotation (signFalse (x, y))⁻¹ * TorusBundle.halfTurn⁻¹ =
      TorusBundle.halfTurn * axisRotation (signFalse (x, y))⁻¹ := by
    have h5 := exchange_conj_mul_comm (a := -1) (b := (signFalse (x, y))⁻¹) (Or.inr rfl)
      (hε.imp (fun h => by rw [h, inv_one]) fun h => by rw [h, inv_neg, inv_one])
    rw [axisRotation_neg_one, exchange_mul_rotationPi_mul_exchange] at h5
    rw [h5, inv_eq_of_mul_eq_one_left TorusBundle.halfTurn_mul_halfTurn]
  rw [flatCoordinate, h1, h2, h3, torusPoint_add_one_right,
    mul_inv_rev _ TorusBundle.halfTurn, mul_assoc TorusBundle.halfTurn⁻¹,
    ← mul_assoc (axisRotation _) TorusBundle.halfTurn⁻¹, h4, mul_assoc, flatCoordinate]

/-- A continuous section is continuous in the frame that turns with the point. -/
theorem continuous_flatCoordinate {σ : cliffordTorus → sphereCoordinates.potentials.Total}
    (hσ : Continuous σ) (hσp : ∀ x, (σ x).pt.proj = x) : Continuous (flatCoordinate σ) := by
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  have hb : ContinuousAt (fun q : ℝ × ℝ => Circle.exp (Real.pi * q.2)) q₀ := by fun_prop
  have hw : Circle.exp (Real.pi * q₀.2) ^ 2 ≠ -Circle.exp (Real.pi * q₀.2) ^ 2 := fun h =>
    Circle.neg_ne_self _ h.symm
  have hmem : (σ (torusPoint q₀)).pt ∈
      sphereCoordinates.baseSet false (Circle.exp (Real.pi * q₀.2)) := by
    refine sphereCoordinates.mem_baseSet_of_notMem ?_ ?_
    · rw [hσp]
      exact notMem_link _
    · rw [hσp]
      exact ⟨fun h => notMem_link _ ((sphereCoordinates.mem_iff _).2 ⟨true, h⟩),
        fun h => hw ((phase_torusPoint_true q₀).symm.trans h)⟩
  have hc : ContinuousAt (fun q => (axisRotation (Circle.exp (Real.pi * q.1))⁻¹) *
      ((sphereCoordinates.pot false (Circle.exp (Real.pi * q₀.2)) (σ (torusPoint q)).pt.proj)⁻¹ *
        (σ (torusPoint q)).fr)) q₀ := by
    refine ContinuousAt.mul (by fun_prop) ?_
    exact ContinuousAt.comp (f := fun q => σ (torusPoint q))
      (sphereCoordinates.potentials.continuousAt_coordinate (i := (false, _)) hmem)
      (hσ.comp continuous_torusPoint).continuousAt
  refine hc.congr ?_
  filter_upwards [hb.eventually (eventually_root_sq_eq _)] with q hq
  have h1 : sphereCoordinates.pot false (Circle.exp (Real.pi * q₀.2)) (σ (torusPoint q)).pt.proj =
      exchange * axisRotation (signTrue q) * exchange *
        (axisRotation (half (phase (sphereCoordinates.z false (torusPoint q)))))⁻¹ := by
    have h2 : sphereCoordinates.sheet false (Circle.exp (Real.pi * q₀.2)) (torusPoint q) =
        Circle.exp (Real.pi * q.2) :=
      (congrArg _ (phase_torusPoint_true q)).trans hq
    rw [hσp, Coordinates.pot, h2]
    exact congrArg (· * _) (one_mul _)
  rw [h1, flatCoordinate, mul_inv_rev, inv_inv, mul_assoc (axisRotation (half _)),
    ← mul_assoc (axisRotation (Circle.exp _)⁻¹), ← axisRotation_mul, signFalse, mul_inv, inv_inv]

/-- **The bundle has no section over the Clifford torus.** -/
theorem not_exists_section :
    ¬ ∃ σ : cliffordTorus → sphereCoordinates.potentials.Total, Continuous σ ∧
      ∀ x, (σ x).pt.proj = x := fun ⟨σ, hσ, hσp⟩ =>
  not_exists_continuous_klein_equivariant rotationPi TorusBundle.halfTurn rfl rfl
    ⟨flatCoordinate σ, continuous_flatCoordinate hσ hσp, flatCoordinate_add_one_left σ,
      flatCoordinate_add_one_right σ⟩

/-! ### The non-integral condition -/

/-- Singular bundle data on the three-sphere with the Hopf link: the singular flat bundle with
half-turns about two orthogonal axes as its holonomies round the two components. -/
def hopfData : SingularBundleData (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    hopfLink :=
  sphereCoordinates.data hasCharts_sphereCoordinates

/-- **The Clifford torus is a non-integral surface.** -/
theorem isNonIntegralSurface_hopfData : IsNonIntegralSurface hopfData cliffordTorus := by
  refine ⟨∅, isTransverseSurface_cliffordTorus, Or.inl ⟨rfl, ?_⟩⟩
  have : PreconnectedSpace cliffordTorus := cliffordHomeo.surjective.denseRange.preconnectedSpace
    cliffordHomeo.continuous
  have hsub : ∀ c d : ConnectedComponents cliffordTorus, c = d := by
    intro c d
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
    exact ConnectedComponents.coe_eq_coe'.2 (by
      rw [PreconnectedSpace.connectedComponent_eq_univ y]
      exact mem_univ x)
  have hset : {c : ConnectedComponents cliffordTorus |
      ¬ ∃ σ : ConnectedComponents.mk ⁻¹' {c} → hopfData.bundle.E, Continuous σ ∧
        ∀ x, (hopfData.bundle.proj (σ x)).proj = (x.1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} =
      {ConnectedComponents.mk (cliffordHomeo 1)} := by
    refine eq_singleton_iff_unique_mem.2 ⟨?_, fun c _ => hsub _ _⟩
    rintro ⟨σ, hσ, hσp⟩
    exact not_exists_section ⟨fun x => σ ⟨x, hsub _ _⟩, hσ.comp (continuous_id.subtype_mk _),
      fun x => hσp ⟨x, hsub _ _⟩⟩
  rw [hset, ncard_singleton]
  exact odd_one

/-- **The Hopf link with its singular flat bundle satisfies the non-integral condition.** -/
theorem nonIntegralCondition_hopfData : NonIntegralCondition hopfData :=
  ⟨_, isNonIntegralSurface_hopfData⟩

end InstantonFloer.HopfSingular
