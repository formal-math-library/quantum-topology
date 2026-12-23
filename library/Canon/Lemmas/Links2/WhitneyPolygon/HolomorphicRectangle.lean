/-
The holomorphic rectangle in the plane: a class of Whitney polygons with one holomorphic
representative.
-/
import Canon.Lemmas.Links2.WhitneyPolygon.ConformalRectangle
import Canon.Lemmas.Links2.WhitneyPolygon.Multiplicity
import Canon.Lemmas.Links2.WhitneyPolygon.PlanePolygon
import Canon.Lemmas.Links2.WhitneyPolygon.Represents

/-!
# The holomorphic rectangle

Let the sides of polygons lie on the lines through the sides of the rectangle with the corners `2`,
`2 - i`, `-i` and `0`.  There is one class of Whitney polygons that connect these corners.  By the
theorem of Riemann and Carathéodory it has exactly one holomorphic representative, and the
polygon has exactly one conformal type.

## Main results

* `Published2.WhitneyPolygon.polygonModuli_rectangle`: the moduli space has one point.
* `Published2.WhitneyPolygon.isPolygonIndex_rectangle`: the class has the index `-1`.
* `Published2.WhitneyPolygon.isPolygonMultiplicity_rectangle`: its multiplicities.
-/

open Complex Metric Set Filter Topology

open HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel

open FloerAnalysis.TriangleModel (single pt symDisk symDisk_apply planeSym exists_eq_symDisk)

open FloerAnalysis.QuarterDisc (complexFamily)

open scoped Real ContDiff Manifold

noncomputable section

namespace Published2.WhitneyPolygon

/-- The lines through the sides of the rectangle with the corners `2`, `2 - i`, `-i` and `0`, in
clockwise order from the right side on. -/
def rectangleSides : Fin 4 → Set ℂ :=
  ![{w | w.re = 2}, {w | w.im = -1}, {w | w.re = 0}, {w | w.im = 0}]

/-- The corners of the rectangle after the corner `2`, in clockwise order. -/
def rectangleCorners : Fin 3 → ℂ := ![2 - I, -I, 0]

/-- The vertices `-1`, `i`, `-i` and a fourth one between `-i` and `-1`. -/
def rectangleVertices (θ : ℝ) (hθ : θ ∈ Ioo (-π) (-(π / 2))) : PolygonVertices 3 where
  angle := ![π, π / 2, -(π / 2), θ, -π]
  strictAnti_angle := by
    have hπ := Real.pi_pos
    refine Fin.strictAnti_iff_succ_lt.2 fun i => ?_
    fin_cases i
    · change π / 2 < π
      linarith
    · change -(π / 2) < π / 2
      linarith
    · exact hθ.2
    · exact hθ.1
  angle_last := by
    change -π = π - 2 * π
    ring

/-- The inclusion of the plane in its first symmetric product is smooth. -/
theorem contMDiff_pt : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ pt := by
  intro w
  have hpt : ∀ w : ℂ, planeSym (fun _ : Fin 1 => w) = pt w := fun w =>
    CoefficientDiffeomorph.plane_apply 1 _
  have hc : Continuous pt := by
    refine (planeSym.continuous.comp (f := fun w : ℂ => fun _ : Fin 1 => w) (by fun_prop)).congr hpt
  have hmd (w : ℂ) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) pt w := by
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) (fun w : ℂ => fun _ : Fin 1 => w) w :=
      mdifferentiableAt_iff_differentiableAt.2 (by fun_prop)
    exact ((planeSym.mdifferentiable one_ne_zero _).comp w h1).congr_of_eventuallyEq
      (.of_forall fun v => (hpt v).symm)
  rw [contMDiffAt_iff_target]
  refine ⟨hc.continuousAt, ContDiffAt.contMDiffAt ?_⟩
  have hs : pt ⁻¹' (chartAt (Fin 1 → ℂ) (pt w)).source ∈ 𝓝 w :=
    hc.continuousAt.preimage_mem_nhds ((chartAt _ _).open_source.mem_nhds (mem_chart_source _ _))
  have ha : AnalyticAt ℂ (fun v => chartAt (Fin 1 → ℂ) (pt w) (pt v)) w := by
    refine DifferentiableOn.analyticAt (fun v hv => ?_) hs
    exact (mdifferentiableAt_iff_differentiableAt.1 ((mdifferentiableAt_atlas
      (chart_mem_atlas (Fin 1 → ℂ) (pt w)) hv).comp v (hmd v))).differentiableWithinAt
  simpa [extChartAt, Function.comp_def] using
    (ha.contDiffAt (n := (⊤ : ℕ∞))).restrict_scalars ℝ

/-- Multiplication by `i` on the symmetric product has square `-1`. -/
theorem complexFamily_apply_apply (z : ℂ) (p : SymmetricProductSpace ℂ 1)
    (v : TangentSpace 𝓘(ℝ, Fin 1 → ℂ) p) : complexFamily z p (complexFamily z p v) = -v := by
  change I • I • (show Fin 1 → ℂ from v) = -(show Fin 1 → ℂ from v)
  rw [smul_smul, I_mul_I, neg_one_smul]

variable {m : ℕ} {P : PolygonVertices m}

/-- A holomorphic polygon in the first symmetric product of the plane is holomorphic in the
plane. -/
theorem differentiableOn_of_isHolomorphicPolygon {T : Fin (m + 1) → Set (SymmetricProductSpace ℂ 1)}
    {x : Fin m → SymmetricProductSpace ℂ 1} {y : SymmetricProductSpace ℂ 1}
    {g : C(closedBall (0 : ℂ) 1, ℂ)}
    (h : IsHolomorphicPolygon 𝓘(ℝ, Fin 1 → ℂ) complexFamily P T x y (symDisk g)) :
    DifferentiableOn ℂ (diskExtension g) (ball 0 1) := by
  obtain ⟨-, -, f, hf, hs, hJ⟩ := h
  have hball : ball (0 : ℂ) 1 ⊆ closedBall 0 1 \ range fun j => exp (P.angle j * I) := fun z hz =>
    ⟨ball_subset_closedBall hz, by
      rintro ⟨j, rfl⟩
      simp [norm_exp_ofReal_mul_I] at hz⟩
  have e : EqOn (diskExtension (symDisk g)) f (ball 0 1) := fun z hz =>
    (dif_pos (ball_subset_closedBall hz)).trans (hf ⟨z, ball_subset_closedBall hz⟩).symm
  have hol : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI (symDisk g) := by
    refine ⟨(hs.mono hball).congr e, fun z hz => ?_⟩
    rw [(eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) e).mfderiv_eq]
    exact hJ z hz
  intro z hz
  have hz' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) (diskExtension (symDisk g)) z :=
    mdifferentiableAt_iff_target.2
      ⟨(MultiplicityUnique.continuousOn_diskExtension _).continuousAt
          (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall),
        mdifferentiableAt_iff_differentiableAt.2
          (StandardDisk.differentiableAt_chartAt_comp hol hz (mem_chart_source _ _))⟩
  have h1 := (planeSym.symm.mdifferentiable one_ne_zero _).comp z hz'
  have h2 : (planeSym.symm ∘ diskExtension (symDisk g)) = fun t _ => diskExtension g t := by
    funext t k
    rw [Function.comp_apply, symDisk, MaslovTransport.diskExtension_comp, diskExtension_planeDisk]
    exact congrFun (planeSym.symm_apply_apply (fun _ => diskExtension g t)) k
  rw [h2, mdifferentiableAt_iff_differentiableAt] at h1
  exact (differentiableAt_pi.1 h1 0).differentiableWithinAt

/-- A polygon in the plane that is holomorphic inside and smooth off the vertices is a holomorphic
polygon in the first symmetric product. -/
theorem isHolomorphicPolygon_symDisk {A : Fin (m + 1) → Set ℂ} {x : Fin m → ℂ} {y : ℂ}
    {g : C(closedBall (0 : ℂ) 1, ℂ)} (h : IsWhitneyPolygon P A x y g) {f : ℂ → ℂ}
    (hf : ∀ z : closedBall (0 : ℂ) 1, f z = g z) (hd : DifferentiableOn ℂ f (ball 0 1))
    (hs : ContDiffOn ℝ ∞ f (closedBall 0 1 \ range fun j => exp (P.angle j * I))) :
    IsHolomorphicPolygon 𝓘(ℝ, Fin 1 → ℂ) complexFamily P (fun j => torus (single (A j)))
      (fun i => pt (x i)) (pt y) (symDisk g) := by
  have hfc : ContinuousOn f (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact g.continuous.congr fun z => (hf z).symm
  obtain ⟨u, hu, hol⟩ := FloerAnalysis.exists_productDisc (S := ℂ) (d := 1) (Ψ := fun _ => f)
    (fun _ => hfc) fun _ z hz => mdifferentiableAt_iff_differentiableAt.2
      (hd.differentiableAt (isOpen_ball.mem_nhds hz))
  obtain rfl : u = symDisk g := ContinuousMap.ext fun z => by
    rw [hu, symDisk_apply, hf]
    rfl
  refine ⟨isWhitneyPolygon_symDisk_iff.2 h, fun z _ => complexFamily_apply_apply z,
    fun z => pt (f z), fun z => (congrArg pt (hf z)).trans (symDisk_apply g z).symm,
    fun z hz => (contMDiff_pt (f z)).comp_contMDiffWithinAt z (hs z hz).contMDiffWithinAt,
    fun z hz => ?_⟩
  have e : EqOn (diskExtension (symDisk g)) (fun z => pt (f z)) (ball 0 1) := fun z hz =>
    (dif_pos (ball_subset_closedBall hz)).trans
      ((hu ⟨z, ball_subset_closedBall hz⟩).trans rfl)
  have := hol.2 z hz
  rw [(eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) e).mfderiv_eq] at this
  exact this

/-- The conformal map onto the rectangle. -/
def rectangleDisk : C(closedBall (0 : ℂ) 1, ℂ) :=
  ⟨fun z => conformalRectangle z,
    conformalRectangle_spec.2.1.comp_continuous (by fun_prop) fun z => z.2⟩

/-- The vertices of the conformal rectangle. -/
def conformalVertices : PolygonVertices 3 := rectangleVertices fourthAngle conformalRectangle_spec.1

/-- The conformal map is a Whitney polygon. -/
theorem isWhitneyPolygon_rectangleDisk :
    IsWhitneyPolygon conformalVertices rectangleSides rectangleCorners 2 rectangleDisk := by
  obtain ⟨hθ, -, -, -, -, h0, h1, h2, h3⟩ := conformalRectangle_spec
  obtain ⟨v1, v2, v3⟩ := conformalRectangle_corners
  have e1 : exp ((π / 2 : ℝ) * I) = I := by simp [exp_pi_div_two_mul_I]
  refine ⟨fun z hz => ?_, fun i z hz => ?_, fun j t ht z hz => ?_⟩
  · change conformalRectangle z = 2
    rw [hz]
    change conformalRectangle (exp (π * I)) = 2
    rw [exp_pi_mul_I, v1]
  · change conformalRectangle z = _
    rw [hz]
    fin_cases i
    · change conformalRectangle (exp ((π / 2 : ℝ) * I)) = 2 - I
      rw [e1, v2]
    · change conformalRectangle (exp ((-(π / 2) : ℝ) * I)) = -I
      rw [ModelDisk.exp_neg_pi_div_two_mul_I, v3]
    · change conformalRectangle (exp ((fourthAngle : ℝ) * I)) = 0
      exact Complex.ext (h2 _ ⟨le_rfl, hθ.2.le⟩) (h3 _ ⟨hθ.1.le, le_rfl⟩)
  · change conformalRectangle z ∈ _
    rw [hz]
    fin_cases j
    exacts [h0 t ht, h1 t ht, h2 t ht, h3 t ht]

/-- The conformal map is smooth off the vertices. -/
theorem contDiffOn_conformalRectangle : ContDiffOn ℝ ∞ conformalRectangle
    (closedBall 0 1 \ range fun j => exp (conformalVertices.angle j * I)) := by
  obtain ⟨hθ, hc, -, hd, -, h0, h1, h2, h3⟩ := conformalRectangle_spec
  intro z hz
  rcases (mem_closedBall_zero_iff.1 hz.1).lt_or_eq with hz1 | hz1
  · exact (((hd.analyticAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz1))).contDiffAt
      (n := (⊤ : ℕ∞))).restrict_scalars ℝ).contDiffWithinAt
  · -- a point of an open side
    have hza {w : ℂ} (hw : ‖w‖ = 1) : exp (arg w * I) = w := by
      have := norm_mul_exp_arg_mul_I w
      rwa [hw, ofReal_one, one_mul] at this
    have hne (j : Fin 5) : arg z ≠ conformalVertices.angle j := fun h =>
      hz.2 ⟨j, by beta_reduce; rw [← h, hza hz1]⟩
    have n0 : arg z ≠ π := hne 0
    have n1 : arg z ≠ π / 2 := hne 1
    have n2 : arg z ≠ -(π / 2) := hne 2
    have n3 : arg z ≠ fourthAngle := hne 3
    have hslit : z ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨n0, by rintro rfl; simp at hz1⟩
    have key {l u b : ℝ} {a : ℂ} (ha : a ≠ 0) (ht : arg z ∈ Ioo l u)
        (hl : ∀ t ∈ Icc l u, (a * conformalRectangle (exp (t * I))).im = b) :
        ContDiffWithinAt ℝ ∞ conformalRectangle (closedBall 0 1) z := by
      refine contDiffWithinAt_of_line hc hd hz1 ha (b := b) ?_
      filter_upwards [(continuousAt_arg hslit).eventually (isOpen_Ioo.mem_nhds ht)] with w hw hw1
      rw [← hza hw1]
      exact hl _ (Ioo_subset_Icc_self hw)
    refine ContDiffWithinAt.mono ?_ sdiff_subset
    rcases lt_or_gt_of_ne n2 with h | h
    · rcases lt_or_gt_of_ne n3 with h' | h'
      · exact key (b := 0) one_ne_zero ⟨neg_pi_lt_arg z, h'⟩ fun t ht => by rw [one_mul, h3 t ht]
      · exact key (b := 0) I_ne_zero ⟨h', h⟩ fun t ht => by rw [I_mul_im, h2 t ht]
    · rcases lt_or_gt_of_ne n1 with h' | h'
      · exact key one_ne_zero ⟨h, h'⟩ fun t ht => by rw [one_mul, h1 t ht]
      · exact key I_ne_zero ⟨h', (arg_le_pi z).lt_of_ne n0⟩ fun t ht => by rw [I_mul_im, h0 t ht]

/-- Between lines there is one class at most. -/
theorem subsingleton_polygonClass {A : Fin (m + 1) → Set ℂ} (hA : ∀ j, Convex ℝ (A j))
    (x : Fin m → ℂ) (y : ℂ) :
    Subsingleton (PolygonClass P (fun j => torus (single (A j))) (fun i => pt (x i)) (pt y)) := by
  refine ⟨fun φ ψ => ?_⟩
  obtain ⟨⟨U, hU⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨⟨V, hV⟩, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨u, rfl⟩ := exists_eq_symDisk U
  obtain ⟨v, rfl⟩ := exists_eq_symDisk V
  have hu := isWhitneyPolygon_symDisk_iff.1 hU
  have hv := isWhitneyPolygon_symDisk_iff.1 hV
  let H := ContinuousMap.Homotopy.affine u v
  refine Quot.sound ⟨{
    toFun := fun p => pt (H p)
    continuous_toFun := contMDiff_pt.continuous.comp H.continuous
    map_zero_left := fun z => by rw [H.apply_zero, symDisk_apply]
    map_one_left := fun z => by rw [H.apply_one, symDisk_apply]
    prop' := fun t => ?_ }⟩
  have h : IsWhitneyPolygon P A x y (H.curry t) := by
    refine ⟨fun z hz => ?_, fun i z hz => ?_, fun j s hs z hz => ?_⟩
    · change AffineMap.lineMap (u z) (v z) (t : ℝ) = y
      rw [hu.1 z hz, hv.1 z hz, AffineMap.lineMap_same_apply]
    · change AffineMap.lineMap (u z) (v z) (t : ℝ) = x i
      rw [hu.2.1 i z hz, hv.2.1 i z hz, AffineMap.lineMap_same_apply]
    · exact (hA j).lineMap_mem (hu.2.2 j s hs z hz) (hv.2.2 j s hs z hz) t.2
  have h' := isWhitneyPolygon_symDisk_iff.2 h
  exact ⟨fun z hz => (symDisk_apply _ z).symm.trans (h'.1 z hz),
    fun i z hz => (symDisk_apply _ z).symm.trans (h'.2.1 i z hz),
    fun j s hs z hz => by
      have := h'.2.2 j s hs z hz
      rw [symDisk_apply] at this
      exact this⟩

/-- The lines are convex. -/
theorem convex_rectangleSides (j : Fin 4) : Convex ℝ (rectangleSides j) := by
  fin_cases j
  exacts [(convex_singleton (2 : ℝ)).linear_preimage reLm,
    (convex_singleton (-1 : ℝ)).linear_preimage imLm,
    (convex_singleton (0 : ℝ)).linear_preimage reLm,
    (convex_singleton (0 : ℝ)).linear_preimage imLm]

/-- Classes of rectangles between the lines through the sides of the rectangle, which connect its
corners. -/
abbrev RectangleClass (θ : ℝ) (hθ : θ ∈ Ioo (-π) (-(π / 2))) : Type :=
  PolygonClass (rectangleVertices θ hθ) (fun j => torus (single (rectangleSides j)))
    (fun i => pt (rectangleCorners i)) (pt 2)

/-- A class of rectangles on the sides of the rectangle has exactly one holomorphic
representative, of exactly one conformal type. -/
theorem polygonModuli_rectangle {θ : ℝ} {hθ : θ ∈ Ioo (-π) (-(π / 2))} (φ : RectangleClass θ hθ) :
    polygonModuli 𝓘(ℝ, Fin 1 → ℂ) (fun _ => complexFamily) φ =
      {(conformalVertices, symDisk rectangleDisk)} := by
  have hsub := subsingleton_polygonClass (P := rectangleVertices θ hθ) convex_rectangleSides
    rectangleCorners 2
  have hπ := Real.pi_pos
  obtain ⟨hθ₀, hFc, hFi, hFd, -, -, -, h2, h3⟩ := conformalRectangle_spec
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨fun i hi => ?_, ?_, ?_⟩, ?_⟩
  · fin_cases i
    exacts [rfl, rfl, rfl, absurd hi (by decide), absurd hi (by decide)]
  · exact isHolomorphicPolygon_symDisk isWhitneyPolygon_rectangleDisk (fun _ => rfl) hFd
      contDiffOn_conformalRectangle
  · exact isPolygonRepresentative_iff.2
      ⟨isWhitneyPolygon_symDisk_iff.2 isWhitneyPolygon_rectangleDisk, Subsingleton.elim _ _⟩
  · rintro ⟨Q, U⟩ ⟨hQ, hU, -⟩
    obtain ⟨g, rfl⟩ := exists_eq_symDisk U
    have hg := isWhitneyPolygon_symDisk_iff.1 hU.1
    have hgd := differentiableOn_of_isHolomorphicPolygon hU
    have q0 : Q.angle 0 = π := hQ 0 (by decide)
    have q1 : Q.angle 1 = π / 2 := hQ 1 (by decide)
    have q2 : Q.angle 2 = -(π / 2) := hQ 2 (by decide)
    have q4 : Q.angle 4 = -π := (Q.angle_last.trans (by rw [q0]; ring) : _)
    have q32 : Q.angle 3 < Q.angle 2 := Q.strictAnti_angle (by decide)
    have q43 : Q.angle 4 < Q.angle 3 := Q.strictAnti_angle (by decide)
    have hext (z : closedBall (0 : ℂ) 1) : diskExtension g z = g z := dif_pos z.2
    have hcb {z : ℂ} (hz : ‖z‖ = 1) : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    have hza {w : ℂ} (hw : ‖w‖ = 1) : w = exp (arg w * I) := by
      have := norm_mul_exp_arg_mul_I w
      rw [hw, ofReal_one, one_mul] at this
      exact this.symm
    have hside (j : Fin 4) {z : ℂ} (hz : ‖z‖ = 1)
        (h : arg z ∈ Icc (Q.angle j.succ) (Q.angle j.castSucc)) :
        diskExtension g z ∈ rectangleSides j :=
      (hext ⟨z, hcb hz⟩).symm ▸ hg.2.2 j _ h ⟨z, hcb hz⟩ (hza hz)
    have heq : EqOn (diskExtension g) conformalRectangle (closedBall 0 1) := by
      refine eqOn_conformalRectangle (MaslovTransport.continuousOn_diskExtension g) hgd
        (fun z hz h => ?_) (fun z hz h => ?_) ?_ ?_ ?_
      · have := abs_le.1 (abs_arg_le_pi_div_two_iff.2 h)
        exact hside 1 hz ⟨q2.trans_le this.1, this.2.trans_eq q1.symm⟩
      · have h' : π / 2 ≤ |arg z| := not_lt.1 fun h' => (abs_arg_lt_pi_div_two_iff.1 h').elim
          h.not_gt fun h => by simp [h] at hz
        rcases le_abs.1 h' with h' | h'
        · exact Or.inl (hside 0 hz ⟨q1.trans_le h', (arg_le_pi z).trans_eq q0.symm⟩)
        · rcases le_total (Q.angle 3) (arg z) with h4 | h4
          · exact Or.inr (Or.inl (hside 2 hz ⟨h4, (le_neg.1 h').trans_eq q2.symm⟩))
          · exact Or.inr (Or.inr (hside 3 hz ⟨q4.trans_le (neg_pi_lt_arg z).le, h4⟩))
      · refine (hext ⟨-1, hcb (by simp)⟩).trans (hg.1 _ ?_)
        rw [q0, exp_pi_mul_I]
      · refine (hext ⟨I, hcb (by simp)⟩).trans (hg.2.1 0 _ ?_)
        change I = exp (Q.angle 1 * I)
        rw [q1]
        simp [exp_pi_div_two_mul_I]
      · refine (hext ⟨-I, hcb (by simp)⟩).trans (hg.2.1 1 _ ?_)
        change -I = exp (Q.angle 2 * I)
        rw [q2, ModelDisk.exp_neg_pi_div_two_mul_I]
    have hgF : g = rectangleDisk := ContinuousMap.ext fun z => (hext z).symm.trans (heq z.2)
    have q3 : Q.angle 3 = fourthAngle := by
      have e1 : conformalRectangle (exp (Q.angle 3 * I)) = 0 :=
        (heq (circlePt (Q.angle 3)).2).symm.trans ((hext _).trans (hg.2.1 2 (circlePt _) rfl))
      have e2 : conformalRectangle (exp (fourthAngle * I)) = 0 :=
        Complex.ext (h2 _ ⟨le_rfl, hθ₀.2.le⟩) (h3 _ ⟨hθ₀.1.le, le_rfl⟩)
      refine Circle.exp_injOn_Ioc (a := -π) (b := π) (by linarith) ⟨by linarith, by linarith⟩
        ⟨hθ₀.1, by linarith [hθ₀.2]⟩ (Circle.ext ?_)
      rw [Circle.coe_exp, Circle.coe_exp]
      exact hFi (circlePt _).2 (circlePt _).2 (e1.trans e2.symm)
    refine Prod.ext ?_ (congrArg symDisk hgF)
    obtain ⟨a, ha, ha'⟩ := Q
    have : a = conformalVertices.angle := funext fun i => by
      fin_cases i
      exacts [q0, q1, q2, q3, q4]
    subst this
    rfl

/-- The lines through the sides of the rectangle with their directions: down, to the left, up, to
the right. -/
theorem rectangleSides_eq (j : Fin 4) : rectangleSides j =
    line ((![2, -I, 0, 0] : Fin 4 → ℂ) j) (-(((j : ℕ) + 1 : ℝ) * (π / 2))) := by
  have e1 : exp ((-(π / 2) : ℝ) * I) = -I := ModelDisk.exp_neg_pi_div_two_mul_I
  have e2 : exp ((-π : ℝ) * I) = -1 := by
    rw [ofReal_neg, neg_mul, exp_neg, exp_pi_mul_I]
    norm_num
  have e3 : exp ((-(3 * (π / 2)) : ℝ) * I) = I := by
    rw [show (-(3 * (π / 2)) : ℝ) = π / 2 - 2 * π by ring, ← Circle.coe_exp, Circle.exp_sub_two_pi,
      Circle.coe_exp, ← coe_circlePt, coe_circlePt_pi_div_two]
  have e4 : exp ((-(2 * π) : ℝ) * I) = 1 := by
    rw [show (-(2 * π) : ℝ) = 0 - 2 * π by ring, ← Circle.coe_exp, Circle.exp_sub_two_pi,
      Circle.coe_exp]
    simp
  ext w
  fin_cases j
  · change w.re = 2 ↔ ∃ r : ℝ, (2 : ℂ) + r * exp (((-((((0 : ℕ) : ℝ) + 1) * (π / 2)) : ℝ) : ℂ) *
      I) = w
    rw [show -((((0 : ℕ) : ℝ) + 1) * (π / 2)) = -(π / 2) by push_cast; ring, e1]
    exact ⟨fun h => ⟨-w.im, Complex.ext (by simp [h]) (by simp)⟩, fun ⟨r, hr⟩ => by simp [← hr]⟩
  · change w.im = -1 ↔ ∃ r : ℝ, (-I : ℂ) + r * exp (((-((((1 : ℕ) : ℝ) + 1) * (π / 2)) : ℝ) : ℂ) *
      I) = w
    rw [show -((((1 : ℕ) : ℝ) + 1) * (π / 2)) = -π by push_cast; ring, e2]
    exact ⟨fun h => ⟨-w.re, Complex.ext (by simp) (by simp [h])⟩, fun ⟨r, hr⟩ => by simp [← hr]⟩
  · change w.re = 0 ↔ ∃ r : ℝ, (0 : ℂ) + r * exp (((-((((2 : ℕ) : ℝ) + 1) * (π / 2)) : ℝ) : ℂ) *
      I) = w
    rw [show -((((2 : ℕ) : ℝ) + 1) * (π / 2)) = -(3 * (π / 2)) by push_cast; ring, e3]
    exact ⟨fun h => ⟨w.im, Complex.ext (by simp [h]) (by simp)⟩, fun ⟨r, hr⟩ => by simp [← hr]⟩
  · change w.im = 0 ↔ ∃ r : ℝ, (0 : ℂ) + r * exp (((-((((3 : ℕ) : ℝ) + 1) * (π / 2)) : ℝ) : ℂ) *
      I) = w
    rw [show -((((3 : ℕ) : ℝ) + 1) * (π / 2)) = -(2 * π) by push_cast; ring, e4]
    exact ⟨fun h => ⟨w.re, Complex.ext (by simp) (by simp [h])⟩, fun ⟨r, hr⟩ => by simp [← hr]⟩

/-- A class of rectangles on the sides of the rectangle has the index `-1` and no other. -/
theorem isPolygonIndex_rectangle {θ : ℝ} {hθ : θ ∈ Ioo (-π) (-(π / 2))} (φ : RectangleClass θ hθ)
    (μ : ℤ) : IsPolygonIndex (fun j => single (rectangleSides j)) φ μ ↔ μ = -1 := by
  have hπ := Real.pi_pos
  have key {u : C(closedBall (0 : ℂ) 1, ℂ)}
      (hu : IsWhitneyPolygon (rectangleVertices θ hθ) rectangleSides rectangleCorners 2 u) (μ : ℤ) :
      HasPolygonIndex SymmetricProductSpace.mk (rectangleVertices θ hθ)
        (fun j => single (rectangleSides j)) (fun i => pt (rectangleCorners i)) (pt 2)
        (symDisk u) μ ↔ μ = -1 := by
    rw [hasPolygonIndex_symDisk_iff]
    have e := funext rectangleSides_eq
    rw [e] at hu ⊢
    rw [hasPolygonIndex_lines_iff hu (Θ := fun _ => π / 2) (Θy := π / 2)
      (fun _ => ⟨by linarith, by linarith⟩) ⟨by linarith, by linarith⟩
      (fun i => ⟨-1, by rw [Fin.val_castSucc, Fin.val_succ]; push_cast; ring⟩)
      ⟨-2, by simp; ring⟩]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    constructor
    · intro h
      have h1 : π * (μ : ℝ) = π * (-1) := by
        rw [h]
        push_cast
        ring
      exact_mod_cast mul_left_cancel₀ Real.pi_ne_zero h1
    · rintro rfl
      push_cast
      ring
  obtain ⟨⟨U, hU⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨u, rfl⟩ := exists_eq_symDisk U
  constructor
  · rintro ⟨U', hU', -, hμ⟩
    obtain ⟨u', rfl⟩ := exists_eq_symDisk U'
    exact (key (isWhitneyPolygon_symDisk_iff.1 hU') μ).1 hμ
  · rintro rfl
    exact ⟨_, hU, rfl, (key (isWhitneyPolygon_symDisk_iff.1 hU) (-1)).2 rfl⟩

/-- The vertices of a polygon can be moved without a change of the polygon in a smaller disk. -/
theorem exists_polygon_eqOn {X : Type*} [TopologicalSpace X] {Q : PolygonVertices m}
    {T : Fin (m + 1) → Set X} {x : Fin m → X} {y : X} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyPolygon Q T x y u) (P : PolygonVertices m) {r : ℝ} (hr : r < 1) :
    ∃ v, IsWhitneyPolygon P T x y v ∧ ∀ z : closedBall (0 : ℂ) 1, ∃ w : closedBall (0 : ℂ) 1,
      ‖(w : ℂ)‖ = ‖(z : ℂ)‖ ∧ v z = u w ∧ (‖(z : ℂ)‖ ≤ r → w = z) := by
  set K := displacement (interp P Q) (P.angle (Fin.last (m + 1)))
  have hK := continuous_displacement (continuous_interp P Q) (interp_add_two_pi P Q)
  set s : ℝ → ℝ := fun t => max 0 ((t - r) / (1 - r))
  have hs : Continuous s := continuous_const.max ((continuous_id.sub continuous_const).div_const _)
  have hc : Continuous fun z : closedBall (0 : ℂ) 1 => turn K (s ‖(z : ℂ)‖) z :=
    (continuous_turn hK).comp ((hs.comp (continuous_norm.comp continuous_subtype_val)).prodMk
      continuous_subtype_val)
  have hm (z : closedBall (0 : ℂ) 1) : turn K (s ‖(z : ℂ)‖) z ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_turn]
    exact mem_closedBall_zero_iff.1 z.2
  let D : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨_, hm z⟩, Continuous.subtype_mk hc hm⟩
  have hD1 (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1) : D z = moveMap P Q z := by
    refine Subtype.ext ?_
    change turn K (s ‖(z : ℂ)‖) z = turn K 1 z
    have : s 1 = 1 := by
      simp only [s]
      rw [div_self (by linarith), max_eq_right zero_le_one]
    rw [hz, this]
  have hv := comp_moveMap (P := P) hu
  have hn {z : closedBall (0 : ℂ) 1} {t : ℝ} (hz : (z : ℂ) = exp (t * I)) : ‖(z : ℂ)‖ = 1 := by
    rw [hz, norm_exp_ofReal_mul_I]
  refine ⟨u.comp D, ⟨fun z hz => ?_, fun i z hz => ?_, fun j t ht z hz => ?_⟩, fun z =>
    ⟨D z, norm_turn _ _ _, rfl, fun hz => Subtype.ext ?_⟩⟩
  · rw [ContinuousMap.comp_apply, hD1 z (hn hz)]
    exact hv.1 z hz
  · rw [ContinuousMap.comp_apply, hD1 z (hn hz)]
    exact hv.2.1 i z hz
  · rw [ContinuousMap.comp_apply, hD1 z (hn hz)]
    exact hv.2.2 j t ht z hz
  · change turn K (s ‖(z : ℂ)‖) z = z
    have : s ‖(z : ℂ)‖ = 0 :=
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    rw [this]
    simp [turn]

/-- Off the lines a class of rectangles on the sides of the rectangle has the multiplicity one
inside and zero outside. -/
theorem isPolygonMultiplicity_rectangle {θ : ℝ} {hθ : θ ∈ Ioo (-π) (-(π / 2))}
    (φ : RectangleClass θ hθ) {p : ℂ} (hp : ∀ j, p ∉ rectangleSides j)
    [Decidable (p ∈ Ioo (0 : ℝ) 2 ×ℂ Ioo (-1 : ℝ) 0)] (n : ℤ) :
    IsPolygonMultiplicity p φ n ↔ n = if p ∈ Ioo (0 : ℝ) 2 ×ℂ Ioo (-1 : ℝ) 0 then 1 else 0 := by
  have hsub := subsingleton_polygonClass (P := rectangleVertices θ hθ) convex_rectangleSides
    rectangleCorners 2
  obtain ⟨-, hFc, hFi, hFd, him, -⟩ := conformalRectangle_spec
  suffices h : ∃ v, IsWhitneyPolygon (rectangleVertices θ hθ) rectangleSides rectangleCorners 2 v ∧
      HasMultiplicity (fun p : Fin 1 → ℂ => p) p (planeDisk v)
        (if p ∈ Ioo (0 : ℝ) 2 ×ℂ Ioo (-1 : ℝ) 0 then 1 else 0) by
    obtain ⟨v, hv, hn⟩ := h
    have h' : IsPolygonMultiplicity p φ (if p ∈ Ioo (0 : ℝ) 2 ×ℂ Ioo (-1 : ℝ) 0 then 1 else 0) :=
      ⟨_, isWhitneyPolygon_symDisk_iff.2 hv, hsub.elim _ φ,
        FloerAnalysis.TriangleModel.hasMultiplicity_symDisk_iff.2 hn⟩
    exact ⟨fun h => isPolygonMultiplicity_unique (fun j _ => hp j) h h', fun h => h ▸ h'⟩
  split_ifs with hpin
  · obtain ⟨q, hq, rfl⟩ := him.symm ▸ hpin
    have hq1 := mem_ball_zero_iff.1 hq
    obtain ⟨r, hqr, hr⟩ := exists_between hq1
    obtain ⟨v, hv, hvw⟩ := exists_polygon_eqOn isWhitneyPolygon_rectangleDisk
      (rectangleVertices θ hθ) hr
    have hnear : ∀ z ∈ closedBall (0 : ℂ) 1, ‖z‖ ≤ r → diskExtension v z = conformalRectangle z :=
      fun z hz hzr => by
        obtain ⟨w, -, hw, hw'⟩ := hvw ⟨z, hz⟩
        rw [diskExtension, dif_pos hz, hw, hw' hzr]
        rfl
    refine ⟨v, hv, (hasMultiplicity_iff_of_crossing hq1 (fun z hz => ⟨fun h => ?_, ?_⟩)
      (L := deriv conformalRectangle q • ContinuousLinearMap.id ℝ ℂ) ?_ (.inl rfl) ?_).2 rfl⟩
    · obtain ⟨w, hwn, hw, hw'⟩ := hvw ⟨z, hz⟩
      rw [diskExtension, dif_pos hz, hw] at h
      have hwq : (w : ℂ) = q := hFi w.2 (ball_subset_closedBall hq) h
      have hzr : ‖z‖ ≤ r := by
        rw [← show ‖(w : ℂ)‖ = ‖z‖ from hwn, hwq]
        exact hqr.le
      rw [hw' hzr] at hwq
      exact hwq
    · rintro rfl
      exact hnear _ hz hqr.le
    · have hd := (hFd.differentiableAt (isOpen_ball.mem_nhds hq)).hasDerivAt.hasFDerivAt
      refine ((hd.restrictScalars ℝ).congr_fderiv (by ext; simp [mul_comm])).congr_of_eventuallyEq
        ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hqr)] with z hz
      have hzr := mem_ball_zero_iff.1 hz
      exact hnear z (mem_closedBall_zero_iff.2 (hzr.trans hr).le) hzr.le
    · rw [clm_det_smul]
      simp [ContinuousLinearMap.det, normSq_pos,
        StableMappingClass.Moduli.deriv_ne_zero_of_injOn isOpen_ball hFd
          (hFi.mono ball_subset_closedBall) hq]
  · obtain ⟨v, hv, hvw⟩ := exists_polygon_eqOn isWhitneyPolygon_rectangleDisk
      (rectangleVertices θ hθ) zero_lt_one
    refine ⟨v, hv, (hasMultiplicity_iff_of_forall_ne fun z hz => hpin ?_).2 rfl⟩
    obtain ⟨w, -, hw, -⟩ := hvw z
    rw [hw] at hz
    have h1 : p ∈ Icc (0 : ℝ) 2 ×ℂ Icc (-1 : ℝ) 0 := by
      rw [← image_conformalRectangle, ← hz]
      exact mem_image_of_mem _ w.2
    exact ⟨⟨h1.1.1.lt_of_ne fun h => hp 2 h.symm, h1.1.2.lt_of_ne (hp 0)⟩,
      h1.2.1.lt_of_ne fun h => hp 1 h.symm, h1.2.2.lt_of_ne (hp 3)⟩

end Published2.WhitneyPolygon
