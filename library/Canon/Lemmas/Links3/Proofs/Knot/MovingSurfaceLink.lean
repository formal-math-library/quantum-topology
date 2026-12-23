/-
The events of a moving link over a surface are the singular moments of its projection.
-/
import Canon.Lemmas.Links3.Knot.MovingCurvesMap
import Canon.Other.Proofs.Lemmas.Knot.MarkedPlane
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.GeneralPosition.Classification

/-!
# Cusps, tangencies and triple points of a moving link over a surface

A smooth family of links in an interval bundle over a surface has its own predicates for a cusp, a
tangency, a triple point and general position.  They are the predicates of
`Published3.MovingCurves` for the projection of the family to the surface.

## Main results

* `Published3.Links.MovingSurfaceLink.hasNoTriple_iff`, `isCuspAt_iff`, `isTangencyAt_iff`,
  `isTripleAt_iff`: the events at a time.
* `Published3.Links.MovingSurfaceLink.isInGeneralPosition_iff`: general position.
-/

noncomputable section

open Canon Filter Set Topology
open scoped Manifold ContDiff

namespace Published3.Links.MovingSurfaceLink

section Calculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℝ → V} {τ t : ℝ}

/-- The parameter derivative of a smooth function is smooth. -/
theorem contDiffAt_partialParam {q : ℝ × ℝ} (hf : ContDiffAt ℝ ∞ f q) :
    ContDiffAt ℝ ∞ (partialParam f) q :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- The derivative in the parameter, near a point where the function is smooth. -/
theorem deriv_param_eventuallyEq (hf : ContDiffAt ℝ ∞ f (τ, t)) :
    ∀ᶠ q in 𝓝 (τ, t), deriv (fun s => f (q.1, s)) q.2 = partialParam f q :=
  (MovingCurves.eventually_differentiableAt hf).mono fun _ hq => (hasDerivAt_param hq).deriv

/-- The iterated derivatives in the parameter, near a point where the function is smooth. -/
theorem iteratedDeriv_param_eventuallyEq (l : ℕ) : ∀ {f : ℝ × ℝ → V}, ContDiffAt ℝ ∞ f (τ, t) →
    iteratedDeriv l (fun s => f (τ, s)) =ᶠ[𝓝 t] fun s => partialParam^[l] f (τ, s) := by
  induction l with
  | zero => exact fun _ => .of_eq iteratedDeriv_zero
  | succ l ih =>
    intro f hf
    have h1 : deriv (fun s => f (τ, s)) =ᶠ[𝓝 t] fun s => partialParam f (τ, s) :=
      (Continuous.prodMk_right τ).continuousAt.eventually (deriv_param_eventuallyEq hf)
    rw [iteratedDeriv_succ']
    exact (h1.iteratedDeriv l).trans (ih (contDiffAt_partialParam hf))

/-- The iterated derivatives of the image of a curve under a linear isomorphism. -/
theorem iteratedDeriv_equiv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V ≃L[ℝ] W)
    (l : ℕ) (g : ℝ → V) :
    iteratedDeriv l (fun s => L (g s)) = fun s => L (iteratedDeriv l g s) := by
  induction l generalizing g with
  | zero => simp only [iteratedDeriv_zero]
  | succ l ih =>
    have h : deriv (fun s => L (g s)) = fun s => L (deriv g s) :=
      funext fun s => congrArg (fun T => T (1 : ℝ)) (L.comp_fderiv (f := g) (x := s))
    rw [iteratedDeriv_succ', iteratedDeriv_succ', h, ih]

end Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {hM : Module.finrank ℝ E' = 3} {o : ManifoldOrientation J M} {p : M → F}
  {A : FibreAtlas I J hM o p} (G : SurfaceFamily A)

/-- The projection of a moving link to the surface. -/
def curves : MovingCurves I F (Fin G.numComponents) where
  finrank_eq_two' := A.finrank_eq_two
  toFun t i s := G.shadow i (t, s)
  domain _ := Ico 0 1
  ordConnected' _ := ordConnected_Ico
  nontrivial' _ := ⟨0, by simp, 1 / 2, by norm_num, by norm_num⟩
  contMDiff' i := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact G.contMDiff_shadow i
  interior' t ht i s _ := G.isInteriorPoint t ht i s

/-- The point of the moving curves that belongs to a parameter of a component. -/
def point (a : Fin G.numComponents × ℝ) : (curves G).Point :=
  ⟨a.1, Int.fract a.2, Int.fract_nonneg _, Int.fract_lt_one _⟩

variable {G} {τ : ℝ}

/-- A parameter is determined by its point up to the period. -/
theorem point_eq_iff {a b : Fin G.numComponents × ℝ} : point G a = point G b ↔ SameParam a b := by
  obtain ⟨i, s⟩ := a
  obtain ⟨j, t⟩ := b
  constructor
  · intro h
    have h1 : (i, Int.fract s) = (j, Int.fract t) :=
      congrArg (fun x : (curves G).Point => (x.1, (x.2 : ℝ))) h
    obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 h1
    refine ⟨rfl, ⌊t⌋ - ⌊s⌋, ?_⟩
    have h3 : Int.fract s = Int.fract t := h2
    rw [Int.fract, Int.fract] at h3
    push_cast
    linarith
  · rintro ⟨rfl : i = j, k, rfl : t = s + k⟩
    simp only [point, Int.fract_add_intCast]

/-- Every point belongs to a parameter. -/
theorem exists_point (x : (curves G).Point) : ∃ a, point G a = x := by
  obtain ⟨i, s, hs⟩ := x
  refine ⟨(i, s), ?_⟩
  simp only [point, Int.fract_eq_self.2 hs]

/-- The position of a point is the projection of the parameter. -/
theorem pos_point (a : Fin G.numComponents × ℝ) :
    (curves G).pos τ (point G a) = G.shadow a.1 (τ, a.2) :=
  SurfaceFamily.shadow_eq_of_sameParam (a := a) (b := (a.1, Int.fract a.2))
    ⟨rfl, -⌊a.2⌋, by push_cast; rw [← sub_eq_add_neg]; rfl⟩ τ

/-- Two parameters meet exactly when they belong to a double point. -/
theorem isMeeting_iff {a b : Fin G.numComponents × ℝ} : G.IsMeeting τ a b ↔
    (curves G).pos τ (point G a) = (curves G).pos τ (point G b) ∧ point G a ≠ point G b := by
  rw [pos_point, pos_point, Ne, point_eq_iff]
  exact Iff.rfl

/-- The derivatives of the motion at a point, in the coordinates of the surface at its position. -/
theorem model_partialDeriv (k l : ℕ) (a : Fin G.numComponents × ℝ) :
    A.model ((curves G).partialDeriv k l τ (point G a)) = iteratedDeriv k (fun t' => iteratedDeriv l
      (fun s => G.plane (G.shadow a.1 (τ, a.2)) a.1 (t', s)) a.2) τ := by
  have h1 : ∀ t', iteratedDeriv l (fun s => G.plane (G.shadow a.1 (τ, a.2)) a.1 (t', s)) a.2 =
      A.model (iteratedDeriv l (fun s => extChartAt I (G.shadow a.1 (τ, a.2))
        (G.shadow a.1 (t', s))) (Int.fract a.2)) := fun t' => by
    have h2 := congrFun (iteratedDeriv_comp_add_const l (fun s => extChartAt I
      (G.shadow a.1 (τ, a.2)) (G.shadow a.1 (t', s))) (⌊a.2⌋ : ℝ)) (Int.fract a.2)
    simp only [G.shadow_add_int, Int.fract_add_floor] at h2
    rw [h2]
    exact congrFun (iteratedDeriv_equiv A.model l _) a.2
  simp only [h1, iteratedDeriv_equiv, MovingCurves.partialDeriv, pos_point]
  rfl

variable {a b c : Fin G.numComponents × ℝ} {x : F}

/-- The derivatives along a curve, in the coordinates of the surface. -/
theorem model_partialDeriv_param (ha : G.shadow a.1 (τ, a.2) = x) (l : ℕ) :
    A.model ((curves G).partialDeriv 0 l τ (point G a)) =
      partialParam^[l] (G.plane x a.1) (τ, a.2) := by
  subst ha
  rw [model_partialDeriv, iteratedDeriv_zero]
  exact (iteratedDeriv_param_eventuallyEq l (G.contDiffAt_plane (A.mem_base _))).self_of_nhds

/-- The velocity of a point, in the coordinates of the surface. -/
theorem model_partialDeriv_time (ha : G.shadow a.1 (τ, a.2) = x) :
    A.model ((curves G).partialDeriv 1 0 τ (point G a)) =
      partialTime (G.plane x a.1) (τ, a.2) := by
  subst ha
  rw [model_partialDeriv, iteratedDeriv_one]
  simp only [iteratedDeriv_zero]
  have h := hasDerivAt_along (hasDerivAt_const τ a.2)
    ((G.contDiffAt_plane (A.mem_base (G.shadow a.1 (τ, a.2)))).differentiableAt (by simp))
  rw [zero_smul, add_zero] at h
  exact h.deriv

/-- The change of the tangent vector in time, in the coordinates of the surface. -/
theorem model_partialDeriv_mixed (ha : G.shadow a.1 (τ, a.2) = x) :
    A.model ((curves G).partialDeriv 1 1 τ (point G a)) =
      partialTime (partialParam (G.plane x a.1)) (τ, a.2) := by
  subst ha
  have hs := G.contDiffAt_plane (A.mem_base (G.shadow a.1 (τ, a.2)))
  rw [model_partialDeriv, iteratedDeriv_one]
  simp only [iteratedDeriv_one]
  have h := hasDerivAt_along (hasDerivAt_const τ a.2)
    ((contDiffAt_partialParam hs).differentiableAt (by simp))
  rw [zero_smul, add_zero] at h
  rw [← h.deriv]
  exact EventuallyEq.deriv_eq ((Continuous.prodMk_left a.2).continuousAt.eventually
    (deriv_param_eventuallyEq hs))

/-- The tangent vector of the projection. -/
theorem partialDeriv_zero_one (a : Fin G.numComponents × ℝ) :
    (curves G).partialDeriv 0 1 τ (point G a) = G.velocity τ a := by
  have h1 : MDifferentiableAt 𝓘(ℝ) I (fun u => G.shadow a.1 (τ, u)) a.2 :=
    ((G.contMDiff_shadow a.1).comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiable
      (by simp) _
  have h2 : G.velocity τ a = deriv (fun u => extChartAt I (G.shadow a.1 (τ, a.2))
      (G.shadow a.1 (τ, u))) a.2 := by
    rw [SurfaceFamily.velocity, curveVelocity, h1.mfderiv]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe,
      range_id, fderivWithin_univ]
    rfl
  apply A.model.injective
  rw [model_partialDeriv, iteratedDeriv_zero, h2, ← iteratedDeriv_one]
  exact congrFun (iteratedDeriv_equiv A.model 1 _) a.2

omit [IsManifold I ∞ F] [T2Space F] in
/-- Two vectors are linearly independent exactly when their coordinates have a nonzero
determinant. -/
theorem linearIndependent_iff (u v : E) :
    LinearIndependent ℝ ![u, v] ↔ Link.planeCross (A.model u) (A.model v) ≠ 0 :=
  (MovingCurves.linearIndependent_map_iff (L := (A.model : E →L[ℝ] ℝ × ℝ)) A.model.injective
    u v).symm.trans ⟨planeCross_ne_zero_of_linearIndependent,
      PlaneDiagram.linearIndependent_of_planeCross⟩

/-- All double points are transversal exactly when all meetings are. -/
theorem transversal_iff (P : (curves G).Point → (curves G).Point → Prop) :
    (∀ y z, y ≠ z → (curves G).pos τ y = (curves G).pos τ z → P y z → LinearIndependent ℝ
      ![(curves G).partialDeriv 0 1 τ y, (curves G).partialDeriv 0 1 τ z]) ↔
      ∀ a b, G.IsMeeting τ a b → P (point G a) (point G b) →
        LinearIndependent ℝ ![G.velocity τ a, G.velocity τ b] := by
  constructor
  · intro h a b hab
    rw [← partialDeriv_zero_one, ← partialDeriv_zero_one]
    exact h _ _ (isMeeting_iff.1 hab).2 (isMeeting_iff.1 hab).1
  · intro h y z hyz hp
    obtain ⟨a, rfl⟩ := exists_point y
    obtain ⟨b, rfl⟩ := exists_point z
    rw [partialDeriv_zero_one, partialDeriv_zero_one]
    exact h a b (isMeeting_iff.2 ⟨hp, hyz⟩)

/-- The projection is immersed exactly when its tangent vectors do not vanish. -/
theorem immersed_iff :
    (∀ y, (curves G).partialDeriv 0 1 τ y ≠ 0) ↔ ∀ a, G.velocity τ a ≠ 0 := by
  constructor
  · intro h a
    rw [← partialDeriv_zero_one]
    exact h _
  · intro h y
    obtain ⟨a, rfl⟩ := exists_point y
    rw [partialDeriv_zero_one]
    exact h a

/-- **Triple points** agree: the projection of a moving link has no triple point at a time exactly
when no parameter meets two others. -/
theorem hasNoTriple_iff : (curves G).HasNoTriplePoint τ ↔ G.HasNoTriple τ := by
  constructor
  · intro h a b c hab hac
    obtain ⟨h1, h2⟩ := isMeeting_iff.1 hab
    obtain ⟨h3, h4⟩ := isMeeting_iff.1 hac
    exact point_eq_iff.1 (((h _ _ _ h1.symm h3).resolve_left h2.symm).resolve_left h4)
  · intro h x y z hxy hyz
    obtain ⟨a, rfl⟩ := exists_point x
    obtain ⟨b, rfl⟩ := exists_point y
    obtain ⟨c, rfl⟩ := exists_point z
    by_contra! hne
    exact hne.2.2 (point_eq_iff.2 (h b a c (isMeeting_iff.2 ⟨hxy.symm, hne.1.symm⟩)
      (isMeeting_iff.2 ⟨hyz, hne.2.1⟩)))

/-- **Generic times** agree. -/
theorem isGenericAt_iff : (curves G).IsGenericAt τ ↔ G.IsGenericAt τ := by
  have h := transversal_iff (G := G) (τ := τ) fun _ _ => True
  simp only [forall_true_left] at h
  exact ⟨fun h' => ⟨immersed_iff.1 h'.1, h.1 h'.2, hasNoTriple_iff.1 h'.3⟩,
    fun h' => ⟨immersed_iff.2 h'.1, h.2 h'.2, hasNoTriple_iff.2 h'.3⟩⟩

/-- **Cusps** agree: a cusp of the projection of a moving link is a cusp of the moving link. -/
theorem isCuspAt_iff : (curves G).IsCuspAt τ (point G a) ↔ G.IsCuspAt τ a := by
  have ht := transversal_iff (G := G) (τ := τ) fun _ _ => True
  simp only [forall_true_left] at ht
  have h3 := linearIndependent_iff (A := A) ((curves G).partialDeriv 0 2 τ (point G a))
    ((curves G).partialDeriv 0 3 τ (point G a))
  rw [model_partialDeriv_param rfl, model_partialDeriv_param rfl] at h3
  have h1 := linearIndependent_iff (A := A) ((curves G).partialDeriv 0 2 τ (point G a))
    ((curves G).partialDeriv 1 1 τ (point G a))
  rw [model_partialDeriv_param rfl, model_partialDeriv_mixed rfl] at h1
  constructor
  · intro h
    have h0 : G.velocity τ a = 0 := by
      rw [← partialDeriv_zero_one]
      exact (h.tangent_eq_zero_iff _).2 rfl
    exact
      { eq_zero := h0
        sameParam := fun b hb => point_eq_iff.1 ((h.tangent_eq_zero_iff _).1
          ((partialDeriv_zero_one b).trans hb)).symm
        third_ne := h3.1 h.semicubical
        speed_ne := h1.1 h.unfolds
        not_isMeeting := fun q hq => (ht.1 h.transversal a q hq).ne_zero 0 h0
        transverse := ht.1 h.transversal
        noTriple := hasNoTriple_iff.1 h.hasNoTriplePoint }
  · intro h
    exact
      { tangent_eq_zero_iff := fun y => by
          obtain ⟨b, rfl⟩ := exists_point y
          rw [partialDeriv_zero_one, point_eq_iff]
          exact ⟨fun hb => (h.sameParam b hb).symm,
            fun hb => (SurfaceFamily.velocity_eq_of_sameParam hb τ).symm.trans h.eq_zero⟩
        semicubical := h3.2 h.third_ne
        unfolds := h1.2 h.speed_ne
        transversal := ht.2 h.transverse
        hasNoTriplePoint := hasNoTriple_iff.2 h.noTriple }

/-- The curvatures of two branches differ at a tangency whichever of them is taken first. -/
theorem planeCross_smul_sub {r : ℝ} (hr : r ≠ 0) (u v w : ℝ × ℝ) :
    Link.planeCross (r • u) (v - r⁻¹ ^ 2 • w) = r⁻¹ * Link.planeCross u (r ^ 2 • v - w) := by
  simp only [Link.planeCross, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp

/-- **Tangencies** agree: a tangency of the projection of a moving link is a tangency of the moving
link. -/
theorem isTangencyAt_iff :
    (curves G).IsTangencyAt τ (point G a) (point G b) ↔ G.IsTangencyAt τ a b := by
  -- the two branches in the coordinates of the surface at the tangency
  have hparallel : G.IsMeeting τ a b → ∀ r : ℝ, G.velocity τ b = r • G.velocity τ a ↔
      partialParam (G.plane (G.shadow a.1 (τ, a.2)) b.1) (τ, b.2) =
        r • partialParam (G.plane (G.shadow a.1 (τ, a.2)) a.1) (τ, a.2) := fun hm r => by
    rw [← partialDeriv_zero_one, ← partialDeriv_zero_one, ← A.model.injective.eq_iff, map_smul,
      model_partialDeriv_param hm.1.symm, model_partialDeriv_param rfl]
    exact Iff.rfl
  have hsimple : G.IsMeeting τ a b → ∀ r : ℝ, r ≠ 0 → G.velocity τ b = r • G.velocity τ a →
      (LinearIndependent ℝ ![(curves G).partialDeriv 0 1 τ (point G a),
        r ^ 2 • (curves G).partialDeriv 0 2 τ (point G a) -
          (curves G).partialDeriv 0 2 τ (point G b)] ↔
      Link.planeCross (partialParam (G.plane (G.shadow a.1 (τ, a.2)) b.1) (τ, b.2))
        (partialParam (partialParam (G.plane (G.shadow a.1 (τ, a.2)) a.1)) (τ, a.2) -
          r⁻¹ ^ 2 • partialParam (partialParam (G.plane (G.shadow a.1 (τ, a.2)) b.1))
            (τ, b.2)) ≠ 0) := fun hm r hr hv => by
    rw [(hparallel hm r).1 hv, planeCross_smul_sub hr, linearIndependent_iff (A := A), map_sub,
      map_smul, model_partialDeriv_param rfl, model_partialDeriv_param rfl,
      model_partialDeriv_param hm.1.symm, Ne, Ne, mul_eq_zero, or_iff_right (inv_ne_zero hr)]
    exact Iff.rfl
  have hpasses : G.IsMeeting τ a b → ∀ r : ℝ, r ≠ 0 → G.velocity τ b = r • G.velocity τ a →
      (LinearIndependent ℝ ![(curves G).partialDeriv 0 1 τ (point G a),
        (curves G).partialDeriv 1 0 τ (point G a) - (curves G).partialDeriv 1 0 τ (point G b)] ↔
      Link.planeCross (partialParam (G.plane (G.shadow a.1 (τ, a.2)) b.1) (τ, b.2))
        (partialTime (G.plane (G.shadow a.1 (τ, a.2)) a.1) (τ, a.2) -
          partialTime (G.plane (G.shadow a.1 (τ, a.2)) b.1) (τ, b.2)) ≠ 0) := fun hm r hr hv => by
    have h : ∀ u v : ℝ × ℝ, Link.planeCross (r • u) v = r * Link.planeCross u v := fun u v => by
      simp only [Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [(hparallel hm r).1 hv, h, linearIndependent_iff (A := A), map_sub,
      model_partialDeriv_param rfl, model_partialDeriv_time hm.1.symm, model_partialDeriv_time rfl,
      Ne, Ne, mul_eq_zero, or_iff_right hr]
    exact Iff.rfl
  have hsym : ∀ d e : Fin G.numComponents × ℝ, s(point G d, point G e) = s(point G a, point G b) ↔
      SameParam a d ∧ SameParam b e ∨ SameParam b d ∧ SameParam a e := fun d e => by
    rw [Sym2.eq_iff, eq_comm, eq_comm (b := point G b), eq_comm (b := point G b),
      eq_comm (b := point G a)]
    simp only [point_eq_iff]
  constructor
  · intro h
    have hm : G.IsMeeting τ a b := isMeeting_iff.2 ⟨h.pos_eq, h.ne⟩
    have him := immersed_iff.1 h.tangent_ne_zero
    obtain ⟨r, hr, h1⟩ := h.simple
    rw [partialDeriv_zero_one, partialDeriv_zero_one] at hr
    have hr0 : r ≠ 0 := fun h' => him b (by rw [hr, h', zero_smul])
    exact
      { immersed := him
        isMeeting := hm
        dependent := fun h' => by
          have := LinearIndependent.pair_iff.1 h' (-r) 1 (by rw [hr]; module)
          exact one_ne_zero this.2
        sameParam := fun d e hde hd => by
          by_contra h'
          exact hd ((transversal_iff fun y z => s(y, z) ≠ s(point G a, point G b)).1 h.transversal
            d e hde fun h'' => h' ((hsym d e).1 h''))
        curvature_ne := fun k hk => by
          have h2 : (r * k * r) • G.velocity τ a = r • G.velocity τ a := by
            rw [← hr, eq_comm, hparallel hm, mul_smul, mul_smul, ← (hparallel hm r).1 hr, ← hk]
            exact (hparallel hm r).1 hr
          have h3 : r * k * r = r := smul_left_injective ℝ (him a) h2
          obtain rfl : k = r⁻¹ := by
            field_simp
            exact mul_left_cancel₀ hr0 (by linarith)
          exact (hsimple hm r hr0 hr).1 h1
        speed_ne := (hpasses hm r hr0 hr).1 h.passes
        noTriple := hasNoTriple_iff.1 h.hasNoTriplePoint }
  · intro h
    obtain ⟨h1, h2⟩ := isMeeting_iff.1 h.isMeeting
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r • G.velocity τ a = G.velocity τ b := by
      by_contra! h'
      exact h.dependent ((LinearIndependent.pair_iff' (h.immersed a)).2 h')
    have hr0 : r ≠ 0 := fun h' => h.immersed b (by rw [← hr, h', zero_smul])
    exact
      { ne := h2
        pos_eq := h1
        simple := ⟨r, by rw [partialDeriv_zero_one, partialDeriv_zero_one, hr],
          (hsimple h.isMeeting r hr0 hr.symm).2 (h.curvature_ne r⁻¹ (by
            rw [(hparallel h.isMeeting r).1 hr.symm, smul_smul, inv_mul_cancel₀ hr0, one_smul]))⟩
        passes := (hpasses h.isMeeting r hr0 hr.symm).2 h.speed_ne
        tangent_ne_zero := immersed_iff.2 h.immersed
        transversal := (transversal_iff fun y z => s(y, z) ≠ s(point G a, point G b)).2
          fun d e hde hne => by
            by_contra h'
            exact hne ((hsym d e).2 (h.sameParam d e hde h'))
        hasNoTriplePoint := hasNoTriple_iff.2 h.noTriple }

/-- A vector is tangent to a branch up to the velocity of its point. -/
theorem not_linearIndependent_sub_iff (h : ∀ a, G.velocity τ a ≠ 0) (u : E) :
    ¬ LinearIndependent ℝ ![(curves G).partialDeriv 0 1 τ (point G a),
      (curves G).partialDeriv 1 0 τ (point G a) - u] ↔
      ∃ r : ℝ, (curves G).partialDeriv 1 0 τ (point G a) +
        r • (curves G).partialDeriv 0 1 τ (point G a) = u := by
  rw [LinearIndependent.pair_iff' (immersed_iff.2 h _)]
  push Not
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨-r, by rw [neg_smul, hr]; abel⟩
  · rintro ⟨r, hr⟩
    exact ⟨-r, by rw [← hr]; module⟩

/-- **Triple points** agree: a triple point of the projection of a moving link, with its branches
listed from the top to the bottom, is a triple point of the moving link. -/
theorem isTripleAt_iff :
    (curves G).IsTripleAt τ (point G a) (point G b) (point G c) ∧
      G.height (G.shadow a.1 (τ, a.2)) b.1 (τ, b.2) <
        G.height (G.shadow a.1 (τ, a.2)) a.1 (τ, a.2) ∧
      G.height (G.shadow a.1 (τ, a.2)) c.1 (τ, c.2) <
        G.height (G.shadow a.1 (τ, a.2)) b.1 (τ, b.2) ↔ G.IsTripleAt τ a b c := by
  have ht := transversal_iff (G := G) (τ := τ) fun _ _ => True
  simp only [forall_true_left] at ht
  -- the velocities in the coordinates of the surface at the triple point
  have hpasses : (∀ a, G.velocity τ a ≠ 0) → G.IsMeeting τ a b → G.IsMeeting τ a c →
      ((∀ u : E, ∃ w ∈ ({point G a, point G b, point G c} : Set (curves G).Point),
        LinearIndependent ℝ ![(curves G).partialDeriv 0 1 τ w,
          (curves G).partialDeriv 1 0 τ w - u]) ↔
      ¬∃ α β γ : ℝ,
        partialTime (G.plane (G.shadow a.1 (τ, a.2)) a.1) (τ, a.2) +
            α • partialParam (G.plane (G.shadow a.1 (τ, a.2)) a.1) (τ, a.2) =
          partialTime (G.plane (G.shadow a.1 (τ, a.2)) b.1) (τ, b.2) +
            β • partialParam (G.plane (G.shadow a.1 (τ, a.2)) b.1) (τ, b.2) ∧
        partialTime (G.plane (G.shadow a.1 (τ, a.2)) a.1) (τ, a.2) +
            α • partialParam (G.plane (G.shadow a.1 (τ, a.2)) a.1) (τ, a.2) =
          partialTime (G.plane (G.shadow a.1 (τ, a.2)) c.1) (τ, c.2) +
            γ • partialParam (G.plane (G.shadow a.1 (τ, a.2)) c.1) (τ, c.2)) := fun him hb hc => by
    have hcoord : ∀ d : Fin G.numComponents × ℝ, G.shadow d.1 (τ, d.2) = G.shadow a.1 (τ, a.2) →
        ∀ r : ℝ, partialTime (G.plane (G.shadow a.1 (τ, a.2)) d.1) (τ, d.2) +
            r • partialParam (G.plane (G.shadow a.1 (τ, a.2)) d.1) (τ, d.2) =
          A.model ((curves G).partialDeriv 1 0 τ (point G d) +
            r • (curves G).partialDeriv 0 1 τ (point G d)) := fun d hd r => by
      rw [map_add, map_smul, model_partialDeriv_time hd, model_partialDeriv_param hd]
      rfl
    simp only [hcoord a rfl, hcoord b hb.1.symm, hcoord c hc.1.symm, A.model.injective.eq_iff]
    rw [← not_iff_not, not_not]
    push Not
    simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq,
      not_linearIndependent_sub_iff him]
    constructor
    · rintro ⟨u, ⟨α, rfl⟩, ⟨β, hβ⟩, γ, hγ⟩
      exact ⟨α, β, γ, hβ.symm, hγ.symm⟩
    · rintro ⟨α, β, γ, hβ, hγ⟩
      exact ⟨_, ⟨α, rfl⟩, ⟨β, hβ.symm⟩, γ, hγ.symm⟩
  constructor
  · rintro ⟨h, h1, h2⟩
    have him := immersed_iff.1 h.tangent_ne_zero
    have hab : G.IsMeeting τ a b := isMeeting_iff.2 ⟨h.pos_eq.1, h.ne.1⟩
    have hbc : G.IsMeeting τ b c := isMeeting_iff.2 ⟨h.pos_eq.2, h.ne.2.1⟩
    have hac : G.IsMeeting τ a c := isMeeting_iff.2 ⟨h.pos_eq.1.trans h.pos_eq.2, h.ne.2.2⟩
    have hall : ∀ d e f, G.IsMeeting τ d e → G.IsMeeting τ d f → ¬ SameParam e f →
        ({point G d, point G e, point G f} : Set (curves G).Point) =
          {point G a, point G b, point G c} := fun d e f hde hdf hef =>
      h.unique _ _ _ (isMeeting_iff.1 hde).2 (fun h' => hef (point_eq_iff.1 h'))
        (isMeeting_iff.1 hdf).2 (isMeeting_iff.1 hde).1
        ((isMeeting_iff.1 hde).1.symm.trans (isMeeting_iff.1 hdf).1)
    exact
      { immersed := him
        transverse := ht.1 h.transversal
        isMeeting_top_middle := hab
        isMeeting_top_bottom := hac
        isMeeting_middle_bottom := hbc
        middle_lt_top := h1
        bottom_lt_middle := h2
        sameParam := fun d e f hde hdf hef => by
          have h3 : point G d ∈ ({point G a, point G b, point G c} : Set (curves G).Point) :=
            hall d e f hde hdf hef ▸ mem_insert _ _
          simp only [mem_insert_iff, mem_singleton_iff, eq_comm (a := point G d),
            point_eq_iff] at h3
          exact h3
        sameParam_of_isMeeting := fun q hq => by
          by_contra! h'
          have h3 : point G q ∈ ({point G a, point G b, point G c} : Set (curves G).Point) := by
            rw [← hall a b q hab hq h'.1]
            simp
          simp only [mem_insert_iff, mem_singleton_iff, eq_comm (a := point G q),
            point_eq_iff] at h3
          exact h3.elim hq.2 (Or.elim · h'.1 h'.2)
        speed_ne := (hpasses him hab hac).1 h.passes }
  · intro h
    obtain ⟨p1, n1⟩ := isMeeting_iff.1 h.isMeeting_top_middle
    obtain ⟨p2, n2⟩ := isMeeting_iff.1 h.isMeeting_middle_bottom
    obtain ⟨p3, n3⟩ := isMeeting_iff.1 h.isMeeting_top_bottom
    refine ⟨?_, h.middle_lt_top, h.bottom_lt_middle⟩
    exact
      { ne := ⟨n1, n2, n3⟩
        pos_eq := ⟨p1, p2⟩
        passes := (hpasses h.immersed h.isMeeting_top_middle h.isMeeting_top_bottom).2 h.speed_ne
        tangent_ne_zero := immersed_iff.2 h.immersed
        transversal := ht.2 h.transverse
        unique := fun x y z hxy hyz hxz pxy pyz => by
          have hmem : ∀ x y z : (curves G).Point, x ≠ y → y ≠ z → x ≠ z →
              (curves G).pos τ x = (curves G).pos τ y → (curves G).pos τ y = (curves G).pos τ z →
              x ∈ ({point G a, point G b, point G c} : Set (curves G).Point) := by
            intro x y z hxy hyz hxz pxy pyz
            obtain ⟨d, rfl⟩ := exists_point x
            obtain ⟨e, rfl⟩ := exists_point y
            obtain ⟨f, rfl⟩ := exists_point z
            have h3 := h.sameParam d e f (isMeeting_iff.2 ⟨pxy, hxy⟩)
              (isMeeting_iff.2 ⟨pxy.trans pyz, hxz⟩) fun h' => hyz (point_eq_iff.2 h')
            simp only [mem_insert_iff, mem_singleton_iff, eq_comm (a := point G d), point_eq_iff]
            exact h3
          refine eq_of_subset_of_ncard_le ?_ ?_
          · rintro w (rfl | rfl | rfl)
            · exact hmem _ _ _ hxy hyz hxz pxy pyz
            · exact hmem _ _ _ hyz hxz.symm hxy.symm pyz (pxy.trans pyz).symm
            · exact hmem _ _ _ hxz.symm hxy hyz.symm (pxy.trans pyz).symm pxy
          · rw [ncard_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩,
              ncard_eq_three.2 ⟨_, _, _, n1, n3, n2, rfl⟩] }

/-- A triple point does not depend on the order of its branches. -/
theorem isTripleAt_of_isMeeting {x y z : (curves G).Point} (h : (curves G).IsTripleAt τ x y z)
    (hab : G.IsMeeting τ a b) (hac : G.IsMeeting τ a c) (hbc : G.IsMeeting τ b c) :
    (curves G).IsTripleAt τ (point G a) (point G b) (point G c) := by
  obtain ⟨p1, n1⟩ := isMeeting_iff.1 hab
  obtain ⟨p2, n2⟩ := isMeeting_iff.1 hbc
  have n3 := (isMeeting_iff.1 hac).2
  have hset := h.unique _ _ _ n1 n2 n3 p1 p2
  exact ⟨⟨n1, n2, n3⟩, ⟨p1, p2⟩, hset ▸ h.passes, h.tangent_ne_zero, h.transversal,
    hset ▸ h.unique⟩

/-- The branches through a triple point can be listed from the top to the bottom. -/
theorem exists_isTripleAt_iff (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (∃ x y z, (curves G).IsTripleAt τ x y z) ↔ ∃ a b c, G.IsTripleAt τ a b c := by
  constructor
  · rintro ⟨x, y, z, h⟩
    obtain ⟨d, rfl⟩ := exists_point x
    obtain ⟨e, rfl⟩ := exists_point y
    obtain ⟨f, rfl⟩ := exists_point z
    have hde : G.IsMeeting τ d e := isMeeting_iff.2 ⟨h.pos_eq.1, h.ne.1⟩
    have hef : G.IsMeeting τ e f := isMeeting_iff.2 ⟨h.pos_eq.2, h.ne.2.1⟩
    have hdf : G.IsMeeting τ d f := isMeeting_iff.2 ⟨h.pos_eq.1.trans h.pos_eq.2, h.ne.2.2⟩
    have mk : ∀ {a b c}, G.IsMeeting τ a b → G.IsMeeting τ a c → G.IsMeeting τ b c →
        G.shadow a.1 (τ, a.2) = G.shadow d.1 (τ, d.2) →
        G.height (G.shadow d.1 (τ, d.2)) b.1 (τ, b.2) <
          G.height (G.shadow d.1 (τ, d.2)) a.1 (τ, a.2) →
        G.height (G.shadow d.1 (τ, d.2)) c.1 (τ, c.2) <
          G.height (G.shadow d.1 (τ, d.2)) b.1 (τ, b.2) →
        ∃ a b c, G.IsTripleAt τ a b c := fun {a b c} hab hac hbc ha h1 h2 =>
      ⟨a, b, c, isTripleAt_iff.1 ⟨isTripleAt_of_isMeeting h hab hac hbc, ha ▸ h1, ha ▸ h2⟩⟩
    rcases (SurfaceFamily.height_ne_of_meeting hτ hde (A.mem_base _)).lt_or_gt with h1 | h1 <;>
      rcases (SurfaceFamily.height_ne_of_meeting hτ hdf (A.mem_base _)).lt_or_gt with h2 | h2 <;>
      rcases (SurfaceFamily.height_ne_of_meeting hτ hef
        (c := G.shadow d.1 (τ, d.2)) (hde.1 ▸ A.mem_base _)).lt_or_gt with h3 | h3
    · exact mk hef.symm hdf.symm hde.symm hdf.1.symm h3 h1
    · exact mk hef hde.symm hdf.symm hde.1.symm h3 h2
    · linarith
    · exact mk hde.symm hef hdf hde.1.symm h1 h2
    · exact mk hdf.symm hef.symm hde hdf.1.symm h2 h1
    · linarith
    · exact mk hdf hde hef.symm rfl h2 h3
    · exact mk hde hdf hef rfl h1 h3
  · rintro ⟨a, b, c, h⟩
    exact ⟨_, _, _, (isTripleAt_iff.2 h).1⟩

/-- **General position** agrees: a moving link is in general position exactly when its projection
is. -/
theorem isInGeneralPosition_iff : (curves G).IsInGeneralPosition ↔ G.IsInGeneralPosition := by
  refine forall₂_congr fun τ hτ => or_congr isGenericAt_iff (and_congr_right fun _ => or_congr ?_
    (or_congr ?_ (exists_isTripleAt_iff hτ)))
  · constructor
    · rintro ⟨x, h⟩
      obtain ⟨a, rfl⟩ := exists_point x
      exact ⟨a, isCuspAt_iff.1 h⟩
    · rintro ⟨a, h⟩
      exact ⟨_, isCuspAt_iff.2 h⟩
  · constructor
    · rintro ⟨x, y, h⟩
      obtain ⟨a, rfl⟩ := exists_point x
      obtain ⟨b, rfl⟩ := exists_point y
      exact ⟨a, b, isTangencyAt_iff.1 h⟩
    · rintro ⟨a, b, h⟩
      exact ⟨_, _, isTangencyAt_iff.2 h⟩

end Published3.Links.MovingSurfaceLink
