/-
Systems of arcs and circles in a manifold, in the two parts of the library.
-/
import Canon.Bridge.Proofs.Clasper.LinkIsotopy
import Canon.Lemmas.Clasper.CurveSystem
import Canon.Other.Proofs.Lemmas.FiniteType.ImmersionDeformation

/-!
# Systems of arcs and circles in the two parts of the library

A system of arcs and circles in a manifold is one map on `Clasper.CurveParam a c`, with circles run
in time `2π`, or a family of curves with parameters in `Canon.ComponentParam c a`, with circles run
in time one and arcs given on the line.  This file translates the parameters, the velocities and
the conditions on a proper immersion.

## Main definitions and results

* `Published.Links.Goussarov.toComponent`, `Published.Links.Goussarov.ofComponent`: parameters.
* `Published.Links.Goussarov.curvesOf`: a family of circles and arcs as one map.
* `Published.Links.Goussarov.isProperImmersionFamily_of_isProper` and
  `Published.Links.Goussarov.isProper_curvesOf`: proper immersions agree.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Filter Function

namespace Published.Links.Goussarov

variable {a c : ℕ}

/-- The circles are run in time one instead of `2π`. -/
def toComponent : Clasper.CurveParam a c → Canon.ComponentParam c a :=
  Sum.elim (fun p => (Sum.inr p.1, (p.2 : ℝ))) fun p => (Sum.inl p.1, (2 * π)⁻¹ * p.2)

/-- The circles are run in time `2π` instead of one, and the parameters of arcs are put into the
interval. -/
def ofComponent (p : Canon.ComponentParam c a) : Clasper.CurveParam a c :=
  Sum.elim (fun j => Sum.inr (j, 2 * π * p.2))
    (fun i => Sum.inl (i, projIcc 0 1 zero_le_one p.2)) p.1

/-- The translation of a parameter of an arc. -/
@[simp] theorem toComponent_inl (i : Fin a) (t : Icc (0 : ℝ) 1) :
    toComponent (Sum.inl (i, t) : Clasper.CurveParam a c) = (Sum.inr i, (t : ℝ)) := rfl

/-- The translation of a parameter of a circle. -/
@[simp] theorem toComponent_inr (j : Fin c) (s : ℝ) :
    toComponent (Sum.inr (j, s) : Clasper.CurveParam a c) = (Sum.inl j, (2 * π)⁻¹ * s) := rfl

/-- The translated parameters are parameters of their component. -/
theorem isValid_toComponent (x : Clasper.CurveParam a c) : (toComponent x).IsValid := by
  rcases x with ⟨i, t⟩ | ⟨j, s⟩
  · exact t.2
  · trivial

/-- There and back a parameter is unchanged. -/
@[simp] theorem ofComponent_toComponent (x : Clasper.CurveParam a c) :
    ofComponent (toComponent x) = x := by
  rcases x with ⟨i, t⟩ | ⟨j, s⟩
  · simp [ofComponent]
  · simp only [ofComponent, toComponent_inr, Sum.elim_inl]
    rw [mul_inv_cancel_left₀ (by positivity : (2 * π : ℝ) ≠ 0)]

/-- A parameter that belongs to its component is unchanged there and back. -/
theorem toComponent_ofComponent {p : Canon.ComponentParam c a} (hp : p.IsValid) :
    toComponent (ofComponent p) = p := by
  obtain ⟨j | i, t⟩ := p
  · simp only [ofComponent, toComponent_inr, Sum.elim_inl]
    rw [inv_mul_cancel_left₀ (by positivity : (2 * π : ℝ) ≠ 0)]
  · simp only [ofComponent, toComponent_inl, Sum.elim_inr]
    rw [projIcc_of_mem _ hp]

/-- Parameters name one point of the source in both senses. -/
theorem isSame_toComponent_iff {x y : Clasper.CurveParam a c} :
    (toComponent x).IsSame (toComponent y) ↔ Clasper.SameParam x y := by
  rcases x with ⟨i, t⟩ | ⟨j, s⟩ <;> rcases y with ⟨i', t'⟩ | ⟨j', s'⟩
  · rw [Clasper.sameParam_inl_inl]
    simp only [Canon.ComponentParam.IsSame, toComponent_inl, Sum.elim_inr, Sum.inr.injEq,
      Prod.mk.injEq, Subtype.ext_iff]
    exact and_congr_right fun _ => eq_comm
  · exact iff_of_false (fun h => Sum.inr_ne_inl h.1) Clasper.not_sameParam_inl_inr
  · exact iff_of_false (fun h => Sum.inl_ne_inr h.1) Clasper.not_sameParam_inr_inl
  · rw [Clasper.sameParam_inr_inr]
    simp only [Canon.ComponentParam.IsSame, toComponent_inr, Sum.elim_inl, Sum.inl.injEq]
    refine and_congr_right fun _ => ⟨fun ⟨n, hn⟩ => ⟨-n, ?_⟩, fun ⟨n, hn⟩ => ⟨-n, ?_⟩⟩
    · have h : s' = s + n * (2 * π) := by
        field_simp at hn
        linarith
      push_cast
      linarith
    · have h : s' = s - n * (2 * π) := by linarith
      subst h
      push_cast
      field_simp
      ring

/-- Parameters name one point of the source in both senses. -/
theorem sameParam_ofComponent_iff {p q : Canon.ComponentParam c a} (hp : p.IsValid)
    (hq : q.IsValid) : Clasper.SameParam (ofComponent p) (ofComponent q) ↔ p.IsSame q := by
  rw [← isSame_toComponent_iff, toComponent_ofComponent hp, toComponent_ofComponent hq]

section Curves

variable {M : Type*} {circle : Fin c → ℝ → M} {arc : Fin a → ℝ → M}

/-- Circles run in time one and arcs given on the line, as one map on the parameters. -/
def curvesOf (circle : Fin c → ℝ → M) (arc : Fin a → ℝ → M) (x : Clasper.CurveParam a c) : M :=
  (toComponent x).point circle arc

/-- The arcs of the one map. -/
@[simp] theorem curvesOf_inl (i : Fin a) (t : Icc (0 : ℝ) 1) :
    curvesOf circle arc (Sum.inl (i, t)) = arc i t := rfl

/-- The circles of the one map. -/
@[simp] theorem curvesOf_inr (j : Fin c) (s : ℝ) :
    curvesOf circle arc (Sum.inr (j, s)) = circle j ((2 * π)⁻¹ * s) := rfl

/-- The point of a parameter that belongs to its component. -/
theorem curvesOf_ofComponent {p : Canon.ComponentParam c a} (hp : p.IsValid) :
    curvesOf circle arc (ofComponent p) = p.point circle arc := by
  rw [curvesOf, toComponent_ofComponent hp]

/-- Every map on the parameters is given by circles run in time one and arcs on the line. -/
theorem curvesOf_eq (Γ : Clasper.CurveParam a c → M) :
    curvesOf (fun j t => Γ (ofComponent (Sum.inl j, t))) (fun i t => Γ (ofComponent (Sum.inr i, t)))
      = Γ := by
  funext x
  conv_rhs => rw [← ofComponent_toComponent x]
  rcases x with ⟨i, t⟩ | ⟨j, s⟩ <;> rfl

/-- The points of a curve system, with circles run in time one. -/
theorem point_ofComponent (Γ : Clasper.CurveParam a c → M) (p : Canon.ComponentParam c a) :
    p.point (fun j t => Γ (ofComponent (Sum.inl j, t)))
      (fun i t => Γ (ofComponent (Sum.inr i, t))) = Γ (ofComponent p) := by
  obtain ⟨j | i, t⟩ := p <;> rfl

end Curves

/-- The factor by which the change of the period of the circles changes the velocities. -/
def speed : Clasper.CurveParam a c → ℝ := Sum.elim (fun _ => 1) fun _ => (2 * π)⁻¹

/-- The factor is positive. -/
theorem speed_pos (x : Clasper.CurveParam a c) : 0 < speed x := by
  rcases x with x | x
  · exact one_pos
  · exact inv_pos.2 (by positivity)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {circle : Fin c → ℝ → M} {arc : Fin a → ℝ → M}

/-- The velocity of a curve within the interval of the line is its derivative along the interval as
a manifold. -/
theorem velocityWithin_Icc (α : ℝ → M) (t : Icc (0 : ℝ) 1) :
    Canon.velocityWithin J α (Icc 0 1) t =
      mfderiv (𝓡∂ 1) J (fun t : Icc (0 : ℝ) 1 => α t) t 1 := by
  have h := mfderivWithin_comp_projIcc_one (I := J) (f := fun t : Icc (0 : ℝ) 1 => α t) (w := t)
  rwa [mfderivWithin_congr (f := α) (fun s hs => by simp [projIcc_of_mem _ hs]) (by simp)] at h

/-- The velocities of both descriptions agree up to the change of the period. -/
theorem velocity_curvesOf (hc : ∀ i, ContMDiff 𝓘(ℝ) J ∞ (circle i))
    (x : Clasper.CurveParam a c) : Clasper.velocity J (curvesOf circle arc) x =
      speed x • (toComponent x).velocity J circle arc := by
  rcases x with ⟨i, t⟩ | ⟨j, s⟩
  · exact (velocityWithin_Icc (J := J) (arc i) t).symm.trans (one_smul ℝ _).symm
  · rw [Clasper.velocity_inr]
    have h := Canon.curveVelocity_comp (I := J) (γ := circle j) (h := fun s => (2 * π)⁻¹ * s)
      (t := s) ((hc j).mdifferentiableAt (by simp)) (by fun_prop)
    rw [deriv_const_mul_field, deriv_id'', mul_one] at h
    exact h

/-- Arcs that are smooth on the interval as a manifold are smooth within the interval of the
line. -/
theorem contMDiffOn_of_contMDiff_Icc {α : ℝ → M}
    (h : ContMDiff (𝓡∂ 1) J ∞ fun t : Icc (0 : ℝ) 1 => α t) :
    ContMDiffOn 𝓘(ℝ) J ∞ α (Icc 0 1) :=
  (h.comp_contMDiffOn contMDiffOn_projIcc).congr fun t ht => by
    simp [projIcc_of_mem _ ht]

variable [IsManifold J ∞ M]

/-- A smooth immersed curve system that sits properly in the manifold is a proper immersion in the
sense of `Canon.IsProperImmersionFamily`. -/
theorem isProperImmersionFamily_of_isProper
    (hper : ∀ x y, Clasper.SameParam x y → curvesOf circle arc x = curvesOf circle arc y)
    (ha : ∀ i, ContMDiff (𝓡∂ 1) J ∞ fun t : Icc (0 : ℝ) 1 => arc i t)
    (hc : ∀ j, ContMDiff 𝓘(ℝ) J ∞ (circle j))
    (hv : ∀ x, Clasper.velocity J (curvesOf circle arc) x ≠ 0)
    (hp : Clasper.IsProper J (curvesOf circle arc)) :
    Canon.IsProperImmersionFamily J circle arc := by
  have hv' : ∀ p : Canon.ComponentParam c a, p.IsValid → p.velocity J circle arc ≠ 0 :=
    fun p hp h0 => hv (ofComponent p) <| by
      rw [velocity_curvesOf hc, toComponent_ofComponent hp, h0, smul_zero]
  refine ⟨hc, fun j t => ?_, fun j t => hv' (Sum.inl j, t) trivial, fun j t => ?_,
    fun i => contMDiffOn_of_contMDiff_Icc (ha i), fun i t ht => hv' (Sum.inr i, t) ht,
    fun i t ht => hp.1 i ⟨t, ht⟩, fun i t ht hT => ?_⟩
  · have h := hper _ _ (Clasper.sameParam_add_two_pi (a := a) j (2 * π * t))
    simp only [curvesOf_inr, mul_add] at h
    rwa [inv_mul_cancel_left₀ (by positivity : (2 * π : ℝ) ≠ 0),
      inv_mul_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0)] at h
  · have h := hp.2.2 j (2 * π * t)
    simp only [curvesOf_inr] at h
    rwa [inv_mul_cancel_left₀ (by positivity : (2 * π : ℝ) ≠ 0)] at h
  · have hI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    obtain ⟨f, hf, hf0, hne⟩ := hp.2.1 i ⟨t, hI⟩ ht
    refine hne (Clasper.eq_zero_of_apply_one_Icc_eq_zero _ _ ?_)
    rw [show (fun s => f (curvesOf circle arc (Sum.inl (i, s)))) =
        f ∘ fun s : Icc (0 : ℝ) 1 => arc i s from rfl,
      mfderiv_comp _ (hf.mdifferentiableAt (by simp)) ((ha i).mdifferentiableAt (by simp))]
    have hT' : Canon.IsTangentToBoundary J (arc i t)
        (Canon.velocityWithin J (arc i) (Icc 0 1) t) := hT
    rw [velocityWithin_Icc (arc i) ⟨t, hI⟩] at hT'
    exact Clasper.mfderiv_apply_eq_zero_of_isTangentToBoundary ((hp.1 i ⟨t, hI⟩).2 ht) hf hf0 hT'

variable (J) in
/-- Near the point `x` the boundary is cut out at first order: some smooth function that vanishes
on the boundary has a differential at `x` that is not zero. -/
def HasBoundaryFunction (x : M) : Prop :=
  ∃ f : M → ℝ, ContMDiff J 𝓘(ℝ) ∞ f ∧ (∀ y ∈ J.boundary M, f y = 0) ∧ mfderiv J 𝓘(ℝ) f x ≠ 0

/-- The velocity of a properly immersed arc at an end, counted from that end, points inwards. -/
theorem mem_inwardDirections (h : Canon.IsProperImmersionFamily J circle arc) (i : Fin a)
    (b : Bool) : (if b then (-1 : ℝ) else 1) •
        Canon.velocityWithin J (arc i) (Icc 0 1) (Clasper.fromEnd b 0) ∈
      Canon.inwardDirections (range J)
        (extChartAt J (arc i (Clasper.fromEnd b 0)) (arc i (Clasper.fromEnd b 0))) := by
  set x := arc i (Clasper.fromEnd b 0)
  set κ := extChartAt J x
  have hb : Clasper.fromEnd b 0 ∈ Icc (0 : ℝ) 1 := Clasper.fromEnd_mem_Icc (by simp)
  set D := Canon.velocityWithin J (arc i) (Icc 0 1) (Clasper.fromEnd b 0)
  have hD : HasDerivWithinAt (κ ∘ arc i) D (Icc 0 1) (Clasper.fromEnd b 0) :=
    Canon.hasDerivWithinAt_extChartAt_self
      ((h.arc_smooth i _ hb).mdifferentiableWithinAt (by simp))
  have hfe : HasDerivWithinAt (Clasper.fromEnd b) (if b then (-1 : ℝ) else 1) (Icc 0 1) 0 := by
    cases b
    · exact hasDerivWithinAt_id _ _
    · exact (hasDerivWithinAt_id _ _).const_sub 1
  have hv := hD.scomp (0 : ℝ) hfe fun t ht => Clasper.fromEnd_mem_Icc ht
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧ arc i (Clasper.fromEnd b t) ∈ κ.source := by
    have hc : ContinuousWithinAt (fun t => arc i (Clasper.fromEnd b t)) (Icc 0 1) 0 :=
      ContinuousWithinAt.comp (h.arc_smooth i _ hb).continuousWithinAt
        (Clasper.contDiff_fromEnd b).continuous.continuousWithinAt
        fun t ht => Clasper.fromEnd_mem_Icc ht
    have h := hc.preimage_mem_nhdsWithin ((isOpen_extChartAt_source x).mem_nhds
      (mem_extChartAt_source (I := J) x))
    rw [nhdsWithin_Icc_eq_nhdsGE one_pos] at h
    exact Eventually.and (Ioo_mem_nhdsGT one_pos) (nhdsWithin_mono _ Ioi_subset_Ici_self h)
  refine Canon.mem_inwardDirections_of_entering J.convex_range J.nonempty_interior
    (mem_range_self _) rfl (hv.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE one_pos))
    (hev.mono fun t ht => ?_) ?_
  · refine (Canon.Skein.isInteriorPoint_iff_extChartAt ht.2).1 ?_
    rw [J.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hbd
    rcases (h.arc_boundary i _ (Clasper.fromEnd_mem_Icc (Ioo_subset_Icc_self ht.1))).1 hbd
      with h | h <;> cases b <;> simp [Clasper.fromEnd] at h <;> linarith [ht.1.1, ht.1.2]
  · exact Canon.not_isTangentToBoundary_smul (x := x) (by cases b <;> simp)
      (h.arc_transverse i _ (Clasper.fromEnd_zero_mem b))

/-- A function that cuts out the boundary at first order changes in every inward direction. -/
theorem mfderiv_apply_ne_zero {x : M} (hx : J.IsBoundaryPoint x) {f : M → ℝ}
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hf0 : ∀ y ∈ J.boundary M, f y = 0)
    (hne : mfderiv J 𝓘(ℝ) f x ≠ 0) {v : E}
    (hv : v ∈ Canon.inwardDirections (range J) (extChartAt J x x)) :
    (mfderiv J 𝓘(ℝ) f x v : ℝ) ≠ 0 := by
  set κ := extChartAt J x
  have hg : HasFDerivWithinAt (f ∘ κ.symm) (mfderiv J 𝓘(ℝ) f x) (range J) (κ x) := by
    have h := (hf.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.comp_def, id] at h
    exact h
  obtain ⟨e, he⟩ : ∃ e : E, (mfderiv J 𝓘(ℝ) f x e : ℝ) ≠ 0 := by
    by_contra! h0
    exact hne (ContinuousLinearMap.ext h0)
  refine IsotopyExtension.apply_ne_zero_of_mem_inwardDirections J.convex_range J.isClosed_range
    (mem_range_self _) ((J.isBoundaryPoint_iff_not_isInteriorPoint x).1 hx) hg ?_ he hv
  filter_upwards [nhdsWithin_mono _ J.isClosed_range.frontier_subset
    (extChartAt_target_mem_nhdsWithin (I := J) x), self_mem_nhdsWithin] with z hz hzf
  refine hf0 _ ((J.isBoundaryPoint_iff_not_isInteriorPoint _).2 fun hi => hzf.2 ?_)
  rw [← κ.right_inv hz]
  exact (Canon.Skein.isInteriorPoint_iff_extChartAt (κ.map_target hz)).1 hi

/-- A proper immersion in the sense of `Canon.IsProperImmersionFamily`, with ends near which the
boundary is cut out at first order, sits properly in the manifold. -/
theorem isProper_curvesOf (h : Canon.IsProperImmersionFamily J circle arc)
    (hb : ∀ i b, HasBoundaryFunction J (arc i (Clasper.fromEnd b 0))) :
    Clasper.IsProper J (curvesOf circle arc) := by
  refine ⟨fun i t => h.arc_boundary i t t.2, fun i t ht => ?_, fun j s => h.circle_interior j _⟩
  obtain ⟨b, hbt⟩ : ∃ b, Clasper.fromEnd b 0 = (t : ℝ) := by
    rcases ht with h' | h'
    exacts [⟨false, by simp [Clasper.fromEnd, h']⟩, ⟨true, by simp [Clasper.fromEnd, h']⟩]
  obtain ⟨f, hf, hf0, hne⟩ := hb i b
  have hx : J.IsBoundaryPoint (arc i (Clasper.fromEnd b 0)) :=
    (h.arc_boundary i _ (Clasper.fromEnd_mem_Icc (by simp))).2 (Clasper.fromEnd_zero_mem b)
  refine ⟨f, hf, hf0, fun h0 => mfderiv_apply_ne_zero hx hf hf0 hne (mem_inwardDirections h i b) ?_⟩
  have ha : ContMDiff (𝓡∂ 1) J ∞ fun t : Icc (0 : ℝ) 1 => arc i t :=
    (h.arc_smooth i).comp_contMDiff contMDiff_subtypeVal_Icc fun t => t.2
  have hD : (mfderiv J 𝓘(ℝ) f (arc i t) (Canon.velocityWithin J (arc i) (Icc 0 1) t : E) : ℝ) =
      0 := by
    have h1 := mfderiv_comp t (hf.mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp))
    rw [velocityWithin_Icc (arc i) t]
    exact congrArg (fun A => A 1) (h1.symm.trans h0)
  have hL : ∀ (L : E →L[ℝ] ℝ) (r : ℝ) (v : E), L v = 0 → L (r • v) = 0 := fun L r v h => by
    rw [map_smul, h, smul_zero]
  rw [hbt]
  exact hL _ _ _ hD

omit [IsManifold J ∞ M] in
/-- A proper immersion has nowhere vanishing velocity in both descriptions. -/
theorem velocity_curvesOf_ne_zero (h : Canon.IsProperImmersionFamily J circle arc)
    (x : Clasper.CurveParam a c) : Clasper.velocity J (curvesOf circle arc) x ≠ 0 := by
  rw [velocity_curvesOf h.circle_smooth]
  refine smul_ne_zero (speed_pos x).ne' ?_
  rcases x with ⟨i, t⟩ | ⟨j, s⟩
  · exact h.arc_velocity i t t.2
  · exact h.circle_velocity j _

end Published.Links.Goussarov
