/-
Drawings of link diagrams with room in a region.
-/
import Canon.Lemmas.BarNatan.Realization.Exists
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.Grown

/-!
# Room in a region

Every record of a link diagram is that of a plane diagram in which a given region contains a given
disc: a similarity of the plane makes any drawing large.

## Main results

* `FurtherNotions.exists_showsRegions_closedBall`.
-/

open BarNatan Diagram Knot Set Filter AdditionalLemmas ComplexCurve
open scoped Topology

noncomputable section

namespace FurtherNotions

/-! ### Enlarged drawings -/

/-- A translation followed by a homothety is conformal. -/
theorem isConformal_similarity {n : ℕ} (D : PlaneDiagram n) {a : ℝ} (ha : a ≠ 0) (q : ℂ) :
    IsConformal D (fun _ z => a * (z - q)) fun _ _ => (a : ℂ) where
  contDiffAt _ _ := contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)
  hasDerivAt i t := by
    simpa using ((hasDerivAt_id (planeToComplex (D i t))).sub_const q).const_mul (a : ℂ)
  ne_zero _ _ := Complex.ofReal_ne_zero.2 ha
  meet i j s t := by
    rw [mul_right_inj' (Complex.ofReal_ne_zero.2 ha), sub_left_inj, planeToComplex_injective.eq_iff]
  agree _ _ _ _ _ := rfl

/-- The frame `F` seen from the point `q`, drawn `a` times as large. -/
abbrev enlarged {X : Σ P : PD, P.Orientation} (F : Frame X) {a : ℝ} (ha : a ≠ 0)
    (q : EuclideanSpace ℝ (Fin 2)) : Frame X :=
  redraw F (isConformal_similarity F.diagram ha (planeToComplex q)).crossesAlike

theorem enlarged_diagram_apply {X : Σ P : PD, P.Orientation} (F : Frame X) {a : ℝ} (ha : a ≠ 0)
    (q : EuclideanSpace ℝ (Fin 2)) (i : Fin F.n) (t : ℝ) :
    (enlarged F ha q).diagram i t = a • (F.diagram i t - q) := by
  apply planeToComplex_injective
  rw [map_smul, map_sub, Complex.real_smul]
  exact planeToComplex_movedDiagram F.diagram
    (isConformal_similarity F.diagram ha (planeToComplex q)) i t

theorem deriv_enlarged_diagram {X : Σ P : PD, P.Orientation} (F : Frame X) {a : ℝ} (ha : a ≠ 0)
    (q : EuclideanSpace ℝ (Fin 2)) (i : Fin F.n) (t : ℝ) :
    deriv ((enlarged F ha q).diagram i) t = a • deriv (F.diagram i) t := by
  have h : (enlarged F ha q).diagram i = fun t => a • (F.diagram i t - q) :=
    funext fun t => enlarged_diagram_apply F ha q i t
  rw [h]
  exact (((((F.diagram.contDiff i).differentiable (by simp)) t).hasDerivAt.sub_const q).const_smul
    a).deriv

private theorem leftOf_smul (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    Frame.leftOf (a • v) = a • Frame.leftOf v := by
  ext i
  fin_cases i <;> simp [Frame.leftOf]

/-- The regions of an enlarged drawing are the enlarged regions. -/
theorem ShowsRegions.enlarged {X : OrientedTangleDiagram []} {F : Frame X.toCode}
    {C : Fin X.regions → Set (EuclideanSpace ℝ (Fin 2))} (h : ShowsRegions X F C) {a : ℝ}
    (ha : a ≠ 0) (q : EuclideanSpace ℝ (Fin 2)) :
    ShowsRegions X (enlarged F ha q) fun r => (fun x => a • (x - q)) '' C r := by
  obtain ⟨hinj, hcomp, hcov, hb, hd, hl⟩ := h
  let g : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.subRight q).trans (Homeomorph.smulOfNeZero a ha)
  have hK : (⋃ i, range ((FurtherNotions.enlarged F ha q).diagram i)) =
      g '' ⋃ i, range (F.diagram i) := by
    rw [image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [← range_comp]
    exact congrArg range (funext fun t => enlarged_diagram_apply F ha q i t)
  have hKc : (g '' ⋃ i, range (F.diagram i))ᶜ = g '' (⋃ i, range (F.diagram i))ᶜ :=
    (g.image_compl _).symm
  refine ⟨fun r r' e => hinj (g.injective.image_injective e), fun r => ?_, ?_, ?_, fun c p => ?_,
    fun l t => ?_⟩
  · obtain ⟨x, hx, hC⟩ := hcomp r
    refine ⟨g x, ?_, ?_⟩
    · rw [hK, g.injective.mem_set_image]
      exact hx
    · show g '' C r = _
      rw [hC, hK, hKc, g.image_connectedComponentIn hx]
  · rw [hK, hKc, ← image_iUnion]
    exact image_mono hcov
  · intro hbd
    refine hb ?_
    have h := (hbd.isCompact_closure.image g.symm.continuous).isBounded
    exact h.subset fun x hx => ⟨g x, subset_closure ⟨x, hx, rfl⟩, g.symm_apply_apply x⟩
  · filter_upwards [hd c p] with r hr
    filter_upwards [hr] with ε hε
    refine ⟨_, hε, ?_⟩
    have h (s t : ℝ) : a • (F.diagram (F.comp (c, p)) t -
        ε • Frame.leftOf (s • deriv (F.diagram (F.comp (c, p))) t) - q) =
        (FurtherNotions.enlarged F ha q).diagram (F.comp (c, p)) t - ε • Frame.leftOf
          (s • deriv ((FurtherNotions.enlarged F ha q).diagram (F.comp (c, p))) t) := by
      rw [enlarged_diagram_apply, deriv_enlarged_diagram, leftOf_smul, leftOf_smul, leftOf_smul]
      module
    exact h _ _
  · obtain ⟨hev, r, hr, hsides, hclo⟩ := hl l t
    refine ⟨?_, r, hr, hsides, ?_⟩
    · filter_upwards [hev] with ε hε
      refine ⟨_, hε, ?_⟩
      show a • (_ + ε • _ - q) = (FurtherNotions.enlarged F ha q).diagram (F.loop l).1 t +
        ε • Frame.leftOf (deriv ((FurtherNotions.enlarged F ha q).diagram (F.loop l).1) t)
      rw [enlarged_diagram_apply, deriv_enlarged_diagram, leftOf_smul]
      module
    · show _ ∈ closure (g '' C r)
      rw [← g.image_closure]
      exact ⟨_, hclo, (enlarged_diagram_apply F ha q (F.loop l).1 t).symm⟩

/-- Every record of a link diagram is that of a plane diagram in which a given region contains a
given disc. -/
theorem exists_showsRegions_closedBall (X : OrientedTangleDiagram []) (r : Fin X.regions) (R : ℝ) :
    ∃ (F : Frame X.toCode) (C : Fin X.regions → Set (EuclideanSpace ℝ (Fin 2))),
      ShowsRegions X F C ∧ Metric.closedBall 0 R ⊆ C r := by
  obtain ⟨F, hF⟩ := exists_isPlaneRecord X
  obtain ⟨C, hC⟩ := (isPlaneRecord_iff_showsRegions X F).1 hF
  obtain ⟨q, hq, hr⟩ := hC.2.1 r
  have hK : IsCompact (⋃ i, range (F.diagram i)) :=
    isCompact_iUnion fun i => (F.diagram.periodic i).compact_of_continuous Real.two_pi_pos.ne'
      (F.diagram.contDiff i).continuous
  have hop : IsOpen (C r) := hr ▸ hK.isClosed.isOpen_compl.connectedComponentIn
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hop q (hr ▸ mem_connectedComponentIn hq)
  have ha : (|R| + 1) / ε ≠ 0 := (div_pos (by positivity) hε).ne'
  refine ⟨enlarged F ha q, _, hC.enlarged ha q, fun x hx => ?_⟩
  refine ⟨((|R| + 1) / ε)⁻¹ • x + q, hb ?_, ?_⟩
  · have h0 : 0 < (|R| + 1) / ε := div_pos (by positivity) hε
    rw [mem_ball_iff_norm, add_sub_cancel_right, norm_smul, norm_inv, Real.norm_of_nonneg h0.le,
      inv_mul_lt_iff₀ h0, div_mul_cancel₀ _ hε.ne']
    exact (mem_closedBall_zero_iff.1 hx).trans_lt ((le_abs_self R).trans_lt (lt_add_one _))
  · simp only [add_sub_cancel_right]
    rw [smul_smul, mul_inv_cancel₀ ha, one_smul]

end FurtherNotions
