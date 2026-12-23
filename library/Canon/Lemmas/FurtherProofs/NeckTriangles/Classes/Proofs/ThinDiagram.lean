/-
The classes of triangles and discs of a thin triple.
-/
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.TurnJumps
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.OneHandle.Diagram
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.ThinIndex
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ClassBounds
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ThinCircles
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TorusLimit

/-!
# The classes of a thin triple

The torus with the three circles of a thin triple is a multi-diagram.  A triangle lifts to the
plane, so its multiplicity at the puncture is zero, and its index is the one of its corners.  The
multiplicities jump across the lower circle by the passages of the first edge, which differ by at
most one between two points; so they are bounded above by a bound below.  A disc is the difference
of two triangles.

## Main definitions

* `FurtherProofs.NeckTriangles.thinDiagram`: the multi-diagram.

## Main results

* `FurtherProofs.NeckTriangles.thinDiagram_triangle`: the triangles.
* `FurtherProofs.NeckTriangles.thinDiagram_disc`: the discs.
-/

open Set Metric Filter Topology HeegaardFloer HeegaardFloer.ModelDisk FloerAnalysis
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis.Stab FloerAnalysis.OneHandle AngleTorus FloerTheory.TorusTwist

/-! ### Passages -/

/-- The passages of two points along one path differ by at most one. -/
theorem crossCount_le_add_one (θ θ' s t : ℝ) : crossCount θ s t ≤ crossCount θ' s t + 1 := by
  have key : ∀ θ, ⌊(t - s) / (2 * π)⌋ ≤ crossCount θ s t ∧
      crossCount θ s t ≤ ⌊(t - s) / (2 * π)⌋ + 1 := fun θ => by
    have e : (t - θ) / (2 * π) = (s - θ) / (2 * π) + (t - s) / (2 * π) := by ring
    have h1 := Int.le_floor_add ((s - θ) / (2 * π)) ((t - s) / (2 * π))
    have h2 := Int.le_floor_add_floor ((s - θ) / (2 * π)) ((t - s) / (2 * π))
    rw [crossCount, e]
    omega
  have h1 := (key θ).2
  have h2 := (key θ').1
  omega

/-- Values that are passages, the last one with the opposite sign, are bounded above by a bound
below. -/
theorem le_add_one_of_crossCount {t : Fin 3 → ℤ} {x : Fin 3 → ℝ} {a b : ℝ}
    (ht : ∀ i, t i = (if i = 2 then -1 else 1) * crossCount (x i) a b) {K : ℕ}
    (hK : ∀ i, -(K : ℤ) ≤ t i) (i : Fin 3) : t i ≤ K + 1 := by
  have h0 := ht 0
  have h1 := ht 1
  have h2 := ht 2
  rw [if_neg (by decide), one_mul] at h0 h1
  rw [if_pos rfl, neg_one_mul] at h2
  have c02 := crossCount_le_add_one (x 0) (x 2) a b
  have c12 := crossCount_le_add_one (x 1) (x 2) a b
  have k0 := hK 0
  have k2 := hK 2
  fin_cases i
  · show t 0 ≤ K + 1
    omega
  · show t 1 ≤ K + 1
    omega
  · show t 2 ≤ K + 1
    omega

/-! ### The diagram -/

variable {h R : ℝ} {q : Fin 3 → ℂ}

/-- The torus with the circles of a thin triple as a multi-diagram. -/
abbrev thinDiagram (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R) : MultiDiagram 3 :=
  torusMultiDiagram (by norm_num) (thinCircles h0 h1 hq).isTorusSystem

/-- The circles of the diagram. -/
theorem circleUnion_thinDiagram (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R) :
    circleUnion (thinDiagram h0 h1 hq) = ⋃ i, range (thinTriple h i) :=
  iUnion_congr fun i => iUnion_const (ι := Fin 1) (range (thinTriple h i))

/-- **The lift of a triangle.** -/
theorem exists_lift_of_isWhitneyTriangle (hh : |h| ≤ 1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    {x y v : SymmetricProductSpace AngleTorus 1}
    (hW : IsWhitneyTriangle (torus fun _ => range (thinTriple h 0))
      (torus fun _ => range (thinTriple h 1)) (torus fun _ => range (thinTriple h 2)) x y v u) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1) ∧ HasThinEdges h F ∧
      ∀ z ∈ closedBall (0 : ℂ) 1,
        diskExtension u z = SymmetricProductSpace.mk fun _ => proj (F z) := by
  have hu : ∀ z : ℂ, ∀ hz : ‖z‖ = 1, diskExtension u z = u ⟨z, mem_closedBall_zero_iff.2 hz.le⟩ :=
    fun z hz => dif_pos _
  obtain ⟨F, hF, hFu, hE⟩ := exists_disc_lift hh (q := fun z => pointDiffeo (diskExtension u z))
    (pointDiffeo.continuous.comp_continuousOn (MultiplicityUnique.continuousOn_diskExtension u))
    (fun z hz hre => mem_torus_iff_pointDiffeo.1 (hu z hz ▸ hW.2.2.2.1 _ hz hre))
    (fun z hz hre him => mem_torus_iff_pointDiffeo.1 (hu z hz ▸ hW.2.2.2.2.1 _ hz hre him))
    (fun z hz hre him => mem_torus_iff_pointDiffeo.1 (hu z hz ▸ hW.2.2.2.2.2 _ hz hre him))
  exact ⟨F, hF, hE, fun z hz => pointDiffeo.injective
    ((hFu z hz).symm.trans (pointDiffeo_mk fun _ => proj (F z)).symm)⟩

/-- **The multiplicity at the puncture** of a triangle is zero: its lift shrinks to the real
line. -/
theorem hasWindingAt_puncture (hh : |h| ≤ 1) {F : ℂ → ℂ} (hF : ContinuousOn F (closedBall 0 1))
    (hE : HasThinEdges h F) {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hu : ∀ z ∈ closedBall (0 : ℂ) 1,
      diskExtension u z = SymmetricProductSpace.mk fun _ => proj (F z)) :
    HasWindingAt (torusCoordinates.point 0) u 0 := by
  set G : ℝ × ℂ → SymmetricProductSpace AngleTorus 1 := fun p => SymmetricProductSpace.mk fun _ =>
    proj (((F p.2).re : ℂ) + ((p.1 * (F p.2).im : ℝ) : ℂ) * Complex.I) with hG
  have hpt : ∀ {p : Fin 1 → AngleTorus} {e : AngleTorus}, SymmetricProductSpace.mk p =
      SymmetricProductSpace.mk (fun _ => e) → ∀ k, p k = e := fun {p e} hp k => by
    have := congrArg pointDiffeo hp
    rwa [pointDiffeo_mk, pointDiffeo_mk, Subsingleton.elim 0 k] at this
  have hcore : ∀ a b : ℝ, |b| ≤ 1 →
      proj ((a : ℂ) + (b : ℂ) * Complex.I) ≠ torusCoordinates.point 0 := fun a b hb he =>
    notMem_torusCoord_source_of_mem_core' ⟨b, abs_le.1 hb, by rw [proj_ofReal_add]; rfl⟩
      (he ▸ torusCoordinates.point_mem 0)
  have hGc : ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ closedBall 0 1) := by
    have hF' : ContinuousOn (fun p : ℝ × ℂ => F p.2) (Icc (0 : ℝ) 1 ×ˢ closedBall 0 1) :=
      hF.comp continuous_snd.continuousOn fun p hp => hp.2
    refine SymmetricProductSpace.mk.continuous.comp_continuousOn (continuousOn_pi.2 fun _ =>
      continuous_proj.comp_continuousOn ?_)
    exact (Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_re.comp_continuousOn
      hF')).add ((Complex.continuous_ofReal.comp_continuousOn (continuous_fst.continuousOn.mul
        (Complex.continuous_im.comp_continuousOn hF'))).mul continuousOn_const)
  refine (HasDiscWinding.of_homotopy SymmetricProductSpace.isQuotientMap_mk
    SymmetricProductSpace.mk_eq_mk_iff (F := G) hGc (fun s hs z hz p hp k => ?_)
    (hasDiscWinding_zero_of_forall_ne SymmetricProductSpace.isQuotientMap_mk
      SymmetricProductSpace.mk_eq_mk_iff ?_ fun z hz p hp k => ?_)).congr fun z hz => ?_
  · rw [hpt hp k]
    rcases hE.re_eq_zero_or (mem_sphere_zero_iff_norm.1 hz) with h' | h'
    · rw [h', proj_ofReal_add, Circle.exp_zero]
      exact fun he => (mk_notMem_torusCoord_source _).2 (he ▸ torusCoordinates.point_mem 0)
    · refine hcore _ _ ?_
      rw [abs_mul, abs_of_nonneg hs.1]
      exact mul_le_one₀ hs.2 (abs_nonneg _) (h'.trans hh)
  · exact hGc.comp (f := fun z : ℂ => ((0 : ℝ), z)) (by fun_prop)
      fun z hz => ⟨left_mem_Icc.2 zero_le_one, hz⟩
  · rw [hpt hp k]
    exact hcore _ _ (by simp)
  · rw [hu z hz, hG]
    simp only [one_mul, Complex.re_add_im]

/-- The points beside the lower circle. -/
theorem sidePoint_torusLower (θ ε : ℝ) :
    sidePoint torusLower θ ε = proj ((θ : ℂ) + (ε : ℂ) * Complex.I) := by
  have h0 : AngleTorus.chart (torusLower (Circle.exp θ)) (torusLower (Circle.exp θ)) = 0 := by
    simp [AngleTorus.chart_apply, AngleTorus.angleChart_apply]
  show (AngleTorus.chart (torusLower (Circle.exp θ))).symm
    (AngleTorus.chart (torusLower (Circle.exp θ)) (torusLower (Circle.exp θ)) +
      ε * (Complex.I * velocity torusLower (Circle.exp θ))) = _
  rw [h0, show velocity torusLower (Circle.exp θ) = 1 from AngleTorus.deriv_chartAt_fst 1 _,
    AngleTorus.chart_symm_apply, proj_ofReal_add]
  exact Prod.ext (by simp [torusLower, AngleTorus.mk]) (by simp [torusLower, AngleTorus.mk])

section Values

variable (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R)
  {x y v : SymmetricProductSpace AngleTorus 1}
  {ψ : TriangleClass (torus (range ∘ (thinDiagram h0 h1 hq).curve 0))
    (torus (range ∘ (thinDiagram h0 h1 hq).curve 1))
    (torus (range ∘ (thinDiagram h0 h1 hq).curve 2)) x y v} {f : AngleTorus → ℤ}
  (hf : HS.IsTriangleMultiplicities ((thinDiagram h0 h1 hq).curve 0)
    ((thinDiagram h0 h1 hq).curve 1) ((thinDiagram h0 h1 hq).curve 2) ψ f)

include hf

/-- The values beside the lower circle over a marked point are those at this point and at the
puncture. -/
theorem values_beside (i : Fin 3) {y : ℝ} :
    ((∃ s ∈ Ioo (0 : ℝ) 1, y = s * (h * thinHeight (q i).re)) →
      f (proj (((q i).re : ℂ) + (y : ℂ) * Complex.I)) = f (proj (q i))) ∧
    (y ∈ Ioc (-π) π → y * (h * thinHeight (q i).re) < 0 →
      f (proj (((q i).re : ℂ) + (y : ℂ) * Complex.I)) = f (torusCoordinates.point 0)) := by
  have hself : ∀ i, ‖q i - q i‖ ≤ 2 * R := fun i => by
    rw [sub_self, norm_zero]
    exact mul_nonneg zero_le_two hq.pos.le
  have hconst : ∀ {p w : AngleTorus},
      p ∈ connectedComponentIn (⋃ i, range (thinTriple h i))ᶜ w → f w = f p := fun {p w} hp =>
    (eq_of_mem_connectedComponentIn (D := thinDiagram h0 h1 hq) hf
      (circleUnion_thinDiagram h0 h1 hq ▸ hp)).symm
  have hre : (((q i).re : ℂ) + (y : ℂ) * Complex.I).re = (q i).re := by simp
  have him : (((q i).re : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  obtain ⟨a, b, hab, hi⟩ : ∃ a b, (∀ u ∈ Ioo a b, u ≠ 0 ∧ |u| < 2 * π ∧ Real.cos u ≠ 0) ∧
      (q i).re ∈ Ioo a b := by
    fin_cases i
    exacts [⟨_, _, fun u => (thin_intervals u).1, hq.re_zero _ (hself 0)⟩,
      ⟨_, _, fun u => (thin_intervals u).2.1, hq.re_one _ (hself 1)⟩,
      ⟨_, _, fun u => (thin_intervals u).2.2, hq.re_two _ (hself 2)⟩]
  refine ⟨fun hy => hconst (proj_mem_thin_component h0 h1 hab (by rwa [hre]) hi
    (by rwa [hre, him]) (hq.im_eq i _ (hself i))), fun hy hneg => ?_⟩
  have hpt : torusCoordinates.point 0 = proj ((π : ℂ) + (π : ℂ) * Complex.I) :=
    (proj_ofReal_add π π).symm
  rw [hpt]
  exact hconst (proj_pi_mem_component h0 h1 (hab _ hi).1 (hab _ hi).2.1
    (fun h' => by simp [h'] at hneg) hy
    (fun h' => (mul_self_nonneg y).not_gt (by rwa [← h'] at hneg)) fun ⟨s, hs, h'⟩ => by
      rw [h'] at hneg
      nlinarith [mul_nonneg hs.1.le (mul_self_nonneg (h * thinHeight (q i).re))])

/-- **The values at the marked points** are passages of a path of angles that ends at zero. -/
theorem exists_eq_crossCount : ∃ b : ℝ, ∀ i, f (proj (q i)) - f (torusCoordinates.point 0) =
    (if i = 2 then -1 else 1) * crossCount (q i).re b 0 := by
  have hπ := Real.pi_pos
  have hfam := (thinDiagram h0 h1 hq).isCurveFamily_curve
  have hself : ∀ i, ‖q i - q i‖ ≤ 2 * R := fun i => by
    rw [sub_self, norm_zero]
    linarith [hq.pos]
  induction ψ using Quot.ind with
  | mk u =>
    obtain ⟨u, hu⟩ := u
    obtain ⟨-, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle (q := SymmetricProductSpace.mk)
      (a := (thinDiagram h0 h1 hq).curve 0) (b := (thinDiagram h0 h1 hq).curve 1)
      (c := (thinDiagram h0 h1 hq).curve 2) hu
    obtain ⟨A, hA⟩ : ∃ A, IsBoundaryLift _ u (-(π / 2)) (π / 2) A :=
      exists_isBoundaryLift (hfam 0) (hedge 0 (by omega))
    obtain ⟨C, hC⟩ : ∃ C, IsBoundaryLift _ u (π / 2) π C :=
      exists_isBoundaryLift (hfam 2) (hedge 1 (by omega))
    obtain ⟨B, hB⟩ : ∃ B, IsBoundaryLift _ u π (3 * π / 2) B :=
      exists_isBoundaryLift (hfam 1) (hedge 2 (by omega))
    -- the first edge ends over a multiple of a turn
    obtain ⟨n, hn⟩ : ∃ n : ℤ, A 0 (π / 2) = 0 + n * (2 * π) := by
      have h3 := congrArg pointDiffeo ((hA.2 (π / 2) ⟨by linarith, le_rfl⟩).trans
        (hC.2 (π / 2) ⟨le_rfl, half_le_self hπ.le⟩).symm)
      rw [pointDiffeo_mk, pointDiffeo_mk] at h3
      exact Circle.exp_eq_exp.1 ((congrArg Prod.fst h3).trans Circle.exp_zero.symm)
    set s := A 0 (-(π / 2))
    set t := A 0 (π / 2)
    refine ⟨s - n * (2 * π), fun i => ?_⟩
    have hcount : crossCount (q i).re (s - n * (2 * π)) 0 = crossCount (q i).re s t := by
      have c1 := DomainDetermines.crossCount_add_int_mul (q i).re (s - n * (2 * π)) n
      have c2 := DomainDetermines.crossCount_add_int_mul (q i).re 0 n
      rw [sub_add_cancel] at c1
      rw [← hn] at c2
      have c3 := crossCount_add (q i).re (s - n * (2 * π)) s t
      have c4 := crossCount_add (q i).re (s - n * (2 * π)) 0 t
      omega
    have hjump : HasJump f torusLower (q i).re (crossCount (q i).re s t) := by
      refine (hasJump_edges (hfam 0) (hfam 1) (hfam 2) hA hC hB (fun w k1 k2 k3 => hf.hasWindingAt w
        (fun k ⟨t, ht⟩ => k1 k t ht) (fun k ⟨t, ht⟩ => k2 k t ht) fun k ⟨t, ht⟩ => k3 k t ht)
        0 (q i).re).1 (fun _ ⟨t, ht⟩ => ?_) fun _ ⟨t, ht⟩ => ?_
      · obtain ⟨rfl, hc⟩ := cos_arg_eq_zero_of_mem h0.ne' (abs_le.2
          ⟨le_trans (by norm_num) h0.le, h1.trans
          (by norm_num)⟩)
          (s := Circle.exp (q i).re) ht.symm
        rw [Complex.cos_arg (Circle.coe_ne_zero _), Circle.norm_coe, div_one, Circle.coe_exp,
          Complex.exp_ofReal_mul_I_re] at hc
        exact (hq.facts (hself i)).1 hc
      · obtain ⟨m, hm⟩ :=
          Circle.exp_eq_exp.1 ((congrArg Prod.fst ht).symm.trans Circle.exp_zero.symm)
        exact (hq.facts (hself i)).2 m (by rw [hm]; ring)
    rw [hcount]
    set H := h * thinHeight (q i).re with hH
    have hH0 : H ≠ 0 := mul_ne_zero h0.ne' fun h' =>
      (hq.facts (hself i)).1 (thinHeight_eq_zero_iff.1 h')
    obtain ⟨ε, hε, hε0, hε1⟩ := (hjump.and (Ioo_mem_nhdsGT (lt_min (abs_pos.2 hH0) hπ))).exists
    rw [sidePoint_torusLower, sidePoint_torusLower] at hε
    have hεH := hε1.trans_le (min_le_left _ _)
    have hεπ := hε1.trans_le (min_le_right _ _)
    split_ifs with hi
    · have hneg : H < 0 := by
        subst hi
        have hx := hq.re_two _ (hself 2)
        exact mul_neg_of_pos_of_neg h0 ((thinHeight_facts _).2.1
          (Real.cos_neg_of_pi_div_two_lt_of_lt hx.1 (by linarith [hx.2])))
      rw [abs_of_neg hneg] at hεH
      rw [(values_beside h0 h1 hq hf i).2 ⟨neg_lt.2 ((neg_le_self hε0.le).trans_lt hεπ), hεπ.le⟩
          (mul_neg_of_pos_of_neg hε0 hneg),
        (values_beside h0 h1 hq hf i).1 ⟨-ε / H, ⟨div_pos_of_neg_of_neg (neg_lt_zero.2 hε0) hneg,
          (div_lt_one_of_neg hneg).2 (lt_neg.2 hεH)⟩, (div_mul_cancel₀ _ hH0).symm⟩] at hε
      omega
    · have hpos : 0 < H := by
        have hx : (q i).re ∈ Ioo (-(π / 2)) (π / 2) := by
          obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
          · have hx := hq.re_zero _ (hself 0)
            exact ⟨hx.1, hx.2.trans_le (div_nonneg (hε0.le.trans hεπ.le) zero_le_two)⟩
          · have hx := hq.re_one _ (hself 1)
            exact ⟨by linarith [hx.1], hx.2⟩
        exact mul_pos h0 ((thinHeight_facts _).1 (Real.cos_pos_of_mem_Ioo hx))
      rw [abs_of_pos hpos] at hεH
      rw [(values_beside h0 h1 hq hf i).1 ⟨ε / H, ⟨div_pos hε0 hpos, (div_lt_one hpos).2 hεH⟩,
          (div_mul_cancel₀ _ hH0).symm⟩,
        (values_beside h0 h1 hq hf i).2 ⟨neg_lt_neg hεπ, (neg_le_self hε0.le).trans hεπ.le⟩
            (mul_neg_of_neg_of_pos (neg_lt_zero.2 hε0) (hε0.trans_le hεH.le))] at hε
      omega

/-- **The multiplicity at the puncture and the index.** -/
theorem eq_zero_and_index {e : AngleTorus} (hx : x = SymmetricProductSpace.mk fun _ => e) {μ : ℤ}
    (hμ : IsTriangleIndex (range ∘ (thinDiagram h0 h1 hq).curve 0)
      (range ∘ (thinDiagram h0 h1 hq).curve 1) (range ∘ (thinDiagram h0 h1 hq).curve 2) ψ μ)
    (e₁ e₂ : AngleTorus) : f (torusCoordinates.point 0) = 0 ∧
      μ = (thinCircles h0 h1 hq).triangleIndex e e₁ e₂ := by
  classical
  have hh : |h| ≤ 1 := abs_le.2 ⟨le_trans (by norm_num) h0.le, h1.trans (by norm_num)⟩
  have hfam := (thinDiagram h0 h1 hq).isCurveFamily_curve
  have hpt : ∀ (i : Fin 3) (k : Fin 1), torusCoordinates.point 0 ∉
      range ((thinDiagram h0 h1 hq).curve i k) := fun i _ ⟨t, ht⟩ =>
    (thinCircles h0 h1 hq).isTorusSystem.notMem i t (by
      rw [show (thinCircles h0 h1 hq).circle i t = torusCoordinates.point 0 from ht]
      exact torusCoordinates.point_mem 0)
  induction ψ using Quot.ind with
  | mk u =>
    obtain ⟨u, hu⟩ := u
    obtain ⟨F, hF, hE, huF⟩ := exists_lift_of_isWhitneyTriangle hh hu
    refine ⟨(hf.hasWindingAt _ (hpt 0) (hpt 1) (hpt 2)).unique (hasWindingAt_puncture hh hF hE huF),
      ?_⟩
    have hμ' := (Polygon.existsUnique_isTriangleIndex (hfam 0) (hfam 1) (hfam 2)
      ((thinDiagram h0 h1 hq).pair 0 1 (by decide)).crosses
      ((thinDiagram h0 h1 hq).pair 1 2 (by decide)).crosses
      ((thinDiagram h0 h1 hq).pair 0 2 (by decide)).crosses _).unique hμ
      (isTriangleIndex_of_hasThinEdges h0 (h1.trans (by norm_num)) hF hE huF hu)
    have he : e = proj (F (-Complex.I)) := by
      have h2 := huF (-Complex.I) (by simp)
      rw [diskExtension, dif_pos (by simp), hu.1 _ rfl, hx] at h2
      simpa only [pointDiffeo_mk] using congrArg pointDiffeo h2
    have hiff : Real.sin (F (-Complex.I)).re = 1 ↔ e = proj (π / 2 : ℝ) := by
      rw [he, Real.sin_eq_one_iff]
      refine ⟨fun ⟨k, hk⟩ => Prod.ext (Circle.exp_eq_exp.2 ⟨k, ?_⟩) ?_, fun h' => ?_⟩
      · rw [Complex.ofReal_re, hk]
      · show Circle.exp (F (-Complex.I)).im = Circle.exp ((π / 2 : ℝ) : ℂ).im
        rw [(hE.corner h0).1, Complex.ofReal_im]
      · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h')
        exact ⟨k, by rw [hk, Complex.ofReal_re]⟩
    rw [hμ']
    exact if_congr hiff rfl rfl

end Values

/-- **The classes of triangles**: the index, and the bound of the multiplicities at the marked
points by a bound below. -/
theorem thinDiagram_triangle (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R)
    {x : (thinDiagram h0 h1 hq).Generator 0 1} {y : (thinDiagram h0 h1 hq).Generator 1 2}
    {v : (thinDiagram h0 h1 hq).Generator 0 2} {e e₁ e₂ : AngleTorus}
    (hx : x.1 = SymmetricProductSpace.mk fun _ => e) (ψ : (thinDiagram h0 h1 hq).TriClass x y v)
    {f : AngleTorus → ℤ} (hf : HS.IsTriangleMultiplicities ((thinDiagram h0 h1 hq).curve 0)
      ((thinDiagram h0 h1 hq).curve 1) ((thinDiagram h0 h1 hq).curve 2) ψ f) {μ : ℤ}
    (hμ : IsTriangleIndex (range ∘ (thinDiagram h0 h1 hq).curve 0)
      (range ∘ (thinDiagram h0 h1 hq).curve 1) (range ∘ (thinDiagram h0 h1 hq).curve 2) ψ μ) :
    μ = 2 * f (torusCoordinates.point 0) + (thinCircles h0 h1 hq).triangleIndex e e₁ e₂ ∧
      ∀ K : ℕ, (∀ i, -(K : ℤ) ≤ f (AngleTorus.proj (q i)) - f (torusCoordinates.point 0)) →
        ∀ i, f (AngleTorus.proj (q i)) - f (torusCoordinates.point 0) ≤ K + 1 := by
  obtain ⟨hz, hi⟩ := eq_zero_and_index h0 h1 hq hf hx hμ e₁ e₂
  obtain ⟨b, hb⟩ := exists_eq_crossCount h0 h1 hq hf
  exact ⟨by rw [hz, hi, mul_zero, zero_add], fun K => le_add_one_of_crossCount hb⟩

/-! ### Discs -/

/-- **Triangles exist** at all corners: at the second crossing of the first two circles it is the
reflection of the one at the first. -/
theorem nonempty_triClass (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R)
    (x : (thinDiagram h0 h1 hq).Generator 0 1) (y : (thinDiagram h0 h1 hq).Generator 1 2)
    (v : (thinDiagram h0 h1 hq).Generator 0 2) :
    Nonempty ((thinDiagram h0 h1 hq).TriClass x y v) := by
  have hh : |h| ≤ 1 := abs_le.2 ⟨by linarith, h1.trans (by norm_num)⟩
  obtain ⟨e, ⟨⟨c1, c2, c3, e1, e2, e3⟩, -⟩, -⟩ := exists_thinTriangle h0 (by linarith : h ≤ 1)
  have key : ∀ g : AngleTorus → AngleTorus, Continuous g →
      (∀ i, ∀ p ∈ range (thinTriple h i), g p ∈ range (thinTriple h i)) →
      g (proj (-(π / 2 : ℝ))) = pointDiffeo x.1 → g (proj (h * Complex.I)) = proj (h * Complex.I) →
      g (proj 0) = proj 0 → Nonempty ((thinDiagram h0 h1 hq).TriClass x y v) := by
    intro g hg hgi g1 g2 g3
    have hy := (thinTriple_crossings h0.ne' hh).2.1 (mem_torus_iff_pointDiffeo.1 y.2.1)
      (mem_torus_iff_pointDiffeo.1 y.2.2)
    have hv := (thinTriple_crossings h0.ne' hh).2.2 (mem_torus_iff_pointDiffeo.1 v.2.1)
      (mem_torus_iff_pointDiffeo.1 v.2.2)
    have hT : ∀ i, ∀ p ∈ range (thinTriple h i),
        pointDiffeo.symm (g p) ∈ torus (range ∘ (thinDiagram h0 h1 hq).curve i) := fun i p hp =>
      mem_torus_iff_pointDiffeo.2 (by
        rw [pointDiffeo.apply_symm_apply]
        exact hgi i p hp)
    exact ⟨Quot.mk _ ⟨⟨fun z => pointDiffeo.symm (g (e z)),
      pointDiffeo.symm.continuous.comp (hg.comp e.continuous)⟩,
      fun z hz => by
        show pointDiffeo.symm (g (e z)) = _
        rw [c1 z hz, g1, pointDiffeo.symm_apply_apply],
      fun z hz => by
        show pointDiffeo.symm (g (e z)) = _
        rw [c2 z hz, g2, ← hy, pointDiffeo.symm_apply_apply],
      fun z hz => by
        show pointDiffeo.symm (g (e z)) = _
        rw [c3 z hz, g3, ← hv, pointDiffeo.symm_apply_apply],
      fun z hz h' => hT 0 _ (e1 z hz h'), fun z hz h' h'' => hT 1 _ (e2 z hz h' h''),
      fun z hz h' h'' => hT 2 _ (e3 z hz h' h'')⟩⟩
  rcases (thinTriple_crossings h0.ne' hh).1 (mem_torus_iff_pointDiffeo.1 x.2.1)
    (mem_torus_iff_pointDiffeo.1 x.2.2) with hx | hx
  · exact key id continuous_id (fun _ _ => id) hx.symm rfl rfl
  · have hr : ∀ w : ℂ, AngleTorus.mk (proj w).1⁻¹ (proj w).2 = proj (-conj w) := fun w =>
      Prod.ext ((Circle.exp_neg _).symm.trans (by simp [proj, AngleTorus.mk]))
        (by simp [proj, AngleTorus.mk])
    refine key (fun p => AngleTorus.mk p.1⁻¹ p.2) (AngleTorus.continuous_mk
      (continuous_inv.comp AngleTorus.continuous_fst) AngleTorus.continuous_snd) ?_ ?_ ?_ ?_
    · rintro i _ ⟨s, rfl⟩
      fin_cases i
      · exact ⟨s⁻¹, rfl⟩
      · exact ⟨s⁻¹, Prod.ext rfl (by simp [thinTriple, thinLower, AngleTorus.mk])⟩
      · exact ⟨s, Prod.ext inv_one.symm rfl⟩
    · rw [hr, hx, map_neg, neg_neg, Complex.conj_ofReal]
    · rw [hr]
      simp
    · rw [hr]
      simp

/-- **The difference of two triangles.**  If the multiplicities and the index of one triangle are
those of another and what is added to them, the latter are zero at the puncture, the difference of
the indices at the corners, and bounded above at the marked points by a bound below. -/
theorem difference_of_triangles (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R)
    {x y v x' y' v' : SymmetricProductSpace AngleTorus 1}
    {ψ : TriangleClass (torus (range ∘ (thinDiagram h0 h1 hq).curve 0))
      (torus (range ∘ (thinDiagram h0 h1 hq).curve 1))
      (torus (range ∘ (thinDiagram h0 h1 hq).curve 2)) x y v}
    {ψ' : TriangleClass (torus (range ∘ (thinDiagram h0 h1 hq).curve 0))
      (torus (range ∘ (thinDiagram h0 h1 hq).curve 1))
      (torus (range ∘ (thinDiagram h0 h1 hq).curve 2)) x' y' v'} {f g : AngleTorus → ℤ}
    (hg : HS.IsTriangleMultiplicities ((thinDiagram h0 h1 hq).curve 0)
      ((thinDiagram h0 h1 hq).curve 1) ((thinDiagram h0 h1 hq).curve 2) ψ g)
    (hf : HS.IsTriangleMultiplicities ((thinDiagram h0 h1 hq).curve 0)
      ((thinDiagram h0 h1 hq).curve 1) ((thinDiagram h0 h1 hq).curve 2) ψ' (f + g))
    {e e' : AngleTorus} (hx : x = SymmetricProductSpace.mk fun _ => e)
    (hx' : x' = SymmetricProductSpace.mk fun _ => e') {μ ν : ℤ}
    (hν : IsTriangleIndex (range ∘ (thinDiagram h0 h1 hq).curve 0)
      (range ∘ (thinDiagram h0 h1 hq).curve 1) (range ∘ (thinDiagram h0 h1 hq).curve 2) ψ ν)
    (hμ : IsTriangleIndex (range ∘ (thinDiagram h0 h1 hq).curve 0)
      (range ∘ (thinDiagram h0 h1 hq).curve 1) (range ∘ (thinDiagram h0 h1 hq).curve 2)
      ψ' (μ + ν)) :
    μ = 2 * f (torusCoordinates.point 0) + ((thinCircles h0 h1 hq).triangleIndex e' e e -
      (thinCircles h0 h1 hq).triangleIndex e e e) ∧
      ∀ K : ℕ, (∀ i, -(K : ℤ) ≤ f (AngleTorus.proj (q i)) - f (torusCoordinates.point 0)) →
        ∀ i, f (AngleTorus.proj (q i)) - f (torusCoordinates.point 0) ≤ K + 1 := by
  obtain ⟨z1, i1⟩ := eq_zero_and_index h0 h1 hq hg hx hν e e
  obtain ⟨z2, i2⟩ := eq_zero_and_index h0 h1 hq hf hx' hμ e e
  obtain ⟨b, hb⟩ := exists_eq_crossCount h0 h1 hq hg
  obtain ⟨b', hb'⟩ := exists_eq_crossCount h0 h1 hq hf
  rw [Pi.add_apply, z1, add_zero] at z2
  refine ⟨by rw [z2]; linarith, fun K => le_add_one_of_crossCount (a := b') (b := b)
    (x := fun i => (q i).re) fun i => ?_⟩
  have h2 := hb' i
  rw [← crossCount_add (q i).re b' b 0, mul_add, ← hb i, Pi.add_apply, Pi.add_apply] at h2
  linarith

/-- **The classes of discs**: the index, and the bound of the multiplicities at the marked points by
a bound below. -/
theorem thinDiagram_disc (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R) {i j : Fin 3}
    (hij : i < j) {x y : (thinDiagram h0 h1 hq).Generator i j} {e e' : AngleTorus}
    (hx : x.1 = SymmetricProductSpace.mk fun _ => e)
    (hy : y.1 = SymmetricProductSpace.mk fun _ => e') (φ : (thinDiagram h0 h1 hq).DiscClass x y)
    {f : AngleTorus → ℤ} (hf : IsDomain (range ∘ (thinDiagram h0 h1 hq).curve i)
      (range ∘ (thinDiagram h0 h1 hq).curve j) φ f) {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ (thinDiagram h0 h1 hq).curve i)
      (range ∘ (thinDiagram h0 h1 hq).curve j) φ μ) :
    μ = 2 * f (torusCoordinates.point 0) + (thinCircles h0 h1 hq).discIndex i j e e' ∧
      ∀ K : ℕ, (∀ a, -(K : ℤ) ≤ f (AngleTorus.proj (q a)) - f (torusCoordinates.point 0)) →
        ∀ a, f (AngleTorus.proj (q a)) - f (torusCoordinates.point 0) ≤ K + 1 := by
  have hfam := (thinDiagram h0 h1 hq).isCurveFamily_curve
  have h01 := ((thinDiagram h0 h1 hq).pair 0 1 (by decide)).crosses
  have h12 := ((thinDiagram h0 h1 hq).pair 1 2 (by decide)).crosses
  have h02 := ((thinDiagram h0 h1 hq).pair 0 2 (by decide)).crosses
  have gen : ∀ {i j : Fin 3} (w : ℂ), proj w ∈ range (thinTriple h i) →
      proj w ∈ range (thinTriple h j) → Nonempty ((thinDiagram h0 h1 hq).Generator i j) :=
    fun w hi hj => ⟨pointDiffeo.symm (proj w), mem_torus_iff_pointDiffeo.2 (by
      rwa [pointDiffeo.apply_symm_apply]), mem_torus_iff_pointDiffeo.2 (by
      rwa [pointDiffeo.apply_symm_apply])⟩
  obtain ⟨x₀⟩ := gen (i := 0) (j := 1) (-(π / 2) : ℝ) ((proj_mem_thin _).1 (by simp))
    ((proj_mem_thin _).2.1 (by simp [thinHeight_eq_zero_iff]))
  obtain ⟨y₀⟩ := gen (i := 1) (j := 2) (h * Complex.I)
    ((proj_mem_thin _).2.1 (by simp [thinHeight_zero])) ((proj_mem_thin _).2.2 (by simp))
  obtain ⟨v₀⟩ := gen (i := 0) (j := 2) 0 ((proj_mem_thin _).1 rfl) ((proj_mem_thin _).2.2 rfl)
  have hx₀ : x₀.1 = SymmetricProductSpace.mk fun _ => pointDiffeo x₀.1 :=
    pointDiffeo.injective (pointDiffeo_mk _).symm
  have hoff : ∀ {a b : Fin 1 → Circle → AngleTorus} {p : AngleTorus}, (∀ k, p ∉ range (a k)) →
      (∀ k, p ∉ range (b k)) → p ∈ offCurves (range ∘ a) (range ∘ b) := fun ha hb => by
    simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
    exact ⟨ha, hb⟩
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨
      (i = 0 ∧ j = 2) := by omega
  · obtain ⟨ψ⟩ := nonempty_triClass h0 h1 hq y y₀ v₀
    obtain ⟨g, hg⟩ := HS.exists_isTriangleMultiplicities ψ
    obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex (hfam 0) (hfam 1) (hfam 2) h01 h12 h02
      ψ
    have key := difference_of_triangles h0 h1 hq (ψ' := spliceFirst φ ψ) hg (f := f)
      (fun p k1 k2 k3 => isTriangleMultiplicity_spliceFirst k1 k2 k3 ((hf p (hoff k1 k2) _).2 rfl)
        (hg p k1 k2 k3)) hy hx hν
      (Polygon.isTriangleIndex_spliceFirst (hfam 0) (hfam 1) (hfam 2) h01 h12 h02 hμ hν)
    refine ⟨key.1.trans (congrArg _ ?_), key.2⟩
    simp only [thinCircles]
    split_ifs <;> simp_all
  · obtain ⟨ψ⟩ := nonempty_triClass h0 h1 hq x₀ y v₀
    obtain ⟨g, hg⟩ := HS.exists_isTriangleMultiplicities ψ
    obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex (hfam 0) (hfam 1) (hfam 2) h01 h12 h02
      ψ
    have key := difference_of_triangles h0 h1 hq (ψ' := spliceSecond φ ψ) hg (f := f)
      (fun p k1 k2 k3 => isTriangleMultiplicity_spliceSecond k1 k2 k3 ((hf p (hoff k2 k3) _).2 rfl)
        (hg p k1 k2 k3)) hx₀ hx₀ hν
      (Polygon.isTriangleIndex_spliceSecond (hfam 0) (hfam 1) (hfam 2) h01 h12 h02 hμ hν)
    exact ⟨key.1.trans (congrArg _ (sub_self _)), key.2⟩
  · obtain ⟨ψ⟩ := nonempty_triClass h0 h1 hq x₀ y₀ x
    obtain ⟨g, hg⟩ := HS.exists_isTriangleMultiplicities ψ
    obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex (hfam 0) (hfam 1) (hfam 2) h01 h12 h02
      ψ
    have key := difference_of_triangles h0 h1 hq (ψ' := spliceThird ψ φ) hg (f := f) (μ := μ)
      (fun p k1 k2 k3 => by
        rw [Pi.add_apply, add_comm]
        exact isTriangleMultiplicity_spliceThird k1 k2 k3 (hg p k1 k2 k3)
          ((hf p (hoff k1 k3) _).2 rfl)) hx₀ hx₀ hν
      (add_comm ν μ ▸ Polygon.isTriangleIndex_spliceThird (hfam 0) (hfam 1) (hfam 2) h01 h12 h02
        hν hμ)
    exact ⟨key.1.trans (congrArg _ (sub_self _)), key.2⟩

end FurtherProofs.NeckTriangles

end
