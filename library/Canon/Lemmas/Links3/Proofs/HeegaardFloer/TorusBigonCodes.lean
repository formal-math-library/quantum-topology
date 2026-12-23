/-
The cell codes of the standard diagrams of genus one with bigons.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain
import Canon.Lemmas.HeegaardFloer.CliffordTorus
import Canon.Lemmas.Links3.Proofs.HeegaardFloer.ParallelCrossings
import Canon.Published3.HeegaardFloer.GenusOneDiagrams
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The codes of the diagrams of genus one with bigons

The circles of `Published3.circleSphereDiagram` and of `Published3.threeCrossingDiagram` cross in
one cyclic order and have a central symmetry, which exchanges the two bigons between them.  The
codes of `Canon.Lemmas.HeegaardFloer.Codes` are read off these diagrams.

## Main results

* `Published3.Links.isCellCode_circleSphereDiagram`: the code `HeegaardFloer.productEdge`, with two
  bigons and an annulus.
* `Published3.Links.isCellCode_threeCrossingDiagram`: the code `HeegaardFloer.fingerEdge`, with two
  bigons and an octagon.
-/

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Cells
open scoped ComplexConjugate Real

noncomputable section

namespace Published3.Links

attribute [local instance] GenusOneDiagrams.riemannSurface_angleTorus

namespace ParallelCrossings

/-- The projection of the plane onto the torus is open. -/
theorem isOpenMap_proj : IsOpenMap AngleTorus.proj :=
  (isLocalHomeomorph_circleExp.isOpenMap.prodMap isLocalHomeomorph_circleExp.isOpenMap).comp
    Complex.equivRealProdCLM.toHomeomorph.isOpenMap

/-- The points next to a curve on the torus, in the plane. -/
theorem sidePoint_eq {c : Circle → AngleTorus} {θ : ℝ} {z : ℂ}
    (h : c (Circle.exp θ) = AngleTorus.proj z) (ε : ℝ) :
    sidePoint c θ ε =
      AngleTorus.proj (z + ε * (Complex.I * velocity c (Circle.exp θ))) := by
  have h0 : ∀ q : AngleTorus, chartAt ℂ q q = 0 := fun q => by
    change AngleTorus.chart q q = 0
    simp [AngleTorus.chart_apply, AngleTorus.angleChart_apply]
  rw [sidePoint, h0, zero_add, h]
  change (AngleTorus.chart _).symm _ = _
  rw [AngleTorus.chart_symm_apply, AngleTorus.proj, AngleTorus.proj, Complex.add_re, Complex.add_im,
    Circle.exp_add, Circle.exp_add]
  rfl

/-- A convex open set `U` of the plane which projects to a region of the curves: it lies off them,
and its boundary lies on them.  The number of its corners is not asked; the two sets to which this
is applied below, `isConvexRegion_productPair` and `isConvexRegion_fingerPair`, are bigons. -/
structure IsConvexRegion (P : CurvePair AngleTorus 1) (U : Set ℂ) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen U
  /-- It is convex. -/
  convex : Convex ℝ U
  /-- It is not empty. -/
  nonempty : U.Nonempty
  /-- It lies in a period of the torus. -/
  abs_lt : ∀ z ∈ U, |z.re| < π ∧ |z.im| < π
  /-- The points of its closure off the curves are its own. -/
  mem_off_iff : ∀ z ∈ closure U, AngleTorus.proj z ∈ P.off ↔ z ∈ U

namespace IsConvexRegion

variable {P : CurvePair AngleTorus 1} {U : Set ℂ} (h : IsConvexRegion P U)
include h

/-- The opposite region of a pair of curves with central symmetry. -/
theorem neg (hP : ∀ z, AngleTorus.proj (-z) ∈ P.off ↔ AngleTorus.proj z ∈ P.off) :
    IsConvexRegion P (-U) where
  isOpen := h.isOpen.neg
  convex := h.convex.neg
  nonempty := h.nonempty.neg
  abs_lt z hz := by simpa using h.abs_lt _ hz
  mem_off_iff z hz := (hP z).symm.trans (h.mem_off_iff _ (by rwa [← Set.mem_neg, neg_closure]))

/-- The set is bounded. -/
theorem isBounded : Bornology.IsBounded U :=
  ((isBounded_Ioo (-π) π).reProdIm (isBounded_Ioo (-π) π)).subset fun z hz =>
    ⟨_root_.abs_lt.1 (h.abs_lt z hz).1, _root_.abs_lt.1 (h.abs_lt z hz).2⟩

/-- Its projection is a region. -/
theorem regionOf_eq {q : AngleTorus} (hq : q ∈ AngleTorus.proj '' U) :
    P.regionOf q = AngleTorus.proj '' U := by
  have h1 := connectedComponentIn_eq_image_of_isOpen AngleTorus.continuous_proj (T := univ)
    (C := P.offᶜ) (isOpenMap_proj U h.isOpen) (inter_univ _) (fun _ => trivial)
    h.convex.isPreconnected h.isBounded.isCompact_closure subset_closure
    (fun z hz hzC => hzC ((h.mem_off_iff z (subset_closure hz)).2 hz))
    (fun z hz hzU hzP => hzU ((h.mem_off_iff z hz).1 hzP)) hq
  rwa [← compl_eq_univ_sdiff, compl_compl] at h1

/-- The projection is injective on it. -/
theorem injOn : InjOn AngleTorus.proj U := fun z hz w hw hzw => by
  obtain ⟨h1, h2⟩ := h.abs_lt z hz
  obtain ⟨h3, h4⟩ := h.abs_lt w hw
  rw [_root_.abs_lt] at h1 h2 h3 h4
  refine Complex.ext ?_ ?_
  · by_contra hne
    exact GenusOneDiagrams.exp_ne_exp hne (_root_.abs_lt.2 ⟨by linarith, by linarith⟩)
      (congrArg Prod.fst hzw)
  · by_contra hne
    exact GenusOneDiagrams.exp_ne_exp hne (_root_.abs_lt.2 ⟨by linarith, by linarith⟩)
      (congrArg Prod.snd hzw)

/-- The region is a disc. -/
theorem nonempty_homeomorph : Nonempty (↥(AngleTorus.proj '' U) ≃ₜ ↥(ball (0 : ℂ) 1)) := by
  have hemb : IsEmbedding (U.domRestrict AngleTorus.proj) :=
    (IsOpenEmbedding.of_continuous_injective_isOpenMap
      (AngleTorus.continuous_proj.comp continuous_subtype_val) h.injOn.injective
      (isOpenMap_proj.domRestrict h.isOpen)).isEmbedding
  obtain ⟨e, he, -, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall h.convex
    (h.isOpen.interior_eq.symm ▸ h.nonempty) h.isBounded
  rw [h.isOpen.interior_eq] at he
  exact ⟨((Homeomorph.setCongr (range_domRestrict _ _)).symm.trans hemb.toHomeomorph.symm).trans
    ((e.image _).trans (Homeomorph.setCongr he))⟩

/-- The region next to an edge is the one of the corner on that side. -/
theorem cornerRegion_eq {e : P.Dart} {c : Bool} {θ : ℝ} {v : Bool} (he : P.Covers e c 0 θ v)
    {z : ℂ} (hz : P.path c 0 θ = AngleTorus.proj z)
    (hU : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      z + (sgn v * ε : ℝ) * (Complex.I * velocity (P.curve c 0) (Circle.exp θ)) ∈ U) :
    P.cornerRegion e = AngleTorus.proj '' U := by
  obtain ⟨y, hy⟩ := h.nonempty
  have hy' := mem_image_of_mem AngleTorus.proj hy
  rw [← he.side_eq, P.side_eq (H := AngleTorus.proj '' U) ?_ ?_ hy' ?_, h.regionOf_eq hy']
  · exact h.convex.isPreconnected.image _ AngleTorus.continuous_proj.continuousOn
  · rintro _ ⟨w, hw, rfl⟩
    exact (h.mem_off_iff w (subset_closure hw)).2 hw
  · filter_upwards [hU] with ε hε
    exact ⟨_, hε, (sidePoint_eq hz _).symm⟩

/-- A corner of such a region without the basepoint. -/
theorem notMem_cornerRegion {e : P.Dart} (he : P.cornerRegion e = AngleTorus.proj '' U)
    {w : AngleTorus} (hw : ∀ z ∈ U, AngleTorus.proj z ≠ w) :
    w ∉ P.cornerRegion e ∧ Nonempty (P.cornerRegion e ≃ₜ ball (0 : ℂ) 1) := by
  rw [he]
  exact ⟨fun ⟨z, hz, hzw⟩ => hw z hz hzw, h.nonempty_homeomorph⟩

end IsConvexRegion

section Symmetric

variable {n : ℕ} {P : CurvePair AngleTorus 1} {t : Fin (n + 2) → ℝ} {s : Fin (n + 2) → Bool}
  {x : Fin (n + 2) ≃ P.Crossing} {U : Set ℂ}

/-- The central symmetry of the torus, in the plane. -/
theorem proj_neg (z : ℂ) : AngleTorus.proj (-z) =
    AngleTorus.mk (AngleTorus.proj z).1⁻¹ (AngleTorus.proj z).2⁻¹ := by
  rw [AngleTorus.proj, Complex.neg_re, Complex.neg_im, Circle.exp_neg, Circle.exp_neg]
  rfl

/-- The points off two curves with central symmetry. -/
theorem neg_mem_off_iff (hP : ∀ c θ, P.path c 0 (-θ) =
      AngleTorus.mk (P.path c 0 θ).1⁻¹ (P.path c 0 θ).2⁻¹) (z : ℂ) :
    AngleTorus.proj (-z) ∈ P.off ↔ AngleTorus.proj z ∈ P.off := by
  suffices key : ∀ z, AngleTorus.proj (-z) ∈ P.off → AngleTorus.proj z ∈ P.off from
    ⟨key z, fun h => key (-z) (by rwa [neg_neg])⟩
  intro z h
  rw [P.mem_off_iff] at h ⊢
  intro c hc
  obtain ⟨i, θ, hθ⟩ := P.exists_path_eq hc
  rw [Subsingleton.elim i 0] at hθ
  refine h c ?_
  rw [proj_neg, ← hθ, ← hP]
  exact P.path_mem_union c 0 _

/-- The two bigons of a pair of curves with central symmetry: one lies to the left of the first
circle between the crossings `0` and `1`, the other to the right of it after the crossing `1`. -/
theorem IsParallel.cornerRegion_bigons (h : IsParallel P t s x) (hU : IsConvexRegion P U)
    (hP : ∀ c θ, P.path c 0 (-θ) = AngleTorus.mk (P.path c 0 θ).1⁻¹ (P.path c 0 θ).2⁻¹)
    {θ : ℝ} {z v : ℂ} (h0 : t 0 < -θ) (h1 : -θ < t 1) (h2 : t 1 < θ) (h3 : θ < t 0 + 2 * π)
    (h4 : ∀ q, t q ≤ t 1 ∨ θ < t q) (hz : P.path false 0 θ = AngleTorus.proj z)
    (hv : velocity (P.curve false 0) (Circle.exp θ) = v)
    (hv' : velocity (P.curve false 0) (Circle.exp (-θ)) = v)
    (hside : ∀ᶠ ε : ℝ in 𝓝[>] 0, z - ε * (Complex.I * v) ∈ U) :
    P.cornerRegion (x 0, 0) = AngleTorus.proj '' (-U) ∧
      P.cornerRegion (x (1 + 1), 2) = AngleTorus.proj '' U := by
  constructor
  · refine (hU.neg (neg_mem_off_iff hP)).cornerRegion_eq (h.covers h0 ((h1.trans h2).trans h3)
      fun q => ?_) (z := -z) (by rw [hP, hz, proj_neg]) ?_
    · induction q using Fin.cases with
      | zero => exact Or.inl le_rfl
      | succ q =>
        exact Or.inr (h1.trans_le (h.strictMono.monotone (Fin.succ_le_succ_iff.2 q.zero_le)))
    · filter_upwards [hside] with ε hε
      rw [hv', Set.mem_neg]
      convert hε using 1
      simp
      ring
  · have hc := (h.covers h2 h3 h4).flip
    have hj : endForward (s 1) 0 = true := rfl
    rw [h.flipDart_eq_of_forward hj] at hc
    refine hU.cornerRegion_eq (e := (x (1 + 1), 2)) hc hz ?_
    filter_upwards [hside] with ε hε
    rw [hv]
    convert hε using 1
    simp
    ring

end Symmetric

/-! ### The diagram of the product of the circle and the two-sphere -/

/-- The circles `x = 0` and `x = sin y` on the torus. -/
def productPair : CurvePair AngleTorus 1 := cellPair circleSphereDiagram

/-- The points off the two circles. -/
theorem off_productPair : productPair.off =
    univ \ (Manifold3.circleSet TorusBigon.lowerCurve ∪
      Manifold3.circleSet TorusBigon.upperCurve) := by
  ext q
  rw [productPair.mem_off_iff, Bool.forall_bool]
  simp [CurvePair.union, curveUnion, Manifold3.mem_circleSet]
  rfl

/-- The circle `x = 0`. -/
theorem productPair_path_false (θ : ℝ) :
    productPair.path false 0 θ = AngleTorus.mk 1 (Circle.exp θ) := rfl

/-- The circle `x = sin y`. -/
theorem productPair_path_true (φ : ℝ) : productPair.path true 0 φ =
    AngleTorus.mk (Circle.exp (Real.sin φ)) (Circle.exp φ) := by
  change AngleTorus.mk (Circle.exp (Circle.exp φ : ℂ).im) (Circle.exp φ) = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The two circles meet at `(0, -π)` and `(0, 0)`. -/
theorem exists_isParallel_productPair :
    ∃ x, IsParallel productPair ![-π, 0] ![true, false] x := by
  have hpi := Real.pi_pos
  refine exists_isParallel ?_ ?_ ?_ ?_ ?_
  · rw [Fin.strictMono_iff_lt_succ]
    simpa using hpi
  · simp; linarith
  · simp [Fin.forall_fin_two, productPair_path_true, productPair_path_false]
  · intro θ φ h
    rw [productPair_path_true, productPair_path_false] at h
    have h1 : Circle.exp θ = Circle.exp φ := congrArg Prod.snd h
    have h2 : Circle.exp (Real.sin φ) = Circle.exp 0 := by
      rw [Circle.exp_zero]
      exact (congrArg Prod.fst h).symm
    have h3 : Real.sin φ = 0 := by
      by_contra hne
      have h3 := abs_le.1 (Real.abs_sin_le_one φ)
      exact GenusOneDiagrams.exp_ne_exp hne
        (_root_.abs_lt.2 ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩) h2
    obtain ⟨k, rfl⟩ := Real.sin_eq_zero_iff.1 h3
    rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
    · refine ⟨1, congrArg (AngleTorus.mk 1) (h1.trans (Circle.exp_eq_exp.2 ⟨l, ?_⟩))⟩
      simp
      ring
    · refine ⟨0, congrArg (AngleTorus.mk 1) (h1.trans (Circle.exp_eq_exp.2 ⟨l + 1, ?_⟩))⟩
      simp
      ring
  · have hv : ∀ y : ℝ, (conj (velocity (productPair.curve false 0) (Circle.exp y)) *
        velocity (productPair.curve true 0) (Circle.exp y)).im = -Real.cos y := fun y => by
      change (conj (velocity (TorusBigon.lowerCurve 0) _) *
        velocity (TorusBigon.upperCurve 0) _).im = _
      rw [TorusBigon.velocity_lowerCurve, TorusBigon.velocity_upperCurve, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re]
      simp [Complex.cos_ofReal_re]
    intro p
    rw [hv]
    fin_cases p <;> simp

/-- The points under the arch of a multiple of the sine, for the coordinates `f` and `g`. -/
def arch (a : ℝ) (f g : ℂ →L[ℝ] ℝ) : Set ℂ := {z | f z ∈ Ioo 0 π ∧ g z < a * Real.sin (f z)}

/-- The points under an arch form an open set. -/
theorem isOpen_arch (a : ℝ) (f g : ℂ →L[ℝ] ℝ) : IsOpen (arch a f g) :=
  (isOpen_Ioo.preimage f.continuous).and (isOpen_lt g.continuous (by fun_prop))

/-- The points under an arch form a convex set. -/
theorem convex_arch {a : ℝ} (ha : 0 ≤ a) (f g : ℂ →L[ℝ] ℝ) : Convex ℝ (arch a f g) :=
  (((strictConcaveOn_sin_Icc.concaveOn.subset Ioo_subset_Icc_self (convex_Ioo 0 π)).smul
    ha).convex_strict_hypograph).linear_preimage (f.prod g : ℂ →ₗ[ℝ] ℝ × ℝ)

/-- The closure of the points under an arch satisfies the weak inequalities. -/
theorem closure_arch_subset (a : ℝ) (f g : ℂ →L[ℝ] ℝ) :
    closure (arch a f g) ⊆ {z | f z ∈ Icc 0 π ∧ g z ≤ a * Real.sin (f z)} :=
  closure_minimal (fun _ hz => ⟨Ioo_subset_Icc_self hz.1, hz.2.le⟩)
    ((isClosed_Icc.preimage f.continuous).and (isClosed_le g.continuous (by fun_prop)))

/-- A point of the bigon `0 < x < sin y`. -/
theorem mem_productBigon :
    (⟨1 / 2, π / 2⟩ : ℂ) ∈ arch 1 Complex.imCLM Complex.reCLM ∩ {z | 0 < z.re} := by
  have hpi := Real.pi_pos
  norm_num [arch, hpi, Real.sin_pi_div_two]

/-- The set `0 < x < sin y` is a bigon between the two circles. -/
theorem isConvexRegion_productPair :
    IsConvexRegion productPair (arch 1 Complex.imCLM Complex.reCLM ∩ {z | 0 < z.re}) where
  isOpen := (isOpen_arch _ _ _).inter (isOpen_lt continuous_const Complex.continuous_re)
  convex := (convex_arch zero_le_one _ _).inter (convex_halfSpace_re_gt 0)
  nonempty := ⟨_, mem_productBigon⟩
  abs_lt z hz := by
    have hpi := Real.pi_gt_three
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hz
    have h5 := Real.sin_le_one z.im
    simp only [Complex.imCLM_apply, Complex.reCLM_apply, mem_ofPred_eq] at h1 h2 h3 h4
    rw [_root_.abs_lt, _root_.abs_lt]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  mem_off_iff z hz := by
    obtain ⟨h1, h2⟩ := closure_inter_subset_inter_closure _ _ hz
    replace h1 := closure_arch_subset _ _ _ h1
    replace h2 := closure_lt_subset_le continuous_const Complex.continuous_re h2
    obtain ⟨⟨h3, h4⟩, h5⟩ := h1
    simp only [Complex.imCLM_apply, Complex.reCLM_apply, mem_ofPred_eq, one_mul] at h2 h3 h4 h5
    have hpi := Real.pi_gt_three
    have h6 := Real.sin_le_one z.im
    have hA : TorusBigon.angle (AngleTorus.proj z) = z.re :=
      Circle.arg_exp (by linarith) (by linarith)
    have hH : TorusBigon.height (AngleTorus.proj z) = Real.sin z.im := by
      change (Circle.exp z.im : ℂ).im = _
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rw [off_productPair, Set.mem_sdiff, mem_union, not_or, TorusBigon.mem_circleSet_lower,
      TorusBigon.mem_circleSet_upper, hA, hH]
    refine ⟨fun ⟨_, h7, h8⟩ => ?_, fun ⟨⟨_, h7⟩, h8⟩ => ⟨trivial, ne_of_gt h8, ?_⟩⟩
    · have h9 := lt_of_le_of_ne h5 h8
      have h10 := lt_of_le_of_ne h2 (Ne.symm h7)
      refine ⟨⟨⟨lt_of_le_of_ne h3 fun h => ?_, lt_of_le_of_ne h4 fun h => ?_⟩, ?_⟩, h10⟩
      · simp only [Complex.imCLM_apply] at h
        rw [← h, Real.sin_zero] at h9
        exact h9.not_ge h2
      · simp only [Complex.imCLM_apply] at h
        rw [h, Real.sin_pi] at h9
        exact h9.not_ge h2
      · simpa using h9
    · exact ne_of_lt (by simpa using h7)

/-! ### The diagram of the three-sphere with three crossings -/

/-- The circles `y = (π/2) sin x` and `x = (π/2) sin y` on the torus. -/
def fingerPair : CurvePair AngleTorus 1 := cellPair threeCrossingDiagram

/-- The circle `y = (π/2) sin x`. -/
theorem fingerPair_path_false (θ : ℝ) : fingerPair.path false 0 θ =
    AngleTorus.mk (Circle.exp θ) (Circle.exp (π / 2 * Real.sin θ)) := by
  change AngleTorus.mk (Circle.exp θ) (Circle.exp (π / 2 * (Circle.exp θ : ℂ).im)) = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The circle `x = (π/2) sin y`. -/
theorem fingerPair_path_true (φ : ℝ) : fingerPair.path true 0 φ =
    AngleTorus.mk (Circle.exp (π / 2 * Real.sin φ)) (Circle.exp φ) := by
  change AngleTorus.mk (Circle.exp (π / 2 * (Circle.exp φ : ℂ).im)) (Circle.exp φ) = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- Equal points of the circle have equal sines. -/
theorem sin_eq_of_exp_eq {x y : ℝ} (h : Circle.exp x = Circle.exp y) : Real.sin x = Real.sin y := by
  rw [← Complex.exp_ofReal_mul_I_im, ← Complex.exp_ofReal_mul_I_im, ← Circle.coe_exp,
    ← Circle.coe_exp, h]

/-- The two circles meet at `(-π/2, -π/2)`, `(0, 0)` and `(π/2, π/2)`. -/
theorem exists_isParallel_fingerPair :
    ∃ x, IsParallel fingerPair ![-(π / 2), 0, π / 2] ![true, false, true] x := by
  have hpi := Real.pi_pos
  refine exists_isParallel ?_ ?_ ?_ ?_ ?_
  · rw [Fin.strictMono_iff_lt_succ]
    simp [Fin.forall_fin_two, hpi]
  · simp
    linarith
  · intro p
    fin_cases p <;> simp [fingerPair_path_true, fingerPair_path_false]
  · intro θ φ h
    rw [fingerPair_path_true, fingerPair_path_false] at h
    have h1 : Circle.exp θ = Circle.exp (π / 2 * Real.sin φ) := congrArg Prod.fst h
    have h2 : Circle.exp φ = Circle.exp (π / 2 * Real.sin θ) := (congrArg Prod.snd h).symm
    obtain ⟨-, h3⟩ := TorusCurve.eq_of_wave_eq (congrArg (π / 2 * ·) (sin_eq_of_exp_eq h2))
      (congrArg (π / 2 * ·) (sin_eq_of_exp_eq h1))
    rcases h3 with h3 | h3 | h3
    exacts [⟨1, fingerPair.path_congr (h1.trans (congrArg _ h3))⟩,
      ⟨2, fingerPair.path_congr (h1.trans (congrArg _ h3))⟩,
      ⟨0, fingerPair.path_congr (h1.trans (congrArg _ h3))⟩]
  · have him : ∀ r : ℝ, (conj (1 + r * Complex.I) * (r + Complex.I)).im = 1 - r * r := fun r => by
      simp [sub_eq_add_neg]
    intro p
    rw [show velocity (fingerPair.curve false 0) _ = _ from TorusCurve.velocity_wave _ _,
      show velocity (fingerPair.curve true 0) _ = _ from TorusCurve.velocity_wave_snd _ _, him]
    fin_cases p
    · simp
    · change 0 < sgn false * (1 - π / 2 * Real.cos 0 * (π / 2 * Real.cos 0))
      rw [Real.cos_zero, sgn_false]
      nlinarith [Real.pi_gt_three]
    · simp

/-- The points off the two circles. -/
theorem proj_mem_off_fingerPair {z : ℂ} : AngleTorus.proj z ∈ fingerPair.off ↔
    Circle.exp z.im ≠ Circle.exp (π / 2 * Real.sin z.re) ∧
      Circle.exp z.re ≠ Circle.exp (π / 2 * Real.sin z.im) := by
  rw [fingerPair.mem_off_iff, Bool.forall_bool]
  refine and_congr (not_congr ⟨fun h => ?_, fun h => ?_⟩) (not_congr ⟨fun h => ?_, fun h => ?_⟩)
  · obtain ⟨i, θ, hθ⟩ := fingerPair.exists_path_eq h
    rw [Subsingleton.elim i 0, fingerPair_path_false] at hθ
    rw [← sin_eq_of_exp_eq (congrArg Prod.fst hθ)]
    exact (congrArg Prod.snd hθ).symm
  · rw [AngleTorus.proj, h, ← fingerPair_path_false]
    exact fingerPair.path_mem_union false 0 _
  · obtain ⟨i, θ, hθ⟩ := fingerPair.exists_path_eq h
    rw [Subsingleton.elim i 0, fingerPair_path_true] at hθ
    rw [← sin_eq_of_exp_eq (congrArg Prod.snd hθ)]
    exact (congrArg Prod.fst hθ).symm
  · rw [AngleTorus.proj, h, ← fingerPair_path_true]
    exact fingerPair.path_mem_union true 0 _

/-- The set `0 < y < (π/2) sin x`, `0 < x < (π/2) sin y` is a bigon between the two circles. -/
theorem isConvexRegion_fingerPair :
    IsConvexRegion fingerPair (arch (π / 2) Complex.imCLM Complex.reCLM ∩
      arch (π / 2) Complex.reCLM Complex.imCLM) where
  isOpen := (isOpen_arch _ _ _).inter (isOpen_arch _ _ _)
  convex := (convex_arch (by positivity) _ _).inter (convex_arch (by positivity) _ _)
  nonempty := ⟨⟨π / 4, π / 4⟩, by
    have hpi := Real.pi_pos
    have h2 := Real.one_lt_sqrt_two
    simp [arch]
    exact ⟨⟨hpi, by linarith⟩, by nlinarith⟩⟩
  abs_lt z hz := ⟨_root_.abs_lt.2 ⟨(neg_lt_zero.2 Real.pi_pos).trans hz.2.1.1, hz.2.1.2⟩,
    _root_.abs_lt.2 ⟨(neg_lt_zero.2 Real.pi_pos).trans hz.1.1.1, hz.1.1.2⟩⟩
  mem_off_iff z hz := by
    obtain ⟨h1, h2⟩ := closure_inter_subset_inter_closure _ _ hz
    obtain ⟨⟨h3, h4⟩, h5⟩ := closure_arch_subset _ _ _ h1
    obtain ⟨⟨h6, h7⟩, h8⟩ := closure_arch_subset _ _ _ h2
    simp only [Complex.imCLM_apply, Complex.reCLM_apply] at h3 h4 h5 h6 h7 h8
    have hne : ∀ {x y : ℝ}, 0 ≤ x → x ≤ π → x < π / 2 * Real.sin y →
        Circle.exp x ≠ Circle.exp (π / 2 * Real.sin y) := fun {x y} h0 h1 h2 =>
      GenusOneDiagrams.exp_ne_exp h2.ne (_root_.abs_lt.2 (by
        have h3 := Real.sin_le_one y
        constructor <;> nlinarith [Real.pi_pos]))
    have hpos : ∀ {x y : ℝ}, 0 ≤ x → x < π / 2 * Real.sin y → 0 ≤ y → y ≤ π → y ∈ Ioo 0 π :=
      fun {x y} h0 h1 h2 h3 => by
        refine ⟨lt_of_le_of_ne h2 fun h => ?_, lt_of_le_of_ne h3 fun h => ?_⟩
        · rw [← h, Real.sin_zero, mul_zero] at h1
          exact h1.not_ge h0
        · rw [h, Real.sin_pi, mul_zero] at h1
          exact h1.not_ge h0
    rw [proj_mem_off_fingerPair]
    refine ⟨fun ⟨h9, h10⟩ => ?_, fun h => ⟨hne h3 h4 h.2.2, hne h6 h7 h.1.2⟩⟩
    have h11 := lt_of_le_of_ne h8 fun h => h9 (congrArg _ h)
    have h12 := lt_of_le_of_ne h5 fun h => h10 (congrArg _ h)
    exact ⟨⟨hpos h6 h12 h3 h4, h12⟩, hpos h3 h11 h6 h7, h11⟩

/-- The bigon lies to the right of the circle `y = (π/2) sin x` at `x = π/6`. -/
theorem eventually_mem_fingerBigon : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    (π / 6 : ℝ) + (π / 4 : ℝ) * Complex.I -
      ε * (Complex.I * (1 + (π / 2 * Real.cos (π / 6) : ℝ) * Complex.I)) ∈
        arch (π / 2) Complex.imCLM Complex.reCLM ∩ arch (π / 2) Complex.reCLM Complex.imCLM := by
  have hpi := Real.pi_pos
  set c := π / 2 * Real.cos (π / 6)
  have hc : 0 < c := mul_pos (by positivity) (by rw [Real.cos_pi_div_six]; positivity)
  have h0 : ∀ᶠ ε : ℝ in 𝓝 0, π / 6 + ε * c < π / 2 * Real.sin (π / 4 - ε) := by
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    rw [zero_mul, add_zero, sub_zero, Real.sin_pi_div_four]
    nlinarith [Real.one_lt_sqrt_two]
  filter_upwards [nhdsWithin_le_nhds h0, Ioo_mem_nhdsGT (show 0 < π / 4 by positivity)] with ε h1 h2
  have h3 : π / 6 + ε * c < π / 2 :=
    h1.trans_le (by nlinarith [Real.sin_le_one (π / 4 - ε)])
  have h4 : 0 < ε * c := mul_pos h2.1 hc
  have h5 := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 6) (y := π / 6 + ε * c)
    (by linarith) h3.le (by linarith)
  rw [Real.sin_pi_div_six] at h5
  have h6 : (π / 6 : ℝ) + (π / 4 : ℝ) * Complex.I - ε * (Complex.I * (1 + (c : ℝ) * Complex.I)) =
      ⟨π / 6 + ε * c, π / 4 - ε⟩ := by
    apply Complex.ext <;> simp
  rw [h6]
  refine ⟨⟨⟨sub_pos.2 h2.2, ?_⟩, h1⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    simp only [Complex.imCLM_apply, Complex.reCLM_apply] <;> nlinarith [h2.1]

end ParallelCrossings

open ParallelCrossings

/-- **The code of the diagram of the product of the circle and the two-sphere.**  The crossing `0`
is the point `(0, π)` and the crossing `1` the point `(0, 0)`; the corners in the region of the
basepoint are those of the annulus outside the two bigons. -/
theorem isCellCode_circleSphereDiagram :
    IsCellCode (univ : Set circleSphereDiagram.Surface)
      (Function.uncurry circleSphereDiagram.lower) (Function.uncurry circleSphereDiagram.upper)
      (circleSphereDiagram.w (0 : Fin 1)) productEdge (fun _ => (0 : Fin 1)) productBase := by
  have hpi := Real.pi_pos
  obtain ⟨x, hx⟩ := exists_isParallel_productPair
  have hP : ∀ c θ, productPair.path c 0 (-θ) =
      AngleTorus.mk (productPair.path c 0 θ).1⁻¹ (productPair.path c 0 θ).2⁻¹ := fun c θ => by
    cases c
    · exact Prod.ext inv_one.symm (Circle.exp_neg θ)
    · rw [productPair_path_true, productPair_path_true, Real.sin_neg, Circle.exp_neg,
        Circle.exp_neg]
      rfl
  obtain ⟨hA, hA'⟩ := hx.cornerRegion_bigons isConvexRegion_productPair hP (θ := π / 2)
    (z := (π / 2 : ℝ) * Complex.I) (v := Complex.I) (by simp; linarith) (by simp; linarith)
    (by simp; linarith) (by simp; linarith) (by simp [Fin.forall_fin_two, hpi.le])
    (by simp [AngleTorus.proj, productPair_path_false]) (TorusBigon.velocity_lowerCurve 0 _)
    (TorusBigon.velocity_lowerCurve 0 _) (by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
      simpa [arch, hpi] using hε.symm)
  have hw : GenusOneDiagrams.secondPoint ∈ productPair.off :=
    range_w_subset_off circleSphereDiagram ⟨(0 : Fin 1), rfl⟩
  have hne : ∀ z : ℂ, z.im ≠ 0 → |z.im| < π → AngleTorus.proj z ≠ GenusOneDiagrams.secondPoint :=
    fun z h0 h1 h2 => GenusOneDiagrams.exp_ne_exp (y := 0) h0 (by rw [sub_zero]; linarith)
      ((congrArg Prod.snd h2).trans Circle.exp_zero.symm)
  have hB := isConvexRegion_productPair
  have hB' := hB.neg (neg_mem_off_iff hP)
  have : PreconnectedSpace AngleTorus := inferInstanceAs (PreconnectedSpace (Circle × Circle))
  have h1 := hx.isCellCode (A := {(0, 0), (0, 2)}) (B := productBase) hw
    (by
      rintro a (rfl | rfl)
      · exact ⟨by decide, hB'.notMem_cornerRegion hA fun z hz =>
          hne z (fun h => by simpa [h] using hz.1.1.1) (hB'.abs_lt z hz).2⟩
      · exact ⟨by decide, hB.notMem_cornerRegion hA' fun z hz =>
          hne z (ne_of_gt hz.1.1.1) (hB.abs_lt z hz).2⟩)
    (fun q hq hwq => by
      have h2 := TorusBigon.mem_connectedComponentIn (off_productPair ▸ hq)
      rw [← off_productPair] at h2
      have h3 := connectedComponentIn_eq h2
      split_ifs at h3
      · have h4 : TorusBigon.weight GenusOneDiagrams.secondPoint = 0 := by
          have h5 : TorusBigon.angle GenusOneDiagrams.secondPoint = π / 2 :=
            Circle.arg_exp (by linarith) (by linarith)
          have h6 : TorusBigon.height GenusOneDiagrams.secondPoint = 0 := Complex.one_im
          rw [TorusBigon.weight, h5, h6, sub_self]
        have h5 := TorusBigon.mem_connectedComponentIn (off_productPair ▸ hw)
        rw [← off_productPair, if_pos h4, h3] at h5
        exact absurd h5 hwq
      · exact ⟨(0, 2), by simp,
          hA'.trans ((hB.regionOf_eq ⟨_, mem_productBigon, rfl⟩).symm.trans h3)⟩
      · exact ⟨(0, 0), by simp, hA.trans ((hB'.regionOf_eq
          ⟨_, Set.neg_mem_neg.2 mem_productBigon, rfl⟩).symm.trans h3)⟩)
    (by decide) (by decide)
  rwa [show parallelEdge ![true, false] = productEdge by decide] at h1

/-- **The code of the diagram of the three-sphere with three crossings.**  The crossings `0`, `1`
and `2` are the points `(-π/2, -π/2)`, `(0, 0)` and `(π/2, π/2)`; the corners in the region of the
basepoint are those of the octagon outside the two bigons. -/
theorem isCellCode_threeCrossingDiagram :
    IsCellCode (univ : Set threeCrossingDiagram.Surface)
      (Function.uncurry threeCrossingDiagram.lower) (Function.uncurry threeCrossingDiagram.upper)
      (threeCrossingDiagram.w (0 : Fin 1)) fingerEdge (fun _ => (0 : Fin 1)) fingerBase := by
  have hpi := Real.pi_pos
  obtain ⟨x, hx⟩ := exists_isParallel_fingerPair
  have hP : ∀ c θ, fingerPair.path c 0 (-θ) =
      AngleTorus.mk (fingerPair.path c 0 θ).1⁻¹ (fingerPair.path c 0 θ).2⁻¹ := fun c θ => by
    cases c
    · rw [fingerPair_path_false, fingerPair_path_false, Real.sin_neg, mul_neg, Circle.exp_neg,
        Circle.exp_neg]
      rfl
    · rw [fingerPair_path_true, fingerPair_path_true, Real.sin_neg, mul_neg, Circle.exp_neg,
        Circle.exp_neg]
      rfl
  have hv := fun θ : ℝ => show velocity (fingerPair.curve false 0) (Circle.exp θ) = _ from
    TorusCurve.velocity_wave _ θ
  obtain ⟨hA, hA'⟩ := hx.cornerRegion_bigons isConvexRegion_fingerPair hP (θ := π / 6)
    (z := (π / 6 : ℝ) + (π / 4 : ℝ) * Complex.I) (by simp; linarith) (by simp; linarith)
    (by simp; linarith) (by simp; linarith) (fun q => by
      fin_cases q <;> simp
      all_goals first | (left; linarith) | (right; linarith))
    (by rw [fingerPair_path_false, Real.sin_pi_div_six, AngleTorus.proj_ofReal_add]; ring_nf) (hv _)
    (by rw [hv, Real.cos_neg]) eventually_mem_fingerBigon
  have hw : AngleTorus.mk (Circle.exp π) (Circle.exp π) ∈ fingerPair.off :=
    range_w_subset_off threeCrossingDiagram ⟨(0 : Fin 1), rfl⟩
  have hne : ∀ z : ℂ, |z.re| < π →
      AngleTorus.proj z ≠ AngleTorus.mk (Circle.exp π) (Circle.exp π) := fun z h1 h2 => by
    rw [_root_.abs_lt] at h1
    exact GenusOneDiagrams.exp_ne_exp h1.2.ne (_root_.abs_lt.2 ⟨by linarith, by linarith⟩)
      (congrArg Prod.fst h2)
  have hB := isConvexRegion_fingerPair
  have hB' := hB.neg (neg_mem_off_iff hP)
  have : PreconnectedSpace AngleTorus := inferInstanceAs (PreconnectedSpace (Circle × Circle))
  have hd : ∀ a ∈ ({(0, 0), (2, 2)} : Set (Fin 3 × ZMod 4)), a ∉ fingerBase ∧
      AngleTorus.mk (Circle.exp π) (Circle.exp π) ∉ fingerPair.cornerRegion (x a.1, a.2) ∧
      Nonempty (fingerPair.cornerRegion (x a.1, a.2) ≃ₜ ball (0 : ℂ) 1) := by
    rintro a (rfl | rfl)
    · exact ⟨by decide, hB'.notMem_cornerRegion hA fun z hz => hne z (hB'.abs_lt z hz).1⟩
    · exact ⟨by decide, hB.notMem_cornerRegion hA' fun z hz => hne z (hB.abs_lt z hz).1⟩
  have h1 := hx.isCellCode (A := {(0, 0), (2, 2)}) (B := fingerBase) hw hd
    (fun q hq hwq => hx.exists_disc_eq hw (fun a ha => (hd a ha).2.1) (by decide) (b := (0, 1))
      (B := fingerBase) (fun e he => by
        have h2 : ∀ e ∈ fingerBase, ∃ k : Fin 8,
          (faceNext (parallelEdge ![true, false, true]))^[k] (0, 1) = e := by decide
        obtain ⟨k, hk⟩ := h2 e he
        exact ⟨k, hk⟩) hq hwq)
    (by decide) (by decide)
  rwa [show parallelEdge ![true, false, true] = fingerEdge by decide] at h1

end Published3.Links

end
