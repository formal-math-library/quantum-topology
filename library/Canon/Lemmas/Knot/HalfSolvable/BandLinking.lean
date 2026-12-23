/-
Linking numbers of pushed curves of a band about a Seifert surface.
-/
import Canon.Knot.SeifertMatrix
import Canon.Lemmas.CassonGordon.ZeroSurgery.LiftedKnot
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Knot.HalfSolvable.LinkingMove
import Canon.Lemmas.Knot.SeifertNullHomologous
import Canon.Lemmas.Knot.SeifertSymplecticCurves
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Surface.TypeCompact

/-!
# Linking numbers along a band

Let `f` be an injective band of a Seifert surface `F` of the knot `k` outside a tube of `k`, and
let `f` push closed curves `a i` of the interior of `F` along the normal.  The pushed curves do not
link `k`, and two of them at different heights link by the Seifert matrix of the curves or by its
transpose, according to which is higher.

## Main results

* `Knot.HalfSolvable.CurveBand.linking_knot`.
* `Knot.HalfSolvable.CurveBand.linking_of_lt`, `Knot.HalfSolvable.CurveBand.linking_of_gt`.
-/

open AlgebraicTopology Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.HalfSolvable

/-- A band of a surface outside a tube of its boundary, which pushes given curves of the surface
along a vector field. -/
structure CurveBand (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (F : Set (EuclideanSpace ℝ (Fin 3))) (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {r : ℕ}
    (a : Fin r → C(Circle, F)) where
  /-- The tube. -/
  tube : Tube k
  /-- The band. -/
  band : C(F × ℝ, EuclideanSpace ℝ (Fin 3))
  /-- How far a height pushes the curves. -/
  shift : ℝ → ℝ
  /-- The band is injective. -/
  injective : Function.Injective band
  /-- The surface contains the knot. -/
  knot_mem : ∀ t, k 0 t ∈ F
  /-- The middle of the band ends on the parallel of the tube. -/
  rim : ∀ (p : F) (t : ℝ), (p : EuclideanSpace ℝ (Fin 3)) = k 0 t → band (p, 0) = tube 0 (t, 1)
  /-- The band stays outside the open tube. -/
  notMem_openTube : ∀ q, band q ∉ tube.openTube
  /-- The band meets the boundary torus only over the knot. -/
  torus : ∀ q, band q ∈ tube.boundaryTorus 0 → (q.1 : EuclideanSpace ℝ (Fin 3)) ∈ k.carrier
  /-- The curves avoid the knot. -/
  curves_notMem : ∀ i w, (a i w : EuclideanSpace ℝ (Fin 3)) ∉ k.carrier
  /-- The push depends continuously on the height. -/
  continuous_shift : Continuous shift
  /-- Height zero does not push. -/
  shift_zero : shift 0 = 0
  /-- Positive heights push to the positive side. -/
  shift_pos : ∀ h, 0 < h → 0 < shift h
  /-- The curves are smooth. -/
  contDiff_curves : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))
  /-- The field is smooth. -/
  contDiff_normal : ContDiff ℝ ∞ ν
  /-- The band pushes the curves along the field. -/
  band_curve : ∀ i w h, band (a i w, h) = (a i w : EuclideanSpace ℝ (Fin 3)) + shift h • ν (a i w)

namespace CurveBand

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {r : ℕ} {a : Fin r → C(Circle, F)}
  (D : CurveBand k F ν a)

/-- The pushed curve at a height, as a map of the circle. -/
def pushed (i : Fin r) (h : ℝ) : C(Circle, EuclideanSpace ℝ (Fin 3)) :=
  D.band.comp ⟨fun w => (a i w, h), by fun_prop⟩

/-- The pushed curve at a height, with the parameter of the line. -/
def curve (i : Fin r) (h : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) := D.pushed i h (Circle.exp t)

/-- The pushed curves are periodic. -/
theorem periodic_curve (i : Fin r) (h : ℝ) : Function.Periodic (D.curve i h) (2 * Real.pi) :=
  fun t => congrArg (D.pushed i h) (by rw [Circle.exp_add, Circle.exp_two_pi, mul_one])

/-- The pushed curves are smooth. -/
theorem contDiff_curve (i : Fin r) (h : ℝ) : ContDiff ℝ 1 (D.curve i h) := by
  rw [show D.curve i h =
    fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) + D.shift h • ν (a i (Circle.exp t))
        from
      funext fun t => D.band_curve i (Circle.exp t) h]
  exact (((D.contDiff_curves i).add ((D.contDiff_normal.comp (D.contDiff_curves i)).const_smul
    (D.shift h)))).of_le (by simp)

/-- The range of a pushed curve. -/
theorem range_curve (i : Fin r) (h : ℝ) : range (D.curve i h) = range (D.pushed i h) := by
  refine Subset.antisymm (range_comp_subset_range _ _) ?_
  rintro _ ⟨w, rfl⟩
  obtain ⟨t, rfl⟩ := exists_exp_eq w
  exact ⟨t, rfl⟩

/-- Pushed curves at different heights are disjoint. -/
theorem pushed_notMem_range {i j : Fin r} {h h' : ℝ} (hne : h ≠ h') (w : Circle) :
    D.pushed i h w ∉ range (D.curve j h') := by
  rw [D.range_curve]
  rintro ⟨u, hu⟩
  exact hne (congrArg Prod.snd (D.injective hu)).symm

/-- A pushed curve stays outside the closed tube. -/
theorem pushed_notMem_closedTube (i : Fin r) (h : ℝ) (w : Circle) :
    D.pushed i h w ∉ D.tube.closedTube := by
  intro hm
  obtain ⟨l, ⟨t, z⟩, ⟨-, hz⟩, he⟩ := mem_iUnion.1 hm
  obtain rfl : l = 0 := Subsingleton.elim _ _
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
  · exact D.notMem_openTube (a i w, h) (mem_iUnion.2
      ⟨0, (t, z), ⟨mem_univ _, mem_ball_zero_iff.2 h1⟩, he⟩)
  · exact D.curves_notMem i w (D.torus (a i w, h)
      ⟨(t, z), ⟨mem_univ _, mem_sphere_zero_iff_norm.2 h1⟩, he⟩)

/-- The linking number is constant while one curve moves without crossing the other. -/
theorem linking_eq_of_uIcc {i j : Fin r} {h h₀ h₁ : ℝ} (hh : h ∉ uIcc h₀ h₁) :
    curveLinkingNumber (D.curve i h) (D.curve j h₀) =
      curveLinkingNumber (D.curve i h) (D.curve j h₁) := by
  let H : C(unitInterval × Circle, EuclideanSpace ℝ (Fin 3)) :=
    D.band.comp ⟨fun q => (a j q.2, h₀ + (q.1 : ℝ) * (h₁ - h₀)), by fun_prop⟩
  refine curveLinkingNumber_eq_of_homotopy (D.contDiff_curve i h) (D.periodic_curve i h)
    (D.contDiff_curve j h₀) (D.contDiff_curve j h₁) H (fun q => ?_) (fun t => ?_) (fun t => ?_)
  · refine D.pushed_notMem_range (fun he => hh ?_) q.2
    rw [← he, ← segment_eq_uIcc]
    exact ⟨1 - q.1, q.1, sub_nonneg.2 q.1.2.2, q.1.2.1, by ring, by
      simp only [smul_eq_mul]; ring⟩
  · show D.band _ = _
    simp [curve, pushed]
  · show D.band _ = _
    simp [curve, pushed]

/-- The linking number of pushed curves at different heights is symmetric. -/
theorem linking_symm {i j : Fin r} {h h' : ℝ} (hne : h ≠ h') :
    curveLinkingNumber (D.curve i h) (D.curve j h') =
      curveLinkingNumber (D.curve j h') (D.curve i h) :=
  curveLinkingNumber_symm (D.contDiff_curve i h) (D.contDiff_curve j h') fun s t he =>
    D.pushed_notMem_range hne (Circle.exp s) ⟨t, he.symm⟩

variable {S : Matrix (Fin r) (Fin r) ℤ}
  (hS : IsSeifertMatrix.OfCurves ν (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) S)

include hS in
/-- Some small positive height pushes the curves by an amount which gives the Seifert matrix. -/
theorem exists_linking_zero :
    ∃ h₀, 0 < h₀ ∧ ∀ i j, curveLinkingNumber (D.curve i 0) (D.curve j h₀) = S i j := by
  have ht : Tendsto D.shift (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((D.continuous_shift.tendsto' 0 0 D.shift_zero)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun h hh => D.shift_pos h hh⟩
  obtain ⟨h₀, he, hpos⟩ := ((ht.eventually hS).and self_mem_nhdsWithin).exists
  refine ⟨h₀, hpos, fun i j => ?_⟩
  rw [he i j]
  refine congrArg₂ _ (funext fun t => ?_) (funext fun t => ?_)
  · show D.band _ = _
    simp [D.band_curve, D.shift_zero]
  · show D.band _ = _
    simp [D.band_curve, IsSeifertMatrix.pushOff]

include hS in
/-- Where the second curve is higher the linking number is the entry of the matrix. -/
theorem linking_of_lt (i j : Fin r) {h h' : ℝ} (hlt : h < h') :
    curveLinkingNumber (D.curve i h) (D.curve j h') = S i j := by
  obtain ⟨h₀, hpos, hval⟩ := D.exists_linking_zero hS
  rw [← hval i j]
  -- lower the first curve below both, move the second, and raise the first
  set m := min h 0 with hm
  have hmh : m ≤ h := min_le_left _ _
  have hm0 : m ≤ 0 := min_le_right _ _
  have e1 : curveLinkingNumber (D.curve i h) (D.curve j h') =
      curveLinkingNumber (D.curve i m) (D.curve j h') := by
    rw [D.linking_symm hlt.ne, D.linking_symm (h := m) (h' := h') (by linarith)]
    exact D.linking_eq_of_uIcc (by rw [uIcc_of_ge hmh]; exact fun hc => by linarith [hc.2])
  have e2 : curveLinkingNumber (D.curve i m) (D.curve j h') =
      curveLinkingNumber (D.curve i m) (D.curve j h₀) :=
    D.linking_eq_of_uIcc fun hc => by
      have : min h' h₀ ≤ m := hc.1
      rcases min_le_iff.1 this with hc' | hc' <;> linarith
  have e3 : curveLinkingNumber (D.curve i m) (D.curve j h₀) =
      curveLinkingNumber (D.curve i 0) (D.curve j h₀) := by
    rw [D.linking_symm (h := m) (h' := h₀) (by linarith), D.linking_symm (h := 0) hpos.ne]
    exact D.linking_eq_of_uIcc (by rw [uIcc_of_le hm0]; exact fun hc => by linarith [hc.2])
  rw [e1, e2, e3]

include hS in
/-- Where the second curve is lower the linking number is the entry of the transpose. -/
theorem linking_of_gt (i j : Fin r) {h h' : ℝ} (hlt : h' < h) :
    curveLinkingNumber (D.curve i h) (D.curve j h') = S j i := by
  rw [D.linking_symm hlt.ne', D.linking_of_lt hS j i hlt]

/-- The pushed curves do not link the knot. -/
theorem linking_knot (hF : IsSeifertSurface k F) (i : Fin r) (h : ℝ) :
    curveLinkingNumber (k 0) (D.curve i h) = 0 := by
  have hk1 : ContDiff ℝ 1 (k 0) := (k.contDiff 0).of_le ENat.LEInfty.out
  have hcore : ∀ i' h' w, D.pushed i' h' w ∉ range (k 0) := by
    rintro i' h' w ⟨t, ht⟩
    exact D.pushed_notMem_closedTube i' h' w (mem_iUnion.2
      ⟨0, (t, 0), ⟨mem_univ _, mem_closedBall_self zero_le_one⟩, (D.tube.core 0 t).trans ht⟩)
  -- raise the curve to height one
  let H : C(unitInterval × Circle, EuclideanSpace ℝ (Fin 3)) :=
    D.band.comp ⟨fun q => (a i q.2, h + (q.1 : ℝ) * (1 - h)), by fun_prop⟩
  have e1 : curveLinkingNumber (k 0) (D.curve i h) = curveLinkingNumber (k 0) (D.curve i 1) :=
    curveLinkingNumber_eq_of_homotopy hk1 (k.periodic 0) (D.contDiff_curve i h)
      (D.contDiff_curve i 1) H (fun q => hcore i _ q.2)
      (fun t => by show D.band _ = _; simp [curve, pushed])
      (fun t => by show D.band _ = _; simp [curve, pushed])
  -- trade the knot for its parallel on the boundary torus
  let P : C(Circle, EuclideanSpace ℝ (Fin 3)) := D.tube.circleTubeMap.comp
      ⟨fun w => (w, 1), by fun_prop⟩
  let γP : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => D.tube 0 (t, 1)
  have hP : ∀ t, P (Circle.exp t) = γP t := fun t => D.tube.circleTubeMap_exp t 1
  have hγP : ContDiff ℝ 1 γP :=
    (contMDiff_iff_contDiff.1 ((D.tube.contMDiff 0).comp
      (contMDiff_id.prodMk contMDiff_const))).of_le ENat.LEInfty.out
  have e2 : curveLinkingNumber (k 0) (D.curve i 1) =
      curveLinkingNumber (D.curve i 1) (k 0) :=
    curveLinkingNumber_symm hk1 (D.contDiff_curve i 1) fun s t he =>
      hcore i 1 (Circle.exp t) ⟨s, he⟩
  let G : C(unitInterval × Circle, EuclideanSpace ℝ (Fin 3)) :=
    D.tube.circleTubeMap.comp ⟨fun q => (q.2, ((q.1 : ℝ) : ℂ)), by fun_prop⟩
  have hG : ∀ q, G q ∈ D.tube.closedTube := by
    rintro ⟨τ, w⟩
    obtain ⟨t, rfl⟩ := exists_exp_eq w
    refine mem_iUnion.2 ⟨0, (t, ((τ : ℝ) : ℂ)), ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩,
      (D.tube.circleTubeMap_exp t _).symm⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg τ.2.1]
    exact τ.2.2
  have e3 : curveLinkingNumber (D.curve i 1) (k 0) = curveLinkingNumber (D.curve i 1) γP :=
    curveLinkingNumber_eq_of_homotopy (D.contDiff_curve i 1) (D.periodic_curve i 1) hk1 hγP G
      (fun q hq => by
        rw [D.range_curve] at hq
        obtain ⟨w, hw⟩ := hq
        exact D.pushed_notMem_closedTube i 1 w (hw ▸ hG q))
      (fun t => by
        show D.tube.circleTubeMap (Circle.exp t, ((0 : ℝ) : ℂ)) = _
        rw [D.tube.circleTubeMap_exp, Complex.ofReal_zero, D.tube.core])
      (fun t => by
        show D.tube.circleTubeMap (Circle.exp t, ((1 : ℝ) : ℂ)) = _
        rw [D.tube.circleTubeMap_exp, Complex.ofReal_one])
  -- the parallel bounds in the level zero
  obtain ⟨d, hd⟩ := exists_circleMap_of_periodic (f := fun t => (⟨k 0 t, D.knot_mem t⟩ : F))
    ((k.contDiff 0).continuous.subtype_mk _) fun t => Subtype.ext (k.periodic 0 t)
  obtain ⟨g₀, hg₀⟩ := hF.1
  have := hg₀.connectedSpace
  have : PathConnectedSpace F :=
    pathConnectedSpace_of_surface hF.2.1 hF.2.2
  obtain ⟨w, hw⟩ := exists_boundary_eq_sum_loopChain (Finset.univ : Finset Unit) (fun _ => 1)
    (fun _ => d) (fun _ => FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop d)))
    (fun _ _ => FundamentalGroup.representsLoop_fromPath _ d fun t => rfl) (by
      rw [hF.abelianization_eq_one (FundamentalGroup.circleLoop d) fun t => ?_]
      · simp
      · show ((d (Circle.exp _) : F) : EuclideanSpace ℝ (Fin 3)) ∈ k.carrier
        rw [hd]
        exact mem_iUnion.2 ⟨0, _, rfl⟩)
  rw [Fintype.sum_unique, one_smul] at hw
  let ι₀ : C(F, EuclideanSpace ℝ (Fin 3)) := D.band.comp ⟨fun x => (x, 0), by fun_prop⟩
  have e4 : curveLinkingNumber (D.curve i 1) γP = 0 := by
    refine curveLinkingNumber_eq_zero_of_boundary (D.contDiff_curve i 1) (D.periodic_curve i 1)
      hγP P hP (w := singularChainPush 2 ι₀ w) ?_ ?_ fun u hu => ?_
    · refine (mem_singularChainsIn_iff _).2 fun σ hσ t => ?_
      classical
      rw [singularChainPush, Finsupp.lmapDomain_apply] at hσ
      obtain ⟨σ', -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
      rintro ⟨u, hu⟩
      exact one_ne_zero (congrArg Prod.snd (D.injective hu))
    · rw [singularChainBoundary_singularChainPush, hw, singularChainPush, lmapDomain_loopChain]
      refine congrArg loopChain (ContinuousMap.ext fun u => ?_)
      obtain ⟨t, rfl⟩ := exists_exp_eq u
      rw [hP]
      exact D.rim _ t (congrArg Subtype.val (hd t))
    · rw [D.range_curve] at hu
      obtain ⟨v, hv⟩ := hu
      refine D.pushed_notMem_closedTube i 1 v (hv ▸ ?_)
      obtain ⟨t, rfl⟩ := exists_exp_eq u
      exact mem_iUnion.2 ⟨0, (t, 1), ⟨mem_univ _, by simp⟩, (hP t).symm⟩
  rw [e1, e2, e3, e4]

end CurveBand

end Knot.HalfSolvable
