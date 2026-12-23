/-
Meridians of the standard handlebodies: their discs, and isotopies on the solid torus.
-/
import Canon.Lemmas.Clasper.CoreWinding
import Canon.Lemmas.FloerAnalysis.SURG.StandardMeridians
import Canon.Lemmas.Links2.AttachingCircles.Embedded
import Canon.Lemmas.Manifold3.SmoothHandlebodyModel
import Canon.Lemmas.Manifold3.WeakReducibilityModels
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Manifold3.WeakReducibility
import Canon.Surface.MappingClassGroup

/-!
# Meridians of the standard handlebodies

The vertical planes through the holes of the standard handlebody cut it in smooth discs, one above
and one below each hole.  The boundary circles of the discs above the holes have independent classes
in the homology of the boundary surface, and so have those of the discs below.

On the solid torus a rotation about the axis carries the meridian on the one side of the axis to
that on the other side.  An isotopy that fixes two points of the innermost circle between the two
meridians does not.

## Main results

* `Published2.Links.MeridianSystem.exists_standard_curves`,
  `Published2.Links.MeridianSystem.exists_reflected_curves`: the meridians above and below the
  holes.
* `Published2.Links.MeridianSystem.turn`: the rotations of the boundary of the solid torus.
* `Published2.Links.MeridianSystem.image_ne_of_fixed`: isotopies with two fixed points.
-/

open Function Metric Set Topology Surface.StandardModel FloerAnalysis.Surgery
open scoped ContDiff Manifold

noncomputable section

namespace Published2.Links.MeridianSystem

variable {g : ℕ}

/-- The disc above a hole of the standard handlebody is smooth. -/
theorem isSmoothDisc_meridianPoint (i : Fin g) :
    Manifold3.IsSmoothDisc (meridianPoint i '' closedBall 0 1) (range (standardMeridian i)) := by
  have hh := meridianHalf_pos i
  have hP : ContDiff ℝ ∞ (meridianProfile i) := by
    unfold meridianProfile hole
    fun_prop
  have hy : ContDiff ℝ ∞ fun v : ℂ => meridianMid i + meridianHalf i * v.re :=
    contDiff_const.add (contDiff_const.mul Complex.reCLM.contDiff)
  let U : Set ℂ := {v | 0 < meridianProfile i (meridianMid i + meridianHalf i * v.re)}
  have hU : IsOpen U := isOpen_lt continuous_const (hP.comp hy).continuous
  have hBU : closedBall 0 1 ⊆ U := fun v hv => meridianProfile_pos i
    ((Complex.abs_re_le_norm v).trans (mem_closedBall_zero_iff.1 hv))
  have hf : ContDiffOn ℝ ∞ (meridianPoint i) U := by
    rw [contDiffOn_euclidean]
    intro k
    fin_cases k
    · exact contDiffOn_const
    · exact hy.contDiffOn
    · exact (contDiffOn_const.mul Complex.imCLM.contDiff.contDiffOn).mul
        ((hP.comp hy).contDiffOn.sqrt fun v hv => hv.ne')
  let l : EuclideanSpace ℝ (Fin 3) → ℂ := fun q => Complex.equivRealProdCLM.symm
    ((q 1 - meridianMid i) / meridianHalf i, q 2 / (meridianHalf i * √(meridianProfile i (q 1))))
  refine ⟨meridianPoint i, ⟨U, hU, hBU, hf.contMDiffOn⟩, meridianPoint_injOn i, fun z hz => ?_, rfl,
    ?_⟩
  · rw [mfderiv_eq_fderiv]
    refine Manifold3.WeakReducibilityTest.injective_fderiv_of_leftInverse (g := l)
      (hU.mem_nhds (hBU hz)) ((hf.contDiffAt (hU.mem_nhds (hBU hz))).differentiableAt (by simp))
      ?_ fun w hw => ?_
    · have h1 : (meridianPoint i z) 1 = meridianMid i + meridianHalf i * z.re := rfl
      have h0 : 0 < meridianProfile i ((meridianPoint i z) 1) := h1 ▸ hBU hz
      have hq : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) => √(meridianProfile i (q 1)))
          (meridianPoint i z) :=
        ((hP.differentiable (by simp) _).comp _ (f := fun q : EuclideanSpace ℝ (Fin 3) => q 1)
          (by fun_prop)).sqrt h0.ne'
      have h2 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) => q 2) (meridianPoint i z) :=
        by fun_prop
      have h3 := h2.mul ((hq.const_mul (meridianHalf i)).inv
        (mul_pos hh (Real.sqrt_pos.2 h0)).ne')
      exact Complex.equivRealProdCLM.symm.differentiableAt.comp _
        (DifferentiableAt.prodMk (by fun_prop) h3)
    · have h0 := (mul_pos hh (Real.sqrt_pos.2 hw)).ne'
      apply Complex.ext
      · simp [l, meridianPoint, hh.ne']
      · show meridianHalf i * w.im * √(meridianProfile i (meridianMid i + meridianHalf i * w.re)) /
          (meridianHalf i * √(meridianProfile i (meridianMid i + meridianHalf i * w.re))) = w.im
        rw [mul_right_comm, mul_div_cancel_left₀ _ h0]
  · ext q
    exact ⟨fun ⟨z, hz, h⟩ => ⟨⟨z, hz⟩, h⟩,
      fun ⟨u, h⟩ => ⟨u, mem_sphere_zero_iff_norm.2 u.norm_coe, h⟩⟩

/-- The boundary surface of the standard handlebody of genus `g` has genus `g`. -/
theorem isOfType_frontier (g : ℕ) :
    Surface.IsOfType (frontier (Manifold3.smoothHandlebody g)) g 0 0 :=
  Surface.isOfType_of_homeomorph_standard (Homeomorph.setCongr
    (Manifold3.frontier_smoothHandlebody g))

/-- **The standard meridians.**  The curves above the holes of the standard handlebody of genus `g`
are disjoint embedded circles of the boundary surface with independent classes, and they bound
smooth discs of the handlebody. -/
theorem exists_standard_curves (g : ℕ) :
    ∃ c : Fin g → C(Circle, frontier (Manifold3.smoothHandlebody g)),
      (∀ i, range (c i) = {q | q.1 0 = -1 + (2 * (i : ℝ) + 1) / g ∧ 0 < q.1 1}) ∧
      (∀ i, IsEmbedding (c i) ∧ ∃ D, Manifold3.IsSmoothDisc D ((↑) '' range (c i)) ∧
        D ⊆ Manifold3.smoothHandlebody g ∧
        D ∩ frontier (Manifold3.smoothHandlebody g) = (↑) '' range (c i)) ∧
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) ∧
      LinearIndependent ℤ fun i => StandardForms.Blanchfield.curveClass (c i) := by
  have hfr := Manifold3.frontier_smoothHandlebody g
  have hmem : ∀ (i : Fin g) (u : Circle),
      standardMeridian i u ∈ frontier (Manifold3.smoothHandlebody g) := fun i u => by
    rw [hfr]
    exact (meridianPoint_mem i u.norm_coe.le).2.2 u.norm_coe
  let c (i : Fin g) : C(Circle, frontier (Manifold3.smoothHandlebody g)) :=
    ⟨fun u => ⟨standardMeridian i u, hmem i u⟩,
      (isSmoothEmbedding_standardMeridian i).isEmbedding.continuous.subtype_mk (hmem i)⟩
  have hc : ∀ i, (↑) '' range (c i) = range (standardMeridian i) := fun i => (range_comp _ _).symm
  have hce : ∀ i, IsEmbedding (c i) := fun i =>
    (isSmoothEmbedding_standardMeridian i).isEmbedding.codRestrict _ (hmem i)
  have hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)) := fun i j hij => by
    show Disjoint (range (c i)) (range (c j))
    rw [← disjoint_image_iff Subtype.val_injective, hc, hc]
    exact disjoint_range_standardMeridian hij
  refine ⟨c, fun i => ?_, fun i => ⟨hce i, _, (hc i).symm ▸ isSmoothDisc_meridianPoint i, ?_, ?_⟩,
    hd, (AttachingCircles.linearIndependent_curveClass_iff_of_isEmbedding (isOfType_frontier g) hce
      hd).2 ?_⟩
  · ext q
    have h1 : q ∈ range (c i) ↔ q.1 ∈ range (standardMeridian i) :=
      exists_congr fun u => Subtype.ext_iff
    rw [h1, range_standardMeridian]
    exact and_iff_right (hfr.subset q.2)
  · rintro _ ⟨z, hz, rfl⟩
    exact (meridianPoint_mem i (mem_closedBall_zero_iff.1 hz)).1
  · rw [hc, hfr]
    ext q
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hq⟩
      have h1 := (meridianPoint_mem i (mem_closedBall_zero_iff.1 hz)).2.1 hq
      exact ⟨⟨z, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨mem_image_of_mem _ (mem_closedBall_zero_iff.2 u.norm_coe.le), hfr ▸ hmem i u⟩
  · have h1 := isConnected_carrier_diff_meridians g
    rw [← hfr, ← Subtype.range_coe (s := frontier (Manifold3.smoothHandlebody g)),
      ← iUnion_congr hc, ← image_iUnion,
      ← image_compl_eq_range_sdiff_image Subtype.val_injective] at h1
    exact ⟨h1.nonempty.of_image,
      IsInducing.subtypeVal.isPreconnected_image.1 h1.isPreconnected⟩

/-- The reflection of space in the plane `y = 0`. -/
def reflection : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrRight 2
    ![LinearIsometryEquiv.refl ℝ ℝ, LinearIsometryEquiv.neg ℝ, LinearIsometryEquiv.refl ℝ ℝ]

/-- The reflection keeps the standard handlebody. -/
theorem reflection_mem_iff {q : EuclideanSpace ℝ (Fin 3)} :
    reflection q ∈ Manifold3.smoothHandlebody g ↔ q ∈ Manifold3.smoothHandlebody g := by
  rw [Manifold3.smoothHandlebody_eq]
  simp [reflection, defect, profile]

/-- The reflection keeps the boundary surface. -/
theorem reflection_mem_frontier_iff {q : EuclideanSpace ℝ (Fin 3)} :
    reflection q ∈ frontier (Manifold3.smoothHandlebody g) ↔
      q ∈ frontier (Manifold3.smoothHandlebody g) := by
  rw [Manifold3.frontier_smoothHandlebody]
  simp [reflection, carrier, profile]

/-- The reflection of a smooth disc is smooth. -/
theorem isSmoothDisc_reflection {D C : Set (EuclideanSpace ℝ (Fin 3))}
    (h : Manifold3.IsSmoothDisc D C) :
    Manifold3.IsSmoothDisc (reflection '' D) (reflection '' C) := by
  obtain ⟨f, ⟨U, hU, hBU, hf⟩, hinj, himm, rfl, rfl⟩ := h
  refine ⟨reflection ∘ f, ⟨U, hU, hBU, reflection.contDiff.contMDiff.comp_contMDiffOn hf⟩,
    reflection.injective.comp_injOn hinj, fun z hz => ?_, image_comp _ _ _, image_comp _ _ _⟩
  have h1 := himm z hz
  rw [mfderiv_eq_fderiv] at h1 ⊢
  rw [reflection.comp_fderiv]
  exact reflection.injective.comp h1

/-- **The standard meridians on the other side.**  The curves below the holes of the standard
handlebody of genus `g` have the same properties. -/
theorem exists_reflected_curves (g : ℕ) :
    ∃ c : Fin g → C(Circle, frontier (Manifold3.smoothHandlebody g)),
      (∀ i, range (c i) = {q | q.1 0 = -1 + (2 * (i : ℝ) + 1) / g ∧ q.1 1 < 0}) ∧
      (∀ i, IsEmbedding (c i) ∧ ∃ D, Manifold3.IsSmoothDisc D ((↑) '' range (c i)) ∧
        D ⊆ Manifold3.smoothHandlebody g ∧
        D ∩ frontier (Manifold3.smoothHandlebody g) = (↑) '' range (c i)) ∧
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) ∧
      LinearIndependent ℤ fun i => StandardForms.Blanchfield.curveClass (c i) := by
  obtain ⟨c, hr, hc, hd, hli⟩ := exists_standard_curves g
  let e : frontier (Manifold3.smoothHandlebody g) ≃ₜ frontier (Manifold3.smoothHandlebody g) :=
    reflection.toHomeomorph.subtype fun q => reflection_mem_frontier_iff.symm
  let c' (i : Fin g) : C(Circle, frontier (Manifold3.smoothHandlebody g)) :=
    ⟨fun u => e (c i u), e.continuous.comp (c i).continuous⟩
  have he : ∀ i, range (c' i) = e '' range (c i) := fun i => range_comp e (c i)
  have hv : ∀ i, (↑) '' range (c' i) = reflection '' ((↑) '' range (c i)) := fun i => by
    rw [he, image_image, image_image]
    rfl
  have hce : ∀ i, IsEmbedding (c' i) := fun i => e.isEmbedding.comp (hc i).1
  refine ⟨c', fun i => ?_, fun i => ⟨hce i, ?_⟩, fun i j hij => ?_,
    AttachingCircles.linearIndependent_curveClass_of_image (isOfType_frontier g)
      (isOfType_frontier g) (fun i => (hc i).1) hce e he hli⟩
  · rw [he, hr]
    ext q
    constructor
    · rintro ⟨p, ⟨h0, h1⟩, rfl⟩
      exact ⟨h0, neg_lt_zero.2 h1⟩
    · rintro ⟨h0, h1⟩
      refine ⟨e.symm q, ⟨h0, neg_pos.2 h1⟩, e.apply_symm_apply q⟩
  · obtain ⟨D, hD, hDB, hDf⟩ := (hc i).2
    refine ⟨reflection '' D, hv i ▸ isSmoothDisc_reflection hD, ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact reflection_mem_iff.2 (hDB hq)
    · rw [hv, ← hDf]
      ext q
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hq⟩
        exact mem_image_of_mem _ ⟨hp, reflection_mem_frontier_iff.1 hq⟩
      · rintro ⟨p, ⟨hp, hq⟩, rfl⟩
        exact ⟨mem_image_of_mem _ hp, reflection_mem_frontier_iff.2 hq⟩
  · show Disjoint (range (c' i)) (range (c' j))
    rw [he, he]
    exact (disjoint_image_iff e.injective).2 (hd hij)

/-- The boundary torus of the standard solid torus by its equation. -/
theorem mem_torus_iff {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ frontier (Manifold3.smoothHandlebody 1) ↔
      q 2 ^ 2 = (1 - (q 0 ^ 2 + q 1 ^ 2)) * (q 0 ^ 2 + q 1 ^ 2 - 1 / 9) := by
  rw [Manifold3.frontier_smoothHandlebody]
  show q 2 ^ 2 = profile 1 (q 0) (q 1) ↔ _
  rw [profile_eq]
  norm_num [hole, sub_sub]

/-- The point of the boundary torus reached by the rotation about the axis by the angle `t`. -/
def turned (t : ℝ) (q : frontier (Manifold3.smoothHandlebody 1)) :
    frontier (Manifold3.smoothHandlebody 1) :=
  ⟨!₂[Real.cos t * q.1 0 - Real.sin t * q.1 1, Real.sin t * q.1 0 + Real.cos t * q.1 1, q.1 2], by
    have h : (Real.cos t * q.1 0 - Real.sin t * q.1 1) ^ 2 +
        (Real.sin t * q.1 0 + Real.cos t * q.1 1) ^ 2 = q.1 0 ^ 2 + q.1 1 ^ 2 := by
      linear_combination (q.1 0 ^ 2 + q.1 1 ^ 2) * Real.sin_sq_add_cos_sq t
    rw [mem_torus_iff]
    show q.1 2 ^ 2 = (1 - ((Real.cos t * q.1 0 - Real.sin t * q.1 1) ^ 2 +
      (Real.sin t * q.1 0 + Real.cos t * q.1 1) ^ 2)) *
        ((Real.cos t * q.1 0 - Real.sin t * q.1 1) ^ 2 +
          (Real.sin t * q.1 0 + Real.cos t * q.1 1) ^ 2 - 1 / 9)
    rw [h]
    exact mem_torus_iff.1 q.2⟩

/-- The rotation by the opposite angle leads back. -/
theorem turned_neg_turned (t : ℝ) (q : frontier (Manifold3.smoothHandlebody 1)) :
    turned (-t) (turned t q) = q := by
  ext i
  fin_cases i
  · simp [turned]
    linear_combination q.1 0 * Real.sin_sq_add_cos_sq t
  · simp [turned]
    linear_combination q.1 1 * Real.sin_sq_add_cos_sq t
  · rfl

/-- The rotation of the boundary of the standard solid torus about the axis by the angle `t`. -/
def turn (t : ℝ) : frontier (Manifold3.smoothHandlebody 1) ≃ₜ
    frontier (Manifold3.smoothHandlebody 1) where
  toFun := turned t
  invFun := turned (-t)
  left_inv := turned_neg_turned t
  right_inv q := by simpa using turned_neg_turned (-t) q
  continuous_toFun := by
    unfold turned
    fun_prop
  continuous_invFun := by
    unfold turned
    fun_prop

/-- The rotations in a group of homeomorphisms are isotopic to the identity through the group. -/
theorem isotopicThrough_turn {G : Subgroup (frontier (Manifold3.smoothHandlebody 1) ≃ₜ
    frontier (Manifold3.smoothHandlebody 1))} (h : ∀ t, turn t ∈ G) (t : ℝ) :
    Homeomorph.IsotopicThrough G (turn t) 1 := by
  refine Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => turned ((1 - p.1) * t) p.2, ?_⟩, fun x => ?_,
    fun x => ?_, fun s => ⟨turn ((1 - s) * t), h _, fun x => rfl⟩⟩
  · unfold turned
    fun_prop
  · simp [turn]
  · ext i
    fin_cases i <;> simp [turned]

/-- Half a turn carries the meridian on the one side of the axis to that on the other side. -/
theorem turn_pi_image :
    turn Real.pi '' {q | q.1 0 = 0 ∧ 0 < q.1 1} = {q | q.1 0 = 0 ∧ q.1 1 < 0} := by
  ext q
  constructor
  · rintro ⟨p, ⟨h0, h1⟩, rfl⟩
    simpa [turn, turned] using And.intro h0 h1
  · rintro ⟨h0, h1⟩
    refine ⟨(turn Real.pi).symm q, ?_, (turn Real.pi).apply_symm_apply q⟩
    show (turned (-Real.pi) q).1 0 = 0 ∧ 0 < (turned (-Real.pi) q).1 1
    simpa [turned] using And.intro h0 h1

/-- A complex function on the boundary torus that vanishes at two points of the innermost circle. -/
def winding (q : frontier (Manifold3.smoothHandlebody 1)) : ℂ :=
  Complex.equivRealProdCLM.symm ((9 * (q.1 0 ^ 2 + q.1 1 ^ 2) - 1) / 4 - q.1 1, q.1 2)

/-- The function is continuous. -/
theorem continuous_winding : Continuous winding :=
  Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)

/-- The points where the function vanishes. -/
theorem eq_of_winding_eq_zero {q : frontier (Manifold3.smoothHandlebody 1)} (h : winding q = 0) :
    q.1 1 = 0 ∧ q.1 0 ^ 2 = 1 / 9 := by
  have h1 : (9 * (q.1 0 ^ 2 + q.1 1 ^ 2) - 1) / 4 - q.1 1 = 0 := congrArg Complex.re h
  have h2 : q.1 2 = 0 := congrArg Complex.im h
  have h3 := mem_torus_iff.1 q.2
  rw [h2, zero_pow two_ne_zero, eq_comm, mul_eq_zero] at h3
  rcases h3 with h3 | h3
  · nlinarith [sq_nonneg (q.1 0)]
  · have h4 : q.1 1 = 0 := by linarith
    rw [h4] at h3
    exact ⟨h4, by linarith⟩

/-- **Isotopies with two fixed points.**  An isotopy of the boundary torus that fixes both points
where the innermost circle meets the first axis carries no meridian on the one side of the axis of
the solid torus to the other side. -/
theorem image_ne_of_fixed {Δ : Set (frontier (Manifold3.smoothHandlebody 1))}
    (hΔ : {q | q.1 1 = 0 ∧ q.1 0 ^ 2 = 1 / 9} ⊆ Δ) {h : Homeomorph.fixing Δ}
    (hh : h ∈ Homeomorph.isotopicToOne (Homeomorph.fixing Δ)) :
    h.1 '' {q | q.1 0 = 0 ∧ 0 < q.1 1} ≠ {q | q.1 0 = 0 ∧ q.1 1 < 0} := by
  intro him
  obtain ⟨F, hF0, hF1, hF⟩ := Homeomorph.isotopicThrough_iff.1
    (Homeomorph.mem_isotopicToOne.1 hh)
  have hmem : ∀ u : Circle, standardMeridian (0 : Fin 1) u ∈
      frontier (Manifold3.smoothHandlebody 1) := fun u => by
    rw [Manifold3.frontier_smoothHandlebody]
    exact (meridianPoint_mem 0 u.norm_coe.le).2.2 u.norm_coe
  let c : C(Circle, frontier (Manifold3.smoothHandlebody 1)) :=
    ⟨fun u => ⟨standardMeridian 0 u, hmem u⟩,
      (isSmoothEmbedding_standardMeridian 0).isEmbedding.continuous.subtype_mk hmem⟩
  have hc : ∀ u, (c u).1 0 = 0 ∧ 0 < (c u).1 1 := fun u => by
    have h1 := (range_standardMeridian (0 : Fin 1)).subset (mem_range_self u)
    show standardMeridian 0 u 0 = 0 ∧ 0 < standardMeridian 0 u 1
    simpa [holeCentre] using h1.2
  let G : C(unitInterval × Circle, ℂ) := ⟨fun p => winding (F (p.1, c p.2)),
    continuous_winding.comp (by fun_prop)⟩
  have hG : ∀ p, G p ≠ 0 := fun p h0 => by
    obtain ⟨k, hk, hkF⟩ := hF p.1
    have h1 := hΔ (eq_of_winding_eq_zero h0)
    have h2 := k.injective ((hkF (c p.2)).trans (hk _ h1).symm)
    have h3 := (eq_of_winding_eq_zero h0).1
    rw [← h2] at h3
    exact (hc p.2).2.ne' h3
  let G0 : C(Circle, ℂ) := G.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id _))
  let G1 : C(Circle, ℂ) := G.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
  have hdeg := Circle.degree_eq_of_homotopic (Circle.unitDirection_homotopic G hG G0 G1
    (fun _ => hG _) (fun _ => hG _) (fun _ => rfl) fun _ => rfl)
  have hdir : ∀ {H : C(Circle, ℂ)} (hH : ∀ u, H u ≠ 0) {u v : Circle},
      Circle.unitDirection H hH u = v → H u = ‖H u‖ * v := fun {H} hH {u v} h => by
    rw [← h, Circle.coe_unitDirection, mul_div_cancel₀ _ (by simpa using hH u)]
  rw [Circle.degree_eq_zero_of_forall_ne_neg_one fun u hu => ?_,
    Circle.degree_eq_one_of_forall_ne_neg fun u hu => ?_] at hdeg
  · exact zero_ne_one hdeg
  · -- along the first meridian the function is never opposite to the parameter
    have h1 : winding (c u) = ‖G1 u‖ * ((-u : Circle) : ℂ) :=
      (congrArg winding (hF1 (c u))).symm.trans (hdir _ hu)
    have h2 : 0 < ‖G1 u‖ := norm_pos_iff.2 (hG _)
    have hre : (9 * (standardMeridian (0 : Fin 1) u 0 ^ 2 + standardMeridian (0 : Fin 1) u 1 ^ 2) -
        1) / 4 - standardMeridian (0 : Fin 1) u 1 = -(‖G1 u‖ * (u : ℂ).re) :=
      (congrArg Complex.re h1).trans (by simp)
    have him' : standardMeridian (0 : Fin 1) u 2 = -(‖G1 u‖ * (u : ℂ).im) :=
      (congrArg Complex.im h1).trans (by simp)
    simp [standardMeridian, meridianPoint, holeCentre, meridianMid, meridianHalf, holeRadius,
      rimHeight] at hre him'
    norm_num at hre him'
    have h3 : (u : ℂ).im = 0 := by
      have h4 := Real.sqrt_nonneg (meridianProfile (0 : Fin 1) (2 / 3 + 1 / 3 * (u : ℂ).re))
      refine (mul_eq_zero.1 (?_ : (1 / 3 * √(meridianProfile (0 : Fin 1)
        (2 / 3 + 1 / 3 * (u : ℂ).re)) + ‖G1 u‖) * (u : ℂ).im = 0)).resolve_left (by positivity)
      linear_combination him'
    have h5 := Circle.normSq_coe u
    rw [Complex.normSq_apply, h3, mul_zero, add_zero] at h5
    rcases mul_self_eq_one_iff.1 h5 with h6 | h6 <;> norm_num [h6] at hre <;> linarith
  · -- along the second one its real part is positive
    have h1 : winding (h.1 (c u)) = ‖G0 u‖ * ((-1 : Circle) : ℂ) :=
      (congrArg winding (hF0 (c u))).symm.trans (hdir _ hu)
    have h2 : 0 < ‖G0 u‖ := norm_pos_iff.2 (hG _)
    have h3 := him.subset (mem_image_of_mem h.1 (hc u))
    have h4 := mem_torus_iff.1 (h.1 (c u)).2
    have hre : (9 * ((h.1 (c u)).1 0 ^ 2 + (h.1 (c u)).1 1 ^ 2) - 1) / 4 - (h.1 (c u)).1 1 =
        -‖G0 u‖ := (congrArg Complex.re h1).trans (by simp)
    rw [h3.1] at h4 hre
    have h5 := h3.2
    nlinarith [sq_nonneg ((h.1 (c u)).1 2)]

/-- The angle about the axis at a point of the standard solid torus. -/
def axisAngle : C(Manifold3.smoothHandlebody 1, Circle) :=
  Circle.unitDirection ⟨fun q => Complex.equivRealProdCLM.symm (q.1 0, q.1 1),
    Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)⟩ fun q h0 => by
      have h1 : q.1 0 = 0 := congrArg Complex.re h0
      have h2 : q.1 1 = 0 := congrArg Complex.im h0
      have h3 : q.1 2 ^ 2 - profile 1 (q.1 0) (q.1 1) ≤ 0 :=
        (Manifold3.smoothHandlebody_eq 1).subset q.2
      norm_num [profile, h1, h2] at h3
      nlinarith [sq_nonneg (q.1 2)]

/-- The outermost circle of the standard solid torus. -/
def longitude : C(Circle, frontier (Manifold3.smoothHandlebody 1)) where
  toFun u := ⟨!₂[(u : ℂ).re, (u : ℂ).im, 0], by
    have h := Circle.normSq_coe u
    rw [Complex.normSq_apply] at h
    simp [mem_torus_iff, sq, h]⟩

/-- The outermost circle runs once round the axis. -/
theorem axisAngle_longitude (u : Circle) (h : (longitude u).1 ∈ Manifold3.smoothHandlebody 1) :
    axisAngle ⟨longitude u, h⟩ = u := by
  have h1 : (Complex.equivRealProdCLM.symm ((u : ℂ).re, (u : ℂ).im) : ℂ) = u := Complex.ext rfl rfl
  refine Circle.ext ?_
  show Complex.equivRealProdCLM.symm ((u : ℂ).re, (u : ℂ).im) /
    ‖Complex.equivRealProdCLM.symm ((u : ℂ).re, (u : ℂ).im)‖ = u
  rw [h1, u.norm_coe, Complex.ofReal_one, div_one]

/-- The outermost circle is embedded. -/
theorem isEmbedding_longitude : IsEmbedding longitude := by
  have hsub := (Manifold3.isClosed_smoothHandlebody 1).frontier_subset
  refine (longitude.continuous.isClosedEmbedding fun u v huv => ?_).isEmbedding
  rw [← axisAngle_longitude u (hsub (longitude u).2),
    ← axisAngle_longitude v (hsub (longitude v).2)]
  simp only [huv]

/-- The points of the outermost circle. -/
theorem range_longitude :
    range longitude = {q | q.1 2 = 0 ∧ 1 / 9 < q.1 0 ^ 2 + q.1 1 ^ 2} := by
  ext q
  constructor
  · rintro ⟨u, rfl⟩
    have h := Circle.normSq_coe u
    rw [Complex.normSq_apply, ← sq, ← sq] at h
    exact ⟨rfl, by norm_num [longitude, h]⟩
  · rintro ⟨h2, h3⟩
    have h4 := mem_torus_iff.1 q.2
    rw [h2, zero_pow two_ne_zero, eq_comm, mul_eq_zero] at h4
    have h5 := h4.resolve_right (sub_pos.2 h3).ne'
    refine ⟨⟨⟨q.1 0, q.1 1⟩, mem_sphere_zero_iff_norm.2 ((pow_eq_one_iff_of_nonneg
      (norm_nonneg _) two_ne_zero).1 ?_)⟩, ?_⟩
    · rw [Complex.sq_norm, Complex.normSq_mk]
      linear_combination -h5
    · ext i
      fin_cases i
      exacts [rfl, rfl, h2.symm]

end Published2.Links.MeridianSystem
