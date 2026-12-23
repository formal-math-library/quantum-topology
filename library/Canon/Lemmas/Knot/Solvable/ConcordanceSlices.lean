/-
The two ends of the cobordism of a concordance as surgered spheres.
-/
import Canon.Lemmas.Knot.Solvable.ConcordanceCobordism
import Canon.Lemmas.Knot.Solvable.ConcordanceEnds
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold3.DehnSurgeryTube

/-!
# The ends of the cobordism of a concordance

At either level the cobordism meets the exterior of the end tube, pushed out onto the far sphere,
and a solid torus whose meridian is the parallel of the tube: the space of the surgery with
coefficient zero along that tube.

## Main results

* `Knot.CylinderTubes.IsHeights.exists_isEmbedding_end`: the surgery glued space embeds onto an
  end of the cobordism.
-/

open scoped Manifold unitInterval
open Set Metric Topology Manifold3

namespace Knot.CylinderTubes

variable {p q : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 4)} {C : ConcordanceCylinders p q}
  {T : CylinderTubes C} {a b : ℝ}

/-- At a level the tube meets the far sphere in the projection of the end. -/
theorem IsHeights.coe_tubeBetween_end (h : T.IsHeights a b) {u s c : ℝ} {ε : I}
    (hu : u = 0 ∧ s = -1 ∨ u = 1 ∧ s = 1) (hend : u = 0 ∧ ε = 0 ∧ c = a ∨ u = 1 ∧ ε = 1 ∧ c = b)
    (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (T.tubeBetween a b (Circle.exp t, ε, w) : EuclideanSpace ℝ (Fin 4)) =
      Real.exp c • (T.endMap 0 u (t, w) : EuclideanSpace ℝ (Fin 4)) := by
  set v := T.tubeHeight a b (Circle.exp t, w) ε with hv
  have hlevel : logNorm (T.tubeBetween a b (Circle.exp t, ε, w)) = c := by
    obtain ⟨-, e0, e1⟩ := h.logNorm_tubeBetween (Circle.exp t, ε, w) hw
    rcases hend with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    exacts [e0.2 rfl, e1.2 rfl]
  have hsc : 0 ≤ s * (v - u) := by
    have h0 := h.lowerHeight_neg (Circle.exp t) hw
    have h1 := h.one_lt_upperHeight (Circle.exp t) hw
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hend with ⟨h', rfl, -⟩ | ⟨h', rfl, -⟩ <;>
      simp only [hv, tubeHeight, Icc.coe_zero, Icc.coe_one] <;> linarith
  have h1 := T.embedding_eq_smul_endMap 0 u hu t w hsc
  rw [add_sub_cancel] at h1
  simp only [tubeBetween, ← hv] at hlevel ⊢
  have h2 := congrArg norm h1
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by positivity)] at h2
  rw [h1, ← h2]
  congr 1
  rw [← hlevel, logNorm, Real.exp_log (norm_pos_iff.2 (T.embedding 0 (Circle.exp t, v, w)).2)]

/-- A point of the solid torus off its core as a point of the tube between the spheres. -/
noncomputable def solidTorusTube (ε : I)
    (x : {x : closedBall (0 : ℂ) 1 × Circle // (x.1 : ℂ) ≠ 0}) : Circle × I × ℂ :=
  (Circle.direction (x.1.1 : ℂ) x.2, ε, ‖(x.1.1 : ℂ)‖ • (x.1.2 : ℂ))

/-- The disc coordinate in the tube has the norm of the disc coordinate in the solid torus. -/
theorem norm_solidTorusTube (ε : I)
    (x : {x : closedBall (0 : ℂ) 1 × Circle // (x.1 : ℂ) ≠ 0}) :
    ‖(solidTorusTube ε x).2.2‖ = ‖(x.1.1 : ℂ)‖ := by
  rw [solidTorusTube, norm_smul, norm_norm, Circle.norm_coe, mul_one]

/-- The solid torus off its core lands in the shell. -/
theorem IsHeights.solidTorusTube_mem_shell (h : T.IsHeights a b) (ε : I)
    (x : {x : closedBall (0 : ℂ) 1 × Circle // (x.1 : ℂ) ≠ 0}) :
    T.tubeBetween a b (solidTorusTube ε x) ∈ T.shell a b :=
  ⟨(TubeCores.apply_mem_compl_iff T.isOpenEmbedding_embedding T.pairwise_disjoint_embedding).2
    (smul_ne_zero (norm_ne_zero_iff.2 x.2) (Circle.coe_ne_zero _)),
    (h.logNorm_tubeBetween (solidTorusTube ε x)
      ((norm_solidTorusTube ε x).trans_le (mem_closedBall_zero_iff.1 x.1.1.2))).1⟩

/-- The solid torus at the parameter `ε` of the cobordism, with its boundary torus in the
shell. -/
noncomputable def IsHeights.solidTorusMap (h : T.IsHeights a b) (ε : I)
    (x : closedBall (0 : ℂ) 1 × Circle) : h.Cobordism :=
  if hx : (x.1 : ℂ) = 0 then
    GluedSpace.inr h.seamPoint Subtype.val (x.2, ε, ⟨0, mem_ball_self one_pos⟩)
  else GluedSpace.inl h.seamPoint Subtype.val ⟨_, h.solidTorusTube_mem_shell ε ⟨x, hx⟩⟩

/-- Off the core the solid torus runs through the shell. -/
theorem IsHeights.solidTorusMap_of_ne (h : T.IsHeights a b) (ε : I)
    (x : {x : closedBall (0 : ℂ) 1 × Circle // (x.1 : ℂ) ≠ 0}) :
    h.solidTorusMap ε x.1 =
      GluedSpace.inl h.seamPoint Subtype.val ⟨_, h.solidTorusTube_mem_shell ε x⟩ := dif_neg x.2

/-- The open solid torus runs through the second piece. -/
theorem IsHeights.solidTorusMap_of_lt (h : T.IsHeights a b) (ε : I)
    (x : closedBall (0 : ℂ) 1 × Circle) (hx : ‖(x.1 : ℂ)‖ < 1) :
    h.solidTorusMap ε x =
      GluedSpace.inr h.seamPoint Subtype.val (x.2, ε, ⟨x.1, mem_ball_zero_iff.2 hx⟩) := by
  by_cases h0 : (x.1 : ℂ) = 0
  · simp only [solidTorusMap, dif_pos h0]
    congr 4
    exact h0.symm
  · rw [h.solidTorusMap_of_ne ε ⟨x, h0⟩]
    refine Eq.trans (congrArg _ (Subtype.ext ?_))
      (GluedSpace.inl_seam (⟨(x.2, ε, ⟨(x.1 : ℂ), mem_ball_zero_iff.2 hx⟩), h0⟩ :
        PuncturedTorusInterval))
    rw [h.coe_seamPoint]
    rfl

/-- The solid torus is mapped continuously. -/
theorem IsHeights.continuous_solidTorusMap (h : T.IsHeights a b) (ε : I) :
    Continuous (h.solidTorusMap ε) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : (x.1 : ℂ) = 0
  · have hO : IsOpen {y : closedBall (0 : ℂ) 1 × Circle | ‖(y.1 : ℂ)‖ < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt
      (hO.mem_nhds (show ‖(x.1 : ℂ)‖ < 1 by simp [hx]))
    refine ((GluedSpace.continuous_inr (a := h.seamPoint)
      (b := (Subtype.val : PuncturedTorusInterval → _))).comp
        (show Continuous fun y : {y : closedBall (0 : ℂ) 1 × Circle | ‖(y.1 : ℂ)‖ < 1} =>
          (y.1.2, ε, (⟨(y.1.1 : ℂ), mem_ball_zero_iff.2 y.2⟩ : ball (0 : ℂ) 1)) by
            fun_prop)).congr fun y => (h.solidTorusMap_of_lt ε y.1 y.2).symm
  · have hO : IsOpen {y : closedBall (0 : ℂ) 1 × Circle | (y.1 : ℂ) ≠ 0} :=
      isOpen_ne.preimage (by fun_prop)
    refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt (hO.mem_nhds hx)
    have ht : Continuous (solidTorusTube ε) :=
      (Circle.continuous_direction
        (G := fun y : {x : closedBall (0 : ℂ) 1 × Circle // (x.1 : ℂ) ≠ 0} => (y.1.1 : ℂ))
        (by fun_prop) _).prodMk (continuous_const.prodMk (by fun_prop))
    exact ((GluedSpace.continuous_inl (a := h.seamPoint)
      (b := (Subtype.val : PuncturedTorusInterval → _))).comp
        (((T.continuous_tubeBetween a b).comp ht).subtype_mk (h.solidTorusTube_mem_shell ε))).congr
          fun y => (h.solidTorusMap_of_ne ε y).symm

/-- The core of the solid torus misses the shell. -/
theorem IsHeights.solidTorusMap_notMem (h : T.IsHeights a b) (ε : I)
    (x : closedBall (0 : ℂ) 1 × Circle) (hx : (x.1 : ℂ) = 0) :
    h.solidTorusMap ε x ∉ range (GluedSpace.inl h.seamPoint
      (Subtype.val : PuncturedTorusInterval → Circle × I × ball (0 : ℂ) 1)) := by
  intro hmem
  rw [h.solidTorusMap_of_lt ε x (by simp [hx]), h.inr_mem_range_inl] at hmem
  exact hmem hx

/-- The solid torus is embedded. -/
theorem IsHeights.injective_solidTorusMap (h : T.IsHeights a b) (ε : I) :
    Function.Injective (h.solidTorusMap ε) := by
  intro x y e
  by_cases hx : (x.1 : ℂ) = 0 <;> by_cases hy : (y.1 : ℂ) = 0
  · rw [h.solidTorusMap_of_lt ε x (by simp [hx]), h.solidTorusMap_of_lt ε y (by simp [hy])] at e
    have := h.isOpenEmbedding_inr.injective e
    simp only [Prod.ext_iff] at this
    exact Prod.ext (Subtype.ext (hx.trans hy.symm)) this.1
  · exact absurd ⟨_, (e.trans (h.solidTorusMap_of_ne ε ⟨y, hy⟩)).symm⟩
      (h.solidTorusMap_notMem ε x hx)
  · exact absurd ⟨_, (h.solidTorusMap_of_ne ε ⟨x, hx⟩).symm.trans e⟩
      (h.solidTorusMap_notMem ε y hy)
  · rw [h.solidTorusMap_of_ne ε ⟨x, hx⟩, h.solidTorusMap_of_ne ε ⟨y, hy⟩] at e
    have := (T.isOpenEmbedding_embedding 0).injective
      (congrArg (fun v : T.shell a b => v.1) (h.isOpenEmbedding_inl.injective e))
    simp only [Prod.ext_iff, solidTorusTube] at this
    obtain ⟨e1, -, e3⟩ := this
    have e4 := congrArg (fun w : ℂ => ‖w‖) e3
    simp only [norm_smul, norm_norm, Circle.norm_coe, mul_one] at e4
    rw [e4] at e3
    refine Prod.ext (Subtype.ext ?_)
      (Subtype.ext (smul_right_injective ℂ (norm_ne_zero_iff.2 hy) e3))
    rw [← norm_smul_direction (x.1 : ℂ) hx, ← norm_smul_direction (y.1 : ℂ) hy, e1, e4]

/-- A point of the far sphere over a point off the link at that end lies in the shell. -/
theorem IsHeights.exp_smul_mem_shell (h : T.IsHeights a b) {u s c : ℝ} {ε : I}
    (hu : u = 0 ∧ s = -1 ∨ u = 1 ∧ s = 1) (hend : u = 0 ∧ ε = 0 ∧ c = a ∨ u = 1 ∧ ε = 1 ∧ c = b)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hx : ∀ t, T.endMap 0 u (t, 0) ≠ x) :
    (⟨Real.exp c • (x : EuclideanSpace ℝ (Fin 4)),
      smul_ne_zero (Real.exp_pos c).ne' (ne_zero_of_mem_unit_sphere x)⟩ :
        ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4)))) ∈ T.shell a b := by
  have hlog : Real.log ‖Real.exp c • (x : EuclideanSpace ℝ (Fin 4))‖ = c := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (Real.exp_pos c).le,
      Real.log_exp]
  have hab : a ≤ c ∧ c ≤ b := by
    rcases hend with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    exacts [⟨le_rfl, h.lt.le⟩, ⟨h.lt.le, le_rfl⟩]
  have ha : 0 < s * (c - u) := by
    have := h.1
    have := h.2.1
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hend with ⟨h', -, rfl⟩ | ⟨h', -, rfl⟩ <;>
      linarith
  refine ⟨fun hm => ?_, by simp only [logNorm, hlog]; exact hab.1,
    by simp only [logNorm, hlog]; exact hab.2⟩
  obtain ⟨i, y, hy, hyx⟩ := mem_iUnion.1 hm
  obtain rfl := Subsingleton.elim i 0
  obtain ⟨t, ht⟩ := T.mem_core_of_smul_eq hu ha hy (congrArg Subtype.val hyx)
  refine hx t (Eq.trans (Subtype.ext ?_) ht)
  simp only [endMap, endTube, embedding, smul_zero, Homeomorph.coe_unitBall_apply_zero]

/-- The gluing map of the surgery along an end tube. -/
theorem exists_isEmbedding_tubeCurve {u s : ℝ} (hu : u = 0 ∧ s = -1 ∨ u = 1 ∧ s = 1)
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hL : ∀ i t, T.endMap i u (t, 0) = L i t) :
    ∃ φ : Circle × Circle → (T.endLinkTube hu hL).exterior, IsEmbedding φ ∧
      range φ = Subtype.val ⁻¹' (T.endLinkTube hu hL).boundaryTorus 0 ∧
      (∀ v, (φ (v, 1) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        tubeCurve (T.endLinkTube hu hL) 0 0 1 v) ∧
      ∀ y, (φ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        T.endMap 0 u (Complex.arg (y.1 : ℂ), (y.2 : ℂ)) := by
  set T' := T.endLinkTube hu hL with hT'
  let φ : Circle × Circle → T'.exterior := fun x =>
    ⟨T.endMap 0 u (Complex.arg (x.1 : ℂ), (x.2 : ℂ)), by
      show T' 0 (Complex.arg (x.1 : ℂ), (x.2 : ℂ)) ∈ T'.exterior
      rw [T'.apply_mem_exterior_iff, Circle.norm_coe]⟩
  have hφinj : Function.Injective φ := by
    rintro ⟨z, w⟩ ⟨z', w'⟩ he
    obtain ⟨-, h1, h2⟩ := T.endMap_injective 0 u hu (congrArg Subtype.val he)
    rw [Circle.exp_arg, Circle.exp_arg] at h2
    exact Prod.ext h2 (Subtype.ext h1)
  have hφc : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    refine ((T.continuous_endTube 0 u).comp torusInclusion.continuous).congr fun x => ?_
    rw [T.endMap_circle, Circle.exp_arg]
    rfl
  refine ⟨φ, (hφc.isClosedEmbedding hφinj).isEmbedding, ?_, fun v => ?_, fun _ => rfl⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(Complex.arg (y.1 : ℂ), (y.2 : ℂ)),
        ⟨trivial, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩, rfl⟩
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, he⟩
      refine ⟨(Circle.exp t, ⟨w, hw⟩), Subtype.ext ?_⟩
      rw [← he]
      exact T'.apply_arg_exp 0 t w
  · show T.endMap 0 u (Complex.arg (v : ℂ), ((1 : Circle) : ℂ)) = _
    simp only [tubeCurve, zpow_zero, Int.cast_one, one_mul, hT', endLinkTube_apply]

/-- **An end of the cobordism is the zero surgery along the end tube.** The space glued from the
exterior of the end tube and a solid torus, the meridian on the parallel, embeds onto the end. -/
theorem IsHeights.exists_isEmbedding_end (h : T.IsHeights a b) {u s c : ℝ} {ε : I}
    (hu : u = 0 ∧ s = -1 ∨ u = 1 ∧ s = 1) (hend : u = 0 ∧ ε = 0 ∧ c = a ∨ u = 1 ∧ ε = 1 ∧ c = b)
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hL : ∀ i t, T.endMap i u (t, 0) = L i t) :
    ∃ φ : Circle × Circle → (T.endLinkTube hu hL).exterior, IsEmbedding φ ∧
      range φ = Subtype.val ⁻¹' (T.endLinkTube hu hL).boundaryTorus 0 ∧
      (∀ v, (φ (v, 1) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        tubeCurve (T.endLinkTube hu hL) 0 0 1 v) ∧
      ∃ j : C(GluedSpace φ torusToSolidTorus, h.Cobordism),
        IsEmbedding j ∧ range j = h.cobordismEnd ε c := by
  obtain ⟨φ, hφ, hφr, hφc, hφy⟩ := exists_isEmbedding_tubeCurve hu hL
  refine ⟨φ, hφ, hφr, hφc, ?_⟩
  have : CompactSpace (T.endLinkTube hu hL).exterior :=
    isCompact_iff_compactSpace.1 (T.endLinkTube hu hL).isCompact_exterior
  have := h.t2Space_cobordism
  let T' := T.endLinkTube hu hL
  have hexp := Real.exp_pos c
  have hopen : ∀ {x}, x ∈ T'.exterior → ∀ t w, ‖w‖ < 1 → T.endMap 0 u (t, w) ≠ x :=
    fun hx t w hw he => hx (mem_iUnion.2 ⟨0, (t, w), ⟨trivial, by simpa using hw⟩, he⟩)
  have hext := fun x : T'.exterior =>
    h.exp_smul_mem_shell hu hend x.1 fun t => hopen x.2 t 0 (by simp)
  let f : T'.exterior → h.Cobordism := fun x => GluedSpace.inl h.seamPoint Subtype.val ⟨_, hext x⟩
  have hfc : Continuous f := GluedSpace.continuous_inl.comp
    (((show Continuous fun x : T'.exterior => Real.exp c • (x.1 : EuclideanSpace ℝ (Fin 4)) by
      fun_prop).subtype_mk _).subtype_mk _)
  -- the value of the tube at the level
  have hval : ∀ x, (T.tubeBetween a b (solidTorusTube ε x) : EuclideanSpace ℝ (Fin 4)) =
      Real.exp c • (T.endMap 0 u (Complex.arg (Circle.direction (x.1.1 : ℂ) x.2 : ℂ),
        ‖(x.1.1 : ℂ)‖ • (x.1.2 : ℂ)) : EuclideanSpace ℝ (Fin 4)) := by
    intro x
    have := h.coe_tubeBetween_end hu hend (Complex.arg (Circle.direction (x.1.1 : ℂ) x.2 : ℂ))
      ((norm_solidTorusTube ε x).trans_le (mem_closedBall_zero_iff.1 x.1.1.2))
    rw [Circle.exp_arg] at this
    exact this
  have hseam : ∀ y, f (φ y) = h.solidTorusMap ε (torusToSolidTorus y) := by
    intro y
    have h0 : ((torusToSolidTorus y).1 : ℂ) ≠ 0 := Circle.coe_ne_zero y.1
    rw [h.solidTorusMap_of_ne ε ⟨_, h0⟩]
    refine congrArg (GluedSpace.inl h.seamPoint Subtype.val) (Subtype.ext (Subtype.ext ?_))
    show Real.exp c • ((φ y).1 : EuclideanSpace ℝ (Fin 4)) = _
    rw [hval, hφy]
    have hd : Circle.direction ((torusToSolidTorus y).1 : ℂ) h0 = y.1 := by
      refine Subtype.ext ?_
      show (y.1 : ℂ) / ((‖(y.1 : ℂ)‖ : ℝ) : ℂ) = y.1
      exact (congrArg (fun r : ℝ => (y.1 : ℂ) / (r : ℂ)) (Circle.norm_coe y.1)).trans
        (by rw [Complex.ofReal_one, div_one])
    show _ = Real.exp c • ((T.endMap 0 u
      (Complex.arg (Circle.direction ((torusToSolidTorus y).1 : ℂ) h0 : ℂ),
        ‖(y.1 : ℂ)‖ • (y.2 : ℂ))) : EuclideanSpace ℝ (Fin 4))
    rw [hd, Circle.norm_coe, one_smul]
  have hfinj : Function.Injective f := fun x y e => by
    have := congrArg (fun v : T.shell a b => (v.1 : EuclideanSpace ℝ (Fin 4)))
      (h.isOpenEmbedding_inl.injective e)
    exact Subtype.ext (Subtype.ext (smul_right_injective _ hexp.ne' this))
  have hfg : ∀ x z, f x = h.solidTorusMap ε z → ∃ y, x = φ y ∧ z = torusToSolidTorus y := by
    intro x z e
    by_cases hz : (z.1 : ℂ) = 0
    · exact absurd ⟨_, e⟩ (h.solidTorusMap_notMem ε z hz)
    have e' : Real.exp c • (x.1 : EuclideanSpace ℝ (Fin 4)) = Real.exp c • _ :=
      (congrArg (fun v : T.shell a b => (v.1 : EuclideanSpace ℝ (Fin 4)))
        (h.isOpenEmbedding_inl.injective (e.trans (h.solidTorusMap_of_ne ε ⟨z, hz⟩)))).trans
          (hval ⟨z, hz⟩)
    have e'' := Subtype.ext (smul_right_injective _ hexp.ne' e')
    have hz1 : ‖(z.1 : ℂ)‖ = 1 := by
      refine le_antisymm (mem_closedBall_zero_iff.1 z.1.2) (le_of_not_gt fun hlt => ?_)
      exact hopen x.2 _ _ ((norm_solidTorusTube ε ⟨z, hz⟩).trans_lt hlt) e''.symm
    obtain ⟨y, rfl⟩ : z ∈ range torusToSolidTorus := by rwa [range_torusToSolidTorus]
    exact ⟨y, hfinj (e.trans (hseam y).symm), rfl⟩
  have hjc := GluedSpace.continuous_desc hseam hfc (h.continuous_solidTorusMap ε)
  refine ⟨⟨GluedSpace.desc f _ hseam, hjc⟩, (hjc.isClosedEmbedding
    (GluedSpace.desc_injective hseam hfinj
    (h.injective_solidTorusMap ε) hfg)).isEmbedding, ?_⟩
  ext P
  constructor
  · rintro ⟨X, rfl⟩
    rcases GluedSpace.exists_inl_or_inr X with ⟨x, rfl⟩ | ⟨z, rfl⟩
    · refine Or.inl ⟨_, ?_, rfl⟩
      show Real.log ‖Real.exp c • (x.1 : EuclideanSpace ℝ (Fin 4))‖ = c
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hexp.le, Real.log_exp]
    · change h.solidTorusMap ε z ∈ _
      by_cases hz : (z.1 : ℂ) = 0
      · exact Or.inr ⟨(z.2, ⟨z.1, by simp [hz]⟩),
          (h.solidTorusMap_of_lt ε z (by simp [hz])).symm⟩
      · rw [h.solidTorusMap_of_ne ε ⟨z, hz⟩]
        refine Or.inl ⟨_, ?_, rfl⟩
        show Real.log ‖(T.tubeBetween a b (solidTorusTube ε ⟨z, hz⟩) :
          EuclideanSpace ℝ (Fin 4))‖ = c
        rw [hval, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hexp.le,
          Real.log_exp]
  · rintro (⟨v, hv, rfl⟩ | ⟨⟨z, w⟩, rfl⟩)
    · set x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
        ⟨(Real.exp c)⁻¹ • (v.1 : EuclideanSpace ℝ (Fin 4)), mem_sphere_zero_iff_norm.2 (by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hexp.le, ← show logNorm v.1 = c from hv,
            logNorm, Real.exp_log (norm_pos_iff.2 v.1.2),
            inv_mul_cancel₀ (norm_ne_zero_iff.2 v.1.2)])⟩
      have hvx : Real.exp c • (x : EuclideanSpace ℝ (Fin 4)) = v.1 := smul_inv_smul₀ hexp.ne' _
      by_cases hx : x ∈ T'.exterior
      · exact ⟨GluedSpace.inl _ _ ⟨x, hx⟩,
          congrArg (GluedSpace.inl h.seamPoint Subtype.val) (Subtype.ext (Subtype.ext hvx))⟩
      · obtain ⟨i, ⟨t, w⟩, ⟨-, hw'⟩, htw'⟩ := mem_iUnion.1 (not_not.1 hx)
        obtain rfl := Subsingleton.elim i 0
        have htw : T.endMap 0 u (t, w) = x := htw'
        have hw : ‖w‖ < 1 := mem_ball_zero_iff.1 hw'
        have htube : T.tubeBetween a b (Circle.exp t, ε, w) = v.1 := Subtype.ext (by
          rw [h.coe_tubeBetween_end hu hend t hw.le, htw, hvx])
        have hw0 : w ≠ 0 := (TubeCores.apply_mem_compl_iff T.isOpenEmbedding_embedding
          T.pairwise_disjoint_embedding).1 (htube ▸ v.2.1 : T.tubeBetween a b _ ∈ _)
        have hr : 0 < ‖w‖ := norm_pos_iff.2 hw0
        have hn' : ‖‖w‖ • (Circle.exp t : ℂ)‖ = ‖w‖ := by
          rw [norm_smul, norm_norm, Circle.norm_coe, mul_one]
        refine ⟨GluedSpace.inr _ _ (⟨‖w‖ • (Circle.exp t : ℂ), mem_closedBall_zero_iff.2
          (hn'.trans_le hw.le)⟩, Circle.direction w hw0),
          (h.solidTorusMap_of_ne ε ⟨_, smul_ne_zero hr.ne' (Circle.coe_ne_zero _)⟩).trans
            (congrArg (GluedSpace.inl h.seamPoint Subtype.val)
              (Subtype.ext (Eq.trans (congrArg (T.tubeBetween a b) ?_) htube)))⟩
        simp only [solidTorusTube, hn', direction_smul_coe hr, norm_smul_direction]
    · refine ⟨GluedSpace.inr _ _ (⟨(w : ℂ), ball_subset_closedBall w.2⟩, z), ?_⟩
      exact h.solidTorusMap_of_lt ε _ (mem_ball_zero_iff.1 w.2)

end Knot.CylinderTubes
