import Canon.Lemmas.Bordism.Higher.EmbeddingImage
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.HigherFusion.Ribbon.CanonicalRows
import Canon.Lemmas.HigherFusion.Ribbon.CurveSimplex
import Canon.Lemmas.HigherFusion.Ribbon.Readings
import Canon.Lemmas.HigherFusion.Ribbon.RestTube

/-!
# Families in the box as simplices of oriented tangles

Over the intervals `[-1, 0]` and `[1, 2]` of the first direction and of the heights and
`[-2, -1]` and `[1, 2]` of the second, the coordinates of the boxes are those of the standard box.
So a family of curves in the box with a tangent and a normal field is an edge of the space of
oriented tangles, trivialised by the canonical rows of the two fields, and reading it along the
standard path gives the family back, the tangents up to positive factors and the normal vectors up
to tangents.

## Main definitions

* `HigherFusion.Ribbon.endedGrid`: the intervals, at the level `HigherFusion.Ribbon.endedLevel`.
* `HigherFusion.Ribbon.boxChart`: the standard path.
* `HigherFusion.Ribbon.IsRawFamily.toSimplex`: the edge of a family.

## Main results

* `HigherFusion.Ribbon.IsRawFamily.chartFamily_toSimplex`,
  `HigherFusion.Ribbon.IsRawFamily.readFields_toSimplex`: reading the edge gives the family back.
-/

open CategoryTheory Simplicial Opposite Set Filter Topology Function Module HigherBord
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.Ribbon

/-- The intervals over which the boxes have the coordinates of the standard box. -/
def endedGrid : ∀ _ : Fin 3, IntSimplex 1 0 :=
  ![IntSimplex.constPair 0 (-1) 0 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    IntSimplex.constPair 0 (-2) (-1) 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    IntSimplex.constPair 0 (-1) 0 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]

/-- The level of tangles between two configurations. -/
abbrev endedLevel : (Fin 3 → SimplexCategory)ᵒᵖ :=
  op fun _ => ⦋1⦌

/-- The intervals of the grid are separated. -/
theorem isSeparatedFamily_endedGrid (i : Fin 3) : IsSeparatedFamily (endedGrid i) := by
  intro a b hab s
  fin_cases a <;> fin_cases b <;> first
    | exact absurd hab (by decide)
    | (fin_cases i <;> simp [endedGrid])

/-- The height intervals of the grid have the rest profile. -/
theorem isRestLevel_endedGrid : IsRestLevel (endedGrid 2) restLevel :=
  isRestLevel_restLevel fun j => by fin_cases j <;> simp [endedGrid]

/-- The point of the interval of parameters at the value `u`. -/
def intervalPoint (u : ℝ) : ExtSimplex 1 :=
  ⟨![1 - u, u], by simp [Fin.sum_univ_two]⟩

/-- A point of the interval of parameters is that of its second coordinate. -/
theorem intervalPoint_apply_one (s : ExtSimplex 1) : intervalPoint (s.1 1) = s := by
  refine Subtype.ext (funext fun i => ?_)
  have h := s.2
  rw [Fin.sum_univ_two] at h
  fin_cases i
  · show 1 - s.1 1 = s.1 0
    linarith
  · rfl

/-- The standard path: the height is the time and the point is the parameter. -/
def boxChart : PathChart 1 where
  level q := q.2
  speed _ := 1
  point q := intervalPoint q.1
  left j _ := ![0, -1] j
  width j _ := ![1, 2] j

/-- A point of the box over a parameter as a point of the boxes. -/
def boxPoint (y : EuclideanThree × ℝ) : Total 0 3 1 :=
  (0, y.1.ofLp, intervalPoint y.2)

/-- A point of the boxes as a point of the box over a parameter. -/
def totalBox (x : Total 0 3 1) : EuclideanThree × ℝ :=
  (WithLp.toLp 2 x.2.1, x.2.2.1 1)

/-- The two maps are inverse. -/
theorem boxPoint_totalBox (x : Total 0 3 1) : boxPoint (totalBox x) = x :=
  Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (intervalPoint_apply_one _))

/-- The two maps are inverse. -/
theorem totalBox_boxPoint (y : EuclideanThree × ℝ) : totalBox (boxPoint y) = y :=
  rfl

/-- Reading points along the standard path. -/
theorem boxTotal_boxChart (y : EuclideanThree × ℝ) : boxTotal boxChart y = boxPoint y := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  show boxCoord boxChart i y = y.1 i
  fin_cases i <;> simp [boxCoord, boxChart, paramHeight_apply]
  ring

/-- The factors of the standard path are one. -/
theorem pathFactor_boxChart (y : EuclideanThree × ℝ) (i : Fin 3) :
    pathFactor boxChart y i = 1 := by
  fin_cases i <;> simp [pathFactor, boxChart]

/-- Rows along the standard path are the rows. -/
theorem chartRow_boxChart (r : Total 0 3 1 → Fin 2 → Fin 3 → ℝ) (y : EuclideanThree × ℝ) :
    chartRow boxChart r y = r (boxPoint y) := by
  funext j i
  simp [chartRow, pathFactor_boxChart, boxTotal_boxChart]

/-- The standard path reads simplices with the standard intervals. -/
theorem isPathChart_boxChart : IsPathChart (constGrid endedGrid 1) boxChart where
  smooth := contDiff_snd
  smooth_point := contDiff_pi.2 fun i => by
    fin_cases i
    · exact contDiff_const.sub contDiff_fst
    · exact contDiff_fst
  smooth_left _ := contDiff_const
  smooth_width _ := contDiff_const
  continuous_speed := continuous_const
  width_pos j _ := by fin_cases j <;> simp [boxChart]
  contains u t _ j := by
    rw [constGrid_b, constGrid_a]
    fin_cases j <;> simp [boxChart, endedGrid]
    norm_num
  climb_or_wait u t _ := by
    refine .inl ⟨one_pos, ?_, ?_, fun j => ⟨?_, ?_⟩⟩
    · show fderiv ℝ Prod.snd (u, t) (0, 1) = 1
      rw [fderiv_snd]
      rfl
    · have h : ∀ i, HasFDerivAt (fun q : ℝ × ℝ => (intervalPoint q.1).1 i)
          (![-ContinuousLinearMap.fst ℝ ℝ ℝ, ContinuousLinearMap.fst ℝ ℝ ℝ] i) (u, t) := by
        intro i
        fin_cases i
        · exact hasFDerivAt_fst.const_sub 1
        · exact hasFDerivAt_fst
      show fderiv ℝ (fun q : ℝ × ℝ => (intervalPoint q.1).1) (u, t) (0, 1) = 0
      rw [(hasFDerivAt_pi.2 h).fderiv]
      funext i
      fin_cases i <;> simp
    all_goals simp [boxChart]
  between u t ht := by
    rw [constGrid_a, constGrid_b]
    simpa [boxChart, endedGrid] using ht
  waits u t ht ht' := by
    rcases not_and_or.1 ht' with h | h
    · refine ⟨0, ?_⟩
      rw [constGrid_a, constGrid_b]
      simpa [boxChart, endedGrid] using And.intro ht.1.le (not_lt.1 h)
    · refine ⟨1, ?_⟩
      rw [constGrid_a, constGrid_b]
      simpa [boxChart, endedGrid] using And.intro (not_lt.1 h) ht.2.le

/-- The boxes of the standard intervals. -/
theorem mem_boxFamily_endedGrid {q : (Fin 3 → ℝ) × ExtSimplex 1} :
    q ∈ boxFamily (constGrid endedGrid 1) ↔
      q.1 0 ∈ Ioo (-1 : ℝ) 2 ∧ q.1 1 ∈ Ioo (-2 : ℝ) 2 ∧ q.1 2 ∈ Ioo (-1 : ℝ) 2 := by
  rw [mem_boxFamily_constGrid, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp [endedGrid]

/-- A family with the standard intervals read along the standard path. -/
theorem chartFamily_boxChart (σ : PBordSimplex 0 1 3 (fun _ => 1) 1)
    (hI : σ.I = constGrid endedGrid 1) : chartFamily boxChart σ.M = boxPoint ⁻¹' σ.M := by
  ext y
  simp only [chartFamily, boxTotal_boxChart, mem_ofPred_eq, mem_preimage, and_iff_left_iff_imp]
  intro h
  have hb := σ.subset_box _ h
  rw [hI] at hb
  exact (mem_boxFamily_endedGrid.1 hb).2.2

/-- The linear part of the inclusion of the box over parameters into the ambient space. -/
def boxLinear : EuclideanThree × ℝ →L[ℝ] Ambient 0 3 1 :=
  (0 : EuclideanThree × ℝ →L[ℝ] Fin 0 → ℝ).prod
    (((EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ EuclideanThree ℝ)).prod
      (ContinuousLinearMap.pi ![-ContinuousLinearMap.snd ℝ EuclideanThree ℝ,
        ContinuousLinearMap.snd ℝ EuclideanThree ℝ]))

/-- The linear part is injective. -/
theorem boxLinear_injective : Injective boxLinear := fun _ _ h =>
  Prod.ext (PiLp.ext fun i => congrFun (congrArg (fun z : Ambient 0 3 1 => z.2.1) h) i)
    (congrFun (congrArg (fun z : Ambient 0 3 1 => z.2.2) h) 1)

/-- The inclusion of the box over parameters is affine with that linear part. -/
theorem hasFDerivAt_boxPoint (y : EuclideanThree × ℝ) :
    HasFDerivAt (fun z => (boxPoint z).toAmbient) boxLinear y := by
  have e : (fun z => (boxPoint z).toAmbient) = fun z => boxLinear z +
      ((0, 0, ![1, 0]) : Ambient 0 3 1) := by
    funext z
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ ?_)
    · simp [boxLinear, boxPoint, Total.toAmbient]
      rfl
    · funext i
      fin_cases i <;> simp [boxLinear, boxPoint, Total.toAmbient, intervalPoint,
        Matrix.vecHead, Matrix.vecTail]
      ring
  rw [e]
  exact boxLinear.hasFDerivAt.add_const _

/-- The inclusion of the box over parameters is smooth. -/
theorem contDiff_boxPoint : ContDiff ℝ ∞ fun z => (boxPoint z).toAmbient :=
  contDiff_const.prodMk (((EuclideanSpace.equiv (Fin 3) ℝ).contDiff.comp contDiff_fst).prodMk
    (contDiff_pi.2 fun i => by
      fin_cases i
      · exact contDiff_const.sub contDiff_snd
      · exact contDiff_snd))

/-- The inclusion of the box over parameters is continuous. -/
theorem continuous_boxPoint : Continuous boxPoint := by
  refine continuous_const.prodMk (((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp
    continuous_fst).prodMk (Continuous.subtype_mk (continuous_pi fun i => ?_) _))
  fin_cases i
  · exact continuous_const.sub continuous_snd
  · exact continuous_snd

/-- The coordinates of a point of the boxes are continuous. -/
theorem continuous_totalBox : Continuous totalBox :=
  ((PiLp.continuous_toLp 2 _).comp (continuous_fst.comp continuous_snd)).prodMk
    ((continuous_apply 1).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

/-- The linear map with the given rows. -/
def rowsMap (r : Fin 2 → Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Matrix.of r))

/-- The values of the linear map are the products with the rows. -/
theorem rowsMap_apply (r : Fin 2 → Fin 3 → ℝ) (w : Fin 3 → ℝ) (j : Fin 2) :
    rowsMap r w j = r j ⬝ᵥ w :=
  rfl

/-- The linear map depends continuously on the rows. -/
theorem continuous_rowsMap : Continuous rowsMap :=
  continuous_clm_apply.2 fun w => continuous_pi fun j => by
    simp only [rowsMap_apply, dotProduct]
    exact continuous_finsetSum _ fun i _ => by fun_prop

namespace IsRawFamily

variable {M : Set (EuclideanThree × ℝ)} {v ν : EuclideanThree × ℝ → EuclideanThree}
  (hM : IsRawFamily M v ν)
include hM

/-- The direction and the normal vector are independent. -/
theorem cross_fields_ne {y : EuclideanThree × ℝ} (hy : y ∈ M) :
    (v y).ofLp ⨯₃ (ν y).ofLp ≠ 0 :=
  cross_ne_zero_of_forall_ne (fun h => (hM.tangent.2 y hy).1 (PiLp.ext (congrFun h)))
    fun t h => hM.normal y hy t (PiLp.ext fun i => by simpa using congrFun h i)

/-- The tangent vectors along the box are the multiples of the tangent field. -/
theorem exists_smul_of_isTangent {y : EuclideanThree × ℝ} (hy : y ∈ M) {z : EuclideanThree}
    (hz : IsTangent M y (z, 0)) : ∃ t : ℝ, t • v y = z := by
  obtain ⟨k, F, hk, hF, hF', hd⟩ := hM.family.exists_slice_localEquation (x := y.1) (s := y.2) hy
  rw [finrank_prod, finrank_self] at hk
  have hdim : finrank ℝ (LinearMap.ker (fderiv ℝ (fun u => F (u, y.2)) y.1).toLinearMap) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker
      (fderiv ℝ (fun u => F (u, y.2)) y.1).toLinearMap
    rw [LinearMap.range_eq_top.2 hF'.2.1, finrank_top, finrank_fin_fun] at h1
    omega
  obtain ⟨t, ht⟩ := exists_smul_eq_of_finrank_eq_one hdim
    (x := (⟨v y, (hd _).trans ((hM.tangent.2 y hy).2 k F hF)⟩ :
      LinearMap.ker (fderiv ℝ (fun u => F (u, y.2)) y.1).toLinearMap))
    (fun h => (hM.tangent.2 y hy).1 (congrArg Subtype.val h))
    ⟨z, (hd _).trans (hz k F hF)⟩
  exact ⟨t, congrArg Subtype.val ht⟩

omit hM in
/-- The family in the boxes submerses as the family does. -/
theorem isSubmersiveOnAt_boxes {G G' : Type*} [AddCommGroup G] [Module ℝ G] [AddCommGroup G']
    [Module ℝ G'] {p : EuclideanThree × ℝ →ₗ[ℝ] G'} {y : EuclideanThree × ℝ}
    (h : IsSubmersiveOnAt 2 M p ⊤ y) {p' : Ambient 0 3 1 →ₗ[ℝ] G} {T : Submodule ℝ G}
    (q : G' →ₗ[ℝ] G) (hq : ∀ e, p' (boxLinear e) = q (p e)) (hT : ∀ w ∈ T, ∃ w', q w' = w)
    (hT' : ∀ w', q w' ∈ T) :
    IsSubmersiveOnAt 2 (Total.toAmbient '' (totalBox ⁻¹' M)) p' T (boxPoint y).toAmbient := by
  refine (h.mono q (fun w hw => (hT w hw).imp fun w' e => ⟨trivial, e⟩)
    fun w _ => hT' w).image contDiff_boxPoint ?_ ?_ ?_ fun e => ?_
  · rw [(hasFDerivAt_boxPoint y).fderiv]
    exact boxLinear_injective
  · exact .of_forall fun z hz => mem_image_of_mem _ hz
  · intro W hW
    have hc : Continuous fun e : Ambient 0 3 1 =>
        ((WithLp.toLp 2 e.2.1, e.2.2 1) : EuclideanThree × ℝ) :=
      ((PiLp.continuous_toLp 2 _).comp (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_apply 1).comp (continuous_snd.comp continuous_snd))
    filter_upwards [hc.continuousAt.preimage_mem_nhds (x := (boxPoint y).toAmbient) hW] with e he
    rintro ⟨x, hx, rfl⟩
    exact ⟨totalBox x, ⟨hx, he⟩, congrArg Total.toAmbient (boxPoint_totalBox x)⟩
  · rw [(hasFDerivAt_boxPoint y).fderiv, hq]
    rfl

/-- The heights and horizontal coordinates of the family. -/
theorem coordinates {y : EuclideanThree × ℝ} (hy : y ∈ M) :
    y.1 0 ∈ Ioo (0 : ℝ) 1 ∧ y.1 1 ∈ Ioo (-1 : ℝ) 1 ∧ y.1 2 ∈ Ioo (-1 : ℝ) 2 :=
  ⟨(hM.inside y hy).1, (hM.inside y hy).2, hM.family.mem_range y hy⟩

/-- Over a compact part of the boxes the family is compact. -/
theorem isCompact_totalBox {K : Set ((Fin 3 → ℝ) × ExtSimplex 1)}
    (hK : K ⊆ boxFamily (constGrid endedGrid 1)) (hKc : IsCompact K) :
    IsCompact (totalBox ⁻¹' M ∩ Prod.snd ⁻¹' K) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have hh : Continuous fun q : (Fin 3 → ℝ) × ExtSimplex 1 => q.1 2 :=
    (continuous_apply 2).comp continuous_fst
  have hu : Continuous fun q : (Fin 3 → ℝ) × ExtSimplex 1 => q.2.1 1 :=
    (continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd)
  obtain ⟨q₁, hq₁, h₁⟩ := hKc.exists_isMinOn hne hh.continuousOn
  obtain ⟨q₂, hq₂, h₂⟩ := hKc.exists_isMaxOn hne hh.continuousOn
  obtain ⟨q₃, -, h₃⟩ := hKc.exists_isMinOn hne hu.continuousOn
  obtain ⟨q₄, -, h₄⟩ := hKc.exists_isMaxOn hne hu.continuousOn
  have hc := (hM.family.proper (q₁.1 2) (q₂.1 2) (q₃.2.1 1) (q₄.2.1 1)
    (mem_boxFamily_endedGrid.1 (hK hq₁)).2.2.1
    (mem_boxFamily_endedGrid.1 (hK hq₂)).2.2.2).image continuous_boxPoint
  have e : totalBox ⁻¹' M ∩ Prod.snd ⁻¹' K =
      boxPoint '' (M ∩ (height ⁻¹' Icc (q₁.1 2) (q₂.1 2)) ×ˢ Icc (q₃.2.1 1) (q₄.2.1 1)) ∩
        Prod.snd ⁻¹' K := by
    ext x
    refine ⟨fun ⟨hx, hxK⟩ => ⟨⟨totalBox x, ⟨hx, ⟨isMinOn_iff.1 h₁ _ hxK,
      isMaxOn_iff.1 h₂ _ hxK⟩, isMinOn_iff.1 h₃ _ hxK, isMaxOn_iff.1 h₄ _ hxK⟩,
      boxPoint_totalBox x⟩, hxK⟩, ?_⟩
    rintro ⟨⟨z, hz, rfl⟩, hxK⟩
    exact ⟨hz.1, hxK⟩
  rw [e]
  exact hc.inter_right (hKc.isClosed.preimage continuous_snd)

/-- The curves of a family as an edge of embedded bordisms. -/
def toBordism : PBordSimplex 0 1 3 (fun _ => 1) 1 where
  I := constGrid endedGrid 1
  M := totalBox ⁻¹' M
  subset_box x hx := by
    obtain ⟨h0, h1, h2⟩ := hM.coordinates hx
    exact mem_boxFamily_endedGrid.2 ⟨⟨by linarith [show 0 < x.2.1 0 from h0.1],
        by linarith [show x.2.1 0 < 1 from h0.2]⟩,
      ⟨by linarith [show -1 < x.2.1 1 from h1.1], by linarith [show x.2.1 1 < 1 from h1.2]⟩, h2⟩
  isBounded :=
    (Set.subsingleton_of_subsingleton (s := Prod.fst '' (totalBox ⁻¹' M))).finite.isBounded
  isClosed x hx hxI := by
    obtain ⟨O, hO, hOI⟩ := exists_isOpen_ambient_box 0 (constGrid endedGrid 1)
    obtain ⟨C, hC, hxC, hCO⟩ := exists_compact_subset hO ((hOI x).2 hxI)
    set K : Set ((Fin 3 → ℝ) × ExtSimplex 1) :=
      (fun q : (Fin 3 → ℝ) × ExtSimplex 1 => ((0, q.1, q.2.1) : Ambient 0 3 1)) ⁻¹' C
    have hKc : IsCompact K := (isClosedEmbedding_boxAmbient 1).isCompact_preimage hC
    have hKI : K ⊆ boxFamily (constGrid endedGrid 1) := fun q hq => (hOI (0, q)).1 (hCO hq)
    refine ((hM.isCompact_totalBox hKI hKc).isClosed.closure_subset ?_).1
    have hV : IsOpen (Total.toAmbient ⁻¹' interior C : Set (Total 0 3 1)) :=
      isOpen_interior.preimage Total.continuous_toAmbient
    refine closure_mono ?_ (hV.inter_closure ⟨hxC, hx⟩)
    rintro z ⟨hzV, hz⟩
    refine ⟨hz, ?_⟩
    show ((0, z.2.1, z.2.2.1) : Ambient 0 3 1) ∈ C
    rw [show ((0, z.2.1, z.2.2.1) : Ambient 0 3 1) = z.toAmbient from
      Prod.ext (Subsingleton.elim _ _) rfl]
    exact interior_subset (X := Ambient 0 3 1) hzV
  proper _ hK hKc := hM.isCompact_totalBox hK hKc
  submersion x hx := by
    rw [← boxPoint_totalBox x]
    refine isSubmersiveOnAt_boxes (hM.family.submersion _ hx)
      (LinearMap.pi ![-LinearMap.id, LinearMap.id]) (fun e => ?_) (fun w hw => ⟨w 1, ?_⟩)
      fun u => ?_
    · funext i
      fin_cases i <;> simp [simplexProj, boxLinear]
    · rw [mem_simplexDirection, Fin.sum_univ_two] at hw
      funext i
      fin_cases i
      · show -w 1 = w 0
        linarith
      · rfl
    · rw [mem_simplexDirection, Fin.sum_univ_two]
      simp
  cut_submersive i j x hx h1 h2 := by
    obtain ⟨g0, g1, -⟩ := hM.coordinates hx
    rw [constGrid_a] at h1
    rw [constGrid_b] at h2
    obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
    · change x.2.1 0 ∈ _ at g0
      exfalso
      fin_cases j <;> simp [endedGrid] at h1 h2 <;> linarith [g0.1, g0.2]
    · change x.2.1 1 ∈ _ at g1
      exfalso
      fin_cases j <;> simp [endedGrid] at h1 h2 <;> linarith [g1.1, g1.2]
    have hreg : height (totalBox x).1 ∉ Ioo (0 : ℝ) 1 := by
      show x.2.1 2 ∉ _
      rintro ⟨a, b⟩
      fin_cases j <;> simp [endedGrid] at h1 h2 <;> linarith
    rw [← boxPoint_totalBox x]
    refine isSubmersiveOnAt_boxes (hM.family.regular _ hx hreg)
      ((LinearMap.pi fun _ => LinearMap.fst ℝ ℝ ℝ).prod
        (LinearMap.pi ![-LinearMap.snd ℝ ℝ ℝ, LinearMap.snd ℝ ℝ ℝ])) (fun e => ?_)
      (fun w hw => ⟨(w.1 ⟨2, le_rfl⟩, w.2 1), ?_⟩) fun u => ⟨trivial, ?_⟩
    · refine Prod.ext (funext fun ⟨a, ha⟩ => ?_) (funext fun a => ?_)
      · obtain rfl : a = 2 := le_antisymm (Fin.le_last a) ha
        rfl
      · fin_cases a <;> simp [cutProj, boxLinear, levelProj]
    · obtain ⟨-, hw⟩ := hw
      rw [SetLike.mem_coe, mem_simplexDirection, Fin.sum_univ_two] at hw
      refine Prod.ext (funext fun ⟨a, ha⟩ => ?_) (funext fun a => ?_)
      · obtain rfl : a = 2 := le_antisymm (Fin.le_last a) ha
        rfl
      · fin_cases a
        · show -w.2 1 = w.2 0
          linarith
        · rfl
    · rw [SetLike.mem_coe, mem_simplexDirection, Fin.sum_univ_two]
      simp

/-- The tangent vectors of the edge along the boxes are those of the family. -/
theorem mem_tangentSpace_boxes {y : EuclideanThree × ℝ} (hy : y ∈ M) (w : Fin 3 → ℝ) :
    ((0, w, 0) : Ambient 0 3 1) ∈
        tangentSpace (Total.toAmbient '' (totalBox ⁻¹' M)) (boxPoint y).toAmbient ↔
      ∃ t : ℝ, t • (v y).ofLp = w := by
  obtain ⟨-, c, F, -, hF, -⟩ := hM.family.submersion y hy
  have h2 : ∀ W ∈ 𝓝 y, ∀ᶠ e in 𝓝 (boxPoint y).toAmbient,
      e ∈ Total.toAmbient '' (totalBox ⁻¹' M) →
        e ∈ (fun z => (boxPoint z).toAmbient) '' (M ∩ W) := by
    intro W hW
    have hc : Continuous fun e : Ambient 0 3 1 =>
        ((WithLp.toLp 2 e.2.1, e.2.2 1) : EuclideanThree × ℝ) :=
      ((PiLp.continuous_toLp 2 _).comp (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_apply 1).comp (continuous_snd.comp continuous_snd))
    filter_upwards [hc.continuousAt.preimage_mem_nhds (x := (boxPoint y).toAmbient) hW] with e he
    rintro ⟨x, hx, rfl⟩
    exact ⟨totalBox x, ⟨hx, he⟩, congrArg Total.toAmbient (boxPoint_totalBox x)⟩
  rw [tangentSpace_image hF hy contDiff_boxPoint
    (by rw [(hasFDerivAt_boxPoint y).fderiv]; exact boxLinear_injective)
    (.of_forall fun z hz => mem_image_of_mem _ hz) h2, (hasFDerivAt_boxPoint y).fderiv,
    Submodule.mem_map]
  constructor
  · rintro ⟨e, he, hew⟩
    have he2 : e.2 = 0 := congrFun (congrArg (fun z : Ambient 0 3 1 => z.2.2) hew) 1
    obtain ⟨t, ht⟩ := hM.exists_smul_of_isTangent hy (z := e.1) (fun c G hG => by
      rw [show ((e.1, 0) : EuclideanThree × ℝ) = e from Prod.ext rfl he2.symm]
      exact mem_tangentSpace_iff.1 he c G hG)
    refine ⟨t, ?_⟩
    rw [← show e.1.ofLp = w from congrArg (fun z : Ambient 0 3 1 => z.2.1) hew, ← ht]
    rfl
  · rintro ⟨t, rfl⟩
    refine ⟨(t • v y, 0), mem_tangentSpace_iff.2 fun c G hG => ?_, ?_⟩
    · rw [show ((t • v y, 0) : EuclideanThree × ℝ) = t • (v y, 0) by simp, map_smul,
        (hM.tangent.2 y hy).2 c G hG, smul_zero]
    · refine Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (funext fun i => ?_))
      fin_cases i <;> simp [boxLinear]

/-- The trivialisation of the edge of a family. -/
def normalMap (_ : IsRawFamily M v ν) (x : Total 0 3 1) : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  rowsMap (canonicalRows (v (totalBox x)).ofLp (ν (totalBox x)).ofLp)

/-- **The edge of a family in the box**, trivialised by the canonical rows of the two fields. -/
def toSimplex : OrientedTangSimplex (fun _ => 1) 1 where
  toPBordSimplex := hM.toBordism
  normal := (totalBox ⁻¹' M).indicator hM.normalMap
  normal_eq_zero _ hx := indicator_of_notMem hx _
  continuousOn_normal := by
    have hf : ∀ {f : EuclideanThree × ℝ → EuclideanThree}, ContinuousOn f M →
        ContinuousOn (fun x => (f (totalBox x)).ofLp) (totalBox ⁻¹' M) := fun hf =>
      (EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp_continuousOn
        (hf.comp continuous_totalBox.continuousOn fun _ h => h)
    exact (continuous_rowsMap.comp_continuousOn (continuousOn_canonicalRows (hf hM.tangent.1)
      (hf hM.continuous) fun x hx => hM.cross_fields_ne hx)).congr
        fun x hx => indicator_of_mem hx _
  surjective_normal x hx z := by
    rw [indicator_of_mem (show x ∈ totalBox ⁻¹' M from hx)]
    have h := hM.cross_fields_ne (y := totalBox x) hx
    obtain ⟨g0, g1⟩ := canonicalRows_dot_normal h
    set r := canonicalRows (v (totalBox x)).ofLp (ν (totalBox x)).ofLp
    obtain ⟨hr0, hr1⟩ : r 0 ⬝ᵥ r 0 = 1 ∧ r 0 ⬝ᵥ r 1 = 0 := isCanonicalRows_canonicalRows h
    refine ⟨z 0 • r 0 - z 1 • (ν (totalBox x)).ofLp, funext fun j => ?_⟩
    rw [normalMap, rowsMap_apply, dotProduct_sub, dotProduct_smul, dotProduct_smul]
    fin_cases j
    · show z 0 * (r 0 ⬝ᵥ r 0) - z 1 * (r 0 ⬝ᵥ _) = z 0
      rw [hr0, g0]
      ring
    · show z 0 * (r 1 ⬝ᵥ r 0) - z 1 * (r 1 ⬝ᵥ _) = z 1
      rw [dotProduct_comm (r 1) (r 0), hr1, g1]
      ring
  normal_eq_zero_iff x hx w := by
    rw [indicator_of_mem (show x ∈ totalBox ⁻¹' M from hx)]
    have h := hM.cross_fields_ne (y := totalBox x) hx
    have e := hM.mem_tangentSpace_boxes (y := totalBox x) hx w
    rw [boxPoint_totalBox] at e
    refine Iff.trans ⟨fun h0 => ?_, ?_⟩ e.symm
    · obtain ⟨t, ht, hc⟩ := canonicalRows_cross h
      obtain ⟨s, hs⟩ := exists_smul_cross_eq
        (show canonicalRows (v (totalBox x)).ofLp (ν (totalBox x)).ofLp 0 ⨯₃
          canonicalRows (v (totalBox x)).ofLp (ν (totalBox x)).ofLp 1 ≠ 0 by
          rw [hc]
          exact smul_ne_zero ht.ne' fun h' => h (by rw [h', map_zero, LinearMap.zero_apply]))
        ((rowsMap_apply _ w 0).symm.trans (congrFun h0 0))
        ((rowsMap_apply _ w 1).symm.trans (congrFun h0 1))
      exact ⟨s * t, by rw [← hs, hc, smul_smul]⟩
    · rintro ⟨t, rfl⟩
      funext j
      rw [normalMap, rowsMap_apply, dotProduct_smul, canonicalRows_dot_direction, smul_zero]
      rfl

/-- The intervals of the edge. -/
theorem toSimplex_I : hM.toSimplex.I = constGrid endedGrid 1 :=
  rfl

/-- The points of the edge. -/
theorem mem_toSimplex {x : Total 0 3 1} : x ∈ hM.toSimplex.M ↔ totalBox x ∈ M :=
  Iff.rfl

/-- The rows of the edge are the canonical rows of the fields. -/
theorem tangleRows_toSimplex {x : Total 0 3 1} (hx : totalBox x ∈ M) :
    tangleRows hM.toSimplex x = canonicalRows (v (totalBox x)).ofLp (ν (totalBox x)).ofLp := by
  funext j i
  rw [tangleRows, show hM.toSimplex.normal x = hM.normalMap x from
    indicator_of_mem (show x ∈ totalBox ⁻¹' M from hx) _, normalMap, rowsMap_apply,
    dotProduct_single, mul_one]

/-- Reading the edge along the standard path gives the family. -/
theorem chartFamily_toSimplex : chartFamily boxChart hM.toSimplex.M = M :=
  (chartFamily_boxChart hM.toBordism rfl).trans rfl

/-- **Reading the edge gives the fields back**, the tangents up to positive factors and the
normal vectors up to tangents. -/
theorem readFields_toSimplex {y : EuclideanThree × ℝ} (hy : y ∈ M) :
    (∃ c : ℝ, 0 < c ∧ readTangent hM.toSimplex boxChart y = c • v y) ∧
      ∃ s : ℝ, readFraming hM.toSimplex boxChart y = ν y + s • v y := by
  have hg := isPathChart_boxChart
  have hr := isNormalRows_tangleRows hM.toSimplex
  have hy' : y ∈ chartFamily boxChart hM.toSimplex.M := hM.chartFamily_toSimplex.symm ▸ hy
  have hrow : chartRow boxChart (tangleRows hM.toSimplex) y =
      canonicalRows (v y).ofLp (ν y).ofLp := by
    rw [chartRow_boxChart, hM.tangleRows_toSimplex (x := boxPoint y) hy]
    rfl
  have h := hM.cross_fields_ne hy
  obtain ⟨t, ht, hc⟩ := canonicalRows_cross h
  obtain ⟨g0, g1⟩ := canonicalRows_dot_normal h
  constructor
  · have hv : (0 : ℝ) < (v y).ofLp ⬝ᵥ (v y).ofLp :=
      dotProduct_self_pos fun h' => h (by rw [h', map_zero, LinearMap.zero_apply])
    refine ⟨(t * ((v y).ofLp ⬝ᵥ (v y).ofLp))⁻¹, inv_pos.2 (mul_pos ht hv), ?_⟩
    refine ((hg.isCurveFamily rfl).eq_unitTangent (hr.orientsFibres hg rfl) hy' ?_ ?_).symm
    · intro c G hG
      rw [show (((t * ((v y).ofLp ⬝ᵥ (v y).ofLp))⁻¹ • v y, 0) : EuclideanThree × ℝ) =
        (t * ((v y).ofLp ⬝ᵥ (v y).ofLp))⁻¹ • (v y, 0) by simp, map_smul]
      rw [hM.chartFamily_toSimplex] at hG
      rw [(hM.tangent.2 y hy).2 c G hG, smul_zero]
    · rw [map_smul, rowCovector, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        hrow, hc, star_trivial, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        inv_mul_cancel₀ (mul_pos ht hv).ne']
  · obtain ⟨d0, d1, -⟩ := hr.dot_rowFraming hg rfl hy'
    rw [hrow] at d0 d1
    obtain ⟨s, hs⟩ := exists_smul_cross_eq
      (show canonicalRows (v y).ofLp (ν y).ofLp 0 ⨯₃ canonicalRows (v y).ofLp (ν y).ofLp 1 ≠ 0 by
        rw [hc]
        exact smul_ne_zero ht.ne' fun h' => h (by rw [h', map_zero, LinearMap.zero_apply]))
      (w := (readFraming hM.toSimplex boxChart y).ofLp - (ν y).ofLp)
      (by rw [dotProduct_sub, d0, g0, sub_self]) (by rw [dotProduct_sub, d1, g1, sub_self])
    refine ⟨s * t, PiLp.ext fun i => ?_⟩
    have := congrFun hs i
    rw [hc] at this
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith

end IsRawFamily

end HigherFusion.Ribbon

end
