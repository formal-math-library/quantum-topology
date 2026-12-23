/-
The standard cobordism of an excision has a metric and an almost complex structure.
-/
import Canon.Lemmas.FurtherProofs.Excision.StandardFrame.Charts
import Canon.Lemmas.StatementNotions.ConicalBifold

/-!
# The metric and the almost complex structure of the standard cobordism

Over metrics and unit fields of the two sides of an excision that fit, the standard cobordism has a
metric with two cylindrical ends and an almost complex structure that is that of the fields on the
ends, is continued along the lines on the first piece and is a product near the core of the neck.

## Main results

* `FarTopology.Excision.TorusExcision.StandardCobordism.exists_frame`.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb InstantonWeb.CylinderModel GaugeAnalysis GaugeAnalysis.ProductField
open InstantonWeb.FlatModel (coord_ext)
open GaugeAnalysis.WebProductCylinder (joinTime_spaceProj spaceProj_joinTime)

noncomputable section

namespace FarTopology.Excision

variable {X X' : TwistedLink} {D : TorusExcision X X'} (S : D.StandardCobordism)
  {p : PositiveAtlas X.orientation X.link} {p' : PositiveAtlas X'.orientation X'.link}
  {g : BifoldMetric p.atlas} {g' : BifoldMetric p'.atlas} (ξ : OrbifoldField g)
  (ξ' : OrbifoldField g')
  (hp : ∀ i, Convex (E := EuclideanSpace ℝ (Fin 3)) ℝ (p.atlas.domain i))
  (hp' : ∀ i, Convex (E := EuclideanSpace ℝ (Fin 3)) ℝ (p'.atlas.domain i))
  (hm : D.IsMatched ξ ξ')

/-- The structure of a field sends time to the field. -/
theorem field_timed {Y W : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    {K : Set Y} {A : BifoldAtlas 3 (𝓡 3) Y K} {γ : BifoldMetric A} (η : OrbifoldField γ)
    (i : A.Index) (E : ℝ × Y → W) (t : ℝ) (x : Coord 3) :
    ((SpaceChart.ofField η i).timed E).field (joinTime t x) 0 0 = 0 ∧
      ∀ k : Fin 3, ((SpaceChart.ofField η i).timed E).field (joinTime t x) k.succ 0 =
        η.toFun i x k := by
  have h := ExcisionCylinderDatum.structureOf_time (γ.gram i x) fun k => η.toFun i x k
  simpa only [SpaceChart.timed, SpaceChart.ofField, spaceProj_joinTime] using h

/-- The bifold, its metric and its almost complex structure. -/
def standardFrame : CobordismFrame ξ ξ' S.left S.right S.surface where
  atlas := FramedPiece.atlas (framePiece ξ ξ' hp hp') (exists_framePiece ξ ξ' hp hp')
    (meets_framePiece ξ ξ' hp hp' hm)
  convex_domain i := (framePiece ξ ξ' hp hp' i).convex_domain
  isOriented := FramedPiece.isOriented _ _ _
  metric := FramedPiece.metric _ _ _
  leftEnd :=
    { index := fun i => .inl (.inl i)
      index_injective := fun _ _ h => Sum.inl_injective (Sum.inl_injective h)
      injOn := (isProductPart_left S).injOn.mono fun q hq =>
        Or.inl (show q.1 < 0 by linarith [show q.1 < -1 from hq.1])
      axes_index := fun _ => rfl
      domain_index := fun _ => rfl
      chart_index := fun i t _ x _ =>
        congrArg (fun y => S.left (t, p.atlas.chart i y)) (spaceProj_joinTime t x)
      gram_index := fun i t _ x _ =>
        congrArg (fun y => blockOne (g.gram i y)) (spaceProj_joinTime t x)
      isHalfLine := ⟨-1, Or.inl rfl⟩ }
  rightEnd :=
    { index := fun i => .inl (.inr i)
      index_injective := fun _ _ h => Sum.inr_injective (Sum.inl_injective h)
      injOn := (isProductPart_right S).injOn.mono fun q hq =>
        show 0 < q.1 by linarith [show 1 < q.1 from hq.1]
      axes_index := fun _ => rfl
      domain_index := fun _ => rfl
      chart_index := fun i t _ x _ =>
        congrArg (fun y => S.right (t, p'.atlas.chart i y)) (spaceProj_joinTime t x)
      gram_index := fun i t _ x _ =>
        congrArg (fun y => blockOne (g'.gram i y)) (spaceProj_joinTime t x)
      isHalfLine := ⟨1, Or.inr rfl⟩ }
  complexField := FramedPiece.complexField _ _ _
  hasField_left i t _ x _ := field_timed ξ i S.left t x
  hasField_right i t _ x _ := field_timed ξ' i S.right t x

/-- The differential of a chart of the early end over the first piece. -/
theorem mfderiv_left {j : p.atlas.Index} {x : Coord 3} (hx : x ∈ p.atlas.domain j) {t : ℝ}
    (hT : p.atlas.chart j x ∉ D.tori) (hK : p.atlas.chart j x ∉ X.link) :
    HasMFDerivAt 𝓘(ℝ, Coord 4) (𝓡 4) ((SpaceChart.ofField ξ j).timed S.left).chart (joinTime t x)
      ((mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) S.body (t, p.atlas.chart j x)).comp
        ((EuclideanSpace.proj (0 : Fin 4) : Coord 4 →L[ℝ] ℝ).prod
          ((mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (p.atlas.chart j) x).comp spaceProj))) := by
  have hA := (p.atlas.contMDiffAt_chart j x hx (isRegularPoint_of_notMem hx hK).2)
    |>.mdifferentiableAt (by simp)
  have hA' : ∀ y, y = x → HasMFDerivAt 𝓘(ℝ, Coord 3) (𝓡 3) (p.atlas.chart j) y
      (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (p.atlas.chart j) x : Coord 3 →L[ℝ] Coord 3) := by
    rintro y rfl
    exact hA.hasMFDerivAt
  have hb := (S.isLocalDiffeomorphOn_body ⟨(t, p.atlas.chart j x), ⟨trivial, hT⟩⟩)
    |>.mdifferentiableAt (by simp)
  have h1 := (EuclideanSpace.proj (0 : Fin 4) : Coord 4 →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt.prodMk
    ((hA' _ (spaceProj_joinTime t x)).comp (joinTime t x) spaceProj.hasFDerivAt.hasMFDerivAt)
  have h2 : ∀ q, q = (t, p.atlas.chart j x) → HasMFDerivAt (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3))
      (𝓡 4) S.body q (mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) S.body
        (t, p.atlas.chart j x) : (ℝ × Coord 3) →L[ℝ] Coord 4) := by
    rintro q rfl
    exact hb.hasMFDerivAt
  refine ((h2 _ (Prod.ext rfl (congrArg (p.atlas.chart j) (spaceProj_joinTime t x)))).comp
    (f := fun z : Coord 4 => (z 0, p.atlas.chart j (spaceProj z))) _ h1).congr_of_eventuallyEq ?_
  have hn : ∀ᶠ y in 𝓝 (spaceProj (joinTime t x)), p.atlas.chart j y ∉ D.tori := by
    rw [spaceProj_joinTime]
    exact ((p.atlas.continuousOn_chart j).continuousAt
      ((p.atlas.isOpen_domain j).mem_nhds hx)).eventually
        ((isClosed_tori D).isOpen_compl.mem_nhds hT)
  filter_upwards [spaceProj.continuous.continuousAt.eventually hn] with r hr
  exact left_of_off S _ hr

/-- The structure continues the field along the lines. -/
theorem isCarriedAlong_standardFrame :
    TorusExcision.StandardCobordism.IsProductField.IsCarriedAlong S.body D.tori
      (standardFrame S ξ ξ' hp hp' hm).complexField ξ := by
  intro i z hz j x hx t hT hK he v hv
  obtain ⟨a, ha, hd⟩ := isModelPiece_framePiece ξ ξ' hp hp' i
  have hL := mfderiv_left S ξ hx hT hK (t := t)
  have hM := meetsComplex_left hm (hd hz) (j := j) (w := joinTime t x)
    (by rwa [spaceProj_joinTime]) (by rwa [spaceProj_joinTime]) (by
      rw [spaceProj_joinTime, ← ha]
      exact he.trans (left_of_off S t hT).symm)
  rw [← ha] at hM
  obtain ⟨u, hu, hu'⟩ := hM.exists_mfderiv_eq hL.mdifferentiableAt v
  have hinj : Function.Injective (mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) S.body
      (t, p.atlas.chart j x)) :=
    ((S.isLocalDiffeomorphOn_body ⟨(t, p.atlas.chart j x),
      ⟨trivial, hT⟩⟩).mfderivToContinuousLinearEquiv (by simp)).injective
  have hreg := isRegularPoint_of_notMem hx hK
  have h1 := hinj (((DFunLike.congr_fun hL.mfderiv u).symm.trans hu.symm).trans hv)
  have h2 : u 0 = 1 := congrArg Prod.fst h1
  have h3 : spaceProj u = 0 :=
    (p.atlas.bijective_mfderiv j x hreg.1 hreg.2).1 ((congrArg Prod.snd h1).trans (map_zero _).symm)
  have hu0 : (fun μ => u μ) = Pi.single 0 1 := funext fun μ => by
    cases μ using Fin.cases with
    | zero => simpa using h2
    | succ k => simpa [spaceProj_apply] using congrArg (fun y : Coord 3 => y k) h3
  obtain ⟨h4, h5⟩ := field_timed ξ j S.left t x
  have h6 : (WithLp.toLp 2 ((modelChart S ξ ξ' (.inl (.inl j))).field (joinTime t x) *ᵥ
      fun μ => u μ) : Coord 4) = joinTime 0 (ξ.toFun j x) := by
    rw [hu0, Matrix.mulVec_single_one]
    refine coord_ext fun μ => ?_
    cases μ using Fin.cases
    exacts [h4, h5 _]
  rw [h6] at hu'
  refine ⟨1, one_pos, hu'.trans ((DFunLike.congr_fun hL.mfderiv _).trans
    (Eq.trans ?_ (one_smul ℝ _).symm))⟩
  exact congrArg (mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) S.body
    (t, p.atlas.chart j x)) (Prod.ext rfl (congrArg
      (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (p.atlas.chart j) x) (spaceProj_joinTime 0 (ξ.toFun j x))))

/-- The differential of the chart of the neck. -/
theorem mfderiv_neckChart {y : Coord 4} {q : (Circle × Circle) × ℂ} (e : neckParam y = q)
    (w : Coord 4) : mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (neckChart S).chart y w =
      mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) S.neck q
        ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (y 2) (w 2),
          mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (y 3) (w 3)), planePart w) := by
  subst e
  refine (DFunLike.congr_fun (mfderiv_comp y
    ((S.isLocalDiffeomorph_neck _).mdifferentiableAt (by simp))
    ((contMDiff_neckParam y).mdifferentiableAt (by simp))) w).trans ?_
  exact congrArg (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) S.neck (neckParam y))
    (mfderiv_neckParam y w)

/-- A structure that fits the chart of the neck is a product near its core. -/
theorem isNearCore_of_meetsComplex {ι : Type} {c : ι → FramedPiece S.surface}
    {hc : ∀ q, ∃ i, ∃ z ∈ (c i).domain, (c i).chart z = q}
    {hc' : ∀ i j, ∀ x ∈ (c i).domain, ∀ y ∈ (c j).domain, (c i).chart x = (c j).chart y →
      (c i).Meets (c j).toFramedChart x y}
    (h : ∀ i, ∀ z ∈ (c i).domain, ∀ y : Coord 4, |2 * y 0 * y 1| < 1 →
      (c i).chart z = (neckChart S).chart y → (c i).MeetsComplex (neckChart S) z y) :
    TorusExcision.StandardCobordism.IsProductField.IsNearCore S.neck
      (FramedPiece.complexField c hc hc') := by
  choose lift hlift using Circle.exp_surjective
  let dexp : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) := fun t r => mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t r
  refine ⟨1, one_pos, fun θ w => (dexp (lift θ.1) (-Function.invFun (dexp (lift θ.2)) w.2),
    dexp (lift θ.2) (Function.invFun (dexp (lift θ.1)) w.1)), fun _ c => Complex.I * c,
    fun _ _ hc => by simp [hc], fun i z hz θ u hu he v => ?_⟩
  have hi : ∀ t : ℝ, Function.Injective (dexp t) := fun t =>
    ((Manifold.isLocalDiffeomorph_circleExp (n := ∞) t).mfderivToContinuousLinearEquiv
      (by simp)).injective
  obtain ⟨a, b⟩ := θ
  set y : Coord 4 := WithLp.toLp 2 ![u.re, u.im, lift a, lift b]
  have hpu : planePart y = u := Complex.ext (by simp [y]) (by simp [y])
  have e : neckParam y = ((a, b), u) := Prod.ext (by simp [neckParam, y, hlift]) hpu
  have hM := h i z hz y (by rwa [← im_sq_planePart, hpu]) (he.trans (congrArg S.neck e).symm)
  obtain ⟨w, hw1, hw2⟩ := hM.exists_mfderiv_eq
    ((isLocalDiffeomorph_neckChart S y).mdifferentiableAt (by simp)) v
  have hinj := ((S.isLocalDiffeomorph_neck ((a, b), u)).mfderivToContinuousLinearEquiv
    (by simp)).injective
  have hJ : ∀ k, (WithLp.toLp 2 ((neckChart S).field y *ᵥ fun μ => w μ) : Coord 4) k =
      ![-w 1, w 0, -w 3, w 2] k := fun k => by
    fin_cases k <;>
      simp [neckChart, structureMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨hθ, hu'⟩ := Prod.ext_iff.1
      (hinj (((mfderiv_neckChart S e w).symm.trans hw1.symm).trans hc))
    obtain ⟨ha, hb⟩ := Prod.ext_iff.1 hθ
    have h0 : w 0 = 0 := by simpa using congrArg Complex.re hu'
    have h1 : w 1 = 0 := by simpa using congrArg Complex.im hu'
    have ea : Function.invFun (dexp (lift a)) c.1 = w 2 := by
      rw [← ha]; exact Function.leftInverse_invFun (hi _) _
    have eb : Function.invFun (dexp (lift b)) c.2 = w 3 := by
      rw [← hb]; exact Function.leftInverse_invFun (hi _) _
    refine hw2.trans ((mfderiv_neckChart S e _).trans
      (congrArg (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) S.neck ((a, b), u)) ?_))
    show _ = ((dexp (lift a) (-Function.invFun (dexp (lift b)) c.2),
      dexp (lift b) (Function.invFun (dexp (lift a)) c.1)), (0 : ℂ))
    rw [ea, eb]
    refine Prod.ext (Prod.ext (congrArg (dexp (lift a)) (hJ 2)) (congrArg (dexp (lift b)) (hJ 3)))
      (Complex.ext ((planePart_re _).trans ((hJ 0).trans ?_)) ((planePart_im _).trans
        ((hJ 1).trans ?_)))
    · simp [h1]
    · simp [h0]
  · obtain ⟨hθ, hu'⟩ := Prod.ext_iff.1
      (hinj (((mfderiv_neckChart S e w).symm.trans hw1.symm).trans hc))
    obtain ⟨ha, hb⟩ := Prod.ext_iff.1 hθ
    have h2 : w 2 = 0 := hi _ (ha.trans (map_zero _).symm)
    have h3 : w 3 = 0 := hi _ (hb.trans (map_zero _).symm)
    have h0 : w 0 = c.re := by simpa using congrArg Complex.re hu'
    have h1 : w 1 = c.im := by simpa using congrArg Complex.im hu'
    refine hw2.trans ((mfderiv_neckChart S e _).trans
      (congrArg (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) S.neck ((a, b), u)) ?_))
    have h3' : -w 3 = (0 : ℝ) := by rw [h3, neg_zero]
    refine Prod.ext (Prod.ext ((congrArg (dexp (lift a)) ((hJ 2).trans h3')).trans (map_zero _))
      ((congrArg (dexp (lift b)) ((hJ 3).trans h2)).trans (map_zero _)))
      (Complex.ext ((planePart_re _).trans ((hJ 0).trans ?_)) ((planePart_im _).trans
        ((hJ 1).trans ?_)))
    · simp [h1]
    · simp [h0]

/-- The structure is a product near the core of the neck. -/
theorem isNearCore_standardFrame :
    TorusExcision.StandardCobordism.IsProductField.IsNearCore S.neck
      (standardFrame S ξ ξ' hp hp' hm).complexField :=
  isNearCore_of_meetsComplex S fun i z hz y hy he => by
    obtain ⟨a, ha, hd⟩ := isModelPiece_framePiece ξ ξ' hp hp' i
    rw [ha] at he ⊢
    exact (meets_modelChart hm (hd hz) (b := .inr ()) hy he).complex

/-- The link misses the core of the neck. -/
theorem notMem_coreCollars_of_mem_link {y : X.Y} (hy : y ∈ X.link) : y ∉ coreCollars D := by
  intro hc
  obtain ⟨k, q, -, e⟩ := mem_iUnion.1 hc
  exact disjoint_left.1 (D.isCollarPair.1 k).2.2.2.1 ⟨q, e⟩ hy

/-- The axes through a point, with the direction of time added. -/
theorem filter_map_joinTime (s : Finset (Fin 3)) (t : ℝ) (x : Coord 3) :
    ({k ∈ ({k ∈ s | x k = 0} : Finset (Fin 3)).map (Fin.succEmb 3) | joinTime t x k = 0} :
      Finset (Fin 4)) = ({k ∈ s | x k = 0} : Finset (Fin 3)).map (Fin.succEmb 3) := by
  refine Finset.filter_eq_self.2 fun k hk => ?_
  obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hk
  exact (Finset.mem_filter.1 hl).2

/-- Over a bifold in normal coordinates the bifold is in normal coordinates. -/
theorem isConicalAt_standardFrame (h : ∀ y ∈ X.link, p.atlas.IsConicalAt y) :
    ∀ q ∈ S.surface, (standardFrame S ξ ξ' hp hp' hm).atlas.IsConicalAt q := by
  rintro _ ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩
  have hT := D.isCollarPair.notMem_coreTori_of_mem_link hy
  rw [← left_of_off S t hT]
  refine StatementNotions.ConicalBifold.isConicalAt_product (h y hy)
    ((isProductPart_left S).isLocalDiffeomorphAt _ (Or.inr hT)) fun i x hx hxy => ?_
  obtain ⟨c, hc, hd, ht, ha⟩ := exists_leftPiece ξ ξ' (S := S) hx
    (notMem_coreCollars_of_mem_link (hxy ▸ hy))
  exact ⟨.inr ⟨c, _, hc, hd⟩, (congrArg (Finset.filter _) ha).trans (filter_map_joinTime _ t x),
    ht t, Eventually.of_forall fun z => congrFun (congrArg FramedChart.chart hc) z⟩

variable {ξ ξ'}

include hp hp' hm in
/-- **The standard cobordism has a metric and an almost complex structure** over metrics and fields
that fit, in normal coordinates if the early end is. -/
theorem TorusExcision.StandardCobordism.exists_frame :
    ∃ F : CobordismFrame ξ ξ' S.left S.right S.surface,
      ((∀ y ∈ X.link, p.atlas.IsConicalAt y) → ∀ q ∈ S.surface, F.atlas.IsConicalAt q) ∧
      IsProductField.IsCarriedAlong S.body D.tori F.complexField ξ ∧
      IsProductField.IsNearCore S.neck F.complexField :=
  ⟨standardFrame S ξ ξ' hp hp' hm, isConicalAt_standardFrame S ξ ξ' hp hp' hm,
    isCarriedAlong_standardFrame S ξ ξ' hp hp' hm, isNearCore_standardFrame S ξ ξ' hp hp' hm⟩

end FarTopology.Excision
