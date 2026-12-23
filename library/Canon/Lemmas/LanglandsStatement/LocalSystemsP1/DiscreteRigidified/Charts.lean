import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.Gluing
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.Charts

/-!
# Points of finite type of the projective line in its two charts

The points of finite type over reduced algebras of the projective line that lie in a chart are
the points of the line, those in both charts are the points of the overlap, and every point has
restrictions to two comaximal principal opens that lie in the two charts.

## Main definitions

* `LanglandsStatement.ProjectiveLine.InChart`: the points in a chart.
* `LanglandsStatement.ProjectiveLine.chartFunctor`: points of the line as points in a chart.

## Main results

* `LanglandsStatement.ProjectiveLine.isEquivalence_chartFunctor`
* `LanglandsStatement.ProjectiveLine.exists_overlapPoint_eq`
* `LanglandsStatement.ProjectiveLine.exists_cover`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open LanglandsStatement.PointedPoints

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [Field k] {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}

/-- A point over a reduced algebra as a map of schemes. -/
abbrev pointHom (z : FinitePoints Ψ (projectiveLine k)) :
    (algSpec (CommRingCat.of k)).obj (op (Ψ.obj z.1.obj)) ⟶ projectiveLine k :=
  z.2

/-- The point over an algebra of finite type given by a map of schemes. -/
abbrev mkPoint (A : (finiteTypeProp (k := k)).FullSubcategory)
    (x : (algSpec (CommRingCat.of k)).obj (op (Ψ.obj A.obj)) ⟶ projectiveLine k) :
    FinitePoints Ψ (projectiveLine k) :=
  ⟨A, x⟩

/-- The points that lie in a chart. -/
def InChart (i : Fin 2) : ObjectProperty (FinitePoints Ψ (projectiveLine k)) := fun z ↦
  ∃ y : (algSpec (CommRingCat.of k)).obj (op (Ψ.obj z.1.obj)) ⟶ chartLine k,
    y ≫ chartIncl k i = pointHom z

/-- They are closed under maps. -/
theorem InChart.map {i : Fin 2} {z w : FinitePoints Ψ (projectiveLine k)} (m : z ⟶ w)
    (h : InChart i z) : InChart i w := by
  obtain ⟨y, hy⟩ := h
  exact ⟨(algSpec (CommRingCat.of k)).map (Ψ.map m.1.hom).op ≫ y,
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hy).trans m.2)⟩

/-- The point with a coordinate moves by moving the coordinate. -/
theorem map_chartPointOf {A B : CommAlgCat.{u} k} (f : A ⟶ B) (c : A) :
    (algSpec (CommRingCat.of k)).map f.op ≫ chartPointOf c = chartPointOf (f.hom c) := by
  rw [← chartPointOf_chartCoordinateAt ((algSpec (CommRingCat.of k)).map f.op ≫ chartPointOf c),
    chartCoordinateAt_map, chartCoordinateAt_chartPointOf]

/-- The point one of the line over every algebra. -/
theorem chartPointOf_one (R : CommAlgCat.{u} k) :
    Over.mkIdTerminal.from ((algSpec (CommRingCat.of k)).obj (op R)) ≫ chartLineOne k =
      chartPointOf (1 : R) := by
  refine Over.OverMorphism.ext ?_
  let g : MvPolynomial (Fin 1) k →+* k :=
    MvPolynomial.eval₂Hom (RingHom.id k) fun _ : Fin 1 ↦ (1 : k)
  rw [Over.mkIdTerminal.hom_ext (Over.mkIdTerminal.from ((algSpec (CommRingCat.of k)).obj (op R)))
    (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap k R))) (Category.comp_id _))]
  show Spec.map (CommRingCat.ofHom (algebraMap k R)) ≫ Spec.map (CommRingCat.ofHom g) =
    Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k R) fun _ : Fin 1 ↦ (1 : R)))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  refine congrArg Spec.map (congrArg CommRingCat.ofHom ?_)
  exact MvPolynomial.ringHom_ext (fun a ↦ by simp [g]) fun j ↦ by simp [g]

variable (e : Ψ ≅ CommAlgCat.nilradicalReduction k)

/-- The point of the projective line over the reduced algebra with the given coordinate in a
chart. -/
def chartPointHom (i : Fin 2) {A : CommAlgCat.{u} k}
    (c : (CommAlgCat.nilradicalReduction k).obj A) :
    (algSpec (CommRingCat.of k)).obj (op (Ψ.obj A)) ⟶ projectiveLine k :=
  chartPointOf ((e.inv.app A).hom c) ≫ chartIncl k i

/-- It is natural. -/
theorem map_chartPointHom (i : Fin 2) {A B : CommAlgCat.{u} k} (f : A ⟶ B)
    (c : (CommAlgCat.nilradicalReduction k).obj A) :
    (algSpec (CommRingCat.of k)).map (Ψ.map f).op ≫ chartPointHom e i c =
      chartPointHom e i (((CommAlgCat.nilradicalReduction k).map f).hom c) := by
  rw [chartPointHom, chartPointHom, ← Category.assoc, map_chartPointOf]
  exact congrArg (fun a ↦ chartPointOf a ≫ chartIncl k i)
    (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (e.inv.naturality f)) c).symm

/-- The coordinate is determined by the point. -/
theorem chartPointHom_injective (i : Fin 2) {A : CommAlgCat.{u} k}
    {c c' : (CommAlgCat.nilradicalReduction k).obj A}
    (h : chartPointHom e i c = chartPointHom e i c') : c = c' := by
  have := mono_chartIncl (k := k) i
  have h' := (chartCoordinateEquiv (Ψ.obj A)).symm.injective ((cancel_mono (chartIncl k i)).1 h)
  simpa using congrArg (e.hom.app A).hom h'

/-- **Points of the line as points of the projective line.** -/
def chartPoints (i : Fin 2) :
    (finitePoints k).FullSubcategory ⥤ FinitePoints Ψ (projectiveLine k) where
  obj z := ⟨⟨z.obj.alg, z.property⟩, chartPointHom e i (reducedPt z.obj)⟩
  map f := CategoryOfElements.homMk ⟨_, _⟩ ⟨_, _⟩
    (ObjectProperty.homMk (CommAlgCat.ofHom f.hom.toAlgHom))
    ((map_chartPointHom e i _ _).trans (congrArg (chartPointHom e i)
      ((isNilpotent_sub_iff f.hom.toAlgHom).1 (isNilpotent_pt f.hom))))
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

/-- They lie in the chart. -/
theorem chartPoints_mem (i : Fin 2) (z : (finitePoints k).FullSubcategory) :
    InChart i ((chartPoints e i).obj z) :=
  ⟨_, rfl⟩

/-- Points in the chart as an equivalence. -/
abbrev chartFunctor (i : Fin 2) :
    (finitePoints k).FullSubcategory ⥤ (InChart (Ψ := Ψ) i).FullSubcategory :=
  ObjectProperty.lift _ (chartPoints e i) (chartPoints_mem e i)

include e in
/-- The reduced coordinate of a point in a chart. -/
theorem exists_chartPointHom_eq (i : Fin 2) {B : CommAlgCat.{u} k}
    (y : (algSpec (CommRingCat.of k)).obj (op (Ψ.obj B)) ⟶ chartLine k) :
    ∃ c : B, chartPointHom e i (Ideal.Quotient.mk (nilradical B) c) = y ≫ chartIncl k i := by
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective ((e.hom.app B).hom (chartCoordinateAt y))
  refine ⟨c, congrArg (· ≫ chartIncl k i)
    ((congrArg chartPointOf ?_).trans (chartPointOf_chartCoordinateAt y))⟩
  rw [hc]
  exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (e.hom_inv_id_app B)) _

/-- Every point in a chart is a point of the line. -/
theorem exists_chartPoints_obj_eq {i : Fin 2} {z : FinitePoints Ψ (projectiveLine k)}
    (h : InChart i z) : ∃ w, (chartPoints e i).obj w = z := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨⟨B, hB⟩, x⟩ := z
  obtain ⟨c, hc⟩ := exists_chartPointHom_eq e i y
  exact ⟨⟨⟨B, c⟩, hB⟩, congrArg (Sigma.mk _) (hc.trans hy)⟩

/-- **The points of the line are those in the chart.** -/
theorem isEquivalence_chartFunctor (i : Fin 2) : (chartFunctor e i).IsEquivalence where
  faithful := ⟨fun {z w} _ _ h ↦ ObjectProperty.hom_ext _ (LinePoint.hom_ext
    (congrArg (fun g : (chartFunctor e i).obj z ⟶ (chartFunctor e i).obj w ↦ g.hom.1.hom.hom) h))⟩
  full := ⟨fun {z w} g ↦ ⟨ObjectProperty.homMk ⟨g.hom.1.hom.hom, by
      rw [coord_alg, coord_alg]
      exact (isNilpotent_sub_iff (z := z.obj) (w := w.obj) g.hom.1.hom.hom).2
        (chartPointHom_injective e i ((map_chartPointHom e i _ _).symm.trans g.hom.2))⟩,
    ObjectProperty.hom_ext _ (Subtype.ext rfl)⟩⟩
  essSurj := ⟨fun z ↦ by
    obtain ⟨w, hw⟩ := exists_chartPoints_obj_eq e z.property
    exact ⟨w, ⟨(InChart i).isoMk (eqToIso hw)⟩⟩⟩

/-- Inverse coordinates give the same point in the two charts. -/
theorem chartPointHom_eq_of_mul_eq_one {A : CommAlgCat.{u} k}
    {c c' : (CommAlgCat.nilradicalReduction k).obj A} (h : c * c' = 1) :
    chartPointHom e 0 c = chartPointHom e 1 c' := by
  have hu : (e.inv.app A).hom c * (e.inv.app A).hom c' = 1 := by rw [← map_mul, h, map_one]
  obtain ⟨q, hq, -⟩ := existsUnique_overlapPoint (k := k) (R := Ψ.obj A)
    (x := (e.inv.app A).hom c) (IsUnit.of_mul_eq_one _ hu)
  have hw : (q ≫ pullback.fst _ _) ≫ chartIncl k 0 = (q ≫ pullback.snd _ _) ≫ chartIncl k 1 := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  have h' := chartCoordinateAt_mul_eq_one _ _ hw
  rw [hq] at h'
  have hs : (e.inv.app A).hom c' = chartCoordinateAt (q ≫ pullback.snd _ _) :=
    left_inv_eq_right_inv ((mul_comm _ _).trans hu) h'
  rw [chartPointHom, chartPointHom, hs, ← hq, chartPointOf_chartCoordinateAt,
    chartPointOf_chartCoordinateAt, hw]

/-- Equal points over an algebra of finite type are isomorphic over it. -/
def sameAlgIso (A : (finiteTypeProp (k := k)).FullSubcategory)
    {x y : (algSpec (CommRingCat.of k)).obj (op (Ψ.obj A.obj)) ⟶ projectiveLine k} (h : x = y) :
    mkPoint A x ≅ mkPoint A y :=
  eqToIso (congrArg (mkPoint A) h)

/-- It is the identity on the algebra. -/
theorem sameAlgIso_hom (A : (finiteTypeProp (k := k)).FullSubcategory)
    {x y : (algSpec (CommRingCat.of k)).obj (op (Ψ.obj A.obj)) ⟶ projectiveLine k} (h : x = y) :
    (sameAlgIso A h).hom.1.hom = 𝟙 A.obj := by
  subst h
  rfl

/-- The inverse coordinates of a point of the overlap. -/
theorem reducedPt_overlap_mul_eq_one (z : (puncturedFinitePoints (k := k)).FullSubcategory) :
    reducedPt z.obj * (show (CommAlgCat.nilradicalReduction k).obj z.obj.alg from
      reducedPt ((overlapInfty k).functor.obj z).obj) = 1 := by
  show Ideal.Quotient.mk (nilradical z.obj.alg) z.obj.pt *
    Ideal.Quotient.mk (nilradical z.obj.alg) (Ring.inverse z.obj.pt) = 1
  rw [← map_mul, Ring.mul_inverse_cancel _ z.property.2, map_one]

/-- Maps of points keep their maps of algebras. -/
theorem chartPoints_map_alg {E' : ObjectProperty (LinePoint k)}
    (φ : CoordinateChange E' (finitePoints k)) (i : Fin 2) {z w : E'.FullSubcategory} (f : z ⟶ w) :
    ((φ.functor ⋙ chartPoints e i).map f).1.hom =
      (CommAlgCat.ofHom f.hom.toAlgHom : z.obj.alg ⟶ w.obj.alg) :=
  rfl

/-- On the overlap the two charts give the same points. -/
def overlapIso :
    (overlapIncl k).functor ⋙ chartPoints e 0 ≅ (overlapInfty k).functor ⋙ chartPoints e 1 :=
  NatIso.ofComponents (fun z ↦ sameAlgIso ⟨z.obj.alg, z.property.1⟩
      (chartPointHom_eq_of_mul_eq_one e (reducedPt_overlap_mul_eq_one z)))
    fun {z w} f ↦ Subtype.ext <| ObjectProperty.hom_ext _ <|
      (congrArg₂ (fun (a : z.obj.alg ⟶ w.obj.alg) (b : w.obj.alg ⟶ w.obj.alg) ↦ a ≫ b)
        (chartPoints_map_alg e (overlapIncl k) 0 f) (sameAlgIso_hom _ _)).trans <|
      ((Category.comp_id (CommAlgCat.ofHom f.hom.toAlgHom : z.obj.alg ⟶ w.obj.alg)).trans
        (Category.id_comp _).symm).trans
      (congrArg₂ (fun (a : z.obj.alg ⟶ z.obj.alg) (b : z.obj.alg ⟶ w.obj.alg) ↦ a ≫ b)
        (sameAlgIso_hom _ _) (chartPoints_map_alg e (overlapInfty k) 1 f)).symm

/-- **The points in both charts are those of the overlap.** -/
theorem exists_overlapPoint_eq {z : FinitePoints Ψ (projectiveLine k)} (h₀ : InChart 0 z)
    (h₁ : InChart 1 z) : ∃ w, (chartPoints e 0).obj ((overlapIncl k).functor.obj w) = z := by
  obtain ⟨⟨⟨B, b⟩, hB⟩, rfl⟩ := exists_chartPoints_obj_eq e h₀
  obtain ⟨y, hy⟩ := h₁
  have hu : IsUnit (reducedPt (⟨B, b⟩ : LinePoint k)) := by
    have h := isUnit_chartCoordinateAt (R := Ψ.obj B) _ y hy.symm
    rw [chartCoordinateAt_chartPointOf] at h
    simpa using h.map (e.hom.app B).hom
  obtain ⟨p, hp, -⟩ := existsUnique_overlapPoint (k := k) hu
  exact ⟨⟨⟨B, b⟩, ((isReducedCoordinate_overlap k).mem_iff ⟨B, b⟩ hB).2 ⟨p, hp⟩⟩, rfl⟩

/-- The point one of the chart is the rational point. -/
theorem chartPoints_onePoint :
    (chartPoints e 0).obj ((overlapIncl k).functor.obj (onePoint k)) =
      groundPoint Ψ (chartLineOne k ≫ chartIncl k 0) := by
  refine congrArg (Sigma.mk _) ?_
  change chartPointOf ((e.inv.app (CommAlgCat.of k k)).hom
      (Ideal.Quotient.mk (nilradical k) (1 : k))) ≫ chartIncl k 0 =
    Over.mkIdTerminal.from _ ≫ chartLineOne k ≫ chartIncl k 0
  refine Eq.trans (congrArg (· ≫ chartIncl k 0) ?_) (Category.assoc _ _ _)
  refine (congrArg chartPointOf ((congrArg (e.inv.app (CommAlgCat.of k k)).hom
    (map_one (Ideal.Quotient.mk (nilradical k)))).trans
      (map_one (e.inv.app (CommAlgCat.of k k)).hom))).trans
    (chartPointOf_one (Ψ.obj (CommAlgCat.of k k))).symm

include e in
/-- **Every point is covered by restrictions in the two charts.** -/
theorem exists_cover (z : FinitePoints Ψ (projectiveLine k)) :
    ∃ f g : z.1.obj, f + g = 1 ∧ InChart 0 (restrictPoint z f) ∧
      InChart 1 (restrictPoint z g) := by
  obtain ⟨⟨B, hB⟩, x⟩ := z
  let l : Spec (CommRingCat.of (Ψ.obj B)) ⟶ (projectiveLine k).left :=
    (show (algSpec (CommRingCat.of k)).obj (op (Ψ.obj B)) ⟶ projectiveLine k from x).left
  let V : Fin 2 → Set (PrimeSpectrum (Ψ.obj B)) := fun i ↦
    l.base ⁻¹' Set.range (chartIncl k i).left
  have hV : ∀ i, IsOpen (V i) := fun i ↦
    ((chartIncl k i).left.isOpenEmbedding.isOpen_range).preimage l.continuous
  obtain ⟨s₀, hs₀⟩ := (PrimeSpectrum.isOpen_iff _).1 (hV 0)
  obtain ⟨s₁, hs₁⟩ := (PrimeSpectrum.isOpen_iff _).1 (hV 1)
  have htop : Ideal.span s₀ ⊔ Ideal.span s₁ = ⊤ := by
    rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, PrimeSpectrum.zeroLocus_sup,
      PrimeSpectrum.zeroLocus_span, PrimeSpectrum.zeroLocus_span, ← hs₀, ← hs₁,
      ← Set.compl_union]
    refine Set.compl_empty_iff.2 (Set.preimage_union.symm.trans ?_)
    exact (congrArg (l.base ⁻¹' ·) (range_chartIncl_union k)).trans Set.preimage_univ
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
    (htop ▸ Submodule.mem_top : (1 : Ψ.obj B) ∈ Ideal.span s₀ ⊔ Ideal.span s₁)
  let π : B →ₐ[k] Ψ.obj B :=
    (e.inv.app B).hom.comp (Ideal.Quotient.mkₐ k (nilradical B))
  have hπn : ∀ {C : CommAlgCat.{u} k} (m : B ⟶ C) (c : B),
      (Ψ.map m).hom (π c) = (e.inv.app C).hom (Ideal.Quotient.mk _ (m.hom c)) := fun m c ↦
    (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (e.inv.naturality m))
      (Ideal.Quotient.mk (nilradical B) c)).symm
  obtain ⟨f, hf⟩ : ∃ f, π f = a := by
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective ((e.hom.app B).hom a)
    exact ⟨f, (congrArg (e.inv.app B).hom hf).trans
      (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (e.hom_inv_id_app B)) a)⟩
  have hg : π (1 - f) = b := by rw [map_sub, map_one, hf, ← hab, add_sub_cancel_left]
  have key : ∀ (i : Fin 2) (s : Set (Ψ.obj B)) (c : B), (V i)ᶜ = PrimeSpectrum.zeroLocus s →
      π c ∈ Ideal.span s → InChart i (restrictPoint (Ψ := Ψ) (X := projectiveLine k)
        ⟨⟨B, hB⟩, x⟩ c) := by
    intro i s c hs hc
    let C : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away c)
    let m : B ⟶ C := CommAlgCat.ofHom (IsScalarTower.toAlgHom k B (Localization.Away c))
    let x' : (algSpec (CommRingCat.of k)).obj (op (Ψ.obj C)) ⟶ projectiveLine k :=
      (algSpec (CommRingCat.of k)).map (Ψ.map m).op ≫ x
    have hr : Set.range x'.left.base ⊆ Set.range (chartIncl k i).left := by
      rintro _ ⟨v, rfl⟩
      have hu : IsUnit ((Ψ.map m).hom (π c)) := by
        rw [hπn]
        exact (((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away c) c).map
          (Ideal.Quotient.mk _)).map (e.inv.app C).hom)
      by_contra hv
      let v' : PrimeSpectrum (Ψ.obj B) := PrimeSpectrum.comap (Ψ.map m).hom.toRingHom v
      have hv' : v' ∈ (V i)ᶜ := hv
      rw [hs, ← PrimeSpectrum.zeroLocus_span] at hv'
      exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (hv' hc) hu)
    refine ⟨Over.homMk (IsOpenImmersion.lift (chartIncl k i).left x'.left hr)
      ((congrArg (_ ≫ ·) (Over.w (chartIncl k i)).symm).trans
        ((IsOpenImmersion.lift_fac_assoc _ _ _ _).trans (Over.w x'))), ?_⟩
    exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hr)
  exact ⟨f, 1 - f, add_sub_cancel f 1, key 0 s₀ f hs₀ (hf ▸ ha),
    key 1 s₁ (1 - f) hs₁ (hg ▸ hb)⟩

end LanglandsStatement.ProjectiveLine

end
