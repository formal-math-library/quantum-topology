/-
The gluing map of a twice cut surface at the vector of a filling.
-/
import Canon.DefectTQFT.FRS.GluingMap
import Canon.DefectTQFT.Proofs.FRS.GluingMap.Absorption
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.DGGPR.LawsHold.CylinderGluing
import Canon.Lemmas.DGGPR.Operations.Union
import Canon.Lemmas.FurtherTheory.FRSGluing.BallAbsorption
import Canon.Lemmas.FurtherTheory.FRSGluing.Lagrangian.Caps
import Canon.Lemmas.LinearAlgebra.MaslovCocycle
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# The gluing map at the vector of a filling

The gluing map of a twice cut surface carries the vector of a filling to the vector of the filling
that one gets from it and the balls by gluing the two cobordisms.  No Maslov correction occurs, as
the Lagrangian subspaces of cut surfaces are pulled back.

A cobordism to a cut surface is mapped onto its gluing with the cobordism back so that orientations
are kept, on the components that do not meet the cut surface as well.  So a filling of `S` and a
filling of the spheres `H` are mapped onto their composite with the two cobordisms back to the
surface `E` that was cut twice into `S ⊔ H`.

## Main results

* `FurtherNotions.FRSGluing.weight_eq_add`: weights add when the middle subspace is pulled back.
* `FurtherNotions.FRSGluing.gluingMap_fillingVector`: the value of the gluing map.
* `FurtherNotions.FRSGluing.gluingMap_eq_map`: a cobordism with the same values has the gluing map.
* `FurtherNotions.FRSGluing.exists_oriented_absorption`: the absorption of one cobordism.
* `FurtherNotions.FRSGluing.exists_isBallAbsorption`: the absorption of both.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set Filter Function
open DefectTQFT DefectTQFT.RoundSphere FurtherTheory.FRSGluing
open DefectTQFT.FRS (pole side)
open DefectTQFT.RoundSheets (spacePoint)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace FurtherNotions.FRSGluing

section Value

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Weights add when the Lagrangian subspace in the middle is pulled back from the end. -/
theorem weight_eq_add {R S T : DecoratedSurface C} {M₁ : DecoratedCobordism R S}
    {M₂ : DecoratedCobordism S T} {X : DecoratedCobordism R T} (h : M₁.IsGluing M₂ X)
    (hL : S.lagrangian = M₂.toBordismB.pullLagrangian T.lagrangian) :
    X.weight = M₁.weight + M₂.weight := by
  obtain ⟨-, -, -, -, -, -, β, hβ, hw⟩ := h
  obtain ⟨β', hβ', hL'⟩ := S.isLagrangian
  obtain rfl := hβ.eq hβ'
  have : FiniteDimensional ℝ (AlgebraicTopology.singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
    AlgebraicTopology.singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  rw [hw, ← hL, LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic _ _ hL'.1, sub_zero]

variable {E S H : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ}
  {U U' : ι → C} (T : TwiceCut E f ε U U' S H)

/-- A filling `X` of `E` is **composed** from the fillings `A` of `S` and `B` of `H`: it is their
disjoint union followed by the two cobordisms back to `E`. -/
def IsComposite (A : DecoratedCobordism DecoratedSurface.empty S)
    (B : DecoratedCobordism DecoratedSurface.empty H)
    (X : DecoratedCobordism DecoratedSurface.empty E) : Prop :=
  ∃ (V : DecoratedCobordism (DecoratedSurface.empty.sum DecoratedSurface.empty) (S.sum H))
    (X₁ : DecoratedCobordism DecoratedSurface.empty T.middle), A.IsDisjointUnion B V ∧
    (V.relabelIn (SurfaceIso.emptySum DecoratedSurface.empty).symm).IsGluing
      T.second.cobordism X₁ ∧ X₁.IsGluing T.first.cobordism X

variable {T} {A : DecoratedCobordism DecoratedSurface.empty S}
  {B : DecoratedCobordism DecoratedSurface.empty H}
  {X : DecoratedCobordism DecoratedSurface.empty E}

/-- The weight of a composite is the sum of the weights of the two fillings. -/
theorem IsComposite.weight_eq (h : IsComposite T A B X) : X.weight = A.weight + B.weight := by
  obtain ⟨V, X₁, ⟨-, -, -, -, hV⟩, h₂, h₁⟩ := h
  rw [weight_eq_add h₁ T.first.lagrangian, weight_eq_add h₂ T.second.lagrangian,
    T.first.weight, T.second.weight, add_zero, add_zero]
  exact hV

variable {k : Type v} [Field k] [BraidedCategory C] [Preadditive C] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)

/-- **The gluing map at the vector of a filling** is the vector of the composite. -/
theorem gluingMap_fillingVector (h : IsComposite T A B X) :
    (T.gluingMap Z B).hom (fillingVector Z.map Z.unit A) = fillingVector Z.map Z.unit X := by
  obtain ⟨V, X₁, hV, h₂, h₁⟩ := h
  have hZ := Z.isGraphTQFT.1
  let e := SurfaceIso.emptySum (DecoratedSurface.empty : DecoratedSurface C)
  -- the disjoint union, read from the empty surface through a cylinder
  obtain ⟨L, -, hL⟩ := DecoratedCobordism.exists_isMappingCylinder e
  obtain ⟨Y, hY⟩ := DecoratedCobordism.exists_isGluing L (V.relabelIn e.symm)
  have hd := hL.gluing_left hY
  rw [DecoratedCobordism.relabelIn_relabelIn, e.trans_symm,
    DecoratedCobordism.relabelIn_refl] at hd
  have hV' : Z.map V = Z.map L ≫ Z.map (V.relabelIn e.symm) :=
    (hZ.map_congr _ _ hd).symm.trans (hZ.map_comp _ _ _ hY)
  have hμ : ((Z.unit.hom ≫ Z.map A) ⊗ₘ (Z.unit.hom ≫ Z.map B)) ≫ (Z.μ S H).hom =
      (λ_ (𝟙_ (ModuleCat.{v} k))).hom ≫ Z.unit.hom ≫ Z.map (V.relabelIn e.symm) := by
    have hu : (𝟙_ (ModuleCat.{v} k) ◁ Z.unit.hom) ≫ (Z.unit.hom ▷ Z.obj DecoratedSurface.empty) ≫
        (Z.μ DecoratedSurface.empty DecoratedSurface.empty).hom ≫ Z.map L =
          (λ_ (𝟙_ (ModuleCat.{v} k))).hom ≫ Z.unit.hom := by
      rw [← hZ.left_unitality _ L hL, leftUnitor_naturality]
    have hn : (Z.map A ⊗ₘ Z.map B) ≫ (Z.μ S H).hom =
        (Z.μ DecoratedSurface.empty DecoratedSurface.empty).hom ≫ Z.map V := hZ.μ_natural A B V hV
    rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, hn, hV',
      MonoidalCategory.tensorHom_def, Category.assoc, ← whisker_exchange_assoc, reassoc_of% hu]
  have key : (Z.unit.hom ≫ Z.map A) ≫ T.gluingMap Z B = Z.unit.hom ≫ Z.map X := by
    have e₁ : Z.map X = Z.map X₁ ≫ Z.map T.first.cobordism := hZ.map_comp _ _ _ h₁
    have e₂ : Z.map X₁ = Z.map (V.relabelIn e.symm) ≫ Z.map T.second.cobordism :=
      hZ.map_comp _ _ _ h₂
    rw [e₁, e₂, TwiceCut.gluingMap, rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc,
      reassoc_of% hμ, unitors_equal, Iso.inv_hom_id_assoc, Category.assoc]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) (1 : k)

/-- **A cobordism has the gluing map** as its value if its gluings with fillings are diffeomorphic
to the composites. -/
theorem gluingMap_eq_map {N : DecoratedCobordism S E}
    (h : ∀ A : DecoratedCobordism DecoratedSurface.empty S,
      ∃ X X', IsComposite T A B X ∧ A.IsGluing N X' ∧ X.IsDiffeomorphic X') :
    T.gluingMap Z B = Z.map N := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨c, rfl⟩ := Z.isGraphTQFT.2.1.surjective_vector S x
  simp only [ReshetikhinTuraev.cobordismVector, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_smul]
  refine Finset.sum_congr rfl fun A _ => congrArg (c A • ·) ?_
  obtain ⟨X, X', hX, hX', hd⟩ := h A
  have e : Z.map X = Z.map X' := Z.isGraphTQFT.1.map_congr X X' hd
  refine (gluingMap_fillingVector Z hX).trans ?_
  rw [fillingVector, e]
  exact (Z.isGraphTQFT.2.1.map_vector A N X' hX').symm

end Value

section Oriented

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R E Γ : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ}
  {K : CutPieces (M := E.surface) f ε Γ.surface} {N : DecoratedCobordism Γ E}
  {proj : Icc (0 : ℝ) 1 × Γ.surface.carrier → N.toBordismB.carrier} (h : K.IsCobordism N proj)
  {W Y : BordismB R.surface Γ.surface} {X : BordismB R.surface E.surface}
  {i₁ : W.carrier → Y.carrier} {i₂ : (BordismB.cylinder Γ.surface).carrier → Y.carrier}
  (hi : BordismB.IsGluing W (BordismB.cylinder Γ.surface) Y i₁ i₂)
  {j₁ : W.carrier → X.carrier} {j₂ : N.toBordismB.carrier → X.carrier}
  (hj : BordismB.IsGluing W N.toBordismB X j₁ j₂)
include h hj

/-- On the cobordism the map of the gluing with the cylinder keeps the orientation. -/
theorem preservesAt_pushCylinder_left (w : W.carrier) :
    Y.orientation.PreservesAt X.orientation (pushCylinder hi j₁ (j₂ ∘ proj)) (i₁ w) := by
  have hloc := h.isLocalDiffeomorphAt_pushCylinder_left hi hj
  have off : ∀ {w}, w ∉ W.outCollar '' {p | p.1.1 0 = 0} →
      Y.orientation.PreservesAt X.orientation (pushCylinder hi j₁ (j₂ ∘ proj)) (i₁ w) :=
    fun {w} hw => Orientation.PreservesAt.of_comp_right (hi.preservesAt_left w hw) (by
        rw [show pushCylinder hi j₁ (j₂ ∘ proj) ∘ i₁ = j₁ from funext (pushCylinder_left hi)]
        exact hj.preservesAt_left w hw)
      ((hloc w).mdifferentiableAt (by simp))
      ((hi.isLocalDiffeomorphAt_left w hw).mdifferentiableAt (by simp))
  by_cases hw : w ∈ W.outCollar '' {p | p.1.1 0 = 0}
  · -- from the seam one gets off it along the collar
    obtain ⟨y, rfl⟩ := (IsGluing.mem_outSeam_iff W w).1 hw
    refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      (U := (fun s => i₁ (W.outCollar (s, y))) '' {s | -1 < halfLineCoord s})
      ((isPreconnected_setOf_lt_halfLineCoord (-1)).image _ ?_) ?_
      (x₀ := i₁ (W.outCollar (halfLineMk 1, y))) ⟨halfLineMk 1, ?_, rfl⟩ (off ?_)
      ⟨halfLineMk 0, ?_, rfl⟩
    · exact (hi.continuous_left.comp (W.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
        (by fun_prop))).continuousOn
    · rintro _ ⟨s, -, rfl⟩
      exact hloc _
    · simp
    · rintro ⟨⟨s, y'⟩, hs, e⟩
      have e' := congrArg (fun p : EuclideanHalfSpace 1 × _ => p.1.1 0) (W.injective_outCollar e)
      exact one_ne_zero ((halfLineCoord_mk_of_nonneg zero_le_one).symm.trans (e'.symm.trans hs))
    · simp
  · exact off hw

/-- **Off the end the map of the gluing with the cylinder keeps the orientation.** -/
theorem preservesAt_pushCylinder {x : Y.carrier} (hx : x ∉ range Y.outEnd) :
    Y.orientation.PreservesAt X.orientation (pushCylinder hi j₁ (j₂ ∘ proj)) x := by
  rcases exists_eq_left_or_right hi x with ⟨w, rfl⟩ | ⟨⟨t, y⟩, rfl⟩
  · exact preservesAt_pushCylinder_left h hi hj w
  -- one gets to the seam along the cylinder
  have hseam : i₂ ((cylinderDiffeomorph Γ.surface).symm (⟨0, left_mem_Icc.2 zero_le_one⟩, y)) =
      i₁ (W.outCollar (halfLineMk 0, y)) := by
    rw [← cylinderDiffeomorph_inCollar_zero, Diffeomorph.symm_apply_apply,
      ← (hi.eq_iff _ _).2 ⟨y, rfl, rfl⟩]
  have ht : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun ht1 => by
    obtain rfl : t = ⟨1, right_mem_Icc.2 zero_le_one⟩ := Subtype.ext ht1
    exact hx ⟨y, (right_top hi y).symm⟩
  refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    (U := (fun s => i₂ ((cylinderDiffeomorph Γ.surface).symm (s, y))) '' Iic t)
    (isPreconnected_Iic.image _ ?_) ?_ ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, t.2.1, rfl⟩ ?_
    ⟨t, mem_Iic.2 le_rfl, rfl⟩
  · exact (hi.continuous_right.comp ((cylinderDiffeomorph Γ.surface).symm.continuous.comp
      (by fun_prop))).continuousOn
  · rintro _ ⟨s, hs, rfl⟩
    refine h.isLocalDiffeomorphAt_pushCylinder hi hj fun ⟨y', hy'⟩ => ?_
    have e := (cylinderDiffeomorph Γ.surface).symm.injective
      (hi.injective_right ((right_top hi y').trans hy'))
    exact absurd (congrArg (fun a : Icc (0 : ℝ) 1 × Γ.surface.carrier => (a.1 : ℝ)) e)
      (ne_of_gt (lt_of_le_of_lt (mem_Iic.1 hs : (s : ℝ) ≤ t) ht))
  · dsimp only
    rw [hseam]
    exact preservesAt_pushCylinder_left h hi hj _

omit hj

/-- **Absorbing the cobordism back keeps the orientation.**  A cobordism to a cut surface can be
mapped onto its gluing with the cobordism back to the old surface so that just the hemispheres at
its end are identified in pairs and the orientation is kept off the end. -/
theorem exists_oriented_absorption {A : DecoratedCobordism R Γ} {X : DecoratedCobordism R E}
    (hX : A.IsGluing N X) : ∃ Q, IsCutAbsorption K A X Q ∧
      ∀ a ∉ (𝓡∂ (2 + 1)).boundary A.toBordismB.carrier,
        A.toBordismB.orientation.PreservesAt X.toBordismB.orientation Q a := by
  obtain ⟨n, ⟨D⟩⟩ := exists_markTubes Γ
  have hI : (⟨BordismB.cylinder Γ.surface, D.graph, 0⟩ : DecoratedCobordism Γ Γ).IsMappingCylinder
      (Diffeomorph.refl (𝓡 2) Γ.surface.carrier ∞) :=
    ⟨cylinderDiffeomorph Γ.surface, CGP.isCylinderMap_cylinder Γ.surface, D.figure_graph, rfl⟩
  obtain ⟨Y, hY⟩ := A.exists_isGluing ⟨BordismB.cylinder Γ.surface, D.graph, 0⟩
  obtain ⟨ψ, hψ, hψf, -⟩ := DecoratedCobordism.gluing_refl hI hY
  obtain ⟨i₁, i₂, hi, hYs, hYf, hYc, -⟩ := hY
  obtain ⟨j₁, j₂, hj, hXs, hXf, hXc, -⟩ := hX
  set P := pushCylinder hi j₁ (j₂ ∘ proj) with hP
  have hend : ∀ y, ψ.symm (A.toBordismB.outEnd y) = Y.toBordismB.outEnd y := fun y => by
    rw [← hψ.apply_outEnd, Diffeomorph.symm_apply_apply]
  have hout : ∃ r > (0 : ℝ), ∀ p : EuclideanHalfSpace 1 × Γ.surface.carrier,
      halfLineCoord p.1 < r →
        P (ψ.symm (A.toBordismB.outCollar p)) = j₂ (proj (cylinderOutCollar _ p)) := by
    obtain ⟨r, hr, hc⟩ := h.exists_pushCylinder_outCollar hi hj
    obtain ⟨r', hr', hc'⟩ := hψ.2.2
    refine ⟨min r r', lt_min hr hr', fun p hp => ?_⟩
    rw [← hc' p (hp.trans_le (min_le_right _ _)), Diffeomorph.symm_apply_apply]
    exact hc p (hp.trans_le (min_le_left _ _))
  obtain ⟨r, hr, hout⟩ := hout
  have htop : ∀ y, P (ψ.symm (A.toBordismB.outEnd y)) =
      j₂ (proj (⟨1, right_mem_Icc.2 zero_le_one⟩, y)) := fun y => by
    rw [hend]
    exact h.pushCylinder_outEnd hi hj y
  have hψs : Injective ψ.symm := ψ.symm.injective
  have hψi : ∀ {a y}, ψ.symm a = Y.toBordismB.outEnd y ↔ a = A.toBordismB.outEnd y := by
    intro a y
    rw [← hend, hψs.eq_iff]
  have hdiff : ∀ a ∉ range A.toBordismB.outEnd,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (P ∘ ψ.symm) a := fun a ha =>
    (ψ.symm.isLocalDiffeomorph a).comp _ _ (h.isLocalDiffeomorphAt_pushCylinder hi hj
      fun ⟨y, hy⟩ => ha ⟨y, (hψi.1 hy.symm).symm⟩)
  have hb : ∀ {a}, a ∉ (𝓡∂ (2 + 1)).boundary A.toBordismB.carrier →
      a ∉ range A.toBordismB.outEnd := fun ha ⟨y, hy⟩ => ha (by
    rw [BordismB.boundary_eq]
    exact Or.inr ((mem_image_collar_zero_iff _ _).2 ⟨y, hy.symm⟩))
  have hfig : Y.graph.figure.map P = A.graph.figure.map (P ∘ ψ.symm) := by
    have hd : ∀ z ∈ Y.graph.figure.1,
        MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (P ∘ ψ.symm) (ψ z.1) := fun z hz =>
      (hdiff _ fun ⟨y, hy⟩ => (A.graph.fst_mem_of_mem_figure (hψf.le.1 ⟨z, hz, rfl⟩)).2.2
        ((mem_image_collar_zero_iff _ _).2 ⟨y, hy.symm⟩)).mdifferentiableAt (by simp)
    rw [← hψf, BordismFigure.map_map_of_mem ψ _ _ (fun z _ => ψ.mdifferentiable (by simp) _) hd]
    exact congrArg (fun k => Y.graph.figure.map k)
      (funext fun z => (congrArg P (ψ.symm_apply_apply z)).symm)
  refine ⟨P ∘ ψ.symm, ⟨(h.continuous_pushCylinder hi hj).comp ψ.symm.continuous,
    (h.surjective_pushCylinder hi hj).comp ψ.symm.surjective, fun a b => ?_, ?_, fun x hx => ?_,
    fun m hm => ?_, fun a ha => hdiff a (hb ha), fun i u hu => ?_, ?_, ?_⟩, fun a ha => ?_⟩
  · refine (h.pushCylinder_eq_iff hi hj (ψ.symm a) (ψ.symm b)).trans ?_
    simp only [hψi, hψs.eq_iff]
  · obtain ⟨r₁, hr₁, h1⟩ := hi.exists_inCollar
    obtain ⟨r₂, hr₂, h2⟩ := hj.exists_inCollar
    obtain ⟨r₃, hr₃, h3⟩ := hψ.2.1
    refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), fun p hp => ?_⟩
    simp only [lt_min_iff] at hp
    rw [comp_apply, ← h3 p hp.2.2, Diffeomorph.symm_apply_apply, ← h1 p hp.1, ← h2 p hp.2.1]
    exact pushCylinder_left hi _
  · exact (htop _).trans ((congrArg j₂ (h.top x hx)).trans (hj.outCollar_zero x))
  · obtain ⟨r', hr', h'⟩ := hj.exists_outCollar
    filter_upwards [h.collar m hm, (continuous_halfLineCoord.comp continuous_fst).continuousAt
      (Iio_mem_nhds (show halfLineCoord (halfLineMk 0) < min r r' by simp [hr, hr']))] with p hp hp'
    have hp' : halfLineCoord p.1 < min r r' := hp'
    refine (hout _ (hp'.trans_le (min_le_left _ _))).trans ?_
    rw [hp]
    exact h' p (hp'.trans_le (min_le_right _ _))
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((h.isLocalDiffeomorphAt_across i hu).comp _ _
        (hj.isLocalDiffeomorphAt_right _ (h.notMem_inSeam (by simp)))) ?_
    have hc : ContinuousAt (fun z : ℝ × S2 => collarDepth |z.1|) (0, u) :=
      (continuous_fst.abs.continuousAt).div (by fun_prop) (by simp)
    filter_upwards [hc (Iio_mem_nhds (show collarDepth |((0 : ℝ), u).1| < r by
        simpa [collarDepth] using hr)), (continuous_fst.abs.continuousAt (x := ((0 : ℝ), u)))
        (Iio_mem_nhds (show |((0 : ℝ), u).1| < 1 / 2 by simp))] with z hz hz'
    have hz' : |z.1| < 1 / 2 := hz'
    have hn : 0 ≤ collarDepth |z.1| := collarProfileInv_nonneg (abs_nonneg _) hz'
    refine Eq.symm ((hout _ ?_).trans ?_)
    · rw [halfLineCoord_mk_of_nonneg hn]
      exact hz
    · rw [cylinderOutCollar, halfLineCoord_mk_of_nonneg hn,
        show collarProfile (collarDepth |z.1|) = |z.1| from collarProfile_collarProfileInv hz']
      rfl
  · rw [← hfig]
    simp only [Function.comp_apply, htop]
    exact figure_fst_pushCylinder h D.figure_graph hi hj hYs hYf hXs hXf
  · rw [← hfig]
    exact figure_snd_pushCylinder h hi (congrArg Prod.snd D.figure_graph) hYc hXc
  · replace ha := hb ha
    have hy : ψ.symm a ∉ range Y.toBordismB.outEnd := fun ⟨y, hy⟩ => ha ⟨y, (hψi.1 hy.symm).symm⟩
    rw [← ψ.apply_symm_apply a] at ha ⊢
    refine Orientation.PreservesAt.of_comp_right (hψ.1 _) ?_
      ((hdiff _ ha).mdifferentiableAt (by simp)) (ψ.mdifferentiable (by simp) _)
    rw [show (P ∘ ψ.symm) ∘ ψ = P from funext fun z => congrArg P (ψ.symm_apply_apply z)]
    exact preservesAt_pushCylinder h hi hj hy

end Oriented

/-- Maps of the sphere that agree below the equator agree on it where they are continuous. -/
theorem eq_of_eq_below {X : Type*} [TopologicalSpace X] [T2Space X] {F G : S2 → X} {v : S2}
    (hv : height v = 0) (hF : ContinuousAt F v) (hG : ContinuousAt G v)
    (h : ∀ u, height u < 0 → F u = G u) : F v = G v := by
  let p : ℝ → ℝ × ℝ × ℝ := fun t => ((spacePoint v).1, (spacePoint v).2.1, -t)
  have hp : ∀ t, 0 < sqLength (p t) := fun t => by
    have h1 : (spacePoint v).1 ^ 2 + (spacePoint v).2.1 ^ 2 + (spacePoint v).2.2 ^ 2 = 1 :=
      DefectTQFT.RoundSheets.sqLength_spacePoint v
    have h2 : (spacePoint v).2.2 = 0 := hv
    rw [h2] at h1
    show 0 < (spacePoint v).1 ^ 2 + (spacePoint v).2.1 ^ 2 + (-t) ^ 2
    nlinarith [sq_nonneg t]
  have h0 : ofSpace (p 0) = v := by
    have h2 : (spacePoint v).2.2 = 0 := hv
    have : p 0 = spacePoint v := Prod.ext rfl (Prod.ext rfl (by simp [p, h2]))
    rw [this, DefectTQFT.RoundSheets.ofSpace_spacePoint]
  have ht : Tendsto (fun t => ofSpace (p t)) (𝓝[>] 0) (𝓝 v) := by
    have hc : ContinuousAt (fun t => ofSpace (p t)) 0 :=
      ((contMDiffAt_ofSpace (hp 0)).continuousAt).comp (by fun_prop)
    have := hc.tendsto
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (hF.tendsto.comp ht) ((hG.tendsto.comp ht).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht'
  refine (h _ ?_).symm
  have h1 := height_ofSpace (hp t)
  have h2 := Real.sqrt_pos.2 (hp t)
  have h3 : (0 : ℝ) < t := ht'
  by_contra hn
  have : 0 ≤ height (ofSpace (p t)) * √(sqLength (p t)) := mul_nonneg (not_lt.1 hn) h2.le
  rw [h1] at this
  linarith [show (p t).2.2 = -t from rfl]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E S H : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ}
  {U U' : ι → C}

/-- The disjoint union of two fillings. -/
def unionCobordism (A : DecoratedCobordism DecoratedSurface.empty S)
    (B : DecoratedCobordism DecoratedSurface.empty H) :
    DecoratedCobordism (DecoratedSurface.empty.sum DecoratedSurface.empty) (S.sum H) :=
  ⟨A.toBordismB.sum B.toBordismB, A.graph.juxtapose B.graph (δ := 1 / 8) ⟨by norm_num, le_rfl⟩,
    A.weight + B.weight⟩

/-- The disjoint union of two fillings, read from the empty surface. -/
def unionFilling (A : DecoratedCobordism DecoratedSurface.empty S)
    (B : DecoratedCobordism DecoratedSurface.empty H) :
    DecoratedCobordism DecoratedSurface.empty (S.sum H) :=
  (unionCobordism A B).relabelIn (SurfaceIso.emptySum DecoratedSurface.empty).symm

/-- The ribbons of the disjoint union under a map. -/
theorem unionFilling_figure_map_fst {A : DecoratedCobordism DecoratedSurface.empty S}
    {B : DecoratedCobordism DecoratedSurface.empty H} {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z]
    {R : (unionFilling A B).toBordismB.carrier → Z}
    (hR : ∀ z ∈ (unionFilling A B).graph.figure.1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) R z.1) :
    ((unionFilling A B).graph.figure.map R).1 =
      (A.graph.figure.map (R ∘ Sum.inl)).1 ∪ (B.graph.figure.map (R ∘ Sum.inr)).1 := by
  have h : (unionFilling A B).graph.figure.1 = _ :=
    A.graph.figure_juxtapose_fst B.graph (δ := 1 / 8) ⟨by norm_num, le_rfl⟩
  have h₁ := BordismFigure.map_map_of_mem
    (Sum.inl : A.toBordismB.carrier → (A.toBordismB.sum B.toBordismB).carrier) R A.graph.figure
    (fun z _ => (isLocalDiffeomorphAt_inl _).mdifferentiableAt (n := ∞) (by simp))
    fun z hz => hR _ (h.ge (Or.inl ⟨z, hz, rfl⟩))
  have h₂ := BordismFigure.map_map_of_mem
    (Sum.inr : B.toBordismB.carrier → (A.toBordismB.sum B.toBordismB).carrier) R B.graph.figure
    (fun z _ => (isLocalDiffeomorphAt_inr _).mdifferentiableAt (n := ∞) (by simp))
    fun z hz => hR _ (h.ge (Or.inr ⟨z, hz, rfl⟩))
  exact (congrArg (fun V => (BordismFigure.map R (V, ∅)).1) h).trans ((image_union _ _ _).trans
    (congrArg₂ _ (congrArg Prod.fst h₁) (congrArg Prod.fst h₂)))

/-- The coupons of the disjoint union under a map. -/
theorem unionFilling_figure_map_snd {A : DecoratedCobordism DecoratedSurface.empty S}
    {B : DecoratedCobordism DecoratedSurface.empty H} {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z]
    {R : (unionFilling A B).toBordismB.carrier → Z} :
    ((unionFilling A B).graph.figure.map R).2 =
      (A.graph.figure.map (R ∘ Sum.inl)).2 ∪ (B.graph.figure.map (R ∘ Sum.inr)).2 := by
  have h : (unionFilling A B).graph.figure.2 = _ :=
    A.graph.figure_juxtapose_snd B.graph (δ := 1 / 8) ⟨by norm_num, le_rfl⟩
  refine (congrArg (fun V => (BordismFigure.map R (∅, V)).2) h).trans ((image_union _ _ _).trans ?_)
  exact congrArg₂ _ (image_image _ _ _) (image_image _ _ _)

variable {T : TwiceCut E f ε U U' S H} {A : DecoratedCobordism DecoratedSurface.empty S}
  {B : DecoratedCobordism DecoratedSurface.empty H}
  {X₁ : DecoratedCobordism DecoratedSurface.empty T.middle}
  {X : DecoratedCobordism DecoratedSurface.empty E}
  {Q₂ : A.toBordismB.carrier ⊕ B.toBordismB.carrier → X₁.toBordismB.carrier}
  {Q₁ : X₁.toBordismB.carrier → X.toBordismB.carrier}

section Second

variable (h₂ : IsCutAbsorption (E := T.middle) T.second.toPieces (unionFilling A B) X₁ Q₂)
include h₂

/-- What is left of `E` stays at the end. -/
theorem second_rest {x : E.surface.carrier} (hx : x ∉ equators f) :
    Q₂ (Sum.inl (A.toBordismB.outEnd (T.rest x))) = X₁.toBordismB.outEnd (T.first.rest x) := by
  have h := h₂.outEnd _ (T.rest_notMem hx)
  rw [← h]
  exact congrArg (fun y => Q₂ ((unionFilling A B).toBordismB.outEnd y)) (T.second_rest x hx).symm

/-- The upper hemispheres stay at the end. -/
theorem second_upper {i : ι} {u : S2} (hu : u ∈ polarCap ε true) :
    Q₂ (Sum.inl (A.toBordismB.outEnd (T.cap i true u))) =
      X₁.toBordismB.outEnd (T.first.cap i true u) := by
  have h := h₂.outEnd _ (T.upper_notMem (i := i) hu)
  rw [← h]
  exact congrArg (fun y => Q₂ ((unionFilling A B).toBordismB.outEnd y)) (T.second_upper i u hu).symm

/-- The southern hemispheres of the spheres stay at the end. -/
theorem second_south {i : ι} {u : S2} (hu : height u ≤ 0) :
    Q₂ (Sum.inr (B.toBordismB.outEnd (T.sphere i u))) =
      X₁.toBordismB.outEnd (T.first.cap i false u) := by
  have hlt : ∀ v, height v < 0 → Q₂ (Sum.inr (B.toBordismB.outEnd (T.sphere i v))) =
      X₁.toBordismB.outEnd (T.first.cap i false v) := fun v hv => by
    have h := h₂.outEnd _ (T.lower_notMem (i := i) (mem_polarCap_of_nonneg T.first.width.1 (by
      simpa [side] using hv.le)) hv.ne)
    rw [← h]
    exact congrArg (fun y => Q₂ ((unionFilling A B).toBordismB.outEnd y))
      (T.second_south i v hv).symm
  rcases lt_or_eq_of_le hu with hu | hu
  · exact hlt u hu
  · refine eq_of_eq_below hu ?_ ?_ hlt
    · exact ((h₂.continuous.comp continuous_inr).comp
        B.toBordismB.outEnd.continuous).continuousAt.comp (T.isSpheres.oriented i u).1.continuousAt
    · exact X₁.toBordismB.outEnd.continuous.continuousAt.comp (T.first.cap_oriented i false u
        (mem_polarCap_of_nonneg T.first.width.1 (by simp [hu]))).1.continuousAt

/-- In the second cobordism the lower hemispheres of `S` are identified with the northern
hemispheres of the spheres. -/
theorem second_eq_iff {a b : A.toBordismB.carrier ⊕ B.toBordismB.carrier} :
    Q₂ a = Q₂ b ↔ a = b ∨ ∃ i u, height u ≤ 0 ∧
      ((a = Sum.inl (A.toBordismB.outEnd (T.cap i false u)) ∧
          b = Sum.inr (B.toBordismB.outEnd (T.sphere i (mirror u)))) ∨
        (b = Sum.inl (A.toBordismB.outEnd (T.cap i false u)) ∧
          a = Sum.inr (B.toBordismB.outEnd (T.sphere i (mirror u))))) := by
  have hlow : ∀ i u, height u ≤ 0 → (unionFilling A B).toBordismB.outEnd
      (T.second.cap i true (halfTurn u)) = Sum.inl (A.toBordismB.outEnd (T.cap i false u)) :=
    fun i u hu => congrArg (unionFilling A B).toBordismB.outEnd (T.second_lower i u
      (mem_polarCap_of_nonneg T.first.width.1 (by simpa [side] using hu)))
  have hnorth : ∀ i u, height u ≤ 0 → (unionFilling A B).toBordismB.outEnd
      (T.second.cap i false (mirror (halfTurn u))) =
        Sum.inr (B.toBordismB.outEnd (T.sphere i (mirror u))) := fun i u hu => by
    have e : mirror (halfTurn u) = halfTurn (mirror u) := spacePoint_injective (by
      simp [spacePoint_mirror, spacePoint_halfTurn, DefectTQFT.FRS.flipZ])
    rw [e]
    exact congrArg (unionFilling A B).toBordismB.outEnd (T.second_north i (mirror u) (by
      rw [height_mirror]
      linarith [T.first.width.1]))
  refine (h₂.eq_iff a b).trans (or_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨i, u, hu, h⟩
    have hu' : height (halfTurn u) ≤ 0 := by simpa using hu
    refine ⟨i, halfTurn u, hu', ?_⟩
    rw [← hlow i _ hu', ← hnorth i _ hu', halfTurn_halfTurn]
    exact h
  · rintro ⟨i, u, hu, h⟩
    refine ⟨i, halfTurn u, by simpa using hu, ?_⟩
    rw [← hlow i _ hu, ← hnorth i _ hu] at h
    exact h

/-- Near the marked points of the surface after the first cut the collar is kept. -/
theorem eventually_second_outCollar {y : T.middle.surface.carrier} {s : Bool} {v : _} {V : C}
    (hy : HasMark T.middle y s v V) {W : Type*} [TopologicalSpace W]
    {g : W → EuclideanHalfSpace 1 × T.middle.surface.carrier} {w : W} (hg : ContinuousAt g w)
    (hw : g w = (halfLineMk 0, y)) : ∀ᶠ z in 𝓝 w, Q₂ ((unionFilling A B).toBordismB.outCollar
      ((g z).1, T.second.rest (g z).2)) = X₁.toBordismB.outCollar (g z) := by
  obtain ⟨m, hm, rfl, -⟩ := hy
  exact hg.eventually (hw ▸ h₂.outCollar m hm)

/-- At the northern hemispheres the map follows the two sides of the first cut. -/
theorem second_twoSided_true (i : ι) : T.first.toPieces.twoSided X₁ i
    =ᶠ[𝓝 (0, ofSpace (pole true))] Q₂ ∘ T.twoSided A B i true := by
  have hε := T.first.width.1
  have hm : mirror (ofSpace (pole true)) = ofSpace (pole false) := spacePoint_injective (by
    rw [spacePoint_mirror, spacePoint_ofSpace_of_sqLength (sqLength_pole _),
      spacePoint_ofSpace_of_sqLength (sqLength_pole _)]
    simp [pole, DefectTQFT.FRS.flipZ])
  have key : ∀ {b : Bool} {g : S2 → S2}, ContinuousAt g (ofSpace (pole true)) →
      g (ofSpace (pole true)) = ofSpace (pole b) → ∀ᶠ z in 𝓝 ((0 : ℝ), ofSpace (pole true)),
        Q₂ ((unionFilling A B).toBordismB.outCollar (halfLineMk (collarDepth |z.1|),
          T.second.rest (T.first.cap i b (g z.2)))) =
            X₁.toBordismB.outCollar (halfLineMk (collarDepth |z.1|), T.first.cap i b (g z.2)) := by
    intro b g hg hb
    have hc : ContinuousAt (T.first.cap i b) (g (ofSpace (pole true))) :=
      hb ▸ (T.first.cap_oriented i b _ (pole_mem_polarCap hε b)).1.continuousAt
    refine eventually_second_outCollar h₂ (T.first.marks_new i b)
      (g := fun z : ℝ × S2 => (halfLineMk (collarDepth |z.1|), T.first.cap i b (g z.2)))
      (ContinuousAt.prodMk ?_ ?_) (Prod.ext ?_ ?_)
    · exact continuous_halfLineMk.continuousAt.comp
        ((continuous_fst.abs.continuousAt).div (by fun_prop) (by simp))
    · have h1 : ContinuousAt (fun z : ℝ × S2 => g z.2) ((0 : ℝ), ofSpace (pole true)) :=
        ContinuousAt.comp (g := g) (f := Prod.snd) hg continuousAt_snd
      exact ContinuousAt.comp (g := T.first.cap i b) hc h1
    · simp [collarDepth]
    · exact congrArg (T.first.cap i b) hb
  filter_upwards [key (b := true) continuousAt_id rfl, key (b := false)
    contMDiff_mirror.continuous.continuousAt hm,
    (isOpen_lt continuous_const (continuous_height.comp continuous_snd)).mem_nhds
      (show 0 < height ((0 : ℝ), ofSpace (pole true)).2 from TwiceCut.north_pole_pos)]
    with z hz hz' h0
  have h0 : 0 < height z.2 := h0
  rw [Function.comp_apply]
  unfold TwiceCut.twoSided CutPieces.twoSided
  split_ifs with ht
  · rw [T.second_south i _ (by simpa using h0)] at hz'
    exact hz'.symm
  · rw [id, T.second_upper i _ (mem_polarCap_of_nonneg hε (by simpa [side] using h0.le))] at hz
    exact hz.symm

/-- The two sides of a southern hemisphere form a local diffeomorphism. -/
theorem second_across (i : ι) : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
    (Q₂ ∘ T.twoSided A B i false) (0, ofSpace (pole false)) := by
  have hε := T.first.width.1
  have hturn : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) ∞
      (Prod.map id halfTurn : ℝ × S2 → ℝ × S2) (0, ofSpace (pole false)) :=
    ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph _).prodMap
      ((⟨⟨halfTurn, halfTurn, halfTurn_halfTurn, halfTurn_halfTurn⟩, contMDiff_halfTurn,
        contMDiff_halfTurn⟩ : Diffeomorph (𝓡 2) (𝓡 2) S2 S2 ∞).isLocalDiffeomorph _)
  have h := h₂.across i (halfTurn (ofSpace (pole false))) (by
    rw [height_halfTurn]
    linarith [TwiceCut.south_pole_lt])
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hturn.comp _ _ h) ?_
  filter_upwards [(isOpen_lt (continuous_height.comp continuous_snd) continuous_const).mem_nhds
    (show height ((0 : ℝ), ofSpace (pole false)).2 < 0 from TwiceCut.south_pole_lt)] with z h0
  have h0 : height z.2 < 0 := h0
  refine congrArg Q₂ ?_
  unfold TwiceCut.twoSided CutPieces.twoSided
  simp only [Prod.map_fst, Prod.map_snd, id]
  split_ifs with ht
  · have e : mirror (halfTurn z.2) = halfTurn (mirror z.2) := spacePoint_injective (by
      simp [spacePoint_mirror, spacePoint_halfTurn, DefectTQFT.FRS.flipZ])
    rw [e]
    exact congrArg (fun y => (unionFilling A B).toBordismB.outCollar (_, y))
      (T.second_north i (mirror z.2) (by
        rw [height_mirror]
        linarith))
  · exact congrArg (fun y => (unionFilling A B).toBordismB.outCollar (_, y)) (T.second_lower i z.2
      (mem_polarCap_of_nonneg hε (by simpa [side] using h0.le)))

/-- The southern poles become inner points. -/
theorem second_isInteriorPoint (i : ι) : (𝓡∂ (2 + 1)).IsInteriorPoint
    (Q₂ (Sum.inl (A.toBordismB.outEnd (T.cap i false (ofSpace (pole false)))))) := by
  have h := ((second_across h₂ i).isInteriorPoint_iff (by simp)).1
    BoundarylessManifold.isInteriorPoint
  have e : T.twoSided A B i false (0, ofSpace (pole false)) =
      Sum.inl (A.toBordismB.outCollar (halfLineMk 0, T.cap i false (ofSpace (pole false)))) := by
    simp [TwiceCut.twoSided, collarDepth]
  rwa [Function.comp_apply, e] at h

end Second

section Both

variable (h₂ : IsCutAbsorption (E := T.middle) T.second.toPieces (unionFilling A B) X₁ Q₂)
  (h₁ : IsCutAbsorption T.first.toPieces X₁ X Q₁)
include h₂ h₁

/-- Glued points go to one point. -/
theorem comp_eq_of_isGlued {a b : A.toBordismB.carrier ⊕ B.toBordismB.carrier}
    (h : T.IsGlued A B a b) : Q₁ (Q₂ a) = Q₁ (Q₂ b) := by
  obtain ⟨i, s, u, hu, rfl, rfl⟩ := h
  cases s
  · exact congrArg Q₁ ((second_eq_iff h₂).2
      (Or.inr ⟨i, u, by simpa [side] using hu, Or.inl ⟨rfl, rfl⟩⟩))
  · have hu' : 0 ≤ height u := by simpa [side] using hu
    rw [second_upper h₂ (mem_polarCap_of_nonneg T.first.width.1 hu), second_south h₂ (by simpa)]
    exact (h₁.eq_iff _ _).2 (Or.inr ⟨i, u, hu', Or.inl ⟨rfl, rfl⟩⟩)

/-- The points that are identified in the composite. -/
theorem comp_eq_iff (a b : A.toBordismB.carrier ⊕ B.toBordismB.carrier) :
    Q₁ (Q₂ a) = Q₁ (Q₂ b) ↔
      ∃ c, (a = c ∨ T.IsGlued A B a c) ∧ (b = c ∨ T.IsGlued A B b c) := by
  constructor
  · -- the two hemispheres of a circle after the first cut
    have key : ∀ {a b : A.toBordismB.carrier ⊕ B.toBordismB.carrier} {i : ι} {u : S2},
        0 ≤ height u → Q₂ a = X₁.toBordismB.outEnd (T.first.cap i true u) →
        Q₂ b = X₁.toBordismB.outEnd (T.first.cap i false (mirror u)) →
        ∃ c, T.IsGlued A B a c ∧ (b = c ∨ T.IsGlued A B b c) := by
      intro a b i u hu ha hb
      have hu' := mem_polarCap_of_nonneg (b := true) T.first.width.1 (by simpa [side] using hu)
      refine ⟨Sum.inr (B.toBordismB.outEnd (T.sphere i (mirror u))), ⟨i, true, u, by
        simpa [side] using hu, ?_, rfl⟩, ?_⟩
      · rw [← second_upper h₂ hu'] at ha
        rcases (second_eq_iff h₂).1 ha with h | ⟨j, w, hw, ⟨-, h⟩ | ⟨h, -⟩⟩
        · exact h
        · exact absurd h (by simp)
        · have := (T.pieces.cap_injective i j true false u hu' w (mem_polarCap_of_nonneg
            T.first.width.1 (by simpa [side] using hw))
              (Prod.ext_iff.1 (A.toBordismB.injective_outCollar
                (Sum.inl_injective h))).2).2.1
          exact Bool.noConfusion this
      · rw [← second_south h₂ (by simpa using hu)] at hb
        rcases (second_eq_iff h₂).1 hb with h | ⟨j, w, hw, ⟨h, h'⟩ | ⟨h, -⟩⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, false, w, by simpa [side] using hw, h, h'⟩
        · exact absurd h (by simp)
    intro h
    rcases (h₁.eq_iff _ _).1 h with h | ⟨i, u, hu, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
    · rcases (second_eq_iff h₂).1 h with h | ⟨i, u, hu, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
      · exact ⟨b, Or.inl h, Or.inl rfl⟩
      · exact ⟨b, Or.inr ⟨i, false, u, by simpa [side] using hu, ha, hb⟩, Or.inl rfl⟩
      · exact ⟨a, Or.inl rfl, Or.inr ⟨i, false, u, by simpa [side] using hu, hb, ha⟩⟩
    · obtain ⟨c, hc, hc'⟩ := key hu ha hb
      exact ⟨c, Or.inr hc, hc'⟩
    · obtain ⟨c, hc, hc'⟩ := key hu hb ha
      exact ⟨c, hc', Or.inr hc⟩
  · rintro ⟨c, ha, hb⟩
    have h : ∀ {a}, a = c ∨ T.IsGlued A B a c → Q₁ (Q₂ a) = Q₁ (Q₂ c) := fun ha =>
      ha.elim (fun e => e ▸ rfl) (comp_eq_of_isGlued h₂ h₁)
    exact (h ha).trans (h hb).symm

/-- Near the marked points of `E` the collar is kept. -/
theorem comp_outCollar {m : MarkedPoint C E.surface} (hm : m ∈ E.marks) :
    ∀ᶠ p in 𝓝 (halfLineMk 0, m.pt), Q₁ (Q₂ (Sum.inl (A.toBordismB.outCollar (p.1, T.rest p.2)))) =
      X.toBordismB.outCollar p := by
  have hn := T.first.marks_notMem m hm
  have hc : ContinuousAt (fun p : EuclideanHalfSpace 1 × E.surface.carrier =>
      (p.1, T.first.rest p.2)) (halfLineMk 0, m.pt) :=
    continuousAt_fst.prodMk ((T.first.rest_oriented _ hn).1.continuousAt.comp
      (x := ((halfLineMk 0, m.pt) : EuclideanHalfSpace 1 × E.surface.carrier)) continuousAt_snd)
  filter_upwards [h₁.outCollar m hm, eventually_second_outCollar h₂ (T.first.marks_old m hm) hc rfl,
    continuousAt_snd.eventually (T.first.toPieces.isClosed_equators.isOpen_compl.mem_nhds hn)]
    with p h h' hp
  exact (congrArg Q₁ ((congrArg (fun y => Q₂ ((unionFilling A B).toBordismB.outCollar (p.1, y)))
    (T.second_rest _ hp).symm).trans h')).trans h

/-- Off the boundary the map is a local diffeomorphism. -/
theorem comp_isLocalDiffeomorphAt {a : A.toBordismB.carrier ⊕ B.toBordismB.carrier}
    (ha : a ∉ (𝓡∂ (2 + 1)).boundary (A.toBordismB.carrier ⊕ B.toBordismB.carrier)) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (Q₁ ∘ Q₂) a := by
  have h := h₂.isLocalDiffeomorphAt a ha
  exact h.comp _ _ (h₁.isLocalDiffeomorphAt _ fun hb => ha ((h.isBoundaryPoint_iff (by simp)).2 hb))

/-- The ribbons are kept, off the points where they cross the hemispheres. -/
theorem comp_figure_fst : {z ∈ X.graph.figure.1 | ∀ i s,
      z.1 ≠ (Q₁ ∘ Q₂) (Sum.inl (A.toBordismB.outEnd (T.cap i s (ofSpace (pole s)))))} =
    (A.graph.figure.map ((Q₁ ∘ Q₂) ∘ Sum.inl)).1 ∪
      (B.graph.figure.map ((Q₁ ∘ Q₂) ∘ Sum.inr)).1 := by
  have hε := T.first.width.1
  -- the figures do not meet the boundary
  have hin : ∀ {R S : DecoratedSurface C} {W : DecoratedCobordism R S}, ∀ z ∈ W.graph.figure.1,
      z.1 ∉ (𝓡∂ (2 + 1)).boundary W.toBordismB.carrier := fun {R S W} z hz h => by
    rw [BordismB.boundary_eq] at h
    exact h.elim (W.graph.fst_mem_of_mem_figure hz).2.1 (W.graph.fst_mem_of_mem_figure hz).2.2
  have hd₂ : ∀ z ∈ (unionFilling A B).graph.figure.1,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ Q₂ z.1 := fun z hz =>
    h₂.isLocalDiffeomorphAt _ (hin z hz)
  have hd₁ : ∀ z ∈ (unionFilling A B).graph.figure.1,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ Q₁ (Q₂ z.1) := fun z hz =>
    h₁.isLocalDiffeomorphAt _ fun hb => hin z hz (((hd₂ z hz).isBoundaryPoint_iff (by simp)).2 hb)
  have h := unionFilling_figure_map_fst (A := A) (B := B) (R := Q₁ ∘ Q₂) fun z hz =>
    ((hd₂ z hz).comp _ _ (hd₁ z hz)).mdifferentiableAt (by simp)
  refine Eq.trans ?_ ((congrArg Prod.fst (BordismFigure.map_map_of_mem Q₂ Q₁ _
    (fun z hz => (hd₂ z hz).mdifferentiableAt (by simp))
    fun z hz => (hd₁ z hz).mdifferentiableAt (by simp))).trans h)
  -- the southern poles are inner points of the first surface
  have hp : ∀ {i w}, Q₁ w = Q₁ (Q₂ (Sum.inl (A.toBordismB.outEnd
      (T.cap i false (ofSpace (pole false)))))) → w = Q₂ (Sum.inl (A.toBordismB.outEnd
        (T.cap i false (ofSpace (pole false))))) := by
    intro i w hw
    have hb : ∀ y, Q₂ (Sum.inl (A.toBordismB.outEnd (T.cap i false (ofSpace (pole false))))) ≠
        X₁.toBordismB.outEnd y := fun y hy => by
      refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (second_isInteriorPoint h₂ i) ?_
      show _ ∈ (𝓡∂ (2 + 1)).boundary X₁.toBordismB.carrier
      rw [BordismB.boundary_eq, hy]
      exact Or.inr ((mem_image_collar_zero_iff _ _).2 ⟨y, rfl⟩)
    rcases (h₁.eq_iff _ _).1 hw with h | ⟨j, u, -, ⟨-, h⟩ | ⟨h, -⟩⟩
    exacts [h, absurd h (hb _), absurd h (hb _)]
  have hlow : ∀ i, Q₂ ((unionFilling A B).toBordismB.outEnd
      (T.second.cap i true (ofSpace (pole true)))) =
        Q₂ (Sum.inl (A.toBordismB.outEnd (T.cap i false (ofSpace (pole false))))) := fun i => by
    have := T.second_lower i _ (pole_mem_polarCap hε false)
    rw [halfTurn_pole] at this
    exact congrArg (fun y => Q₂ ((unionFilling A B).toBordismB.outEnd y)) this
  have hup := fun i => second_upper h₂ (i := i) (pole_mem_polarCap hε true)
  ext z
  constructor
  · rintro ⟨hz, hc⟩
    obtain ⟨w, hw, rfl⟩ := h₁.figure_fst.le ⟨hz, fun i => (hup i) ▸ hc i true⟩
    exact ⟨w, h₂.figure_fst.le ⟨hw, fun i e => hc i false (congrArg Q₁ (e.trans (hlow i)))⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hw, hc⟩ := h₂.figure_fst.ge hw
    obtain ⟨hz, hc'⟩ := h₁.figure_fst.ge ⟨w, hw, rfl⟩
    refine ⟨hz, fun i s => ?_⟩
    cases s
    · exact fun e => hc i ((hp e).trans (hlow i).symm)
    · exact fun e => hc' i (e.trans (congrArg Q₁ (hup i)))

/-- **Both cobordisms are absorbed.** -/
theorem isBallAbsorption_comp : IsBallAbsorption T A B X (Q₁ ∘ Q₂) where
  continuous := h₁.continuous.comp h₂.continuous
  surjective := h₁.surjective.comp h₂.surjective
  eq_iff := comp_eq_iff h₂ h₁
  outEnd x hx := (congrArg Q₁ (second_rest h₂ hx)).trans (h₁.outEnd x hx)
  outCollar m hm := comp_outCollar h₂ h₁ hm
  isLocalDiffeomorphAt_inl a ha := isLocalDiffeomorphAt_comp_inl_iff.2
    (comp_isLocalDiffeomorphAt h₂ h₁ fun h => ha (by
      rw [ModelWithCorners.boundary_disjointUnion] at h
      simpa using h))
  isLocalDiffeomorphAt_inr a ha := isLocalDiffeomorphAt_comp_inr_iff.2
    (comp_isLocalDiffeomorphAt h₂ h₁ fun h => ha (by
      rw [ModelWithCorners.boundary_disjointUnion] at h
      simpa using h))
  across i s := by
    cases s
    · exact (second_across h₂ i).comp _ _ (h₁.isLocalDiffeomorphAt _
        ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
          (((second_across h₂ i).isInteriorPoint_iff (by simp)).1
            BoundarylessManifold.isInteriorPoint)))
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (h₁.across i (ofSpace (pole true)) TwiceCut.north_pole_pos)
        ((second_twoSided_true h₂ i).fun_comp Q₁)
  figure_fst := comp_figure_fst h₂ h₁
  figure_snd := h₁.figure_snd.trans
    ((congrArg (fun V => (BordismFigure.map Q₁ (∅, V)).2) h₂.figure_snd).trans
      ((image_image _ _ _).trans (unionFilling_figure_map_snd (R := Q₁ ∘ Q₂))))

end Both

/-- **A filling of `S` and a filling of the spheres are mapped onto their composite with the two
cobordisms back to `E`**, so that just the hemispheres are identified and orientations are kept. -/
theorem exists_isBallAbsorption (T : TwiceCut E f ε U U' S H)
    (A : DecoratedCobordism DecoratedSurface.empty S)
    (B : DecoratedCobordism DecoratedSurface.empty H) :
    ∃ (X : DecoratedCobordism DecoratedSurface.empty E)
      (Q : A.toBordismB.carrier ⊕ B.toBordismB.carrier → X.toBordismB.carrier),
      IsComposite T A B X ∧ IsBallAbsorption T A B X Q ∧
        ∀ a ∉ (𝓡∂ (2 + 1)).boundary A.toBordismB.carrier,
          A.toBordismB.orientation.PreservesAt X.toBordismB.orientation (Q ∘ Sum.inl) a := by
  obtain ⟨X₁, hX₁⟩ := (unionFilling A B).exists_isGluing T.second.cobordism
  obtain ⟨X, hX⟩ := X₁.exists_isGluing T.first.cobordism
  obtain ⟨Q₂, h₂, o₂⟩ := exists_oriented_absorption T.second.isCobordism hX₁
  obtain ⟨Q₁, h₁, o₁⟩ := exists_oriented_absorption T.first.isCobordism hX
  have hδ : (1 / 8 : ℝ) ∈ Ioc (0 : ℝ) (1 / 8) := ⟨by norm_num, le_rfl⟩
  refine ⟨X, Q₁ ∘ Q₂, ⟨unionCobordism A B, X₁, ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _,
    A.graph.figure_juxtapose_fst B.graph hδ, A.graph.figure_juxtapose_snd B.graph hδ, rfl⟩,
    hX₁, hX⟩, isBallAbsorption_comp h₂ h₁, fun a ha => ?_⟩
  have ha' : Sum.inl a ∉ (𝓡∂ (2 + 1)).boundary (A.toBordismB.carrier ⊕ B.toBordismB.carrier) := by
    rw [ModelWithCorners.boundary_disjointUnion]
    simpa using ha
  have hl := h₂.isLocalDiffeomorphAt _ ha'
  have hb := fun hb => ha' ((hl.isBoundaryPoint_iff (by simp)).2 hb)
  exact (Orientation.preservesAt_comp_inl_iff _ B.toBordismB.orientation _ _ a).2
    (Orientation.PreservesAt.comp (o₁ _ hb) (o₂ _ ha')
      ((h₁.isLocalDiffeomorphAt _ hb).mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp)))

end FurtherNotions.FRSGluing

end
