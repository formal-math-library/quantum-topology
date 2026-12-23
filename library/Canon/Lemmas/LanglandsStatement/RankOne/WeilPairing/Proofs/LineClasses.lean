import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints
import Canon.Lemmas.LanglandsSpectral.RK1.LineBundleMaps.Proofs.ClassifyingGenerator
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.ClassifiedLines
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.LinesMap
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.Proofs.PairClasses

/-!
# Lines are determined by the classes of their line bundles

A generating line bundle on the stack of lines turns lines on a prestack in groupoids into line
bundles.  Two lines whose line bundles are isomorphic are isomorphic: at the points where both have
generators they are maps to the trivial torsors of the multiplicative group, which are determined by
the line bundle, and these points cover the prestack.

## Main definitions

* `LanglandsStatement.StackLine.HasGenerator`: the points at which a line has a generator.

## Main results

* `LanglandsStatement.StackLine.isClassifyingStack_torsorPoints`: the stack of lines is the
  classifying stack of the multiplicative group.
* `LanglandsStatement.StackLine.nonempty_iso_of_bundleClass_eq`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat

/-- Sets of vertices closed under targets of edges are seen on the source of a left anodyne map. -/
theorem InfinityCat.mem_of_leftAnodyne {A B : SSet.{u}} {i : A ⟶ B} (hi : leftAnodyne i)
    {P : Set (B _⦋0⦌)} (hP : ∀ x y, Edge x y → x ∈ P → y ∈ P) (h : ∀ a, i.app _ a ∈ P)
    (b : B _⦋0⦌) : b ∈ P := by
  have := hi _ (leftFibrations_fullSubcomplex_ι P hP)
  have sq : CommSq (Subcomplex.lift i (range_le_fullSubcomplex _ h)) i (fullSubcomplex B P).ι
    (𝟙 B) := ⟨by rw [Subcomplex.lift_ι, Category.comp_id]⟩
  exact (congrArg (· ∈ P)
    (ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right (op ⦋0⦌)) b)).mp
      ((vertex_mem_fullSubcomplex_iff _).1 (sq.lift.app _ b).2)

namespace LanglandsStatement.StackLine

open ActedFunctor ClassicalPrestack SatakeTheory.DerivedFoundations LanglandsSpectral.LineBundleMaps
  LanglandsSpectral.RankOne

section Generators

variable {k : Type u} [CommRing k] {V : ClassicalPrestack k} (M N : StackLine V)

/-- The points at which a line has a generator, the image of the unit of the ground ring. -/
def HasGenerator : ObjectProperty V.obj := fun v =>
  Nonempty ((classifyingToLines k).obj (⟨CommAlgCat.of k k, PUnit.unit⟩ : QuotientPoint _) ⟶
    M.toLines.obj v)

variable {M} in
/-- The image of a generator is a generator. -/
theorem HasGenerator.map {v w : V.obj} (φ : v ⟶ w) (h : M.HasGenerator v) : M.HasGenerator w :=
  Nonempty.map (· ≫ M.toLines.map φ) h

/-- A base change of the value of a line at a point is its value at an image of the point. -/
theorem exists_toLines_map_eq {v : V.obj} {P : (linePrestack k).obj} (m : M.toLines.obj v ⟶ P) :
    ∃ (w : V.obj) (φ : v ⟶ w) (χ : P ⟶ M.toLines.obj w),
      m ≫ χ = M.toLines.map φ ∧ IsIso ((linePrestack k).p.map χ) := by
  have key {S : CommAlgCat.{u} k} (σ : V.p.obj v ⟶ S) : ∃ (w : V.obj) (φ : v ⟶ w)
      (i : S ⟶ V.p.obj w), σ ≫ i = V.p.map φ ∧ IsIso i := by
    obtain ⟨w, φ, hφ⟩ := V.exists_lift v σ
    obtain rfl := IsHomLift.codomain_eq V.p σ φ
    exact ⟨w, φ, 𝟙 _, (Category.comp_id σ).trans (IsHomLift.eq_of_isHomLift V.p σ φ),
      inferInstance⟩
  obtain ⟨w, φ, i, hi, hi'⟩ := key ((linePrestack k).p.map m)
  obtain ⟨χ, ⟨hχ, h⟩, -⟩ := (linePrestack k).existsUnique_factor m (M.toLines.map φ) i hi
  exact ⟨w, φ, χ, h, hχ ▸ hi'⟩

/-- A line has a generator over an étale covering of each point. -/
theorem exists_hom_hasGenerator (v : V.obj) : ∃ (w : V.obj) (φ : v ⟶ w),
    ((V.p.map φ).hom.toRingHom.Etale ∧ (V.p.map φ).hom.toRingHom.FaithfullyFlat) ∧
      M.HasGenerator w := by
  obtain ⟨x, m, he, hf⟩ := exists_hom_classifyingToLines (M.toLines.obj v)
  obtain ⟨w, φ, χ, h, hχ⟩ := M.exists_toLines_map_eq m
  have hb := ConcreteCategory.bijective_of_isIso ((linePrestack k).p.map χ)
  have hm : V.p.map φ = (linePrestack k).p.map m ≫ (linePrestack k).p.map χ :=
    (congrArg (linePrestack k).p.map h.symm).trans ((linePrestack k).p.map_comp m χ)
  refine ⟨w, φ, ?_, ⟨(classifyingToLines k).map
    (⟨CommAlgCat.ofHom (Algebra.ofId k _), 1, rfl⟩ : QuotientPoint.Hom _ _) ≫ χ⟩⟩
  rw [hm]
  exact ⟨RingHom.Etale.stableUnderComposition _ _ he (.of_bijective hb),
    RingHom.FaithfullyFlat.stableUnderComposition _ _ hf (.of_bijective hb)⟩

/-- Two lines have generators over an étale covering of each point. -/
theorem exists_hom_hasGenerator_pair (v : V.obj) : ∃ (w : V.obj) (φ : v ⟶ w),
    ((V.p.map φ).hom.toRingHom.Etale ∧ (V.p.map φ).hom.toRingHom.FaithfullyFlat) ∧
      M.HasGenerator w ∧ N.HasGenerator w := by
  obtain ⟨w, φ, h, hM⟩ := M.exists_hom_hasGenerator v
  obtain ⟨w', φ', h', hN⟩ := N.exists_hom_hasGenerator w
  refine ⟨w', φ ≫ φ', ?_, hM.map φ', hN⟩
  rw [V.p.map_comp]
  exact ⟨RingHom.Etale.stableUnderComposition _ _ h.1 h'.1,
    RingHom.FaithfullyFlat.stableUnderComposition _ _ h.2 h'.2⟩

end Generators

attribute [local instance] DivisionRing.toRatAlgebra

section Torsors

variable {k : Type u} [Field k] {V : ClassicalPrestack k}

/-- The trivial torsors of the multiplicative group as points of a prestack under the prestack of
lines. -/
abbrev torsorPoints {Z : Prestack k} (j : (linePrestack k).toPrestack ⟶ Z) :
    classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj :=
  animatedPointsMap (classifyingToLines k) ≫ (linePrestack k).toPrestackUnit ≫ j.hom

variable {Z : Prestack k} {j : (linePrestack k).toPrestack ⟶ Z}

/-- Lines with generators are points in the component of the trivial torsor. -/
theorem toPrestackMap_comp_mem_componentSet
    {F : V.toBasedCategory ⥤ᵇ (linePrestack k).toBasedCategory}
    (hF : ∀ v, Nonempty ((classifyingToLines k).obj
      (⟨CommAlgCat.of k k, PUnit.unit⟩ : QuotientPoint _) ⟶ F.obj v))
    (y : V.toPrestack.points _⦋0⦌) : (Hom.points (toPrestackMap F ≫ j)).app (op ⦋0⦌) y ∈
      componentSet Z.obj (torsorVertex _ (torsorPoints j)) := by
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  have : Quasicategory Z.points := quasicategory_of_innerFibration Z.proj
  refine mem_of_leftAnodyne (leftFactorization.hi (Arrow.mk V.animatedPoints.hom))
    (P := {y | (Hom.points (toPrestackMap F ≫ j)).app (op ⦋0⦌) y ∈ componentSet Z.obj _})
    (fun x y e hx => mem_componentSet_of_edge hx (e.map _)) (fun v => ?_) y
  obtain ⟨v, rfl⟩ := nerveEquiv.symm.surjective v
  obtain ⟨f⟩ := hF v
  let g := ((linePrestack k).toPrestackUnit ≫ j.hom).left
  have e : V.toPrestackUnit ≫ (toPrestackMap F ≫ j).hom =
      animatedPointsMap F ≫ (linePrestack k).toPrestackUnit ≫ j.hom :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j.hom) (toPrestackUnit_naturality F)).trans
      (Category.assoc _ _ _))
  have h : (Hom.points (toPrestackMap F ≫ j)).app (op ⦋0⦌)
      (V.toPrestackUnit.left.app (op ⦋0⦌) (nerveEquiv.symm v)) =
        g.app (op ⦋0⦌) (nerveEquiv.symm (F.obj v)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg CommaMorphism.left e) (op ⦋0⦌))
      (nerveEquiv.symm v)).trans (congrArg (g.app (op ⦋0⦌))
        (show (animatedPointsMap F).left.app (op ⦋0⦌) (nerveEquiv.symm v) =
          nerveEquiv.symm (F.obj v) from ComposableArrows.ext₀ rfl))
  exact ⟨((nerve.edgeMk f).map g).ofEq
    (congrArg (g.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)) h.symm⟩

end Torsors

variable {k : Type u} [Field k] [CharZero k] {V : ClassicalPrestack k} {Z : Prestack k}
  {j : (linePrestack k).toPrestack ⟶ Z} (hj : IsUniversalMapTo IsDerivedStack j.hom)

include hj

/-- **The stack of lines is the classifying stack of the multiplicative group.** -/
theorem isClassifyingStack_torsorPoints :
    IsClassifyingStack k (AddMonoidAlgebra k ℤ) (torsorPoints j) :=
  ⟨hj.1, hj.2.1, fun _ hY hY' => (isLocalAlong_animatedPointsMap
    exists_isAugmentedCechConerve_conerveDiagram (classifyingToLines k)
      exists_hom_classifyingToLines hY').comp
        (((linePrestack k).isLocalAlong_toPrestackUnit hY).comp (hj.2.2 _ hY hY'))⟩

variable {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : IsGeneratingLineBundle Z L) {M N : StackLine V}
  (h : bundleClass j L M = bundleClass j L N)

include hL h

/-- Lines whose line bundles are isomorphic have homotopic maps to the stack of lines. -/
theorem areNaturallyEquivalentOver_classify_of_bundleClass_eq :
    AreNaturallyEquivalentOver Z.proj (Hom.points (M.classify j)) (Hom.points (N.classify j)) := by
  have := animatedAlgebras.quasicategory k
  have hη := isClassifyingStack_torsorPoints hj
  obtain ⟨L₁, hL₁, -, hinj, hline⟩ := exists_classifyingSheaf hη
  have h₁ : bundleClass j L₁ M = bundleClass j L₁ N := by
    rcases eq_or_mul_eq_one_of_isGeneratingLineBundle hη hL₁ hline hL with e | e
    · simpa only [bundleClass, e] using h
    · have hM : bundleClass j L M * bundleClass j L₁ M = 1 :=
        ((map_mul _ _ _).symm.trans (congrArg _ e)).trans (map_one _)
      have hN : bundleClass j L N * bundleClass j L₁ N = 1 :=
        ((map_mul _ _ _).symm.trans (congrArg _ e)).trans (map_one _)
      exact left_inv_eq_right_inv ((mul_comm _ _).trans hM) (h ▸ hN)
  -- the points where both lines have generators
  let P : ObjectProperty V.obj := fun v => M.HasGenerator v ∧ N.HasGenerator v
  have hP {a b : V.obj} (φ : a ⟶ b) (h : P a) : P b := ⟨h.1.map φ, h.2.map φ⟩
  let ι := restrictPointsι V P hP
  have hι : ι.toFunctor.Full := inferInstanceAs P.ι.Full
  have hι' : ι.toFunctor.Faithful := inferInstanceAs P.ι.Faithful
  have hloc : IsLocalAlong (animatedPointsMap ι) Z.obj :=
    isLocalAlong_animatedPointsMap exists_isAugmentedCechConerve_conerveDiagram ι (fun v => by
      obtain ⟨w, φ, h, hw⟩ := M.exists_hom_hasGenerator_pair N v
      exact ⟨⟨w, hw⟩, φ, h⟩) hj.2.1
  have q (F : V.toBasedCategory ⥤ᵇ (linePrestack k).toBasedCategory) :
      pullbackClass (toPrestackMap (ι.comp F) ≫ j) (sheafClass L₁) =
        pullbackClass (toPrestackMap ι) (pullbackClass (toPrestackMap F ≫ j) (sheafClass L₁)) := by
    rw [toPrestackMap_comp, Category.assoc]
    exact (pullbackClass_pullbackClass _ _ _).symm
  rw [bundleClass, bundleClass, classify, classify] at h₁
  have h₂ := hinj (toPrestackMap (ι.comp M.toLines) ≫ j) (toPrestackMap (ι.comp N.toLines) ≫ j)
    (toPrestackMap_comp_mem_componentSet fun v => v.property.1)
    (toPrestackMap_comp_mem_componentSet fun v => v.property.2)
    ((q M.toLines).trans ((congrArg (pullbackClass (toPrestackMap ι)) h₁).trans (q N.toLines).symm))
  have e (F : V.toBasedCategory ⥤ᵇ (linePrestack k).toBasedCategory) :
      (restrictPoints V P hP).toPrestackUnit ≫ (toPrestackMap (ι.comp F) ≫ j).hom =
        animatedPointsMap ι ≫ V.toPrestackUnit ≫ (toPrestackMap F ≫ j).hom := by
    rw [toPrestackMap_comp]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (toPrestackMap F ≫ j).hom)
      (toPrestackUnit_naturality ι)).trans (Category.assoc _ _ _))
  refine (V.isLocalAlong_toPrestackUnit Z.property).areNaturallyEquivalentOver Z.property
    (hloc.areNaturallyEquivalentOver Z.property ?_)
  have h₃ : AreNaturallyEquivalentOver Z.obj.hom
      ((restrictPoints V P hP).toPrestackUnit ≫ (toPrestackMap (ι.comp M.toLines) ≫ j).hom).left
      ((restrictPoints V P hP).toPrestackUnit ≫ (toPrestackMap (ι.comp N.toLines) ≫ j).hom).left :=
    CatTransfer.areNaturallyEquivalentOver_comp_left _ h₂
  rw [e, e] at h₃
  exact h₃

/-- **Lines whose line bundles are isomorphic are isomorphic.** -/
theorem nonempty_iso_of_bundleClass_eq : Nonempty (M.Iso N) :=
  nonempty_iso_of_classify hj (areNaturallyEquivalentOver_classify_of_bundleClass_eq hj hL h)

end LanglandsStatement.StackLine

end
