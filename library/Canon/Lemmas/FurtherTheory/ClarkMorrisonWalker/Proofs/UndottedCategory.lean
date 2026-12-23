/-
With two invertible the category of dotted cobordisms is that of the cobordisms without dots.
-/
import Mathlib.CategoryTheory.Widesubcategory
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.Proofs.HandleCrossing

/-!
# The category without dots

Clark, Morrison and Walker take cobordisms without dots, over a ring in which two is invertible.
Replacing each dot by half a handle carries the dotted theory to theirs: what a dot costs that
crosses a seam follows, as a handle crosses it at the same cost.  So the two linear categories are
equivalent, by the functor that forgets that a combination has no dots.

## Main definitions and results

* `ClarkMorrisonWalker.UndottedCob`: cobordisms without dots modulo the relations without dots.
* `ClarkMorrisonWalker.UndottedCob.toDisCob`: their classes in the dotted theory.
* `ClarkMorrisonWalker.UndottedCob.isEquivalence_toDisCob`: this is an equivalence of categories.
-/

noncomputable section

open scoped Classical

open CategoryTheory Sum

namespace ClarkMorrisonWalker

variable {S T U : DisorientedSmoothing}

namespace DisorientedSurface

variable (Y : DisorientedSurface S T)

/-- The surface with a handle in the place of each dot. -/
def handled : DisorientedSurface S T :=
  { Y with
    euler := fun r => Y.euler r - 2 * Y.dots r
    dots := fun _ => 0
    exists_genus := fun r => by
      obtain ⟨g, hg⟩ := Y.exists_genus r
      exact ⟨g + Y.dots r, by rw [hg]; push_cast; ring⟩ }

/-- The number of dots. -/
def dotCount : ℕ := ∑ᶠ r, Y.dots r

variable {Y}

/-- Homeomorphic surfaces are so with handles for dots. -/
theorem IsHomeomorphic.handled {Z : DisorientedSurface S T} (h : Y.IsHomeomorphic Z) :
    Y.handled.IsHomeomorphic Z.handled := by
  obtain ⟨eZ, eR, hz, hp, he, hd⟩ := h
  exact ⟨eZ, eR, hz, hp, fun r => congrArg₂ (fun (a : ℤ) (n : ℕ) => a - 2 * (n : ℤ)) (he r) (hd r),
    fun _ => rfl⟩

/-- They have as many dots. -/
theorem IsHomeomorphic.dotCount_eq {Z : DisorientedSurface S T} (h : Y.IsHomeomorphic Z) :
    Y.dotCount = Z.dotCount := by
  obtain ⟨-, eR, -, -, -, hd⟩ := h
  exact (finsum_congr fun r => (hd r).symm).trans (finsum_comp_equiv eR)

/-- A surface without dots keeps its handles. -/
theorem handled_isHomeomorphic (h : ∀ r, Y.dots r = 0) : Y.handled.IsHomeomorphic Y :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun p => by rcases p with c | c | z <;> rfl,
    fun r => by
      show Y.euler r = Y.euler r - 2 * (Y.dots r : ℤ)
      simp [h r],
    fun r => h r⟩

/-- Dots are replaced before or after gluing. -/
theorem handled_comp_isHomeomorphic (Y : DisorientedSurface S T) (Z : DisorientedSurface T U) :
    (Y.comp Z).handled.IsHomeomorphic (Y.handled.comp Z.handled) := by
  refine ⟨Equiv.refl _, Equiv.refl _, fun m => rfl, fun p => ?_, fun C => ?_, fun C => ?_⟩
  · rcases p with c | c | z <;> rfl
  · have h : fiberSum (Sum.elim (fun r => Y.euler r - 2 * (Y.dots r : ℤ))
        fun r => Z.euler r - 2 * (Z.dots r : ℤ)) (Quot.mk (Y.RegionJoined Z)) C =
        fiberSum (Sum.elim Y.euler Z.euler) (Quot.mk _) C -
          2 * (fiberSum (Sum.elim Y.dots Z.dots) (Quot.mk _) C : ℕ) := by
      let _ := Fintype.ofFinite Y.Region
      let _ := Fintype.ofFinite Z.Region
      simp only [fiberSum, finsum_eq_sum_of_fintype, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rcases r with r | r <;> split_ifs <;> simp
    show fiberSum (Sum.elim (fun r => Y.euler r - 2 * (Y.dots r : ℤ))
        fun r => Z.euler r - 2 * (Z.dots r : ℤ)) (Quot.mk (Y.RegionJoined Z)) C - _ =
      fiberSum (Sum.elim Y.euler Z.euler) (Quot.mk _) C -
          fiberSum (fun _ => (1 : ℤ)) (Y.middleRegion Z) C -
        2 * (fiberSum (Sum.elim Y.dots Z.dots) (Quot.mk _) C : ℕ)
    rw [h, sub_right_comm]
    rfl
  · exact (congrArg (fun d => fiberSum d (Quot.mk (Y.RegionJoined Z)) C)
      (Sum.elim_const_const (0 : ℕ))).trans (fiberSum_zero _ _)

/-- The dots of two surfaces glued. -/
theorem dotCount_comp (Y : DisorientedSurface S T) (Z : DisorientedSurface T U) :
    (Y.comp Z).dotCount = Y.dotCount + Z.dotCount := by
  let _ := Fintype.ofFinite Y.Region
  let _ := Fintype.ofFinite Z.Region
  refine (finsum_fiberSum (Sum.elim Y.dots Z.dots) (Quot.mk (Y.RegionJoined Z))).trans ?_
  simp only [dotCount, finsum_eq_sum_of_fintype, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- A dot more. -/
theorem dotCount_addDot (Y : DisorientedSurface S T) (a : Y.Region) :
    (Y.addDot a).dotCount = Y.dotCount + 1 := by
  let _ := Fintype.ofFinite Y.Region
  have h : ∑ r, (Y.dots r + if r = a then 1 else 0) = ∑ r, Y.dots r + 1 := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a, if_pos (Finset.mem_univ a)]
  exact (finsum_eq_sum_of_fintype (α := Y.Region) _).trans (h.trans
    (congrArg (· + 1) (finsum_eq_sum_of_fintype _).symm))

/-- With handles for dots, a dot more is a handle more. -/
theorem handled_addDot_isHomeomorphic (Y : DisorientedSurface S T) (a : Y.Region) :
    (Y.addDot a).handled.IsHomeomorphic (addHandle Y a).handled := by
  have h : ∀ r, Y.euler r - (if r = a then (2 : ℤ) else 0) - 2 * (Y.dots r : ℤ) =
      Y.euler r - 2 * ((Y.dots r + if r = a then 1 else 0 : ℕ) : ℤ) := fun r => by
    split_ifs <;> push_cast <;> ring
  exact ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl,
    fun p => by rcases p with c | c | z <;> rfl, h, fun _ => rfl⟩

/-- A surface with dots is one with a dot less, and the dot. -/
theorem exists_addDot (Y : DisorientedSurface S T) (h : Y.dotCount ≠ 0) :
    ∃ (Z : DisorientedSurface S T) (a : Z.Region), (Z.addDot a).IsHomeomorphic Y := by
  let _ := Fintype.ofFinite Y.Region
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((finsum_eq_sum_of_fintype Y.dots).symm.trans_ne h)
  refine ⟨Y.withDots fun r => Y.dots r - if r = a then 1 else 0, a, Equiv.refl _, Equiv.refl _,
    fun _ => rfl, fun p => by rcases p with c | c | z <;> rfl, fun _ => rfl, fun r => ?_⟩
  show Y.dots r = Y.dots r - (if r = a then 1 else 0) + if r = a then 1 else 0
  by_cases hr : r = a
  · rw [if_pos hr, hr, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 ha)]
  · rw [if_neg hr]
    rfl

end DisorientedSurface

/-- The cobordisms without dots. -/
def IsUndotted : MorphismProperty DisorientedSmoothing := fun S T f =>
  ∃ Y : DisorientedSurface S T, (∀ r, Y.dots r = 0) ∧ DisorientedCobordism.mk Y = f

instance : IsUndotted.IsMultiplicative where
  id_mem S := ⟨DisorientedSurface.product S, fun r => rfl, rfl⟩
  comp_mem := by
    rintro S T U _ _ ⟨Y, hY, rfl⟩ ⟨Z, hZ, rfl⟩
    refine ⟨Y.comp Z, fun C => ?_, rfl⟩
    refine (congrArg (fun d => fiberSum d (Quot.mk (Y.RegionJoined Z)) C)
      (funext fun r => ?_)).trans (DisorientedSurface.fiberSum_zero _ _)
    rcases r with r | r
    exacts [hY r, hZ r]

/-- The cobordism with a handle in the place of each dot. -/
def DisorientedCobordism.handled (f : DisorientedCobordism S T) : DisorientedCobordism S T :=
  Quotient.map DisorientedSurface.handled (fun _ _ => DisorientedSurface.IsHomeomorphic.handled) f

/-- It has no dots. -/
theorem DisorientedCobordism.isUndotted_handled (f : DisorientedCobordism S T) :
    IsUndotted (f.handled : S ⟶ T) := by
  induction f using Quotient.ind with | _ Y => ?_
  exact ⟨Y.handled, fun _ => rfl, rfl⟩

/-- The number of dots. -/
def DisorientedCobordism.dotCount (f : DisorientedCobordism S T) : ℕ :=
  Quotient.lift DisorientedSurface.dotCount
    (fun _ _ => DisorientedSurface.IsHomeomorphic.dotCount_eq) f

/-- A cobordism without dots is not changed. -/
theorem IsUndotted.handled_eq {f : DisorientedCobordism S T} (h : IsUndotted (f : S ⟶ T)) :
    f.handled = f := by
  obtain ⟨Y, hY, rfl⟩ := h
  exact Quotient.sound (DisorientedSurface.handled_isHomeomorphic hY)

/-- It has no dots to count. -/
theorem IsUndotted.dotCount_eq {f : DisorientedCobordism S T} (h : IsUndotted (f : S ⟶ T)) :
    f.dotCount = 0 := by
  obtain ⟨Y, hY, rfl⟩ := h
  exact (finsum_congr hY).trans finsum_zero

variable (R : Type) [CommRing R]

/-- Combinations of cobordisms without dots as combinations of cobordisms. -/
def undottedInclusion : Free R (WideSubcategory IsUndotted) ⥤ Free R DisorientedSmoothing :=
  Free.lift R (wideSubcategoryInclusion IsUndotted ⋙ Free.embedding R _)

instance : (undottedInclusion R).Additive :=
  inferInstanceAs (Free.lift R _).Additive

instance : (undottedInclusion R).Linear R :=
  inferInstanceAs ((Free.lift R _).Linear R)

/-- Each dot replaced by half a handle. -/
def halve [Invertible (2 : R)] : DisorientedSmoothing ⥤ Free R (WideSubcategory IsUndotted) where
  obj S := Free.of R ⟨S⟩
  map f := Finsupp.single ⟨DisorientedCobordism.handled f, f.isUndotted_handled⟩
    ((⅟2 : R) ^ DisorientedCobordism.dotCount f)
  map_id S := by
    have h : IsUndotted (𝟙 S) := IsUndotted.id_mem S
    rw [IsUndotted.dotCount_eq h, pow_zero]
    exact congrArg (Finsupp.single · (1 : R)) (WideSubcategory.hom_ext _ h.handled_eq)
  map_comp {S T U} f g := by
    refine Eq.trans ?_ (Free.single_comp_single R (WideSubcategory IsUndotted) _ _ _ _).symm
    induction f using Quotient.ind with | _ Y => ?_
    induction g using Quotient.ind with | _ Z => ?_
    refine congrArg₂ Finsupp.single (WideSubcategory.hom_ext _ (Quotient.sound
      (DisorientedSurface.handled_comp_isHomeomorphic Y Z))) ?_
    exact (congrArg ((⅟2 : R) ^ ·) (DisorientedSurface.dotCount_comp Y Z)).trans (pow_add _ _ _)

open LocalPicture HalvedHandles DotReplacement

variable [Invertible (2 : R)] (ω : Rˣ)

/-- The **relations without dots** of Clark, Morrison and Walker, each set to zero: a sphere, a
torus less two, the neck with halved handles, genus three and the three fringe relations. -/
def undottedRelations : Set (LocalCombination R) :=
  {⟨DisorientedSmoothing.empty, Finsupp.single sphere 1⟩, torusRelation, halvedNeck,
    ⟨DisorientedSmoothing.empty, Finsupp.single genusThree 1⟩,
    ⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single (seamDisc true) 1 - Finsupp.single disc (ω : R)⟩,
    ⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single (seamDisc false) 1 - Finsupp.single disc ((ω⁻¹ : Rˣ) : R)⟩,
    ⟨fourMarks, Finsupp.single facingSeams 1 - Finsupp.single turnedSeams ((ω⁻¹ : Rˣ) : R)⟩}

/-- What vanishes modulo the relations without dots: their span, put anywhere into cobordisms
without dots. -/
def undottedSpan (X Y : Free R (WideSubcategory IsUndotted)) : Submodule R (X ⟶ Y) :=
  Submodule.span R {z | ∃ r ∈ undottedRelations R ω, ∃ (T : DisorientedSmoothing)
    (f : X ⟶ Free.of R ⟨T.disjointUnion r.1⟩)
    (h : Free.of R (⟨T.disjointUnion r.1⟩ : WideSubcategory IsUndotted) ⟶ Free.of R ⟨T⟩)
    (g : Free.of R ⟨T⟩ ⟶ Y),
      (undottedInclusion R).map h = glueRelation T r ∧ z = f ≫ h ≫ g}

variable {R ω} in
/-- The span is closed under composition. -/
theorem comp_mem_undottedSpan {X Y Z : Free R (WideSubcategory IsUndotted)} (f : X ⟶ Y) {z : Y ⟶ Z}
    (hz : z ∈ undottedSpan R ω Y Z) : f ≫ z ∈ undottedSpan R ω X Z := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r, hr, T, a, h, b, e, rfl⟩ := hz
    exact Submodule.subset_span ⟨r, hr, T, f ≫ a, h, b, e, (Category.assoc _ _ _).symm⟩
  | zero => simp
  | add a b _ _ ha hb => rw [Preadditive.comp_add]; exact add_mem ha hb
  | smul c a _ ha => rw [Linear.comp_smul]; exact Submodule.smul_mem _ c ha

variable {R ω} in
/-- The span is closed under composition. -/
theorem mem_undottedSpan_comp {X Y Z : Free R (WideSubcategory IsUndotted)} {z : X ⟶ Y}
    (hz : z ∈ undottedSpan R ω X Y) (g : Y ⟶ Z) : z ≫ g ∈ undottedSpan R ω X Z := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r, hr, T, a, h, b, e, rfl⟩ := hz
    exact Submodule.subset_span ⟨r, hr, T, a, h, b ≫ g, e, by simp only [Category.assoc]⟩
  | zero => simp
  | add a b _ _ ha hb => rw [Preadditive.add_comp]; exact add_mem ha hb
  | smul c a _ ha => rw [Linear.smul_comp]; exact Submodule.smul_mem _ c ha

/-- Equality modulo the relations without dots. -/
def undottedRel : HomRel (Free R (WideSubcategory IsUndotted)) := fun X Y f g =>
  f - g ∈ undottedSpan R ω X Y

instance : Congruence (undottedRel R ω) where
  equivalence :=
    { refl := fun f => by simp [undottedRel]
      symm := fun h => by simpa [undottedRel] using neg_mem h
      trans := fun h h' => by simpa [undottedRel] using add_mem h h' }
  comp_left f g g' h := by
    show f ≫ g - f ≫ g' ∈ _
    rw [← Preadditive.comp_sub]; exact comp_mem_undottedSpan f h
  comp_right g h := by
    show _ ≫ g - _ ≫ g ∈ _
    rw [← Preadditive.sub_comp]; exact mem_undottedSpan_comp h g

variable {R ω} in
/-- Equality modulo the relations respects sums. -/
theorem undottedRel_add ⦃X Y : Free R (WideSubcategory IsUndotted)⦄ (f₁ f₂ g₁ g₂ : X ⟶ Y)
    (h : undottedRel R ω f₁ f₂) (h' : undottedRel R ω g₁ g₂) :
    undottedRel R ω (f₁ + g₁) (f₂ + g₂) := by
  simpa [undottedRel, add_sub_add_comm] using add_mem h h'

variable {R ω} in
/-- Equality modulo the relations respects scalars. -/
theorem undottedRel_smul (a : R) ⦃X Y : Free R (WideSubcategory IsUndotted)⦄ (f₁ f₂ : X ⟶ Y)
    (h : undottedRel R ω f₁ f₂) : undottedRel R ω (a • f₁) (a • f₂) := by
  simpa [undottedRel, smul_sub] using Submodule.smul_mem _ a h

/-- The **linear category of Clark, Morrison and Walker** for links: combinations of cobordisms
without dots modulo the relations without dots, genus three being zero as in the original theory. -/
def UndottedCob : Type 1 :=
  CategoryTheory.Quotient (undottedRel R ω)

namespace UndottedCob

instance : Category (UndottedCob R ω) :=
  CategoryTheory.Quotient.category _

instance : Preadditive (UndottedCob R ω) :=
  CategoryTheory.Quotient.preadditive _ undottedRel_add

/-- The class of combinations without dots. -/
def classFunctor : Free R (WideSubcategory IsUndotted) ⥤ UndottedCob R ω :=
  CategoryTheory.Quotient.functor _

instance : (classFunctor R ω).Additive :=
  CategoryTheory.Quotient.functor_additive _ undottedRel_add

instance : Linear R (UndottedCob R ω) :=
  letI : Preadditive (CategoryTheory.Quotient (undottedRel R ω)) :=
    CategoryTheory.Quotient.preadditive _ undottedRel_add
  haveI := CategoryTheory.Quotient.functor_additive (undottedRel R ω) undottedRel_add
  CategoryTheory.Quotient.linear R (undottedRel R ω) undottedRel_smul

end UndottedCob

/-- The relations without dots are among those with halved handles. -/
theorem undottedRelations_subset : undottedRelations R ω ⊆ HalvedHandles.relations ω := by
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [HalvedHandles.relations]

variable {R ω}

/-- What vanishes without dots vanishes with them. -/
theorem map_undottedInclusion_mem {X Y : Free R (WideSubcategory IsUndotted)} {z : X ⟶ Y}
    (hz : z ∈ undottedSpan R ω X Y) :
    (undottedInclusion R).map z ∈ relationSpan (localRelations R ω) _ _ := by
  rw [← HalvedHandles.relationSpan_eq]
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r, hr, T, a, h, b, e, rfl⟩ := hz
    rw [Functor.map_comp, Functor.map_comp, e]
    exact Submodule.subset_span ⟨r, undottedRelations_subset R ω hr, T, _, _, rfl⟩
  | zero => rw [Functor.map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [Functor.map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [Functor.map_smul]; exact Submodule.smul_mem _ c ha

/-- A dot that crosses a seam, as half a handle. -/
theorem seamDot_mem {L : Set (LocalCombination R)} {a : R} (hd : dotAsHandle ∈ L)
    (hL : (⟨fourMarks, Finsupp.single facingSeams 1 - Finsupp.single turnedSeams a⟩ :
      LocalCombination R) ∈ L) (i : Bool) (T : DisorientedSmoothing) :
    glueRelation T (⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single ((seamDisc i).withDots fun r : Bool => if r = i then 1 else 0) 1 -
        Finsupp.single ((seamDisc i).withDots fun r : Bool => if r = i then 0 else 1) (a ^ 2)⟩ :
          LocalCombination R) ∈ relationSpan L _ _ := by
  have h := FurtherTheory.Fringe.insertPicture_sub_mem
    (FurtherTheory.Fringe.addHandle_across_mem hL (seamDisc i) (fun _ => rfl) ()) T
  have dot : ∀ (x : (seamDisc i).Region) (d : Bool → ℕ), (∀ r, d r = if r = x then 1 else 0) →
      (single (((seamDisc i).withDots d).insertPicture T) : Free.of R _ ⟶ Free.of R T) -
        (⅟2 : R) • single ((addHandle (seamDisc i) x).insertPicture T) ∈ relationSpan L _ _ :=
    fun x d hx => by
      have h := addDot_sub_mem hd ((seamDisc i).insertPicture T) (inr x)
      rwa [single_congr (addDot_insertPicture (seamDisc i) x d
          (fun r => (hx r).trans (zero_add _).symm) T),
        single_congr (addHandle_insertPicture (seamDisc i) x T)] at h
  have side : ∀ b r : Bool, r = (b == i) ↔ r = (seamDisc i).regionOf (inr (inr ((), b))) :=
    fun _ _ => Iff.rfl
  have h₁ := dot ((seamDisc i).regionOf (inr (inr ((), true))))
    (fun r : Bool => if r = i then 1 else 0)
    fun r => if_congr ((by cases i <;> simp : r = i ↔ r = (true == i)).trans (side true r)) rfl rfl
  have h₂ := dot ((seamDisc i).regionOf (inr (inr ((), false))))
    (fun r : Bool => if r = i then 0 else 1)
    fun r => (ite_not (r = i) (1 : ℕ) 0).symm.trans
      (if_congr ((by cases i <;> simp : ¬r = i ↔ r = (false == i)).trans (side false r)) rfl rfl)
  rw [glueRelation_sub]
  convert add_mem (sub_mem h₁ (Submodule.smul_mem _ (a ^ 2) h₂)) (Submodule.smul_mem _ (⅟2 : R) h)
    using 1
  simp only [smul_sub, smul_comm (a ^ 2) (⅟2 : R)]
  abel

omit [Invertible (2 : R)] in
/-- A formal cobordism without dots. -/
theorem map_undottedInclusion_single {S T : WideSubcategory IsUndotted} (f : S ⟶ T) (c : R) :
    (undottedInclusion R).map (Finsupp.single f c : Free.of R S ⟶ Free.of R T) =
      (Finsupp.single f.hom c : Free.of R S.obj ⟶ Free.of R T.obj) :=
  (Free.lift_map_single R _ f c).trans
    ((Finsupp.smul_single c _ _).trans (by rw [smul_eq_mul, mul_one]; rfl))

/-- Without dots the combination does not change. -/
theorem map_halve_undottedInclusion {X Y : Free R (WideSubcategory IsUndotted)} (z : X ⟶ Y) :
    (Free.lift R (halve R)).map ((undottedInclusion R).map z) = z := by
  induction z using Finsupp.induction_linear with
  | zero => exact (congrArg _ (Functor.map_zero _ _ _)).trans (Functor.map_zero _ _ _)
  | add a b ha hb =>
    exact (congrArg _ (Functor.map_add _)).trans ((Functor.map_add _).trans (congrArg₂ _ ha hb))
  | single f c =>
    refine (congrArg _ (map_undottedInclusion_single f c)).trans
      ((Free.lift_map_single R (halve R) f.hom c).trans ?_)
    refine (Finsupp.smul_single c _ _).trans (congrArg₂ Finsupp.single
      (WideSubcategory.hom_ext _ f.property.handled_eq) ?_)
    rw [IsUndotted.dotCount_eq f.property, pow_zero, smul_eq_mul, mul_one]

/-- The local relations follow from those without dots and what a dot is. -/
theorem relationSpan_le_insert (X Y : Free R DisorientedSmoothing) :
    relationSpan (localRelations R ω) X Y ≤
      relationSpan (insert dotAsHandle (undottedRelations R ω)) X Y := by
  rw [← HalvedHandles.relationSpan_eq]
  refine relationSpan_le (fun r hr T => ?_) X Y
  have self : ∀ r ∈ insert dotAsHandle (undottedRelations R ω),
      glueRelation T r ∈ relationSpan (insert dotAsHandle (undottedRelations R ω)) _ _ :=
    fun r hr => by simpa using comp_glue_mem (T := T) hr (𝟙 _)
  have hd : dotAsHandle ∈ insert dotAsHandle (undottedRelations R ω) := Set.mem_insert _ _
  have ht : (⟨fourMarks, Finsupp.single facingSeams 1 -
      Finsupp.single turnedSeams ((ω⁻¹ : Rˣ) : R)⟩ : LocalCombination R) ∈
        insert dotAsHandle (undottedRelations R ω) := by simp [undottedRelations]
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 8 exact self _ (by simp [undottedRelations])
  · exact seamDot_mem hd ht true T
  · have h := seamDot_mem hd ht false T
    rwa [show (fun r : Bool => if r = false then 1 else 0) = fun r : Bool => if r then 0 else 1 from
        funext fun r => by cases r <;> rfl,
      show (fun r : Bool => if r = false then 0 else 1) = fun r : Bool => if r then 1 else 0 from
        funext fun r => by cases r <;> rfl] at h

/-- The relations without dots, put anywhere, have no dots. -/
theorem exists_map_eq_glueRelation {r : LocalCombination R} (hr : r ∈ undottedRelations R ω)
    (T : DisorientedSmoothing) :
    ∃ h : Free.of R (⟨T.disjointUnion r.1⟩ : WideSubcategory IsUndotted) ⟶ Free.of R ⟨T⟩,
      (undottedInclusion R).map h = glueRelation T r := by
  let Q : ∀ M, (DisorientedSurface M DisorientedSmoothing.empty →₀ R) → Prop := fun M q =>
    ∃ h : Free.of R (⟨T.disjointUnion M⟩ : WideSubcategory IsUndotted) ⟶ Free.of R ⟨T⟩,
      (undottedInclusion R).map h = glueRelation T (⟨M, q⟩ : LocalCombination R)
  have one : ∀ {M} (P : DisorientedSurface M DisorientedSmoothing.empty) (c : R),
      (∀ r, P.dots r = 0) → Q M (Finsupp.single P c) := fun P c hP => by
    refine ⟨Finsupp.single ⟨DisorientedCobordism.mk (P.insertPicture T), _, fun r => ?_, rfl⟩ c,
      (map_undottedInclusion_single _ c).trans (Eq.symm ?_)⟩
    · rcases r with r | r
      exacts [rfl, hP r]
    · exact Finsupp.mapDomain_single
  have sub : ∀ {M} (q q' : DisorientedSurface M DisorientedSmoothing.empty →₀ R),
      Q M q → Q M q' → Q M (q - q') := by
    rintro M q q' ⟨h, e⟩ ⟨h', e'⟩
    refine ⟨h - h', (Functor.map_sub _).trans ((congrArg₂ (· - ·) e e').trans ?_)⟩
    simp only [glueRelation, Finsupp.mapDomain_sub]
    rfl
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one _ _ fun _ => rfl
  · exact sub _ _ (one _ _ fun _ => rfl) (one _ _ fun _ => rfl)
  · exact sub _ _ (sub _ _ (one _ _ fun _ => rfl) (one _ _ fun _ => rfl)) (one _ _ fun _ => rfl)
  · exact one _ _ fun _ => rfl
  all_goals exact sub _ _ (one _ _ fun _ => rfl) (one _ _ fun _ => rfl)

omit ω in
/-- A surface, with half handles for dots. -/
theorem map_halve_single (Y : DisorientedSurface S T) :
    (Free.lift R (halve R)).map (single Y : Free.of R S ⟶ Free.of R T) =
      Finsupp.single ⟨DisorientedCobordism.mk Y.handled, Y.handled, fun _ => rfl, rfl⟩
        ((⅟2 : R) ^ Y.dotCount) :=
  (Free.lift_map_single R (halve R) (DisorientedCobordism.mk Y) 1).trans (one_smul R _)

omit ω in
/-- A dot becomes half a handle. -/
theorem map_halve_addDot (Y : DisorientedSurface S T) (a : Y.Region) :
    (Free.lift R (halve R)).map (single (Y.addDot a) : Free.of R S ⟶ Free.of R T) =
      (⅟2 : R) • (Free.lift R (halve R)).map (single (addHandle Y a)) := by
  rw [map_halve_single, map_halve_single, DisorientedSurface.dotCount_addDot, pow_succ']
  refine Eq.trans ?_ (Finsupp.smul_single (⅟2 : R) _ _).symm
  exact congrArg (Finsupp.single · _) (WideSubcategory.hom_ext _
    (Quotient.sound (Y.handled_addDot_isHomeomorphic a)))

/-- With half handles for dots, what vanishes in the dotted theory vanishes without dots. -/
theorem map_halve_mem {X Y : Free R DisorientedSmoothing} {z : X ⟶ Y}
    (hz : z ∈ relationSpan (localRelations R ω) X Y) :
    (Free.lift R (halve R)).map z ∈ undottedSpan R ω _ _ := by
  replace hz := relationSpan_le_insert X Y hz
  induction hz using Submodule.span_induction with
  | zero => rw [Functor.map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [Functor.map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [Functor.map_smul]; exact Submodule.smul_mem _ c ha
  | mem z hz =>
    obtain ⟨r, hr, T, a, b, rfl⟩ := hz
    rw [Functor.map_comp, Functor.map_comp]
    refine comp_mem_undottedSpan _ (mem_undottedSpan_comp ?_ _)
    rcases hr with rfl | hr
    · have h := map_halve_addDot (R := R) (disc.insertPicture T) (inr ())
      rw [single_congr (addDot_insertPicture disc () (fun _ => 1) (fun r => by
          cases r; simp [disc, discs]) T),
        single_congr (addHandle_insertPicture disc () T)] at h
      rw [glueRelation_sub, Functor.map_sub, Functor.map_smul, h, sub_self]
      exact zero_mem _
    · obtain ⟨h, e⟩ := exists_map_eq_glueRelation hr T
      rw [show (Free.lift R (halve R)).map (glueRelation T r) = h from
        (congrArg _ e.symm).trans (map_halve_undottedInclusion h)]
      exact Submodule.subset_span ⟨r, hr, T, 𝟙 _, h, 𝟙 _, e,
        ((Category.id_comp _).trans (Category.comp_id h)).symm⟩

/-- In the dotted theory every surface is a multiple of the one with handles for dots. -/
theorem ofSurface_eq_handled (Y : DisorientedSurface S T) :
    (DisCob.ofSurface Y : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      (⅟2 : R) ^ Y.dotCount • DisCob.ofSurface Y.handled := by
  have congr : ∀ {P Q : DisorientedSurface S T}, P.IsHomeomorphic Q →
      (DisCob.ofSurface P : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) = DisCob.ofSurface Q :=
    fun h => congrArg DisCob.ofCobordism (Quotient.sound h)
  induction h : Y.dotCount generalizing Y with
  | zero =>
    let _ := Fintype.ofFinite Y.Region
    have h₀ : ∑ r, Y.dots r = 0 := (finsum_eq_sum_of_fintype _).symm.trans h
    rw [pow_zero, one_smul, congr (DisorientedSurface.handled_isHomeomorphic fun r =>
      Finset.sum_eq_zero_iff.1 h₀ r (Finset.mem_univ r))]
  | succ n ih =>
    obtain ⟨Z, a, hZ⟩ := Y.exists_addDot (h.trans_ne n.succ_ne_zero)
    have hn : (addHandle Z a).dotCount = n := Nat.succ_injective
      ((Z.dotCount_addDot a).symm.trans (hZ.dotCount_eq.trans h))
    rw [← congr hZ, ofSurface_addDot_eq_half, ih _ hn, smul_smul, ← pow_succ',
      congr (hZ.handled.symm.trans (Z.handled_addDot_isHomeomorphic a))]

/-- In the dotted theory a combination equals the one with half handles for dots. -/
theorem map_classFunctor_halve {S T : DisorientedSmoothing} (z : Free.of R S ⟶ Free.of R T) :
    (DisCob.classFunctor R ω).map ((undottedInclusion R).map ((Free.lift R (halve R)).map z)) =
      (DisCob.classFunctor R ω).map z := by
  have key : ∀ a b : Free.of R S ⟶ Free.of R T, (DisCob.classFunctor R ω).map
      ((undottedInclusion R).map ((Free.lift R (halve R)).map (a + b))) =
        (DisCob.classFunctor R ω).map ((undottedInclusion R).map ((Free.lift R (halve R)).map a)) +
        (DisCob.classFunctor R ω).map ((undottedInclusion R).map ((Free.lift R (halve R)).map b)) :=
    fun a b => by rw [Functor.map_add, Functor.map_add, Functor.map_add]
  induction z using Finsupp.induction_linear with
  | zero =>
    have h := key 0 0
    rw [add_zero, left_eq_add] at h
    exact h.trans (Functor.map_zero _ _ _).symm
  | add a b ha hb => exact (key a b).trans ((congrArg₂ _ ha hb).trans (Functor.map_add _).symm)
  | single f c =>
    induction f using Quotient.ind with | _ Y => ?_
    refine (congrArg _ (congrArg _ (Free.lift_map_single R (halve R) _ c))).trans ?_
    refine (congrArg _ (congrArg _ (Finsupp.smul_single c _ _))).trans ?_
    refine (congrArg _ (map_undottedInclusion_single _ _)).trans ?_
    have h : ∀ (Z : DisorientedSurface S T) (d : R), (DisCob.classFunctor R ω).map
        (Finsupp.single (DisorientedCobordism.mk Z) d : Free.of R S ⟶ Free.of R T) =
          d • DisCob.ofSurface Z := fun Z d => by
      rw [finsuppSingle_eq_smul]
      rfl
    exact (h Y.handled _).trans (((smul_smul c _ _).symm.trans
      (congrArg (c • ·) (ofSurface_eq_handled Y).symm)).trans (h Y c).symm)

namespace UndottedCob

/-- The class in the dotted theory of the class of a combination without dots. -/
def toDisCob : UndottedCob R ω ⥤ DisCob R ω :=
  CategoryTheory.Quotient.lift _ (undottedInclusion R ⋙ DisCob.classFunctor R ω) fun X Y f g h => by
    refine CategoryTheory.Quotient.sound _ ?_
    show _ - _ ∈ _
    rw [← Functor.map_sub]
    exact map_undottedInclusion_mem h

instance : (toDisCob : UndottedCob R ω ⥤ DisCob R ω).Additive where
  map_add {X Y f g} := by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor (undottedRel R ω)).map_surjective f
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor (undottedRel R ω)).map_surjective g
    exact Functor.map_add (undottedInclusion R ⋙ DisCob.classFunctor R ω)

instance : (toDisCob : UndottedCob R ω ⥤ DisCob R ω).Linear R where
  map_smul {X Y} f a := by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor (undottedRel R ω)).map_surjective f
    exact congrArg (DisCob.classFunctor R ω).map ((undottedInclusion R).map_smul a f)

/-- **With two invertible the dotted theory is that of Clark, Morrison and Walker**: the linear
category of dotted cobordisms is equivalent to that of the cobordisms without dots. -/
theorem isEquivalence_toDisCob : (toDisCob : UndottedCob R ω ⥤ DisCob R ω).IsEquivalence where
  faithful := ⟨fun {X Y} f g h => by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor (undottedRel R ω)).map_surjective f
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor (undottedRel R ω)).map_surjective g
    refine CategoryTheory.Quotient.sound _ ?_
    have h' : (DisCob.classFunctor R ω).map ((undottedInclusion R).map (f - g)) = 0 := by
      rw [Functor.map_sub, Functor.map_sub, sub_eq_zero]
      exact h
    have h₀ := map_halve_mem (mem_of_map_eq_zero h')
    rwa [map_halve_undottedInclusion] at h₀⟩
  full := ⟨fun {X Y} f => by
    obtain ⟨z, rfl⟩ := (CategoryTheory.Quotient.functor (relationRel ω)).map_surjective f
    exact ⟨(CategoryTheory.Quotient.functor (undottedRel R ω)).map ((Free.lift R (halve R)).map z),
      map_classFunctor_halve z⟩⟩
  essSurj := ⟨fun X => ⟨(classFunctor R ω).obj (Free.of R ⟨X.smoothing⟩), ⟨Iso.refl _⟩⟩⟩

end UndottedCob

end ClarkMorrisonWalker

end
