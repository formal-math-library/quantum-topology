import Canon.HigherCat.CompleteSegalSpace
import Canon.HigherFusion.Ribbon.FixedPoint.Proofs.BraidedSegal
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.ArrowFamilies
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.ConstantFamilies
import Canon.Lemmas.HigherCat.FixedPointComplete
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.TriangleWitness
import Canon.Lemmas.HigherFusion.Ribbon.BraidedSpace

/-!
# Rigid braided monoidal (∞,1)-categories and their fixed points form complete Segal spaces

The functors of rigid braided monoidal (∞,1)-categories that are invertible up to homotopy are the
levelwise weak equivalences of their graphical calculi.  The families of these equivalences over
simplices are, by their targets, a trivial fibration over the ∞-groupoid `Brd`, so up to weak
equivalence they are the identities: the Segal space of rigid braided monoidal (∞,1)-categories is
complete.  So is that of the homotopy fixed points of the rotations, whose objects are the ribbon
(∞,1)-categories.

## Main results

* `Supplements.mem_invSpace_braidedSpace_iff`: the invertible functors are the equivalences.
* `Supplements.isCompleteSegalSpace_braidedSpace`
* `Supplements.isCompleteSegalSpace_fixedPointSpace`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {p : SimplexCategory}

/-- The functor of a string of one functor between families of calculi, as a transformation. -/
abbrev functorOf (s : (nerve (CalculusFunctors p)) _⦋1⦌) :
    (ComposableArrows.left s).obj ⟶ (ComposableArrows.right s).obj :=
  (ComposableArrows.hom s).hom

/-- A property of maps that only depends on them up to weak equivalence. -/
def IsHomotopyInvariant (P : MorphismProperty SSet.{0}) : Prop :=
  ∀ ⦃A B A' B' : SSet.{0}⦄ (f : A ⟶ B) (f' : A' ⟶ B') (i : A ⟶ A') (j : B ⟶ B'),
    f ≫ j = i ≫ f' → IsWeakEquivalence i → IsWeakEquivalence j → (P f ↔ P f')

section Invariant

variable {P : MorphismProperty SSet.{0}} (hP : IsHomotopyInvariant P)

include hP

/-- The values of a functor between families of calculi over a simplex are those of the functor
between their sections. -/
theorem iff_sections {F F' : CalculusFunctors p} (u : F ⟶ F') (x : (solidFramings p).Elements) :
    P (u.hom.app x) ↔ P (((sectionsOver (bijective_framingOperator (p := p))).map u.hom).app
      ((CategoryOfElements.map (solidFramings.map (SimplexCategory.const p ⦋0⦌ 0))).obj x)) :=
  (hP _ _ (((sectionsOver.counit (bijective_framingOperator (p := p))).app F.obj).app x)
    (((sectionsOver.counit (bijective_framingOperator (p := p))).app F'.obj).app x)
    (congrArg (fun t => t.app x)
      ((sectionsOver.counit (bijective_framingOperator (p := p))).naturality u.hom))
    (isWeakEquivalence_sectionsOver_counit _ F.property.1
      (isWeakEquivalence_toUnit_operatorSSet p) F.property.2.1 _)
    (isWeakEquivalence_sectionsOver_counit _ F'.property.1
      (isWeakEquivalence_toUnit_operatorSSet p) F'.property.2.1 _)).symm

/-- The values of a functor between families of calculi over a simplex are the same, up to weak
equivalence, over all points of the simplex. -/
theorem forall_vertex_iff (s : (nerve (CalculusFunctors p)) _⦋1⦌) (i : Fin (p.len + 1)) :
    (∀ x, P ((functorOf ((functorNerves.map (SimplexCategory.const ⦋0⦌ p i).op).app (op ⦋1⦌) s)).app
      x)) ↔ ∀ x, P ((functorOf s).app x) := by
  refine ⟨fun h x => ?_, fun h x => h _⟩
  obtain ⟨J, x⟩ := x
  have key := h ((solidFramings ⦋0⦌).elementsMk J (x.1, OrderHom.const _ 0))
  refine (iff_sections hP _ _).2 ?_
  have key' := (iff_sections hP (ComposableArrows.hom s)
    ((solidFramings p).elementsMk J (x.1, OrderHom.const _ i))).1 key
  exact key'

/-- The property is the same for the functors in one path component. -/
theorem forall_iff_of_mk_eq {a b : (nerve (CalculusFunctors ⦋0⦌)) _⦋1⦌}
    (h : (SSet.π₀.mk a : SSet.π₀ (braidedSpace _⦋1⦌)) = SSet.π₀.mk b) :
    (∀ x, P ((functorOf a).app x)) ↔ ∀ x, P ((functorOf b).app x) := by
  let B (a : (nerve (CalculusFunctors ⦋0⦌)) _⦋1⦌) : Prop := ∀ x, P ((functorOf a).app x)
  refine iff_of_eq (congrArg (SSet.π₀.lift (X := braidedSpace _⦋1⦌) B fun a b e => propext ?_) h)
  have h₀ := forall_vertex_iff hP (p := ⦋1⦌) e.edge 0
  have h₁ := forall_vertex_iff hP (p := ⦋1⦌) e.edge 1
  rw [← SimplexCategory.δ_one_eq_const] at h₀
  rw [← SimplexCategory.δ_zero_eq_const] at h₁
  have e₀ : (functorNerves.map (SimplexCategory.δ (1 : Fin 2)).op).app (op ⦋1⦌) e.edge = a :=
    e.src_eq
  have e₁ : (functorNerves.map (SimplexCategory.δ (0 : Fin 2)).op).app (op ⦋1⦌) e.edge = b :=
    e.tgt_eq
  rw [e₀] at h₀
  rw [e₁] at h₁
  exact h₀.trans h₁.symm

end Invariant

/-- Precomposition with the map is surjective on homotopy classes of maps to spaces. -/
def preSurjective : MorphismProperty SSet.{0} := fun _ _ f =>
  ∀ (W : SSet.{0}) [SSet.KanComplex W], Function.Surjective (HomotopyClass.precomp f W)

/-- Precomposition with the map is injective on homotopy classes of maps to spaces. -/
def preInjective : MorphismProperty SSet.{0} := fun _ _ f =>
  ∀ (W : SSet.{0}) [SSet.KanComplex W], Function.Injective (HomotopyClass.precomp f W)

/-- This only depends on the map up to weak equivalence. -/
theorem isHomotopyInvariant_preSurjective : IsHomotopyInvariant preSurjective := by
  intro A B A' B' f f' i j h hi hj
  refine forall_congr' fun W => forall_congr' fun _ => ?_
  have e := congrArg (fun g => HomotopyClass.precomp g W) h
  rw [HomotopyClass.precomp_comp, HomotopyClass.precomp_comp] at e
  rw [← Function.Surjective.of_comp_iff _ (hj W).2, e]
  exact Function.Surjective.of_comp_iff' (hi W) _

/-- This only depends on the map up to weak equivalence. -/
theorem isHomotopyInvariant_preInjective : IsHomotopyInvariant preInjective := by
  intro A B A' B' f f' i j h hi hj
  refine forall_congr' fun W => forall_congr' fun _ => ?_
  have e := congrArg (fun g => HomotopyClass.precomp g W) h
  rw [HomotopyClass.precomp_comp, HomotopyClass.precomp_comp] at e
  rw [← Function.Injective.of_comp_iff' _ (hj W), e]
  exact Function.Injective.of_comp_iff (hi W).1 _

/-- The first map of such a composite is such a map. -/
theorem preSurjective_of_comp {A B C : SSet.{0}} {f : A ⟶ B} {g : B ⟶ C}
    (h : preSurjective (f ≫ g)) : preSurjective f := fun W _ => by
  have h := h W
  rw [HomotopyClass.precomp_comp] at h
  exact h.of_comp

/-- The second map of such a composite is such a map. -/
theorem preInjective_of_comp {A B C : SSet.{0}} {f : A ⟶ B} {g : B ⟶ C}
    (h : preInjective (f ≫ g)) : preInjective g := fun W _ => by
  have h := h W
  rw [HomotopyClass.precomp_comp] at h
  exact h.of_comp

/-- The long side of a triangle of functors is the composite of the two others. -/
theorem functorOf_triangle (t : (nerve (CalculusFunctors ⦋0⦌)) _⦋2⦌)
    (x : (solidFramings ⦋0⦌).Elements) :
    (functorOf ((nerve (CalculusFunctors ⦋0⦌)).δ 1 t)).app x =
      (functorOf ((nerve (CalculusFunctors ⦋0⦌)).δ 2 t)).app x ≫
        (functorOf ((nerve (CalculusFunctors ⦋0⦌)).δ 0 t)).app x :=
  congrArg (fun f => f.hom.app x) (Functor.map_comp (show Fin 3 ⥤ CalculusFunctors ⦋0⦌ from t)
    (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) (homOfLE (show (1 : Fin 3) ≤ 2 by decide)))

/-- **Invertible functors of rigid braided categories are equivalences.** -/
theorem isWeakEquivalence_functorOf_of_isInvertible {e : (nerve (CalculusFunctors ⦋0⦌)) _⦋1⦌}
    (h : IsInvertible braidedSpace e) (x : (solidFramings ⦋0⦌).Elements) :
    IsWeakEquivalence ((functorOf e).app x) := by
  obtain ⟨⟨t, ht, ht'⟩, s, hs, hs'⟩ := h.exists_triangles
  have hid (y : (nerve (CalculusFunctors ⦋0⦌)) _⦋0⦌) (x : (solidFramings ⦋0⦌).Elements) :
      IsWeakEquivalence ((functorOf ((nerve (CalculusFunctors ⦋0⦌)).σ 0 y)).app x) :=
    (congrArg IsWeakEquivalence (congrArg (fun f => f.hom.app x) (CategoryTheory.Functor.map_id
      (show Fin 1 ⥤ CalculusFunctors ⦋0⦌ from y) 0))).mpr (isWeakEquivalence_id _)
  have h₁ := (forall_iff_of_mk_eq isHomotopyInvariant_preSurjective ht').2 fun x W _ =>
    (hid _ x W).2
  have h₂ := (forall_iff_of_mk_eq isHomotopyInvariant_preInjective hs').2 fun x W _ =>
    (hid _ x W).1
  have h₃ := (forall_iff_of_mk_eq isHomotopyInvariant_preSurjective ht).1 fun x =>
    preSurjective_of_comp ((congrArg (fun f => preSurjective f) (functorOf_triangle t x)).mp (h₁ x))
  have h₄ := (forall_iff_of_mk_eq isHomotopyInvariant_preInjective hs).1 fun x =>
    preInjective_of_comp ((congrArg (fun f => preInjective f) (functorOf_triangle s x)).mp (h₂ x))
  exact fun W _ => ⟨h₄ x W, h₃ x W⟩

/-! ### The equivalences -/

/-- The equivalences of families of calculi are functors. -/
def CalculusFamilies.toFunctors (p : SimplexCategory) : CalculusFamilies p ⥤ CalculusFunctors p :=
  ObjectProperty.lift _ (EquivalenceCategory.forget _) fun F => F.property

/-- The strings of equivalences among the strings of functors. -/
def equivalenceStrings : calculusNerves.flip ⟶ braidedSpace :=
  (flipFunctor _ _ _).map
    { app p := nerveMap (CalculusFamilies.toFunctors p.unop)
      naturality _ _ _ := rfl }

/-- A functor that is an equivalence, as a string of one equivalence. -/
def ofFunctor (s : (nerve (CalculusFunctors p)) _⦋1⦌)
    (h : ∀ x, IsWeakEquivalence ((functorOf s).app x)) : (nerve (CalculusFamilies p)) _⦋1⦌ :=
  ComposableArrows.mk₁ (⟨functorOf s, h⟩ : (⟨_, (ComposableArrows.left s).property⟩ :
    CalculusFamilies p) ⟶ ⟨_, (ComposableArrows.right s).property⟩)

/-- The functor of this string. -/
theorem equivalenceStrings_ofFunctor (s : (nerve (CalculusFunctors p)) _⦋1⦌)
    (h : ∀ x, IsWeakEquivalence ((functorOf s).app x)) :
    (equivalenceStrings.app (op ⦋1⦌)).app (op p) (ofFunctor s h) = s := by
  obtain ⟨A, B, f, rfl⟩ := ComposableArrows.mk₁_surjective s
  exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)

/-- Strings of one equivalence are determined by their functors. -/
theorem ofFunctor_equivalenceStrings (s : (nerve (CalculusFamilies p)) _⦋1⦌) :
    ofFunctor ((equivalenceStrings.app (op ⦋1⦌)).app (op p) s) (ComposableArrows.hom s).2 = s := by
  obtain ⟨A, B, f, rfl⟩ := ComposableArrows.mk₁_surjective s
  rfl

/-- Weak equivalences are a property up to weak equivalence. -/
theorem isHomotopyInvariant_isWeakEquivalence :
    IsHomotopyInvariant fun _ _ f => IsWeakEquivalence f := fun _ _ _ _ _ _ _ _ h hi hj =>
  ⟨fun hf => .of_comp_left hi (h ▸ hf.comp hj), fun hf' => .of_comp_right hj (h ▸ hi.comp hf')⟩

/-- Rigid braided categories are all equivalences up to weak equivalence, through the identities. -/
theorem isWeakEquivalence_σ_calculusNerves :
    IsWeakEquivalence (SimplicialObject.σ (X := calculusNerves.flip) (0 : Fin 1)) :=
  .of_comp_right (isWeakEquivalence_of_rlp_monomorphisms rlp_monomorphisms_target)
    ((congrArg IsWeakEquivalence (SimplicialObject.δ_comp_σ_self calculusNerves.flip)).mpr
      (isWeakEquivalence_id _))

/-- **The invertible functors of rigid braided categories are the equivalences.** -/
theorem mem_invSpace_braidedSpace_iff (hX : ∀ m : ℕ, SSet.KanComplex (braidedSpace _⦋m⦌))
    (s : (nerve (CalculusFunctors p)) _⦋1⦌) : s ∈ (invSpace braidedSpace).obj (op p) ↔
      ∀ x, IsWeakEquivalence ((functorOf s).app x) := by
  have key (i : Fin (p.len + 1)) := forall_vertex_iff isHomotopyInvariant_isWeakEquivalence s i
  refine ⟨fun h => (key 0).1 fun x => isWeakEquivalence_functorOf_of_isInvertible (h 0) x,
    fun h i => ?_⟩
  have hi := (key i).2 h
  obtain ⟨c, hc⟩ := isWeakEquivalence_σ_calculusNerves.bijective_mapπ₀.2
    (SSet.π₀.mk (X := calculusNerves.flip _⦋1⦌) (ofFunctor _ hi))
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  have e := congrArg (SSet.mapπ₀ (equivalenceStrings.app (op ⦋1⦌))) hc
  refine (isInvertible_congr_of_π₀_mk_eq hX ?_).1
    (isInvertible_degenerate braidedSpace ((equivalenceStrings.app (op ⦋0⦌)).app (op ⦋0⦌) y))
  refine Eq.trans ?_ (e.trans (congrArg SSet.π₀.mk (equivalenceStrings_ofFunctor _ hi)))
  exact congrArg SSet.π₀.mk (congrArg (fun f => f.app (op ⦋0⦌) y)
    (equivalenceStrings.naturality (SimplexCategory.σ (0 : Fin 1)).op)).symm

/-- Strings of no equivalences are those of no functors. -/
instance isIso_equivalenceStrings_zero : IsIso (equivalenceStrings.app (op ⦋0⦌)) := by
  have (p : SimplexCategoryᵒᵖ) : IsIso ((equivalenceStrings.app (op ⦋0⦌)).app p) :=
    (isIso_iff_bijective _).2 ⟨fun s s' h => ComposableArrows.ext₀ (C := CalculusFamilies p.unop)
      (EquivalenceCategory.ext (congrArg (fun t => (ComposableArrows.left
        (C := CalculusFunctors p.unop) (n := 0) t).obj) h)), fun s =>
          ⟨(nerveEquiv (C := CalculusFamilies p.unop)).symm ⟨(ComposableArrows.left
            (C := CalculusFunctors p.unop) (n := 0) s).obj, (ComposableArrows.left
              (C := CalculusFunctors p.unop) (n := 0) s).property⟩,
          ComposableArrows.ext₀ (C := CalculusFunctors p.unop) rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- The equivalences are the invertible functors. -/
theorem exists_isIso_invSpace_braidedSpace
    (hX : ∀ m : ℕ, SSet.KanComplex (braidedSpace _⦋m⦌)) :
    ∃ j : calculusNerves.flip _⦋1⦌ ⟶ (invSpace braidedSpace : SSet.{1}), IsIso j ∧
      j ≫ (invSpace braidedSpace).ι = equivalenceStrings.app (op ⦋1⦌) := by
  let j : calculusNerves.flip _⦋1⦌ ⟶ (invSpace braidedSpace : SSet.{1}) :=
    SSet.Subcomplex.lift (equivalenceStrings.app (op ⦋1⦌)) <| by
      rintro p _ ⟨s, rfl⟩
      exact (mem_invSpace_braidedSpace_iff hX _).2 (ComposableArrows.hom s).2
  have (p : SimplexCategoryᵒᵖ) : IsIso (j.app p) :=
    (isIso_iff_bijective _).2 ⟨fun s s' h => by
      have key {t t' : (nerve (CalculusFunctors p.unop)) _⦋1⦌} (e : t = t') (ht ht') :
          ofFunctor t ht = ofFunctor t' ht' := by
        subst e
        rfl
      exact (ofFunctor_equivalenceStrings s).symm.trans ((key (congrArg Subtype.val h) _ _).trans
        (ofFunctor_equivalenceStrings s')), fun s =>
          ⟨ofFunctor s.1 ((mem_invSpace_braidedSpace_iff hX _).1 s.2),
            Subtype.ext (equivalenceStrings_ofFunctor _ _)⟩⟩
  exact ⟨j, NatIso.isIso_of_isIso_app _, SSet.Subcomplex.lift_ι _ _⟩

/-- **The (∞,1)-category of rigid braided monoidal (∞,1)-categories is complete**: up to weak
equivalence its invertible functors are the identities. -/
theorem isWeakEquivalence_toInvSpace_braidedSpace
    (hX : ∀ m : ℕ, SSet.KanComplex (braidedSpace _⦋m⦌)) :
    IsWeakEquivalence (toInvSpace braidedSpace) := by
  obtain ⟨j, _, hj⟩ := exists_isIso_invSpace_braidedSpace hX
  refine .of_comp_left (isWeakEquivalence_of_isIso (equivalenceStrings.app (op ⦋0⦌))) ?_
  have e : equivalenceStrings.app (op ⦋0⦌) ≫ toInvSpace braidedSpace =
      SimplicialObject.σ (X := calculusNerves.flip) (0 : Fin 1) ≫ j := by
    refine (cancel_mono (invSpace braidedSpace).ι).1 ?_
    rw [Category.assoc, Category.assoc, hj]
    exact (equivalenceStrings.naturality (SimplexCategory.σ (0 : Fin 1)).op).symm
  rw [e]
  exact isWeakEquivalence_σ_calculusNerves.comp (isWeakEquivalence_of_isIso j)

/-- **Rigid braided monoidal (∞,1)-categories and their functors form a complete Segal space.** -/
theorem isCompleteSegalSpace_braidedSpace : IsCompleteSegalSpace braidedSpace :=
  ⟨isSegalSpace_braidedSpace,
    isWeakEquivalence_toInvSpace_braidedSpace isSegalSpace_braidedSpace.1⟩

/-- **The homotopy fixed points of the rotations form a complete Segal space.** -/
theorem isCompleteSegalSpace_fixedPointSpace : IsCompleteSegalSpace fixedPointSpace :=
  ⟨isSegalSpace_fixedPointSpace, isWeakEquivalence_toInvSpace_fixedPointLevels rotations
    isSegalSpace_braidedSpace.1 isCompleteSegalSpace_braidedSpace.2⟩

end Supplements
