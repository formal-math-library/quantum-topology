import Canon.CategoryTheory.Collage
import Canon.Lemmas.InfinityCat.LocalOver
import Canon.Lemmas.InfinityCat.ProductDescent
import Canon.Lemmas.InfinityCat.StructuredArrowDescent
import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Yoneda

/-!
# Descent along a functor with coreflective towers

Let `Θ : L ⥤ Q` be a functor between categories over `P` by `pr : L ⥤ P` and `π : Q ⥤ P`, with a
transformation `τ : pr ⟶ Θ ⋙ π`.  Suppose that for every object `x` of `P` some functor into the
arrows from `x` into the image of `pr` is a left adjoint and stays one after composing with `Θ`
into the arrows from `x` into the image of `π`, as is a tower of thickenings of `x`.  Then every
left fibration is local along the nerve of `Θ`, and along its products with any simplicial set:
sections over `Q` restrict to sections over `L` by an equivalence.

## Main definitions and results

* `InfinityCat.TowerDescent.outArrows`: the map on arrows from an object.
* `InfinityCat.TowerDescent.isLocalOver_nerveMap`: locality along the nerve of `Θ`.
* `InfinityCat.TowerDescent.isLocalOver_whiskerRight_nerveMap`: locality along its products.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.TowerDescent

variable {L Q P : Type max u v} [Category.{v} L] [Category.{v} Q] [Category.{v} P]
  (Θ : L ⥤ Q) (pr : L ⥤ P) (π : Q ⥤ P) (τ : pr ⟶ Θ ⋙ π)

/-- An arrow from `x` into the image of `pr` continues to one into the image of `π`. -/
def outArrows (x : P) : StructuredArrow x pr ⥤ StructuredArrow x π where
  obj s := StructuredArrow.mk (Y := Θ.obj s.right) (s.hom ≫ τ.app s.right)
  map {s s'} g := StructuredArrow.homMk (Θ.map g.right)
    ((Category.assoc _ _ _).trans ((congrArg (s.hom ≫ ·) (τ.naturality g.right).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ τ.app s'.right) (StructuredArrow.w g)))))
  map_id _ := StructuredArrow.ext _ _ (Θ.map_id _)
  map_comp _ _ := StructuredArrow.ext _ _ (Θ.map_comp _ _)

/-- The category with the objects of `L` and of `Q` and the maps `Θ l ⟶ q` between them. -/
abbrev Total : Type max u v := CategoryTheory.Collage (Θ.op ⋙ coyoneda)

/-- Its retraction onto `Q`. -/
def retraction : Total Θ ⥤ Q :=
  CategoryTheory.Collage.mkFunctor Θ (𝟭 Q) (fun _ _ x => x) (fun _ _ _ => rfl) fun _ _ _ _ _ => rfl

/-- Its projection to `P`. -/
def projection : Total Θ ⥤ P :=
  CategoryTheory.Collage.mkFunctor pr π (fun a _ x => τ.app a ≫ π.map x)
    (fun {a a'} f b (x : Θ.obj a' ⟶ b) => by
      change τ.app a ≫ π.map (Θ.map f ≫ x) = pr.map f ≫ τ.app a' ≫ π.map x
      rw [π.map_comp]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ π.map x) (τ.naturality f).symm).trans (Category.assoc _ _ _)))
    (fun a b b' g (x : Θ.obj a ⟶ b) => by
      change τ.app a ≫ π.map (x ≫ g) = (τ.app a ≫ π.map x) ≫ π.map g
      rw [π.map_comp, Category.assoc])

/-- The retraction onto `Q` is a left adjoint of the inclusion of `Q`. -/
def retractionAdjunction :
    retraction Θ ⊣ (CategoryTheory.Collage.inclRight : Q ⥤ Total Θ) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X q => match X with
        | .left _ => Equiv.refl _
        | .right _ => Equiv.refl _
      homEquiv_naturality_left_symm := by
        rintro (_ | _) (_ | _) q f g
        all_goals first
          | exact PEmpty.elim (f : PEmpty)
          | rfl
      homEquiv_naturality_right := by
        rintro (_ | _) q q' f g
        all_goals rfl }

/-- The objects of `L`. -/
def sourceObjects : ObjectProperty (Total Θ) := fun X => ∃ l, X = .left l

/-- The inclusion of `L` onto its objects. -/
def toSourceObjects : L ⥤ (sourceObjects Θ).FullSubcategory :=
  (sourceObjects Θ).lift CategoryTheory.Collage.inclLeft fun l => ⟨l, rfl⟩

/-- The category of the objects of `L` is equivalent to `L`. -/
theorem isEquivalence_toSourceObjects : (toSourceObjects Θ).IsEquivalence where
  faithful := ⟨fun h => congrArg InducedCategory.Hom.hom h⟩
  full := ⟨fun f => ⟨f.hom, rfl⟩⟩
  essSurj := ⟨fun ⟨X, hX⟩ => by
    obtain ⟨l, rfl⟩ := hX
    exact ⟨l, ⟨Iso.refl _⟩⟩⟩

/-- The arrows from `x` into the objects of `L`. -/
abbrev sourceArrows (x : P) :
    ObjectProperty (StructuredArrow x (projection Θ pr π τ)) :=
  (sourceObjects Θ).inverseImage (StructuredArrow.proj x (projection Θ pr π τ))

/-- The arrows from `x` into the image of `pr` are those into the objects of `L`. -/
def toSourceArrows (x : P) :
    StructuredArrow x pr ⥤ (sourceArrows Θ pr π τ x).FullSubcategory :=
  (sourceArrows Θ pr π τ x).lift
    { obj := fun s => StructuredArrow.mk (S := x) (T := projection Θ pr π τ)
        (Y := CategoryTheory.Collage.left s.right) s.hom
      map := fun g => StructuredArrow.homMk g.right (StructuredArrow.w g)
      map_id := fun _ => StructuredArrow.ext _ _ rfl
      map_comp := fun _ _ => StructuredArrow.ext _ _ rfl }
    fun s => ⟨s.right, rfl⟩

/-- The two descriptions of the arrows into the objects of `L` agree. -/
theorem isEquivalence_toSourceArrows (x : P) :
    (toSourceArrows Θ pr π τ x).IsEquivalence where
  faithful := ⟨fun {s s'} g g' h => StructuredArrow.ext _ _
    (congrArg (fun f : (toSourceArrows Θ pr π τ x).obj s ⟶ _ => f.hom.right) h)⟩
  full := ⟨fun {s s'} f => ⟨StructuredArrow.homMk (f.hom.right : s.right ⟶ s'.right)
      (StructuredArrow.w f.hom), InducedCategory.hom_ext (StructuredArrow.ext _ _ rfl)⟩⟩
  essSurj := ⟨fun ⟨⟨⟨⟨⟩⟩, r, f⟩, hr⟩ => by
    obtain ⟨l, hl⟩ := hr
    change r = _ at hl
    subst hl
    exact ⟨StructuredArrow.mk (S := x) (T := pr) (Y := l) f, ⟨eqToIso rfl⟩⟩⟩

/-- An object corepresenting the maps from the values of a functor makes the costructured arrows
have a terminal object. -/
theorem hasTerminal_costructuredArrow {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    (Z : D) {R : C} (e : ∀ n, (F.obj n ⟶ Z) ≃ (n ⟶ R))
    (he : ∀ {n n' : C} (φ : n ⟶ n') (g : F.obj n' ⟶ Z), e n (F.map φ ≫ g) = φ ≫ e n' g) :
    Limits.HasTerminal (CostructuredArrow F Z) := by
  refine (Limits.IsTerminal.ofUniqueHom (Y := CostructuredArrow.mk ((e R).symm (𝟙 R)))
    (fun g => CostructuredArrow.homMk (e _ g.hom) ((e _).injective ?_)) ?_).hasTerminal
  · exact (he _ _).trans ((congrArg (_ ≫ ·) ((e R).apply_symm_apply _)).trans (Category.comp_id _))
  · intro g m
    refine CostructuredArrow.hom_ext _ _ ?_
    refine Eq.trans ?_ (congrArg (e g.left) (CostructuredArrow.w m))
    exact ((he _ _).trans ((congrArg (m.left ≫ ·) ((e R).apply_symm_apply _)).trans
      (Category.comp_id _))).symm

/-- A tower that is a left adjoint into both parts is one into all arrows from `x`. -/
theorem isLeftAdjoint_comp_ι {x : P} {N : Type max u v} [Category.{v} N]
    (T : N ⥤ StructuredArrow x pr) [T.IsLeftAdjoint]
    [(T ⋙ outArrows Θ pr π τ x).IsLeftAdjoint] :
    (T ⋙ toSourceArrows Θ pr π τ x ⋙ (sourceArrows Θ pr π τ x).ι).IsLeftAdjoint := by
  let a₁ := Adjunction.ofIsLeftAdjoint T
  let a₂ := Adjunction.ofIsLeftAdjoint (T ⋙ outArrows Θ pr π τ x)
  let F := T ⋙ toSourceArrows Θ pr π τ x ⋙ (sourceArrows Θ pr π τ x).ι
  suffices ∀ Y, Limits.HasTerminal (CostructuredArrow F Y) from
    isLeftAdjoint_of_costructuredArrowTerminals F
  rintro ⟨⟨⟨⟩⟩, (l | q), f⟩
  · let Y : StructuredArrow x pr := StructuredArrow.mk (Y := l) f
    let Z : StructuredArrow x (projection Θ pr π τ) :=
      StructuredArrow.mk (Y := CategoryTheory.Collage.left l) f
    let e : ∀ n, (F.obj n ⟶ Z) ≃ (T.obj n ⟶ Y) := fun n =>
      { toFun := fun g => StructuredArrow.homMk (g.right : (T.obj n).right ⟶ l)
          (StructuredArrow.w g)
        invFun := fun g => StructuredArrow.homMk (f := F.obj n) (f' := Z) g.right
          (StructuredArrow.w g)
        left_inv := fun _ => StructuredArrow.ext _ _ rfl
        right_inv := fun _ => StructuredArrow.ext _ _ rfl }
    exact hasTerminal_costructuredArrow F Z (fun n => (e n).trans (a₁.homEquiv n Y))
      fun φ g => (congrArg (a₁.homEquiv _ Y) (StructuredArrow.ext _ _ rfl)).trans
        (a₁.homEquiv_naturality_left (f := φ) (g := e _ g))
  · let Y : StructuredArrow x π := StructuredArrow.mk (Y := q) f
    let Z : StructuredArrow x (projection Θ pr π τ) :=
      StructuredArrow.mk (Y := CategoryTheory.Collage.right q) f
    let e : ∀ n, (F.obj n ⟶ Z) ≃ ((T ⋙ outArrows Θ pr π τ x).obj n ⟶ Y) := fun n =>
      { toFun := fun g => StructuredArrow.homMk (g.right : Θ.obj (T.obj n).right ⟶ q)
          ((Category.assoc _ _ _).trans (StructuredArrow.w g))
        invFun := fun g => StructuredArrow.homMk (f := F.obj n) (f' := Z) g.right
          ((Category.assoc _ _ _).symm.trans (StructuredArrow.w g))
        left_inv := fun _ => StructuredArrow.ext _ _ rfl
        right_inv := fun _ => StructuredArrow.ext _ _ rfl }
    exact hasTerminal_costructuredArrow F Z (fun n => (e n).trans (a₂.homEquiv n Y))
      fun φ g => (congrArg (a₂.homEquiv _ Y) (StructuredArrow.ext _ _ rfl)).trans
        (a₂.homEquiv_naturality_left (f := φ) (g := e _ g))

variable {B : SSet.{max u v}} [Quasicategory B] {W : Over B} (hW : leftFibrations W.hom)
  (h : ∀ x : P, ∃ (N : Type max u v) (_ : Category.{v} N) (T : N ⥤ StructuredArrow x pr),
    T.IsLeftAdjoint ∧ (T ⋙ outArrows Θ pr π τ x).IsLeftAdjoint)

include hW h in
/-- Left fibrations are local along the inclusion of `L`. -/
theorem isLocalOver_nerveMap_inclLeft (w : nerve (Total Θ) ⟶ B) :
    IsLocalOver W (nerveMap (CategoryTheory.Collage.inclLeft : L ⥤ Total Θ)) w := by
  have := isEquivalence_toSourceObjects Θ
  refine isLocalOver_nerveMap_comp (F := toSourceObjects Θ) (G := (sourceObjects Θ).ι) rfl
    (isLocalOver_nerveMap_of_isEquivalence _ _ hW) ?_
  refine isLocalAlong_nerveMap_ι_of_forall_structuredArrow (projection Θ pr π τ) _ w hW
    fun x => ?_
  obtain ⟨N, _, T, hT, hT'⟩ := h x
  have := isEquivalence_toSourceArrows Θ pr π τ x
  have := isLeftAdjoint_comp_ι Θ pr π τ T
  exact isLocalOver_nerveMap_of_comp_left
    (Functor.assoc T (toSourceArrows Θ pr π τ x) (sourceArrows Θ pr π τ x).ι)
    (isLocalOver_nerveMap_of_adjunction
      ((Adjunction.ofIsLeftAdjoint T).comp (toSourceArrows Θ pr π τ x).asEquivalence.toAdjunction)
      _ hW)
    (isLocalOver_nerveMap_of_adjunction (Adjunction.ofIsLeftAdjoint
      (T ⋙ toSourceArrows Θ pr π τ x ⋙ (sourceArrows Θ pr π τ x).ι)) _ hW)

include hW h in
/-- **Descent along a functor with coreflective towers.** -/
theorem isLocalOver_nerveMap (w : nerve Q ⟶ B) : IsLocalOver W (nerveMap Θ) w :=
  isLocalOver_nerveMap_comp (F := CategoryTheory.Collage.inclLeft) (G := retraction Θ) rfl
    (isLocalOver_nerveMap_inclLeft Θ pr π τ hW h _)
    (isLocalOver_nerveMap_of_adjunction (retractionAdjunction Θ) w hW)

/-- The nerve of the inclusion of `L` is a monomorphism. -/
theorem mono_nerveMap_inclLeft :
    Mono (nerveMap (CategoryTheory.Collage.inclLeft : L ⥤ Total Θ)) := by
  have : ∀ Δ, Mono ((nerveMap (CategoryTheory.Collage.inclLeft : L ⥤ Total Θ)).app Δ) := fun Δ =>
    (mono_iff_injective _).2 fun a b hab => by
      have hobj : ∀ i, a.obj i = b.obj i := fun i => CategoryTheory.Collage.left.inj
        (congrArg (fun F : ComposableArrows (Total Θ) Δ.unop.len => F.obj i) hab)
      refine CategoryTheory.Functor.ext hobj fun i j f => ?_
      have hincl : (CategoryTheory.Collage.inclLeft : L ⥤ Total Θ).Faithful := ⟨fun h => h⟩
      exact hincl.map_injective ((Functor.congr_hom hab f).trans (by
        rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
        rfl))
  exact NatTrans.mono_of_mono_app _

include hW in
/-- Left fibrations are local along the products of the retraction. -/
theorem isLocalOver_whiskerRight_retraction {Y : SSet.{max u v}} (G : nerve Q ⊗ Y ⟶ B) :
    IsLocalOver W (nerveMap (retraction Θ) ▷ Y) G := by
  let i : nerve Q ⟶ nerve (Total Θ) := nerveMap CategoryTheory.Collage.inclRight
  let r : nerve (Total Θ) ⟶ nerve Q := nerveMap (retraction Θ)
  have hir : i ≫ r = 𝟙 _ := rfl
  have : Mono i := mono_of_mono_fac hir
  have hi : IsLocalOver W (i ▷ Y) (r ▷ Y ≫ G) := by
    refine isLocalAlong_whiskerRight_of_forall_vertex hW i _ fun y => ?_
    have hy : lift (𝟙 (nerve (Total Θ))) (SSet.const y) ≫ r ▷ Y =
        r ≫ lift (𝟙 (nerve Q)) (SSet.const y) := by
      rw [lift_whiskerRight, comp_lift, Category.id_comp, Category.comp_id, comp_const]
    have := IsLocalOver.of_comp_right (f := i) (g := r)
      (w := lift (𝟙 (nerve Q)) (SSet.const y) ≫ G)
      (isLocalOver_nerveMap_of_adjunction (retractionAdjunction Θ) _ hW)
      (by rw [hir]; exact IsLocalOver.of_isIso hW _ _)
    rw [← Category.assoc r, ← hy, Category.assoc] at this
    exact this
  refine IsLocalOver.of_comp_left hi ?_
  rw [← comp_whiskerRight, hir, id_whiskerRight]
  exact IsLocalOver.of_isIso hW _ _

include hW h in
/-- **Descent along the products of a functor with coreflective towers.** -/
theorem isLocalOver_whiskerRight_nerveMap {Y : SSet.{max u v}} (G : nerve Q ⊗ Y ⟶ B) :
    IsLocalOver W (nerveMap Θ ▷ Y) G := by
  have := mono_nerveMap_inclLeft Θ
  have hl : IsLocalOver W (nerveMap (CategoryTheory.Collage.inclLeft : L ⥤ Total Θ) ▷ Y)
      (nerveMap (retraction Θ) ▷ Y ≫ G) :=
    isLocalAlong_whiskerRight_of_forall_vertex hW _ _ fun y =>
      isLocalOver_nerveMap_inclLeft Θ pr π τ hW h _
  have hc := hl.comp (isLocalOver_whiskerRight_retraction Θ hW G)
  rw [← comp_whiskerRight] at hc
  exact hc

end InfinityCat.TowerDescent

end
