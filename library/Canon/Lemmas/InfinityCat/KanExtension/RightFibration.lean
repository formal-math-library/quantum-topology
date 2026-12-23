import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.DeformationAnodyne
import Canon.Lemmas.InfinityCat.KanExtension.ColimitTransport
import Canon.Lemmas.InfinityCat.KanExtension.Slices

/-!
# Kan extensions along right fibrations

If `K` has an initial object, the inclusions of the cone at the vertex `0` into the rim of
`K ⋆ [r + 1]`, and of the rim into all of it, deform onto this object, so they are left anodyne.
Hence a cone on `K` in the total space of a left fibration is a colimit cone exactly when its image
in the base is one.  So, for a class of objects that contains a terminal object, a functor to the
total space of a right fibration is a right Kan extension exactly when its image in the base is one
(compare Lurie, *Higher topos theory*, Proposition 4.4.2.9).

## Main results

* `InfinityCat.NerveCone.isColimitOver_comp_iff_of_leftFibrations`: colimit cones.
* `InfinityCat.KanExtension.isRightKanExtension_comp_iff`: right Kan extensions.
-/

universe v u

open CategoryTheory Simplicial SSet Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.NerveCone

variable {K : Type u} [Category.{v} K] {a : K} (ha : IsInitial a)

include ha in
/-- An initial object of `K` has at most one arrow to an object of `K ⋆ [r]`. -/
theorem subsingleton_hom_left {r : ℕ} (x : Join K (Fin (r + 1))) :
    Subsingleton (Join.left a ⟶ x) := by
  rcases x with x | x
  · exact ⟨fun g g' ↦ ULift.ext _ _ (ha.hom_ext _ _)⟩
  · exact ⟨fun g g' ↦ Subsingleton.elim (α := PUnit) _ _⟩

/-- The arrows of `K ⋆ [r]` from an initial object of `K`. -/
def fromInitial (r : ℕ) : (Functor.const (Join K (Fin (r + 1)))).obj (Join.left a) ⟶ 𝟭 _ where
  app
    | .left k => (Join.inclLeft K _).map (ha.to k)
    | .right j => Join.edge a j
  naturality _ y _ := (subsingleton_hom_left ha y).elim _ _

/-- The arrows from an initial object are compatible with the cone at the vertex `0`. -/
theorem transformationFunctor_fromInitial (r : ℕ) :
    transformationFunctor (fromInitial ha 0) ⋙ inclZero K (r + 1) =
      (𝟭 (Fin 2)).prod (inclZero K (r + 1)) ⋙ transformationFunctor (fromInitial ha (r + 1)) := by
  have hobj : ∀ z, (transformationFunctor (fromInitial ha 0) ⋙ inclZero K (r + 1)).obj z =
      ((𝟭 (Fin 2)).prod (inclZero K (r + 1)) ⋙
        transformationFunctor (fromInitial ha (r + 1))).obj z := by
    rintro ⟨j, z⟩
    fin_cases j <;> rfl
  refine CategoryTheory.Functor.hext hobj ?_
  rintro ⟨j, z⟩ ⟨j', z'⟩ g
  have key : ∀ {x y x' y' : Join K (Fin (r + 2))} (f : x ⟶ y) (f' : x' ⟶ y'),
      x = .left a → x = x' → y = y' → HEq f f' := by
    rintro x y _ _ f f' rfl rfl rfl
    exact heq_of_eq ((subsingleton_hom_left ha y).elim _ _)
  have h := leOfHom g.1
  match j, j' with
  | 0, _ => exact key _ _ rfl (hobj _) (hobj _)
  | 1, 0 => exact absurd h (show ¬ ((1 : Fin 2) ≤ 0) by decide)
  | 1, 1 =>
    exact heq_of_eq ((congrArg (inclZero K (r + 1)).map (Category.id_comp g.2)).trans
      (Category.id_comp ((inclZero K (r + 1)).map g.2)).symm)

/-- The homotopy from an initial object of `K`, on the chains that miss a vertex. -/
def rimFromInitial (r : ℕ) :
    (rim K r : SSet.{max u v}) ⊗ Δ[1] ⟶ (rim K r : SSet.{max u v}) :=
  Subcomplex.lift ((rim K r).ι ▷ Δ[1] ≫ nerveHomotopy (fromInitial ha r)) (by
    rintro m _ ⟨⟨⟨x, l, hl⟩, t⟩, rfl⟩
    have key : ∀ (j : Fin 2) (y : Join K (Fin (r + 1))),
        (transformationFunctor (fromInitial ha r)).obj (j, y) = .right l → y = .right l := by
      rintro j y hy
      fin_cases j
      · cases hy
      · exact hy
    exact ⟨l, fun i hi ↦ hl i (key _ _ hi)⟩)

/-- The chains at an initial object of `K` miss every vertex. -/
def rimInitial (_ : IsInitial a) (r : ℕ) : (rim K r : SSet.{max u v}) _⦋0⦌ :=
  ⟨nerveEquiv.symm (Join.left a), 0, fun _ ↦ nofun⟩

/-- The homotopy on the rim is the restriction of that on `K ⋆ [r]`. -/
theorem rimFromInitial_ι (r : ℕ) : rimFromInitial ha r ≫ (rim K r).ι =
    (rim K r).ι ▷ Δ[1] ≫ nerveHomotopy (fromInitial ha r) :=
  Subcomplex.lift_ι _ _

/-- The start of the homotopy is constant. -/
theorem ι₀_rimFromInitial (r : ℕ) : ι₀ ≫ rimFromInitial ha r = SSet.const (rimInitial ha r) := by
  rw [← cancel_mono (rim K r).ι, Category.assoc, rimFromInitial_ι, ι₀_comp_assoc,
    ι₀_nerveHomotopy, nerveMap_const]
  exact (comp_const _ _).trans (const_comp (rimInitial ha r) (rim K r).ι).symm

/-- The end of the homotopy is the identity. -/
theorem ι₁_rimFromInitial (r : ℕ) : ι₁ ≫ rimFromInitial ha r = 𝟙 _ := by
  rw [← cancel_mono (rim K r).ι, Category.assoc, rimFromInitial_ι, ι₁_comp_assoc,
    ι₁_nerveHomotopy]
  rfl

include ha in
/-- **The cone at the vertex `0` is left anodyne in the rim**, if `K` has an initial object. -/
theorem leftAnodyne_toRim (r : ℕ) : leftAnodyne (toRim (K := K) r) := by
  refine leftAnodyne_of_deformation (toRim r)
    (SSet.const (X := (rim K (r + 1) : SSet.{max u v})) (nerveEquiv.symm (Join.left a)))
    (rimFromInitial ha (r + 1)) (nerveHomotopy (fromInitial ha 0)) ?_ ?_ ?_
  · refine (ι₀_rimFromInitial ha _).trans (Eq.trans ?_ (const_comp _ (toRim r)).symm)
    exact congrArg SSet.const (Subtype.ext (ComposableArrows.ext₀ rfl))
  · exact ι₁_rimFromInitial ha _
  · ext m ⟨x, t⟩
    exact Subtype.ext (congrArg (fun Φ ↦ (SimplexCategory.toCat.map
      (stdSimplex.objEquiv t)).toFunctor.prod' (x : ComposableArrows (Join K (Fin 1)) _) ⋙ Φ)
        (transformationFunctor_fromInitial ha r))

include ha in
/-- **The rim is left anodyne**, if `K` has an initial object. -/
theorem leftAnodyne_rim_ι (r : ℕ) : leftAnodyne (rim K r).ι := by
  refine leftAnodyne_of_deformation _ (SSet.const (rimInitial ha r))
    (nerveHomotopy (fromInitial ha r)) (rimFromInitial ha r) ?_ ?_ (rimFromInitial_ι ha r)
  · rw [ι₀_nerveHomotopy, nerveMap_const, const_comp]
    rfl
  · rw [ι₁_nerveHomotopy]
    rfl

include ha in
/-- **Colimit cones along a left fibration.**  If `K` has an initial object, a cone on `K` in the
total space of a left fibration is a colimit cone exactly when its image in the base is one. -/
theorem isColimitOver_comp_iff_of_leftFibrations {U C S : SSet.{max u v}} {π : U ⟶ C}
    (hπ : leftFibrations π) (p : C ⟶ S) (F : nerve (Join K (Fin 1)) ⟶ U) :
    IsColimitOver (π ≫ p) F ↔ IsColimitOver p (F ≫ π) := by
  constructor
  · intro h r f w hw hF
    have := leftAnodyne_toRim ha r π hπ
    have sq : CommSq F (toRim r) π f := ⟨hF.symm⟩
    obtain ⟨G, hG, hGw⟩ := h r sq.lift w (by rw [← hw, ← Category.assoc, sq.fac_right]) sq.fac_left
    exact ⟨G ≫ π, by rw [← Category.assoc, hG, sq.fac_right], by rw [Category.assoc, hGw]⟩
  · intro h r f w hw hF
    obtain ⟨G, hG, hGw⟩ := h r (f ≫ π) w (by rw [Category.assoc, hw]) (by rw [← hF, Category.assoc])
    have := leftAnodyne_rim_ι ha (r + 1) π hπ
    have sq : CommSq f (rim K (r + 1)).ι π G := ⟨hG.symm⟩
    exact ⟨sq.lift, sq.fac_left, by rw [← Category.assoc, sq.fac_right, hGw]⟩

end InfinityCat.NerveCone

namespace InfinityCat.KanExtension

variable {Q : Type (max u v)} [Category.{v} Q] {P : Q → Prop} {t : Q}

/-- A terminal object in a class is initial over every object of the opposite. -/
def isInitialBelow (ht : IsTerminal t) (hP : P t) (b : Qᵒᵖ) :
    IsInitial (CostructuredArrow.mk (S := ObjectProperty.ι fun a : Qᵒᵖ ↦ P a.unop)
      (Y := (⟨op t, hP⟩ : ObjectProperty.FullSubcategory _)) (ht.from b.unop).op :
        Below (fun a : Qᵒᵖ ↦ P a.unop) b) :=
  IsInitial.ofUniqueHom (fun a ↦ CostructuredArrow.homMk
      (ObjectProperty.homMk (ht.from a.left.obj.unop).op) (Quiver.Hom.unop_inj (ht.hom_ext _ _)))
    fun _ _ ↦ CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
      (Quiver.Hom.unop_inj (ht.hom_ext _ _)))

/-- **Right Kan extensions along a right fibration.**  If a terminal object lies in the class, a
functor to the total space is a right Kan extension exactly when its image in the base is one. -/
theorem isRightKanExtension_comp_iff (ht : IsTerminal t) (hP : P t) {E D S : SSet.{max u v}}
    {π : E ⟶ D} (hπ : leftFibrations (opFunctor.map π)) (q : D ⟶ S) (F : nerve Q ⟶ E) :
    IsRightKanExtension (π ≫ q) P F ↔ IsRightKanExtension q P (F ≫ π) := by
  refine forall₂_congr fun b _ ↦ ?_
  have e : dual (𝟭 Qᵒᵖ) (F ≫ π) = dual (𝟭 Qᵒᵖ) F ≫ opFunctor.map π := by
    rw [dual, dual, Functor.map_comp, Category.assoc]
  rw [Functor.map_comp, e, ← Category.assoc]
  exact NerveCone.isColimitOver_comp_iff_of_leftFibrations (isInitialBelow ht hP b) hπ _ _

end InfinityCat.KanExtension
