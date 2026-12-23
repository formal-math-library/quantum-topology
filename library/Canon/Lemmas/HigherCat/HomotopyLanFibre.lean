import Canon.Lemmas.HigherCat.HomotopyLan
import Canon.Lemmas.HigherCat.NerveContraction
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# The values of a diagram in its homotopy left Kan extension

Let `q : C ⥤ D` be a functor with co-Cartesian lifts.  Then the value at `d` of the homotopy left
Kan extension of a diagram `G` along `q` is the total space over the fibre of `q`, the homotopy
colimit of `G` over the objects `c` with `q c = d`.

The value of `G` at an object `c` maps to the homotopy left Kan extension at `d`, for every map
`q c ⟶ d`.  Let `G` have a map to the restriction of a diagram `Z` on `D` that is a weak equivalence
on contractible final parts.  Then the value at `c` is the whole space as soon as its map to the
value of `Z` at `d` is a weak equivalence.

## Main definitions

* `HigherCat.uliftHomotopyLan.fiberMap`: the map from the total space over a fibre of `q`.
* `HigherCat.uliftHomotopyLan.ι`: the inclusion of the value at an object.

## Main results

* `HigherCat.uliftHomotopyLan.isWeakEquivalence_fiberMap`
* `HigherCat.HasContractibleFinalParts.isWeakEquivalence_nerve_fiber`
* `HigherCat.HasContractibleFinalParts.isWeakEquivalence_ι`
-/

universe u v w

open CategoryTheory CobordismProgram FoundationalLemmas.Cofinal

noncomputable section

namespace HigherCat

section Small

variable {C D : Type u} [SmallCategory C] [SmallCategory D] {q : C ⥤ D}

/-- The inclusion of a fibre is a weak equivalence if the map from the fibre to the value of a
suitable diagram is one. -/
theorem homotopyLan.isWeakEquivalence_ι {G : C ⥤ SSet.{u}} {Z : D ⥤ SSet.{u}} (τ : G ⟶ q ⋙ Z)
    {d : D} {I : Type u} [SmallCategory I] (Φ : I ⥤ CostructuredArrow q d)
    (hI : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (nerve I)))
    (hΦ : ∀ X, IsWeakEquivalence
      (SSet.stdSimplex.isTerminalObj₀.from (nerve (StructuredArrow X Φ))))
    (hτ : ∀ i, IsWeakEquivalence (τ.app (Φ.obj i).left ≫ Z.map (Φ.obj i).hom))
    {X : CostructuredArrow q d} (hX : IsWeakEquivalence (τ.app X.left ≫ Z.map X.hom)) :
    IsWeakEquivalence (homotopyColimit.ι (CostructuredArrow.proj q d ⋙ G) X) :=
  (homotopyLan.isWeakEquivalence_map_comp_counit τ Φ hI hΦ hτ).of_comp_right hX

/-- The inclusions of a fibre for two weakly equivalent diagrams are weak equivalences together. -/
theorem homotopyLan.isWeakEquivalence_ι_iff {G G' : C ⥤ SSet.{u}} (h : AreWeaklyEquivalent G G')
    {d : D} {X : CostructuredArrow q d} :
    IsWeakEquivalence (homotopyColimit.ι (CostructuredArrow.proj q d ⋙ G) X) ↔
      IsWeakEquivalence (homotopyColimit.ι (CostructuredArrow.proj q d ⋙ G') X) := by
  induction h with
  | rel F G h =>
    obtain ⟨τ, hτ⟩ := h
    have e := homotopyColimit.ι_naturality (Functor.whiskerLeft (CostructuredArrow.proj q d) τ) X
    have h := isWeakEquivalence_homotopyColimit_map
      (Functor.whiskerLeft (CostructuredArrow.proj q d) τ) fun Y => hτ _
    exact ⟨fun hF => (hτ X.left).of_comp_left (e ▸ hF.comp h),
      fun hG => h.of_comp_right (e ▸ (hτ X.left).comp hG)⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Small

variable {C D : Type w} [SmallCategory C] [SmallCategory D]

section Fibre

variable (q : C ⥤ D) (d : D)

/-- The fibre of a functor `q` over `d`, as a part of the category of maps from values of `q` to
`d`. -/
def fiberToCostructuredArrow : AsSmall.{u} (q.Fiber d) ⥤
    CostructuredArrow (AsSmall.down ⋙ q ⋙ AsSmall.up : AsSmall.{u} C ⥤ AsSmall.{u} D)
      (AsSmall.up.obj d) where
  obj a := CostructuredArrow.mk (Y := AsSmall.up.obj (ULift.down a).1)
    (AsSmall.up.map (eqToHom (ULift.down a).2))
  map {a b} φ := CostructuredArrow.homMk (AsSmall.up.map φ.down.1) (by
    have := φ.down.2
    exact congrArg ULift.up ((IsHomLift.commSq q (𝟙 d) φ.down.1).w.trans (Category.comp_id _)))

/-- The map from the homotopy colimit of a diagram over the fibre of `q` over `d` to the homotopy
left Kan extension at `d`. -/
def uliftHomotopyLan.fiberMap (G : C ⥤ SSet.{max u w}) :
    (homotopyColimit (AsSmall.{u} (q.Fiber d))).obj
        (AsSmall.down ⋙ Functor.Fiber.fiberInclusion ⋙ G) ⟶
      ((uliftHomotopyLan.{u} q).obj G).obj d :=
  homotopyColimit.pre (fiberToCostructuredArrow.{u} q d)
    (CostructuredArrow.proj (AsSmall.down ⋙ q ⋙ AsSmall.up : AsSmall.{u} C ⥤ AsSmall.{u} D)
      (AsSmall.up.obj d) ⋙ (AsSmall.down : AsSmall.{u} C ⥤ C) ⋙ G)

variable {q d}

/-- If there are co-Cartesian lifts, the fibre over `d` is homotopy final. -/
theorem isWeakEquivalence_nerve_structuredArrow_fiber
    (h : ∀ {c : C} (f : q.obj c ⟶ d), ∃ (b : C) (φ : c ⟶ b), q.IsCocartesian f φ)
    (X : CostructuredArrow (AsSmall.down ⋙ q ⋙ AsSmall.up : AsSmall.{u} C ⥤ AsSmall.{u} D)
      (AsSmall.up.obj d)) : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from
        (nerve (StructuredArrow X (fiberToCostructuredArrow.{u} q d)))) := by
  let f : q.obj (ULift.down X.left) ⟶ d := X.hom.down
  obtain ⟨b, φ, hφ⟩ := h f
  have key (a : StructuredArrow X (fiberToCostructuredArrow.{u} q d)) :
      q.IsHomLift f (show ULift.down X.left ⟶ (ULift.down a.right).1 from a.hom.left.down) :=
    IsHomLift.of_commsq _ _ _ rfl (ULift.down a.right).2
      ((congrArg ULift.down (CostructuredArrow.w a.hom)).trans (Category.id_comp _).symm)
  refine isWeakEquivalence_nerve_of_isInitial (c := StructuredArrow.mk
    (Y := AsSmall.up.obj (Functor.Fiber.mk (IsHomLift.codomain_eq q f φ)))
      (CostructuredArrow.homMk (AsSmall.up.map φ)
        (congrArg ULift.up ((IsHomLift.commSq q f φ).w.trans (Category.id_comp _)))))
    (Limits.IsInitial.ofUniqueHom (fun a => StructuredArrow.homMk (AsSmall.up.map
      ⟨@Functor.IsCocartesian.map _ _ _ _ q _ _ _ _ f φ _ (ULift.down a.right).1 a.hom.left.down
        (key a), @Functor.IsCocartesian.map_isHomLift _ _ _ _ q _ _ _ _ f φ _
          (ULift.down a.right).1 _ (key a)⟩)
      (CostructuredArrow.hom_ext _ _ (congrArg ULift.up
        (@Functor.IsCocartesian.fac _ _ _ _ q _ _ _ _ f φ _ (ULift.down a.right).1
          a.hom.left.down (key a)))))
    fun a m => StructuredArrow.hom_ext _ _ (congrArg ULift.up (Subtype.ext
      (@Functor.IsCocartesian.map_uniq _ _ _ _ q _ _ _ _ f φ _ (ULift.down a.right).1
        a.hom.left.down (key a) m.right.down.1 m.right.down.2
          (congrArg (fun f => f.left.down) (StructuredArrow.w m))))))

/-- If `q` has co-Cartesian lifts and contractible final parts, its fibres have weakly contractible
nerves. -/
theorem HasContractibleFinalParts.isWeakEquivalence_nerve_fiber
    {P : ∀ ⦃c d⦄, (q.obj c ⟶ d) → Prop} (hq : HasContractibleFinalParts q P)
    (h : ∀ {c : C} (f : q.obj c ⟶ d), ∃ (b : C) (φ : c ⟶ b), q.IsCocartesian f φ) :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (nerve (q.Fiber d))) := by
  obtain ⟨I, _, Φ, -, hI, hΦ⟩ := hq.asSmall.{w} (AsSmall.up.obj d)
  refine isWeakEquivalence_nerve_of_equivalence (AsSmall.equiv.{w} (C := q.Fiber d)) ?_
  rw [← SSet.stdSimplex.isTerminalObj₀.comp_from (nerveMap (fiberToCostructuredArrow.{w} q d))]
  rw [← SSet.stdSimplex.isTerminalObj₀.comp_from (nerveMap Φ)] at hI
  exact (isWeakEquivalence_of_isCofinal (isLeftCofinal_nerveMap_of_isWeakEquivalence _
    (isWeakEquivalence_nerve_structuredArrow_fiber h))).comp ((isWeakEquivalence_of_isCofinal
      (isLeftCofinal_nerveMap_of_isWeakEquivalence _ hΦ)).of_comp_left hI)

/-- If `q` has co-Cartesian lifts of all maps to `d`, the homotopy left Kan extension at `d` is the
total space over the fibre of `q` over `d`. -/
theorem uliftHomotopyLan.isWeakEquivalence_fiberMap
    (h : ∀ {c : C} (f : q.obj c ⟶ d), ∃ (b : C) (φ : c ⟶ b), q.IsCocartesian f φ)
    (G : C ⥤ SSet.{max u w}) : IsWeakEquivalence (fiberMap.{u} q d G) :=
  homotopyColimit.isWeakEquivalence_pre_of_contractible _ _
    (isWeakEquivalence_nerve_structuredArrow_fiber h)

end Fibre

variable {q : C ⥤ D}

/-- The inclusion of the fibre over `c` into the homotopy left Kan extension at `d`, for a map
`q c ⟶ d`. -/
def uliftHomotopyLan.ι (G : C ⥤ SSet.{max u w}) {c : C} {d : D} (f : q.obj c ⟶ d) :
    G.obj c ⟶ ((uliftHomotopyLan.{u} q).obj G).obj d :=
  homotopyColimit.ι (CostructuredArrow.proj (AsSmall.down ⋙ q ⋙ AsSmall.up :
    AsSmall.{u} C ⥤ AsSmall.{u} D) (AsSmall.up.obj d) ⋙ (AsSmall.down : AsSmall.{u} C ⥤ C) ⋙ G)
      (CostructuredArrow.mk (Y := AsSmall.up.obj c) (AsSmall.up.map f))

variable {E : Type*} [Category* E]

/-- Let `G` be a family of diagrams on `C` and let `τ` map a weakly equivalent family to the
restriction of a family `Z` on `D`.  If there are contractible final parts of maps `q c ⟶ d` for
which the composites of `τ` and `Z` are weak equivalences, then for each of these maps the fibre of
the homotopy left Kan extension of `G` is the whole space. -/
theorem HasContractibleFinalParts.isWeakEquivalence_ι {G G' : E × C ⥤ SSet.{max u w}}
    (h : AreWeaklyEquivalent G G') {Z : E × D ⥤ SSet.{max u w}} (τ : G' ⟶ (𝟭 E).prod q ⋙ Z)
    (hq : HasContractibleFinalParts q fun c d f => ∀ e, IsWeakEquivalence
      (τ.app (e, c) ≫ Z.map ((𝟙 e, f) : (e, q.obj c) ⟶ (e, d)))) {e : E} {c : C} {d : D}
    {f : q.obj c ⟶ d} (hf : IsWeakEquivalence
      (τ.app (e, c) ≫ Z.map ((𝟙 e, f) : (e, q.obj c) ⟶ (e, d)))) :
    IsWeakEquivalence (uliftHomotopyLan.ι.{u} ((Functor.curry.obj G).obj e) f) := by
  have h' : AreWeaklyEquivalent ((AsSmall.down : AsSmall.{u} C ⥤ C) ⋙ (Functor.curry.obj G).obj e)
      ((AsSmall.down : AsSmall.{u} C ⥤ C) ⋙ (Functor.curry.obj G').obj e) :=
    h.whiskerLeft ((AsSmall.down : AsSmall.{u} C ⥤ C) ⋙
      Functor.prod' ((Functor.const C).obj e) (𝟭 C))
  refine (homotopyLan.isWeakEquivalence_ι_iff h').2 ?_
  obtain ⟨I, _, Φ, hΦ, hI, h⟩ := hq.asSmall.{u} (AsSmall.up.obj d)
  let τ' : (AsSmall.down : AsSmall.{u} C ⥤ C) ⋙ (Functor.curry.obj G').obj e ⟶
      (AsSmall.down ⋙ q ⋙ AsSmall.up : AsSmall.{u} C ⥤ AsSmall.{u} D) ⋙
        (AsSmall.down : AsSmall.{u} D ⥤ D) ⋙ (Functor.curry.obj Z).obj e :=
    { app := fun c => τ.app (e, ULift.down c)
      naturality := fun c c' f => τ.naturality
        ((𝟙 e, f.down) : (e, ULift.down c) ⟶ (e, ULift.down c')) }
  exact homotopyLan.isWeakEquivalence_ι τ' Φ hI h (fun i => hΦ i e) hf

end HigherCat
