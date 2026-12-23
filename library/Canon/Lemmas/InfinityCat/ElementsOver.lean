import Canon.Lemmas.InfinityCat.UniqueLiftsFromStart
import Mathlib.CategoryTheory.LocallyCartesianClosed.Over

/-!
# Elements of set-valued functors over a simplicial set

For a map `r : S ⟶ nerve B` a functor `F` from `B` to types gives a simplicial set over `S`,
the base change of the nerve of its category of elements: the strictly discrete left fibration
of the composite of `F` with `r`.

## Main definitions

* `InfinityCat.nerveElements r F`: this simplicial set over `S`.
* `InfinityCat.elementsOverMap r α`: the map of a natural transformation.
* `InfinityCat.elementPairs α β`: the pairs of elements with the same image, with
  `InfinityCat.elementPairsComparison`, an isomorphism of its elements with the fibre product.
* `InfinityCat.elementsOverPair`: the map out of a fibre product given by an operation on such
  pairs.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

noncomputable section

namespace InfinityCat

variable {B : Type (u + 1)} [Category.{u} B] {S : SSet.{u + 1}} (r : S ⟶ nerve B)
  {F G H K : B ⥤ Type (u + 1)}

/-- The elements of `F` along `r`, as a simplicial set over `S`. -/
abbrev nerveElements (F : B ⥤ Type (u + 1)) : Over S :=
  Over.mk (pullback.fst r (nerveMap (CategoryOfElements.π F)))

/-- The elements along `r` have unique lifts from the first vertex. -/
theorem isDiscreteLeftFibration_nerveElements (F : B ⥤ Type (u + 1)) :
    IsDiscreteLeftFibration (nerveElements r F).hom :=
  (isDiscreteLeftFibration_nerveMap_π F).pullback_fst r

/-- The nerve of the projection of a category of elements is a left fibration. -/
theorem leftFibrations_nerveMap_π (F : B ⥤ Type (u + 1)) :
    SSet.leftFibrations (nerveMap (CategoryOfElements.π F)) := by
  rintro _ _ _ ⟨i, hi⟩
  refine ⟨fun {σ τ} sq => ?_⟩
  rename_i n
  cases n with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (by have := Fin.lt_def.1 hi; simp_all)
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    obtain ⟨y, ⟨hy, hy₀⟩, -⟩ := isDiscreteLeftFibration_nerveMap_π F 1 (SSet.yonedaEquiv τ)
      (SSet.yonedaEquiv (SSet.horn.ι 0 1 h10 ≫ σ)) (by
        rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.w, SSet.horn.ι_ι_assoc,
          yonedaEquiv_δ_comp, vertexOf_zero_one])
    refine ⟨⟨⟨SSet.yonedaEquiv.symm y, ?_, SSet.yonedaEquiv.injective ?_⟩⟩⟩
    · refine SSet.horn.hom_ext _ _ fun j hj => ?_
      obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj
      rw [← SSet.horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
        SSet.horn.ι_ι_assoc, yonedaEquiv_δ_comp, Equiv.apply_symm_apply, ← hy₀,
        vertexOf_zero_one]
    · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hy]
  | succ n =>
    obtain ⟨l, h₁, h₂⟩ := exists_lift_horn_nerveMap_π F i hi σ τ sq.w
    exact ⟨⟨⟨l, h₁, h₂⟩⟩⟩

/-- The elements along `r` form a left fibration. -/
theorem leftFibrations_elementsOver (F : B ⥤ Type (u + 1)) :
    SSet.leftFibrations (nerveElements r F).hom :=
  MorphismProperty.pullback_fst (P := SSet.leftHornInclusions.rlp) _ _
    (leftFibrations_nerveMap_π F)

/-- A natural transformation maps elements to elements over `S`. -/
def elementsOverMap (α : F ⟶ G) : nerveElements r F ⟶ nerveElements r G :=
  Over.homMk (pullback.lift (pullback.fst _ _)
      (pullback.snd _ _ ≫ nerveMap (NatTrans.mapElements α))
      (by rw [pullback.condition, Category.assoc]; rfl))
    (pullback.lift_fst _ _ _)

theorem elementsOverMap_fst (α : F ⟶ G) :
    (elementsOverMap r α).left ≫ pullback.fst r (nerveMap (CategoryOfElements.π G)) =
      pullback.fst r (nerveMap (CategoryOfElements.π F)) :=
  pullback.lift_fst _ _ _

theorem elementsOverMap_snd (α : F ⟶ G) :
    (elementsOverMap r α).left ≫ pullback.snd r (nerveMap (CategoryOfElements.π G)) =
      pullback.snd r (nerveMap (CategoryOfElements.π F)) ≫ nerveMap (NatTrans.mapElements α) :=
  pullback.lift_snd _ _ _

theorem elementsOverMap_id (F : B ⥤ Type (u + 1)) :
    elementsOverMap r (𝟙 F) = 𝟙 (nerveElements r F) := by
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
  · exact (pullback.lift_fst _ _ _).trans (Category.id_comp _).symm
  · exact (pullback.lift_snd _ _ _).trans rfl

theorem elementsOverMap_comp (α : F ⟶ G) (β : G ⟶ H) :
    elementsOverMap r (α ≫ β) = elementsOverMap r α ≫ elementsOverMap r β := by
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
  · exact (pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg _ (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _))).symm
  · simp only [elementsOverMap, Over.comp_left, Over.homMk_left, Category.assoc,
      pullback.lift_snd, pullback.lift_snd_assoc]
    rfl

section Pairs

variable (α : F ⟶ H) (β : G ⟶ H)

/-- The pairs of elements of `F` and `G` with the same image in `H`. -/
def elementPairs : B ⥤ Type (u + 1) where
  obj b := {p : F.obj b × G.obj b // α.app b p.1 = β.app b p.2}
  map f := ↾fun p => ⟨(F.map f p.1.1, G.map f p.1.2), by
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, p.2]⟩
  map_id b := ConcreteCategory.hom_ext _ _ fun p => Subtype.ext
    (Prod.ext (Functor.map_id_apply F b p.1.1) (Functor.map_id_apply G b p.1.2))
  map_comp f g := ConcreteCategory.hom_ext _ _ fun p => Subtype.ext
    (Prod.ext (Functor.map_comp_apply F f g p.1.1) (Functor.map_comp_apply G f g p.1.2))

/-- The first of a pair. -/
def elementPairs.fst : elementPairs α β ⟶ F where
  app _ := ↾fun p => p.1.1

/-- The second of a pair. -/
def elementPairs.snd : elementPairs α β ⟶ G where
  app _ := ↾fun p => p.1.2

theorem elementPairs.condition : elementPairs.fst α β ≫ α = elementPairs.snd α β ≫ β := by
  ext b p
  exact p.2

/-- The elements of the pairs map to the fibre product of the elements. -/
def elementPairsComparison :
    (nerveElements r (elementPairs α β)).left ⟶
      pullback (elementsOverMap r α).left (elementsOverMap r β).left :=
  pullback.lift (elementsOverMap r (elementPairs.fst α β)).left
    (elementsOverMap r (elementPairs.snd α β)).left (by
      rw [← Over.comp_left, ← Over.comp_left, ← elementsOverMap_comp, ← elementsOverMap_comp,
        elementPairs.condition])

/-- Simplices of elements over `S` are equal if their images and their chains are. -/
theorem elementsOver_ext {n : SimplexCategory} {a b : (nerveElements r F).left.obj (op n)}
    (h₁ : (pullback.fst r (nerveMap (CategoryOfElements.π F))).app (op n) a =
      (pullback.fst r (nerveMap (CategoryOfElements.π F))).app (op n) b)
    (h₂ : (pullback.snd r (nerveMap (CategoryOfElements.π F))).app (op n) a =
      (pullback.snd r (nerveMap (CategoryOfElements.π F))).app (op n) b) : a = b :=
  SSet.yonedaEquiv.symm.injective (pullback.hom_ext
    (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, h₁]))
    (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, h₂])))

/-- A simplex of elements over `S` from a simplex of `S` and an element over its start. -/
def elementsOverMk (F : B ⥤ Type (u + 1)) {n : SimplexCategory} (σ : S.obj (op n))
    (a : F.obj ((r.app (op n) σ).obj 0)) : (nerveElements r F).left.obj (op n) :=
  SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm σ)
    (SSet.yonedaEquiv.symm (liftElements F (r.app (op n) σ) a : (nerve F.Elements).obj (op n)))
    (SSet.yonedaEquiv.injective (by
      erw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      rfl)))

@[simp]
theorem fst_elementsOverMk {n : SimplexCategory} (σ : S.obj (op n))
    (a : F.obj ((r.app (op n) σ).obj 0)) :
    (pullback.fst r (nerveMap (CategoryOfElements.π F))).app (op n) (elementsOverMk r F σ a) = σ := by
  rw [elementsOverMk, ← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

@[simp]
theorem snd_elementsOverMk {n : SimplexCategory} (σ : S.obj (op n))
    (a : F.obj ((r.app (op n) σ).obj 0)) :
    (pullback.snd r (nerveMap (CategoryOfElements.π F))).app (op n) (elementsOverMk r F σ a) =
      liftElements F (r.app (op n) σ) a := by
  rw [elementsOverMk, ← SSet.yonedaEquiv_comp, pullback.lift_snd]
  exact Equiv.apply_symm_apply _ _

/-- Every simplex of elements over `S` is given by a simplex of `S` and an element. -/
theorem exists_elementsOverMk {n : SimplexCategory} (z : (nerveElements r F).left.obj (op n)) :
    ∃ σ a, z = elementsOverMk r F σ a := by
  let σ := (pullback.fst r (nerveMap (CategoryOfElements.π F))).app (op n) z
  let c : ComposableArrows F.Elements n.len :=
    (pullback.snd r (nerveMap (CategoryOfElements.π F))).app (op n) z
  have h : r.app (op n) σ = c ⋙ CategoryOfElements.π F :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := r) (g := nerveMap (CategoryOfElements.π F))) (op n)) z
  obtain ⟨a, ha⟩ : ∃ a, c = liftElements F (r.app (op n) σ) a := by
    rw [h]
    exact ⟨_, eq_liftElements F c⟩
  exact ⟨σ, a, elementsOver_ext r (fst_elementsOverMk r σ a).symm
    (ha.trans (snd_elementsOverMk r σ a).symm)⟩

/-- The element of such a simplex is unique. -/
theorem elementsOverMk_injective {n : SimplexCategory} {σ : S.obj (op n)}
    {a a' : F.obj ((r.app (op n) σ).obj 0)} (h : elementsOverMk r F σ a = elementsOverMk r F σ a') :
    a = a' := by
  have h' := congrArg ((pullback.snd r (nerveMap (CategoryOfElements.π F))).app (op n)) h
  rw [snd_elementsOverMk, snd_elementsOverMk] at h'
  have h₀ := congrArg (fun c : ComposableArrows F.Elements n.len => c.obj 0) h'
  exact eq_of_heq (Sigma.mk.inj ((liftElements_obj_zero F _ a).symm.trans
    (h₀.trans (liftElements_obj_zero F _ a')))).2

/-- The image of such a simplex under a natural transformation. -/
theorem elementsOverMap_mk {n : SimplexCategory} (σ : S.obj (op n))
    (a : F.obj ((r.app (op n) σ).obj 0)) :
    (elementsOverMap r α).left.app (op n) (elementsOverMk r F σ a) =
      elementsOverMk r H σ (α.app _ a) := by
  refine elementsOver_ext r ?_ ?_
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (elementsOverMap_fst r α) _) _).trans
      ((fst_elementsOverMk r σ a).trans (fst_elementsOverMk r σ _).symm)
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (elementsOverMap_snd r α) _) _).trans
      ((congrArg ((nerveMap (NatTrans.mapElements α)).app _) (snd_elementsOverMk r σ a)).trans
        (Eq.trans ?_ (snd_elementsOverMk r σ _).symm))
    refine elements_simplex_ext H _ _ rfl ?_
    change (⟨_, α.app _ (F.map _ a)⟩ : H.Elements) = ⟨_, H.map _ (α.app _ a)⟩
    rw [NatTrans.naturality_apply]

theorem elementPairsComparison_fst :
    elementPairsComparison r α β ≫ pullback.fst _ _ =
      (elementsOverMap r (elementPairs.fst α β)).left :=
  pullback.lift_fst _ _ _

theorem elementPairsComparison_snd :
    elementPairsComparison r α β ≫ pullback.snd _ _ =
      (elementsOverMap r (elementPairs.snd α β)).left :=
  pullback.lift_snd _ _ _

theorem comparison_fst {n : SimplexCategory} (σ : S.obj (op n))
    (a : (elementPairs α β).obj ((r.app (op n) σ).obj 0)) :
    (pullback.fst (elementsOverMap r α).left (elementsOverMap r β).left).app _
        ((elementPairsComparison r α β).app _ (elementsOverMk r (elementPairs α β) σ a)) =
      elementsOverMk r F σ a.1.1 :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (elementPairsComparison_fst r α β) _) _).trans
    (elementsOverMap_mk r _ σ a)

theorem comparison_snd {n : SimplexCategory} (σ : S.obj (op n))
    (a : (elementPairs α β).obj ((r.app (op n) σ).obj 0)) :
    (pullback.snd (elementsOverMap r α).left (elementsOverMap r β).left).app _
        ((elementPairsComparison r α β).app _ (elementsOverMk r (elementPairs α β) σ a)) =
      elementsOverMk r G σ a.1.2 :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (elementPairsComparison_snd r α β) _) _).trans
    (elementsOverMap_mk r _ σ a)

/-- The elements of the pairs are the fibre product of the elements. -/
theorem isIso_elementPairsComparison : IsIso (elementPairsComparison r α β) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun n => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  all_goals obtain ⟨n⟩ := n
  · intro z z' h
    obtain ⟨σ, ⟨⟨x, y⟩, hxy⟩, rfl⟩ := exists_elementsOverMk r z
    obtain ⟨σ', ⟨⟨x', y'⟩, hxy'⟩, rfl⟩ := exists_elementsOverMk r z'
    have hx := (comparison_fst r α β σ ⟨(x, y), hxy⟩).symm.trans
      ((congrArg _ h).trans (comparison_fst r α β σ' ⟨(x', y'), hxy'⟩))
    have hy := (comparison_snd r α β σ ⟨(x, y), hxy⟩).symm.trans
      ((congrArg _ h).trans (comparison_snd r α β σ' ⟨(x', y'), hxy'⟩))
    obtain rfl : σ = σ' := by
      have := congrArg ((pullback.fst r (nerveMap (CategoryOfElements.π F))).app (op n)) hx
      rwa [fst_elementsOverMk, fst_elementsOverMk] at this
    obtain rfl : x = x' := elementsOverMk_injective r hx
    obtain rfl : y = y' := elementsOverMk_injective r hy
    rfl
  · intro p
    obtain ⟨σ, x, hx⟩ := exists_elementsOverMk r
      ((pullback.fst (elementsOverMap r α).left (elementsOverMap r β).left).app (op n) p)
    obtain ⟨σ', y, hy⟩ := exists_elementsOverMk r
      ((pullback.snd (elementsOverMap r α).left (elementsOverMap r β).left).app (op n) p)
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := (elementsOverMap r α).left) (g := (elementsOverMap r β).left)) (op n)) p
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, hx, hy, elementsOverMap_mk,
      elementsOverMap_mk] at h
    obtain rfl : σ = σ' := by
      have := congrArg ((pullback.fst r (nerveMap (CategoryOfElements.π H))).app (op n)) h
      rwa [fst_elementsOverMk, fst_elementsOverMk] at this
    refine ⟨elementsOverMk r _ σ ⟨(x, y), elementsOverMk_injective r h⟩, ?_⟩
    refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext
      (SSet.yonedaEquiv.injective ?_) (SSet.yonedaEquiv.injective ?_)) <;>
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
    · exact (comparison_fst r α β σ _).trans hx.symm
    · exact (comparison_snd r α β σ _).trans hy.symm

/-- The map out of the fibre product of the elements of `F` and `G` over those of `H` that an
operation on pairs gives. -/
def elementsOverPair (e : elementPairs α β ⟶ K) :
    pullback (elementsOverMap r α).left (elementsOverMap r β).left ⟶ (nerveElements r K).left :=
  have := isIso_elementPairsComparison r α β
  inv (elementPairsComparison r α β) ≫ (elementsOverMap r e).left

/-- Its value at a pair of elements. -/
theorem elementPairsComparison_elementsOverPair (e : elementPairs α β ⟶ K) :
    elementPairsComparison r α β ≫ elementsOverPair r α β e = (elementsOverMap r e).left := by
  have := isIso_elementPairsComparison r α β
  rw [elementsOverPair, IsIso.hom_inv_id_assoc]

/-- The map lies over `S`. -/
theorem elementsOverPair_hom (e : elementPairs α β ⟶ K) :
    elementsOverPair r α β e ≫ (nerveElements r K).hom =
      pullback.fst _ _ ≫ (nerveElements r F).hom := by
  have := isIso_elementPairsComparison r α β
  rw [← cancel_epi (elementPairsComparison r α β), reassoc_of%
    elementPairsComparison_elementsOverPair, reassoc_of% elementPairsComparison_fst, Over.w,
    Over.w]

end Pairs

end InfinityCat
