/-
Objects of derived categories of sheaves are glued if they have no endomorphisms of negative degree.
-/
import Canon.Lemmas.MicrolocalSheaf.Assembly.OpensInduction
import Canon.Lemmas.FurtherNotions.PerverseDescent.Morphisms

/-!
# Gluing objects of the derived category of sheaves

Objects over the members of an open cover which are compared on the intersections, with the cocycle
condition, come from one object if they have no endomorphisms of negative degree.
-/

noncomputable section

namespace FurtherNotions.PerverseDescent

/-!
### Gluing data in the derived category of sheaves

A gluing datum consists of objects on the members of a family of open subsets and of comparison
maps on the intersections that satisfy the cocycle condition. A family of maps from `E` to the
objects of the datum, over its open subsets, is compatible when the comparison maps carry its
members to each other. These families play the role of the morphisms from `E` to the glued object.
-/

section GluingDatum

universe w w' u

open CategoryTheory Limits Pretriangulated TopologicalSpace Topology
open TopCat.Sheaf.Microlocal

variable {R : Type u} [Ring R] {X : TopCat.{u}}
variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

variable (R X) in
/-- Objects on the members of a family of open subsets, with comparison maps on the intersections
that satisfy the cocycle condition. -/
structure GluingDatum (ι : Type*) where
  /-- The open subsets. -/
  opens : ι → Opens X
  /-- The objects. -/
  obj : ι → SheafDerived R X
  /-- The comparison maps. -/
  map : ∀ i j, (derivedCut R (opens j)).obj (obj i) ⟶ obj j
  isIso_map : ∀ i j, ∀ x ∈ opens i ⊓ opens j, IsIso ((derivedStalk R x).map (map i j))
  map_map : ∀ i j k, (derivedCut R (opens k)).map (map i j) ≫ map j k =
    (derivedCut R (opens k)).map ((derivedCutMap R (opens j)).app (obj i)) ≫ map i k

namespace GluingDatum

variable {ι : Type*} (D : GluingDatum R X ι) {E F G : SheafDerived R X}

/-- The families of maps from `E` to the objects of the datum, over its open subsets. -/
abbrev Family (E : SheafDerived R X) : Type _ :=
  ∀ i, (derivedCut R (D.opens i)).obj E ⟶ D.obj i

/-- The composite of a map and a family. -/
def comp (f : E ⟶ F) (θ : D.Family F) : D.Family E :=
  fun i ↦ (derivedCut R (D.opens i)).map f ≫ θ i

/-- The members of the composite of a map and a family are composites. -/
theorem comp_apply (f : E ⟶ F) (θ : D.Family F) (i : ι) :
    D.comp f θ i = (derivedCut R (D.opens i)).map f ≫ θ i :=
  rfl

/-- Composition with a family is associative. -/
theorem comp_comp (f : E ⟶ F) (g : F ⟶ G) (θ : D.Family G) :
    D.comp f (D.comp g θ) = D.comp (f ≫ g) θ :=
  funext fun i ↦ by simp [comp]

/-- The composite of the zero map and a family is zero. -/
theorem zero_comp (θ : D.Family F) : D.comp (0 : E ⟶ F) θ = 0 :=
  funext fun i ↦ by simp [comp]

/-- Composition with a family is compatible with differences. -/
theorem sub_comp (f g : E ⟶ F) (θ : D.Family F) :
    D.comp (f - g) θ = D.comp f θ - D.comp g θ :=
  funext fun i ↦ by simp [comp, Functor.map_sub, Preadditive.sub_comp]

/-- The comparison maps carry the members of a family to each other. -/
def IsCompatible (θ : D.Family E) : Prop :=
  ∀ i j, (derivedCut R (D.opens j)).map (θ i) ≫ D.map i j =
    (derivedCut R (D.opens j)).map ((derivedCutMap R (D.opens i)).app E) ≫ θ j

variable {D} in
/-- The composite of a map and a compatible family is compatible. -/
theorem IsCompatible.comp {θ : D.Family F} (h : D.IsCompatible θ) (f : E ⟶ F) :
    D.IsCompatible (D.comp f θ) := fun i j ↦ by
  rw [comp_apply, comp_apply, Functor.map_comp, Category.assoc, h i j,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  exact congrArg (fun g ↦ (derivedCut R (D.opens j)).map g ≫ θ j)
    ((derivedCutMap R (D.opens i)).naturality f)

/-- The comparison maps out of one object form a compatible family. -/
theorem isCompatible_map (i : ι) : D.IsCompatible (D.map i) :=
  fun j k ↦ D.map_map i j k

/-- The comparison map of an object with itself is the canonical one. -/
theorem map_self (i : ι) : D.map i i = (derivedCutMap R (D.opens i)).app (D.obj i) := by
  have := isIso_derivedCutMap (D.opens i) (hasStalksIn_derivedCut (D.opens i) (D.obj i))
  have h := (comp_bijective
    (hasStalksIn_derivedCut (D.opens i) ((derivedCut R (D.opens i)).obj (D.obj i)))
    (D.map i i) fun x hx ↦ D.isIso_map i i x ⟨hx, hx⟩).1 (D.map_map i i i)
  have h₁ := (derivedCutMap R (D.opens i)).naturality (D.map i i)
  have h₂ := (derivedCutMap R (D.opens i)).naturality ((derivedCutMap R (D.opens i)).app (D.obj i))
  rw [← cancel_epi ((derivedCutMap R (D.opens i)).app ((derivedCut R (D.opens i)).obj (D.obj i)))]
  exact h₁.symm.trans ((congrArg (· ≫ (derivedCutMap R (D.opens i)).app (D.obj i)) h).trans h₂)

variable {D}

/-- Over one of the open subsets a compatible family is determined by one member. -/
theorem IsCompatible.ext {i : ι} (hE : HasStalksIn (D.opens i : Set X) E) {θ θ' : D.Family E}
    (h : D.IsCompatible θ) (h' : D.IsCompatible θ') (e : θ i = θ' i) : θ = θ' := funext fun j ↦ by
  have := isIso_derivedCutMap (D.opens i) hE
  rw [← cancel_epi ((derivedCut R (D.opens j)).map ((derivedCutMap R (D.opens i)).app E)),
    ← h i j, ← h' i j, e]

/-- Over one of the open subsets the compatible families are the maps to the object there. -/
theorem IsCompatible.exists_eq_comp_map {i : ι} (hE : HasStalksIn (D.opens i : Set X) E)
    {θ : D.Family E} (h : D.IsCompatible θ) : ∃ f : E ⟶ D.obj i, D.comp f (D.map i) = θ := by
  have := isIso_derivedCutMap (D.opens i) hE
  refine ⟨inv ((derivedCutMap R (D.opens i)).app E) ≫ θ i,
    ((D.isCompatible_map i).comp _).ext hE h ?_⟩
  rw [comp_apply, map_self]
  exact ((derivedCutMap R (D.opens i)).naturality _).trans (IsIso.hom_inv_id_assoc _ _)

variable (D) in
/-- The object `E` has no maps of negative degree to the objects of the datum, over any open subset
of theirs. -/
def IsNonneg (E : SheafDerived R X) : Prop :=
  ∀ (i : ι) (W : Opens X), W ≤ D.opens i → ∀ (n : ℕ)
    (f : ((derivedCut R W).obj E)⟦(n : ℤ) + 1⟧ ⟶ D.obj i), f = 0

/-- The cut of an object without maps of negative degree to the datum has no such maps either. -/
theorem IsNonneg.cut (h : D.IsNonneg E) (U : Opens X) :
    D.IsNonneg ((derivedCut R U).obj E) := fun i W hW n f ↦ by
  obtain ⟨e, -⟩ := exists_iso_derivedCut (U := W ⊓ U) (K := E)
    ((hasStalksIn_inter_derivedCut (hasStalksIn_derivedCut U E) W).mono fun x hx ↦ ⟨hx.2, hx.1⟩)
    ((derivedCutMap R W).app _ ≫ (derivedCutMap R U).app E) fun x hx ↦ by
      have := isIso_stalk_derivedCutMap W hx.1 ((derivedCut R U).obj E)
      have := isIso_stalk_derivedCutMap U hx.2 E
      rw [Functor.map_comp]
      exact IsIso.comp_isIso
  rw [← cancel_epi ((shiftFunctor _ ((n : ℤ) + 1)).map e.inv),
    h i _ (inf_le_left.trans hW) n (_ ≫ f), comp_zero]

variable (D) in
/-- The family `θ` exhibits `K` as the glued object over `W`. -/
structure IsSolution (W : Opens X) {K : SheafDerived R X} (θ : D.Family K) : Prop where
  hasStalksIn : HasStalksIn (W : Set X) K
  isCompatible : D.IsCompatible θ
  isIso : ∀ i, ∀ x ∈ W ⊓ D.opens i, IsIso ((derivedStalk R x).map (θ i))

variable (D) in
/-- The objects of the datum have no endomorphisms of negative degree over any open subset. -/
def HasNoNegative : Prop :=
  ∀ (i : ι) (W : Opens X), W ≤ D.opens i → ∀ (n : ℕ)
    (f : ((derivedCut R W).obj (D.obj i))⟦(n : ℤ) + 1⟧ ⟶ D.obj i), f = 0

/-- A glued object over an open subset has no maps of negative degree to the objects of the datum
if they have no such endomorphisms. -/
theorem IsSolution.isNonneg {W : Opens X} {θ : D.Family E} (h : D.IsSolution W θ)
    (hD : D.HasNoNegative) : D.IsNonneg E := fun i V hV n f ↦ by
  obtain ⟨e, -⟩ := exists_iso_derivedCut (U := V ⊓ W) (K := D.obj i)
    ((hasStalksIn_inter_derivedCut h.hasStalksIn V).mono fun x hx ↦ ⟨hx.2, hx.1⟩)
    ((derivedCutLE hV).app E ≫ θ i) fun x hx ↦ by
      have := isIso_stalk_derivedCutLE hV hx.1 E
      have := h.isIso i x ⟨hx.2, hV hx.1⟩
      rw [Functor.map_comp]
      exact IsIso.comp_isIso
  rw [← cancel_epi ((shiftFunctor _ ((n : ℤ) + 1)).map e.inv),
    hD i _ (inf_le_left.trans hV) n (_ ≫ f), comp_zero]

/-- Sums of objects without maps of negative degree to the datum. -/
theorem IsNonneg.sum {E : ℕ → SheafDerived R X} {S : SheafDerived R X} {s : ∀ n, E n ⟶ S}
    (hs : IsSumOf s) (h : ∀ n, D.IsNonneg (E n)) : D.IsNonneg S := fun i W hW n f ↦
  ((isSumOf_mapDerivedCategory (cutOpen R W) hs).shift _).hom_ext fun m ↦ by
    rw [h m i W hW n (_ ≫ f), comp_zero]

/-- Maps out of the third object of a triangle to an object of the datum, over a cut, vanish when
they do so on the second object. -/
theorem eq_zero_of_triangle {T : Triangle (SheafDerived R X)} (hT : T ∈ distTriang _)
    (h : D.IsNonneg T.obj₁) (i : ι) (W : Opens X) (hW : W ≤ D.opens i)
    (f : (derivedCut R W).obj T.obj₃ ⟶ D.obj i) (hf : (derivedCut R W).map T.mor₂ ≫ f = 0) :
    f = 0 := by
  obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₃ _ ((derivedCut R W).map_distinguished _ hT) f hf
  exact (congrArg _ (h i W hW 0 g)).trans comp_zero

/-- A compatible family on the second object of a triangle that vanishes on the first one extends to
the third one. -/
theorem exists_isCompatible_of_triangle {S T G : SheafDerived R X} {d : S ⟶ T} {g : T ⟶ G}
    {δ : G ⟶ S⟦(1 : ℤ)⟧} (hT : Triangle.mk d g δ ∈ distTriang _) (h : D.IsNonneg S)
    {θ : D.Family T} (hθ : D.IsCompatible θ) (h0 : D.comp d θ = 0) :
    ∃ θ' : D.Family G, D.IsCompatible θ' ∧ D.comp g θ' = θ := by
  have key : ∀ i, ∃ f : (derivedCut R (D.opens i)).obj G ⟶ D.obj i,
      (derivedCut R (D.opens i)).map g ≫ f = θ i := fun i ↦
    (Triangle.yoneda_exact₂ _ ((derivedCut R (D.opens i)).map_distinguished _ hT) (θ i)
      (congrFun h0 i)).imp fun _ h ↦ h.symm
  choose θ' hθ' using key
  refine ⟨θ', fun i j ↦ ?_, funext hθ'⟩
  rw [← sub_eq_zero]
  refine eq_zero_of_triangle ((derivedCut R (D.opens i)).map_distinguished _ hT)
    (h.cut (D.opens i)) j (D.opens j) le_rfl _ ?_
  have hn : (derivedCut R (D.opens i)).map g ≫ (derivedCutMap R (D.opens i)).app G =
      (derivedCutMap R (D.opens i)).app T ≫ g := (derivedCutMap R (D.opens i)).naturality _
  change (derivedCut R (D.opens j)).map ((derivedCut R (D.opens i)).map g) ≫ _ = 0
  rw [Preadditive.comp_sub, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hθ', hn,
    Functor.map_comp_assoc, hθ', hθ i j, sub_self]

end GluingDatum

end GluingDatum

/-!
### Gluing objects of the derived category of sheaves

Let a gluing datum on a second countable space consist of objects without endomorphisms of negative
degree over open subsets. Then the objects glue to one object, which represents the compatible
families and is therefore unique up to exactly one isomorphism. Binary unions are treated by the
Mayer–Vietoris triangle and increasing unions by the telescope.
-/

section GluedObject

universe w w' u

open CategoryTheory Limits Pretriangulated TopologicalSpace Topology
open TopCat.Sheaf.Microlocal
open scoped ZeroObject

namespace GluingDatum

variable {R : Type u} [Ring R] {X : TopCat.{u}}
variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]
variable {ι : Type*} {D : GluingDatum R X ι} {K E F : SheafDerived R X} {θ : D.Family K}

/-- By composition with `θ` the maps from `E` to `K` are the compatible families on `E`, and there
are no such maps of negative degree. -/
structure Represents (θ : D.Family K) (E : SheafDerived R X) : Prop where
  eq_zero : ∀ (n : ℕ) (f : E⟦(n : ℤ) + 1⟧ ⟶ K), f = 0
  injective : ∀ f : E ⟶ K, D.comp f θ = 0 → f = 0
  surjective : ∀ η : D.Family E, D.IsCompatible η → ∃ f : E ⟶ K, D.comp f θ = η

namespace Represents

/-- Whether `θ` represents the compatible families on an object depends only on its isomorphism
class. -/
theorem of_iso (h : Represents θ E) (e : E ≅ F) : Represents θ F where
  eq_zero n f := by
    rw [← cancel_epi ((shiftFunctor _ ((n : ℤ) + 1)).map e.hom), h.eq_zero n (_ ≫ f), comp_zero]
  injective f hf := by
    rw [← cancel_epi e.hom, comp_zero]
    refine h.injective _ ?_
    rw [← comp_comp, hf]
    exact funext fun i ↦ comp_zero
  surjective η hη := by
    obtain ⟨f, hf⟩ := h.surjective _ (hη.comp e.hom)
    refine ⟨e.inv ≫ f, ?_⟩
    rw [← comp_comp, hf, comp_comp, e.inv_hom_id]
    exact funext fun i ↦ by simp [comp]

/-- The third object of a triangle. -/
theorem obj₃ {T : Triangle (SheafDerived R X)} (hT : T ∈ distTriang _) (h : D.IsNonneg T.obj₁)
    (h₁ : Represents θ T.obj₁) (h₂ : Represents θ T.obj₂) : Represents θ T.obj₃ where
  eq_zero n f := by
    have key (g : (T.obj₁⟦(n : ℤ) + 1⟧)⟦(1 : ℤ)⟧ ⟶ K) : g = 0 := by
      rw [← cancel_epi ((shiftFunctorAdd' (SheafDerived R X) ((n : ℤ) + 1) 1 (((n + 1 : ℕ) : ℤ) + 1)
        (by push_cast; ring)).hom.app T.obj₁), comp_zero]
      exact h₁.eq_zero (n + 1) _
    obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₃ _ (Triangle.shift_distinguished T hT ((n : ℤ) + 1)) f
      (h₂.eq_zero n _)
    exact (congrArg _ (key g)).trans comp_zero
  injective f hf := by
    obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₃ _ hT f (h₂.injective _ (by
      rw [← comp_comp, hf]
      exact funext fun i ↦ comp_zero))
    exact (congrArg _ (h₁.eq_zero 0 g)).trans comp_zero
  surjective η hη := by
    obtain ⟨f₂, hf₂⟩ := h₂.surjective _ (hη.comp T.mor₂)
    obtain ⟨f, rfl⟩ := Triangle.yoneda_exact₂ _ hT f₂ (h₁.injective _ (by
      rw [← comp_comp, hf₂, comp_comp, comp_distTriang_mor_zero₁₂ _ hT, zero_comp]))
    refine ⟨f, funext fun i ↦ sub_eq_zero.1 ?_⟩
    refine eq_zero_of_triangle hT h i (D.opens i) le_rfl _ ?_
    rw [Preadditive.comp_sub, sub_eq_zero]
    simpa [comp] using congrFun hf₂ i

/-- Sums. -/
theorem sum {E : ℕ → SheafDerived R X} {S : SheafDerived R X} {s : ∀ n, E n ⟶ S}
    (hs : IsSumOf s) (h : ∀ n, Represents θ (E n)) : Represents θ S where
  eq_zero n f := (hs.shift _).hom_ext fun m ↦ by rw [(h m).eq_zero n (_ ≫ f), comp_zero]
  injective f hf := hs.hom_ext fun m ↦ by
    rw [comp_zero]
    refine (h m).injective _ ?_
    rw [← comp_comp, hf]
    exact funext fun i ↦ comp_zero
  surjective η hη := by
    choose f hf using fun m ↦ (h m).surjective _ (hη.comp (s m))
    obtain ⟨g, hg⟩ := hs.exists_desc f
    refine ⟨g, funext fun i ↦ (isSumOf_mapDerivedCategory (cutOpen R (D.opens i)) hs).hom_ext
      fun m ↦ ?_⟩
    have := congrFun (hf m) i
    rw [← hg m] at this
    simpa [comp] using this

/-- Direct sums. -/
theorem biprod (hE : Represents θ E) (hF : Represents θ F) : Represents θ (E ⊞ F) where
  eq_zero n f := by
    have e : (𝟙 (E ⊞ F))⟦(n : ℤ) + 1⟧' ≫ f = 0 := by
      rw [← biprod.total, Functor.map_add, Preadditive.add_comp, Functor.map_comp,
        Functor.map_comp, Category.assoc, Category.assoc, hE.eq_zero n (_ ≫ f),
        hF.eq_zero n (_ ≫ f), comp_zero, comp_zero, add_zero]
    simpa using e
  injective f hf := by
    refine biprod.hom_ext' _ _ ?_ ?_
    · rw [comp_zero]
      refine hE.injective _ ?_
      rw [← comp_comp, hf]
      exact funext fun i ↦ comp_zero
    · rw [comp_zero]
      refine hF.injective _ ?_
      rw [← comp_comp, hf]
      exact funext fun i ↦ comp_zero
  surjective η hη := by
    obtain ⟨f, hf⟩ := hE.surjective _ (hη.comp biprod.inl)
    obtain ⟨g, hg⟩ := hF.surjective _ (hη.comp biprod.inr)
    refine ⟨biprod.desc f g, funext fun i ↦ ?_⟩
    have h₁ : (derivedCut R (D.opens i)).map biprod.inl ≫ D.comp (biprod.desc f g) θ i =
        (derivedCut R (D.opens i)).map biprod.inl ≫ η i := by
      rw [← comp_apply, comp_comp, biprod.inl_desc]
      exact congrFun hf i
    have h₂ : (derivedCut R (D.opens i)).map biprod.inr ≫ D.comp (biprod.desc f g) θ i =
        (derivedCut R (D.opens i)).map biprod.inr ≫ η i := by
      rw [← comp_apply, comp_comp, biprod.inr_desc]
      exact congrFun hg i
    have e : (derivedCut R (D.opens i)).map (𝟙 (E ⊞ F)) ≫ D.comp (biprod.desc f g) θ i =
        (derivedCut R (D.opens i)).map (𝟙 (E ⊞ F)) ≫ η i := by
      rw [← biprod.total, Functor.map_add, Preadditive.add_comp, Preadditive.add_comp,
        Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
        Category.assoc, h₁, h₂]
    simpa using e

end Represents

/-- The glued object over `W` represents the compatible families on objects with stalks in one of
the open subsets and in `W`. -/
theorem IsSolution.represents_of_hasStalksIn {W : Opens X} (hθ : D.IsSolution W θ)
    (hN : D.IsNonneg E) {i : ι} (hE : HasStalksIn (W ⊓ D.opens i : Opens X) E) :
    Represents θ E := by
  let U := D.opens i
  let c := derivedCut R U
  let ε := derivedCutMap R U
  have hEi : HasStalksIn (U : Set X) E := hE.mono fun x hx ↦ hx.2
  have : IsIso (ε.app E) := isIso_derivedCutMap U hEi
  -- maps to `K` and to the object of the datum are those to the cut of `K`
  have h₁ {F : SheafDerived R X} (hF : HasStalksIn (W ⊓ D.opens i : Opens X) F) :
      Function.Bijective fun φ : F ⟶ c.obj K ↦ φ ≫ ε.app K :=
    comp_bijective (U := W ⊓ D.opens i) hF _ fun x hx ↦ isIso_stalk_derivedCutMap U hx.2 K
  have h₂ {F : SheafDerived R X} (hF : HasStalksIn (W ⊓ D.opens i : Opens X) F) :
      Function.Bijective fun φ : F ⟶ c.obj K ↦ φ ≫ θ i :=
    comp_bijective (U := W ⊓ D.opens i) hF _ (hθ.isIso i)
  have hn (f : E ⟶ c.obj K) : c.map (f ≫ ε.app K) = ε.app E ≫ f := by
    refine derivedCut_hom_ext (hasStalksIn_derivedCut U E) ?_
    rw [Category.assoc]
    exact ε.naturality (f ≫ ε.app K)
  refine ⟨fun n f ↦ ?_, fun f hf ↦ ?_, fun η hη ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := (h₁ (hE.shift _)).2 f
    have : g = 0 := (h₂ (hE.shift _)).1 (by
      change g ≫ θ i = 0 ≫ θ i
      rw [Limits.zero_comp, ← cancel_epi ((shiftFunctor _ ((n : ℤ) + 1)).map (ε.app E)), comp_zero]
      exact hN i U le_rfl n _)
    change g ≫ ε.app K = 0
    rw [this, Limits.zero_comp]
  · obtain ⟨g, rfl⟩ := (h₁ hE).2 f
    have : g = 0 := (h₂ hE).1 (by
      change g ≫ θ i = 0 ≫ θ i
      rw [Limits.zero_comp, ← cancel_epi (ε.app E), comp_zero, ← Category.assoc, ← hn]
      exact congrFun hf i)
    change g ≫ ε.app K = 0
    rw [this, Limits.zero_comp]
  · obtain ⟨f, rfl⟩ := hη.exists_eq_comp_map hEi
    obtain ⟨g, rfl⟩ := (h₂ hE).2 f
    refine ⟨g ≫ ε.app K, (hθ.isCompatible.comp _).ext hEi hη ?_⟩
    rw [comp_apply, comp_apply, map_self]
    change c.map (g ≫ ε.app K) ≫ θ i = c.map (g ≫ θ i) ≫ ε.app _
    rw [hn, ε.naturality, Category.assoc]
    rfl

/-- The glued object over `W` represents the compatible families on cuts to open subsets of `W`. -/
theorem IsSolution.represents_derivedCut [SecondCountableTopology X] {W : Opens X}
    (hθ : D.IsSolution W θ) (hW : W ≤ ⨆ i, D.opens i) (hN : D.IsNonneg E) {V : Opens X}
    (hV : V ≤ W) : Represents θ ((derivedCut R V).obj E) := by
  refine Opens.induction_of_inf (Q := fun V ↦ Represents θ ((derivedCut R V).obj E))
    (B := {V | ∃ i, V ≤ W ⊓ D.opens i}) ?_ (fun V ⟨i, hi⟩ ↦ ?_) (fun V ⟨i, hi⟩ V' _ ↦
      ⟨i, inf_le_left.trans hi⟩) (fun V V' h h' h'' ↦ ?_) (fun U hU h ↦ ?_) fun x hx ↦ ?_
  · have h0 : IsZero ((derivedCut R ⊥).obj E) :=
      (isZero_iff_derivedStalk _).2 fun x ↦ hasStalksIn_derivedCut ⊥ E x id
    exact ⟨fun n f ↦ ((shiftFunctor _ _).map_isZero h0).eq_of_src _ _,
      fun f _ ↦ h0.eq_of_src _ _, fun η _ ↦ ⟨0, funext fun i ↦
        ((derivedCut R (D.opens i)).map_isZero h0).eq_of_src _ _⟩⟩
  · exact hθ.represents_of_hasStalksIn (hN.cut V) ((hasStalksIn_derivedCut V E).mono hi)
  · obtain ⟨δ, hT⟩ := exists_mayerVietoris V V' E
    exact Represents.obj₃ hT (hN.cut _) h'' (h.biprod h')
  · obtain ⟨S, s, d, g, δ, hs, hT, -, -⟩ := exists_telescope_derivedCut hU E
    have hS : Represents θ S := Represents.sum hs h
    exact Represents.obj₃ hT (IsNonneg.sum hs fun n ↦ hN.cut _) hS hS
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hW (hV hx))
    exact ⟨V ⊓ D.opens i, ⟨i, inf_le_inf_right _ hV⟩, ⟨hx, hi⟩, inf_le_left⟩

/-- The cut of a map is invertible on the stalks where the map is. -/
theorem isIso_stalk_derivedCut_map (U : Opens X) {f : E ⟶ F} {x : X}
    (hf : IsIso ((derivedStalk R x).map f)) :
    IsIso ((derivedStalk R x).map ((derivedCut R U).map f)) := by
  by_cases hx : x ∈ U
  · have := isIso_stalk_derivedCutMap U hx E
    have := isIso_stalk_derivedCutMap U hx F
    have : IsIso ((derivedStalk R x).map ((derivedCut R U).map f) ≫
        (derivedStalk R x).map ((derivedCutMap R U).app F)) := by
      rw [← Functor.map_comp, (derivedCutMap R U).naturality f, Functor.map_comp]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_stalk_derivedCutMap U hx E) hf
    exact IsIso.of_isIso_comp_right _ ((derivedStalk R x).map ((derivedCutMap R U).app F))
  · exact ⟨0, (hasStalksIn_derivedCut U E x hx).eq_of_src _ _,
      (hasStalksIn_derivedCut U F x hx).eq_of_src _ _⟩

/-- A map is invertible on a stalk where the families that it relates are. -/
theorem isIso_stalk_of_comp {f : E ⟶ K} {i : ι} {x : X} (hx : x ∈ D.opens i)
    (hθ : IsIso ((derivedStalk R x).map (θ i)))
    (hf : IsIso ((derivedStalk R x).map (D.comp f θ i))) : IsIso ((derivedStalk R x).map f) := by
  have h₁ : IsIso ((derivedStalk R x).map ((derivedCut R (D.opens i)).map f)) := by
    rw [comp_apply, Functor.map_comp] at hf
    exact IsIso.of_isIso_comp_right _ ((derivedStalk R x).map (θ i))
  have := isIso_stalk_derivedCutMap (D.opens i) hx E
  have := isIso_stalk_derivedCutMap (D.opens i) hx K
  have : IsIso ((derivedStalk R x).map ((derivedCutMap R (D.opens i)).app E) ≫
      (derivedStalk R x).map f) := by
    rw [← Functor.map_comp]
    refine (congrArg (fun g ↦ IsIso ((derivedStalk R x).map g))
      ((derivedCutMap R (D.opens i)).naturality f)).mp ?_
    rw [Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left ((derivedStalk R x).map ((derivedCutMap R (D.opens i)).app E)) _

/-- A family is invertible on a stalk where its composite with an invertible map is. -/
theorem isIso_stalk_of_comp_left {f : E ⟶ K} {i : ι} {x : X}
    (hf : IsIso ((derivedStalk R x).map f))
    (h : IsIso ((derivedStalk R x).map (D.comp f θ i))) :
    IsIso ((derivedStalk R x).map (θ i)) := by
  have := isIso_stalk_derivedCut_map (D.opens i) hf
  rw [comp_apply, Functor.map_comp] at h
  exact IsIso.of_isIso_comp_left ((derivedStalk R x).map ((derivedCut R (D.opens i)).map f)) _

/-- Glued objects over two open subsets give one over the union. -/
theorem exists_isSolution_sup [SecondCountableTopology X] (hD : D.HasNoNegative) {U V : Opens X}
    {K₁ K₂ : SheafDerived R X} {θ₁ : D.Family K₁} {θ₂ : D.Family K₂} (h₁ : D.IsSolution U θ₁)
    (h₂ : D.IsSolution V θ₂) (hV : V ≤ ⨆ i, D.opens i) :
    ∃ (K : SheafDerived R X) (θ : D.Family K), D.IsSolution (U ⊔ V) θ := by
  have hN := h₁.isNonneg hD
  let a := (derivedCutMap R V).app K₁
  obtain ⟨b, hb⟩ := (h₂.represents_derivedCut hV hN le_rfl).surjective _ (h₁.isCompatible.comp a)
  have hE : HasStalksIn ((U : Set X) ∩ V) ((derivedCut R V).obj K₁) :=
    hasStalksIn_inter_derivedCut h₁.hasStalksIn V
  have ha (x) (hx : x ∈ (U : Set X) ∩ V) : IsIso ((derivedStalk R x).map a) :=
    isIso_stalk_derivedCutMap V hx.2 K₁
  obtain ⟨G, g, δ, hT, hgU, hgV⟩ := exists_triangle_of_pieces rfl h₁.hasStalksIn h₂.hasStalksIn hE
    a b ha fun x hx ↦ by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hV hx.2)
      refine isIso_stalk_of_comp hi (h₂.isIso i x ⟨hx.2, hi⟩) ?_
      have := ha x hx
      have := h₁.isIso i x ⟨hx.1, hi⟩
      have := isIso_stalk_derivedCut_map (D.opens i) (ha x hx)
      rw [hb, comp_apply, Functor.map_comp]
      exact IsIso.comp_isIso
  let θ : D.Family (K₁ ⊞ K₂) := D.comp biprod.fst θ₁ + D.comp biprod.snd θ₂
  have hθ : D.IsCompatible θ := fun i j ↦ by
    have e₁ := h₁.isCompatible.comp (biprod.fst : K₁ ⊞ K₂ ⟶ K₁) i j
    have e₂ := h₂.isCompatible.comp (biprod.snd : K₁ ⊞ K₂ ⟶ K₂) i j
    simp only [θ, Pi.add_apply, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, e₁, e₂]
  have hl : D.comp biprod.inl θ = θ₁ := funext fun i ↦ by
    simp [θ, comp, Preadditive.comp_add, ← Functor.map_comp_assoc]
  have hr : D.comp biprod.inr θ = θ₂ := funext fun i ↦ by
    simp [θ, comp, Preadditive.comp_add, ← Functor.map_comp_assoc]
  obtain ⟨η, hη, hηθ⟩ := exists_isCompatible_of_triangle hT (hN.cut V) hθ (by
    rw [biprod.lift_eq, Preadditive.neg_comp, ← sub_eq_add_neg, sub_comp, ← comp_comp, ← comp_comp,
      hl, hr, hb, sub_self])
  refine ⟨G, η, hasStalksIn_obj₃ _ hT (hE.mono fun x hx ↦ Or.inl hx.1) (hasStalksIn_biprod
    (h₁.hasStalksIn.mono fun x hx ↦ Or.inl hx) (h₂.hasStalksIn.mono fun x hx ↦ Or.inr hx)), hη,
    fun i x hx ↦ ?_⟩
  rcases hx.1 with hU | hV
  · refine isIso_stalk_of_comp_left (hgU x hU) ?_
    rw [← comp_comp, hηθ, hl]
    exact h₁.isIso i x ⟨hU, hx.2⟩
  · refine isIso_stalk_of_comp_left (hgV x hV) ?_
    rw [← comp_comp, hηθ, hr]
    exact h₂.isIso i x ⟨hV, hx.2⟩

/-- Glued objects over the members of an increasing sequence of open subsets give one over the
union. -/
theorem exists_isSolution_iSup [SecondCountableTopology X] (hD : D.HasNoNegative) {U : ℕ → Opens X}
    (hU : Monotone U) (hUD : ∀ n, U n ≤ ⨆ i, D.opens i)
    (h : ∀ n, ∃ (K : SheafDerived R X) (θ : D.Family K), D.IsSolution (U n) θ) :
    ∃ (K : SheafDerived R X) (θ : D.Family K), D.IsSolution (⨆ n, U n) θ := by
  choose K θ hθ using h
  have hb (n) : ∃ b : K n ⟶ K (n + 1), D.comp b (θ (n + 1)) = θ n :=
    have := isIso_derivedCutMap (U n) (hθ n).hasStalksIn
    (((hθ (n + 1)).represents_derivedCut (hUD (n + 1)) ((hθ n).isNonneg hD)
      (hU n.le_succ)).of_iso (asIso ((derivedCutMap R (U n)).app (K n)))).surjective _
      (hθ n).isCompatible
  choose b hb using hb
  obtain ⟨S, G, s, d, g, δ, hs, hT, hd, hg, hG⟩ := exists_telescope_opens hU
    (fun n ↦ (hθ n).hasStalksIn) b fun n x hx ↦ by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hUD n hx)
      refine isIso_stalk_of_comp hi ((hθ (n + 1)).isIso i x ⟨hU n.le_succ hx, hi⟩) ?_
      rw [hb]
      exact (hθ n).isIso i x ⟨hx, hi⟩
  have hsum (i) := isSumOf_mapDerivedCategory (cutOpen R (D.opens i)) hs
  choose η hη' using fun i ↦ (hsum i).exists_desc fun n ↦ θ n i
  have hη (n) : D.comp (s n) η = θ n := funext fun i ↦ hη' i n
  have hηc : D.IsCompatible η := fun i j ↦
    (isSumOf_mapDerivedCategory (cutOpen R (D.opens j)) (hsum i)).hom_ext fun n ↦ by
      have hn : (derivedCut R (D.opens i)).map (s n) ≫ (derivedCutMap R (D.opens i)).app S =
          (derivedCutMap R (D.opens i)).app (K n) ≫ s n :=
        (derivedCutMap R (D.opens i)).naturality _
      change (derivedCut R (D.opens j)).map ((derivedCut R (D.opens i)).map (s n)) ≫ _ =
        (derivedCut R (D.opens j)).map ((derivedCut R (D.opens i)).map (s n)) ≫ _
      rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hn, hη' i n,
        (hθ n).isCompatible i j, Functor.map_comp_assoc, hη' j n]
  obtain ⟨ζ, hζ, hζη⟩ := exists_isCompatible_of_triangle hT
    (IsNonneg.sum hs fun n ↦ (hθ n).isNonneg hD) hηc
    (funext fun i ↦ (hsum i).hom_ext fun n ↦ by
      have e : D.comp (s n) (D.comp d η) = 0 := by
        rw [comp_comp, hd, sub_comp, ← comp_comp, hη, hη, hb, sub_self]
      exact (congrFun e i).trans comp_zero.symm)
  refine ⟨G, ζ, hG, hζ, fun i x hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := Opens.mem_iSup.1 hx.1
  refine isIso_stalk_of_comp_left (hg n x hn) ?_
  rw [← comp_comp, hζη, hη]
  exact (hθ n).isIso i x ⟨hn, hx.2⟩

/-- **Gluing.** On a second countable space a gluing datum whose objects have no endomorphisms of
negative degree over open subsets has a glued object over every open subset that it covers. -/
theorem exists_isSolution [SecondCountableTopology X] (hD : D.HasNoNegative) {W : Opens X}
    (hW : W ≤ ⨆ i, D.opens i) :
    ∃ (K : SheafDerived R X) (θ : D.Family K), D.IsSolution W θ := by
  refine (Opens.induction_of_inf (Q := fun W ↦ W ≤ ⨆ i, D.opens i ∧
      ∃ (K : SheafDerived R X) (θ : D.Family K), D.IsSolution W θ) (B := {V | ∃ i, V ≤ D.opens i})
    ⟨bot_le, 0, 0, fun x _ ↦ ?_, fun i j ↦ ?_, fun i x hx ↦ hx.1.elim⟩ (fun V ⟨i, hi⟩ ↦
      ⟨hi.trans (le_iSup _ i), (derivedCut R V).obj (D.obj i),
        D.comp ((derivedCutMap R V).app (D.obj i)) (D.map i), hasStalksIn_derivedCut V _,
        (D.isCompatible_map i).comp _, fun j x hx ↦ ?_⟩)
    (fun V ⟨i, hi⟩ V' _ ↦ ⟨i, inf_le_left.trans hi⟩)
    (fun U V ⟨hU, _, _, h₁⟩ ⟨hV, _, _, h₂⟩ _ ↦ ⟨sup_le hU hV, exists_isSolution_sup hD h₁ h₂ hV⟩)
    (fun U hU h ↦ ⟨iSup_le fun n ↦ (h n).1, exists_isSolution_iSup hD hU (fun n ↦ (h n).1)
      fun n ↦ (h n).2⟩) fun x hx ↦ ?_).2
  · exact ((derivedStalk R x).map_isZero (isZero_zero _))
  · exact (((derivedCut R (D.opens j)).map_isZero ((derivedCut R (D.opens i)).map_isZero
      (isZero_zero _)))).eq_of_src _ _
  · have := isIso_stalk_derivedCut_map (D.opens j) (isIso_stalk_derivedCutMap V hx.1 (D.obj i))
    have := D.isIso_map i j x ⟨hi hx.1, hx.2⟩
    rw [comp_apply, Functor.map_comp]
    exact IsIso.comp_isIso
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hW hx)
    exact ⟨W ⊓ D.opens i, ⟨i, inf_le_right⟩, ⟨hx, hi⟩, inf_le_left⟩

end GluingDatum

end GluedObject

/-!
### Maps out of the inverse image of a glued object

Let `K` be glued from the objects of a gluing datum on `X`, and let `p : S ⟶ X` be a map. Maps from
the inverse images of these objects to an object `V` on `S` that are compatible with the comparison
maps come from exactly one map from the inverse image of `K` to `V`, if there are no such maps of
degree `-1`.
-/

section GluedPullback

universe w w' u

open CategoryTheory Limits Pretriangulated TopologicalSpace Topology
open TopCat.Sheaf.Microlocal

variable {R : Type u} [Ring R] {X S : TopCat.{u}}
variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- The inverse image of a map that is invertible on stalks is so on the stalks above. -/
theorem isIso_stalk_derivedPullback_map (p : S ⟶ X) {K L : SheafDerived R X} (f : K ⟶ L) {s : S}
    (hf : IsIso ((derivedStalk R (p s)).map f)) :
    IsIso ((derivedStalk R s).map ((derivedPullback R p).map f)) :=
  (NatIso.isIso_map_iff (derivedPullbackStalkIso p s) f).2 hf

/-- The inverse image of a cut is the cut of the inverse image. -/
theorem exists_iso_pullback_derivedCut (p : S ⟶ X) (U : Opens X) (K : SheafDerived R X) :
    ∃ e : (derivedPullback R p).obj ((derivedCut R U).obj K) ≅
        (derivedCut R ((Opens.map p).obj U)).obj ((derivedPullback R p).obj K),
      e.hom ≫ (derivedCutMap R ((Opens.map p).obj U)).app _ =
        (derivedPullback R p).map ((derivedCutMap R U).app K) :=
  exists_iso_derivedCut ((hasStalksIn_derivedCut U K).derivedPullback p) _ fun _ hs ↦
    isIso_stalk_derivedPullback_map p _ (isIso_stalk_derivedCutMap U hs K)

/-- The inverse image of a repeated cut is the cut of the inverse image to the intersection. -/
theorem exists_iso_pullback_cut_cut (p : S ⟶ X) (U V : Opens X) (K : SheafDerived R X)
    {e : (derivedPullback R p).obj ((derivedCut R U).obj K) ≅
      (derivedCut R ((Opens.map p).obj U)).obj ((derivedPullback R p).obj K)}
    (he : e.hom ≫ (derivedCutMap R ((Opens.map p).obj U)).app _ =
      (derivedPullback R p).map ((derivedCutMap R U).app K))
    {e' : (derivedPullback R p).obj ((derivedCut R V).obj K) ≅
      (derivedCut R ((Opens.map p).obj V)).obj ((derivedPullback R p).obj K)}
    (he' : e'.hom ≫ (derivedCutMap R ((Opens.map p).obj V)).app _ =
      (derivedPullback R p).map ((derivedCutMap R V).app K)) :
    ∃ q : (derivedPullback R p).obj ((derivedCut R V).obj ((derivedCut R U).obj K)) ≅
        (derivedCut R ((Opens.map p).obj U ⊓ (Opens.map p).obj V)).obj
          ((derivedPullback R p).obj K),
      q.hom ≫ (derivedCutLE inf_le_left).app _ ≫ e.inv =
        (derivedPullback R p).map ((derivedCutMap R V).app ((derivedCut R U).obj K)) ∧
      q.hom ≫ (derivedCutLE inf_le_right).app _ ≫ e'.inv =
        (derivedPullback R p).map ((derivedCut R V).map ((derivedCutMap R U).app K)) := by
  have hn : (derivedCut R V).map ((derivedCutMap R U).app K) ≫ (derivedCutMap R V).app K =
      (derivedCutMap R V).app ((derivedCut R U).obj K) ≫ (derivedCutMap R U).app K :=
    (derivedCutMap R V).naturality _
  have hs : HasStalksIn (((Opens.map p).obj U ⊓ (Opens.map p).obj V : Opens S) : Set S)
      ((derivedPullback R p).obj ((derivedCut R V).obj ((derivedCut R U).obj K))) :=
    (hasStalksIn_inter_derivedCut (hasStalksIn_derivedCut U K) V).derivedPullback p
  obtain ⟨q, hq⟩ := exists_iso_derivedCut (K := (derivedPullback R p).obj K) hs
    ((derivedPullback R p).map ((derivedCutMap R V).app ((derivedCut R U).obj K) ≫
      (derivedCutMap R U).app K))
    fun s hs ↦ isIso_stalk_derivedPullback_map p _ (by
      have := isIso_stalk_derivedCutMap V hs.2 ((derivedCut R U).obj K)
      have := isIso_stalk_derivedCutMap U hs.1 K
      rw [Functor.map_comp]
      exact IsIso.comp_isIso)
  refine ⟨q, ?_, ?_⟩
  · refine (comp_bijective (hs.mono inf_le_left) ((derivedPullback R p).map
      ((derivedCutMap R U).app K)) fun s hs ↦ isIso_stalk_derivedPullback_map p _
        (isIso_stalk_derivedCutMap U hs K)).1 ?_
    simp only [Category.assoc, ← he, Iso.inv_hom_id_assoc, derivedCutLE_comp, hq]
    rw [he, ← Functor.map_comp]
  · refine (comp_bijective (hs.mono inf_le_right) ((derivedPullback R p).map
      ((derivedCutMap R V).app K)) fun s hs ↦ isIso_stalk_derivedPullback_map p _
        (isIso_stalk_derivedCutMap V hs K)).1 ?_
    simp only [Category.assoc, ← he', Iso.inv_hom_id_assoc, derivedCutLE_comp, hq]
    rw [he', ← Functor.map_comp, hn]

namespace GluingDatum

variable {ι : Type*} {D : GluingDatum R X ι} {K : SheafDerived R X} {θ : D.Family K} {p : S ⟶ X}
  {V : SheafDerived R S} {γ : ∀ i, (derivedPullback R p).obj (D.obj i) ⟶ V}

variable (D p) in
/-- The maps from the inverse images of the objects of the datum to `V` are compatible with the
comparison maps. -/
def IsCocone (γ : ∀ i, (derivedPullback R p).obj (D.obj i) ⟶ V) : Prop :=
  ∀ i j, (derivedPullback R p).map (D.map i j) ≫ γ j =
    (derivedPullback R p).map ((derivedCutMap R (D.opens j)).app (D.obj i)) ≫ γ i

/-- The map `ϑ` is the given one over each of the open subsets. -/
def IsDesc (θ : D.Family K) (γ : ∀ i, (derivedPullback R p).obj (D.obj i) ⟶ V)
    (ϑ : (derivedPullback R p).obj K ⟶ V) : Prop :=
  ∀ i, (derivedPullback R p).map ((derivedCutMap R (D.opens i)).app K) ≫ ϑ =
    (derivedPullback R p).map (θ i) ≫ γ i

section Cover

variable (hcov : ∀ x : X, ∃ i, x ∈ D.opens i)
include hcov

/-- The map from the inverse image of a glued object is invertible if the given ones are so over the
open subsets. -/
theorem IsDesc.isIso {ϑ : (derivedPullback R p).obj K ⟶ V} (h : IsDesc θ γ ϑ)
    (hθ : D.IsSolution ⊤ θ)
    (hγ : ∀ i s, p s ∈ D.opens i → IsIso ((derivedStalk R s).map (γ i))) : IsIso ϑ :=
  (isIso_iff_derivedStalk _).2 fun s ↦ by
    obtain ⟨i, hi⟩ := hcov (p s)
    have h₁ := isIso_stalk_derivedPullback_map p _ (isIso_stalk_derivedCutMap (D.opens i) hi K)
    have h₂ := isIso_stalk_derivedPullback_map p _ (hθ.isIso i (p s) ⟨trivial, hi⟩)
    have h₃ := hγ i s hi
    have : IsIso ((derivedStalk R s).map ((derivedPullback R p).map
        ((derivedCutMap R (D.opens i)).app K)) ≫ (derivedStalk R s).map ϑ) := by
      rw [← Functor.map_comp, h i, Functor.map_comp]
      exact IsIso.comp_isIso
    exact IsIso.of_isIso_comp_left ((derivedStalk R s).map ((derivedPullback R p).map
        ((derivedCutMap R (D.opens i)).app K))) _

variable [SecondCountableTopology S] (hneg : ∀ (W : Opens S)
  (f : ((derivedCut R W).obj ((derivedPullback R p).obj K))⟦(1 : ℤ)⟧ ⟶ V), f = 0)
include hneg

/-- Maps out of the inverse image agree when they do so over the open subsets. -/
theorem eq_of_forall_pullback_derivedCutMap {ϑ ϑ' : (derivedPullback R p).obj K ⟶ V}
    (h : ∀ i, (derivedPullback R p).map ((derivedCutMap R (D.opens i)).app K) ≫ ϑ =
      (derivedPullback R p).map ((derivedCutMap R (D.opens i)).app K) ≫ ϑ') : ϑ = ϑ' := by
  have := isIso_derivedCutMap (R := R) ⊤ (K := (derivedPullback R p).obj K)
    fun x hx ↦ (hx trivial).elim
  rw [← cancel_epi ((derivedCutMap R ⊤).app ((derivedPullback R p).obj K))]
  refine eq_of_locally hneg fun s _ ↦ ?_
  obtain ⟨i, hi⟩ := hcov (p s)
  refine ⟨(Opens.map p).obj (D.opens i), le_top, hi, ?_⟩
  obtain ⟨e, he⟩ := exists_iso_pullback_derivedCut p (D.opens i) K
  rw [derivedCutLE_comp_assoc, derivedCutLE_comp_assoc, ← cancel_epi e.hom, reassoc_of% he,
    reassoc_of% he, h]

/-- **Maps out of the inverse image of a glued object** are the compatible families of maps out of
the inverse images of the objects of the datum. -/
theorem IsCocone.existsUnique (hγ : D.IsCocone p γ) (hθ : D.IsCompatible θ) :
    ∃! ϑ : (derivedPullback R p).obj K ⟶ V, IsDesc θ γ ϑ := by
  choose e he using fun i ↦ exists_iso_pullback_derivedCut p (D.opens i) K
  obtain ⟨ψ, hψ⟩ := exists_glue hneg (fun i ↦ (Opens.map p).obj (D.opens i))
    (fun i ↦ (e i).inv ≫ (derivedPullback R p).map (θ i) ≫ γ i) (by
      intro i j s hs
      refine ⟨(Opens.map p).obj (D.opens i) ⊓ (Opens.map p).obj (D.opens j), inf_le_left,
        inf_le_right, hs, ?_⟩
      obtain ⟨q, hqi, hqj⟩ := exists_iso_pullback_cut_cut p (D.opens i) (D.opens j) K (he i) (he j)
      have hn : (derivedCut R (D.opens j)).map (θ i) ≫
          (derivedCutMap R (D.opens j)).app (D.obj i) =
            (derivedCutMap R (D.opens j)).app _ ≫ θ i := (derivedCutMap R (D.opens j)).naturality _
      rw [← cancel_epi q.hom, reassoc_of% hqi, reassoc_of% hqj, ← Functor.map_comp_assoc,
        ← Functor.map_comp_assoc, ← hn, ← hθ i j, Functor.map_comp_assoc, Functor.map_comp_assoc,
        hγ i j])
  have := isIso_derivedCutMap (R := R) (⨆ i, (Opens.map p).obj (D.opens i))
    (K := (derivedPullback R p).obj K) fun s hs ↦
      (hs (Opens.mem_iSup.2 (hcov (p s)))).elim
  have hψ' : IsDesc θ γ (inv ((derivedCutMap R (⨆ i, (Opens.map p).obj (D.opens i))).app
      ((derivedPullback R p).obj K)) ≫ ψ) := fun i ↦ by
    have h := derivedCutLE_comp (le_iSup (fun i ↦ (Opens.map p).obj (D.opens i)) i)
      ((derivedPullback R p).obj K)
    rw [← he, ← h, Category.assoc, Category.assoc]
    exact (congrArg _ (congrArg _ (IsIso.hom_inv_id_assoc _ _))).trans
      ((congrArg _ (hψ i)).trans (Iso.hom_inv_id_assoc _ _))
  exact ⟨_, hψ', fun ϑ h ↦ eq_of_forall_pullback_derivedCutMap hcov hneg fun i ↦
    (h i).trans (hψ' i).symm⟩

end Cover

end GluingDatum

end GluedPullback

end FurtherNotions.PerverseDescent

end
