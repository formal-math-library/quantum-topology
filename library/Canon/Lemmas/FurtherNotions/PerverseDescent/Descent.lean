/-
Descent for objects of derived categories of sheaves on a category of spaces.
-/
import Canon.Lemmas.FurtherNotions.PerverseDescent.GluedObject
import Canon.Lemmas.FurtherNotions.PerverseDescent.Morphisms
import Canon.Lemmas.FurtherNotions.VanishingExt.HomBelow

/-!
# Descent for models of a sheaf

Objects of the derived categories of sheaves on the spaces of a category over `X` are the inverse
images of one object on `X`, if they have no endomorphisms of negative degree and some of the spaces
cover `X`.
-/

noncomputable section

namespace FurtherNotions.PerverseDescent

/-!
### Models of a sheaf on spaces over `X`

A category of spaces over `X` is given, with an object of the derived category of sheaves on each
space and with maps between their inverse images along the morphisms. For an object `K` on `X` the
maps from the inverse images of `K` to these objects form a presheaf on the category. It has the
sheaf property for open embeddings, if there are no such maps of degree `-1`.
-/

section Models

universe w w' u

open CategoryTheory Limits Pretriangulated TopologicalSpace Topology
open TopCat.Sheaf.Microlocal

/-- A category of spaces over `X` with objects of their derived categories of sheaves. -/
structure Models (R : Type u) [Ring R] (X : TopCat.{u})
    [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
    (M : Type*) [Category* M] where
  /-- The spaces. -/
  space : M → TopCat.{u}
  /-- The maps to `X`. -/
  map : ∀ m, space m ⟶ X
  /-- The objects. -/
  obj : ∀ m, SheafDerived R (space m)
  /-- The maps of spaces. -/
  hom : ∀ {m n : M}, (m ⟶ n) → (space m ⟶ space n)
  hom_map : ∀ {m n : M} (g : m ⟶ n), hom g ≫ map n = map m
  hom_comp : ∀ {l m n : M} (f : l ⟶ m) (g : m ⟶ n), hom (f ≫ g) = hom f ≫ hom g
  /-- Inverse images along the maps to `X`. -/
  iso : ∀ {m n : M} (g : m ⟶ n),
    derivedPullback R (map n) ⋙ derivedPullback R (hom g) ≅ derivedPullback R (map m)
  /-- Inverse images along composites. -/
  comp : ∀ {l m n : M} (f : l ⟶ m) (g : m ⟶ n),
    derivedPullback R (hom g) ⋙ derivedPullback R (hom f) ≅ derivedPullback R (hom (f ≫ g))
  comp_iso : ∀ {l m n : M} (f : l ⟶ m) (g : m ⟶ n) (K : SheafDerived R X),
    (comp f g).hom.app ((derivedPullback R (map n)).obj K) ≫ (iso (f ≫ g)).hom.app K =
      (derivedPullback R (hom f)).map ((iso g).hom.app K) ≫ (iso f).hom.app K
  /-- The maps between the objects. -/
  pull : ∀ {m n : M} (g : m ⟶ n), (derivedPullback R (hom g)).obj (obj n) ⟶ obj m
  comp_pull : ∀ {l m n : M} (f : l ⟶ m) (g : m ⟶ n),
    (comp f g).hom.app (obj n) ≫ pull (f ≫ g) = (derivedPullback R (hom f)).map (pull g) ≫ pull f

variable {R : Type u} [Ring R] {X : TopCat.{u}}
variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
variable {M : Type*} [Category* M]

namespace Models

variable (A : Models R X M) {K L : SheafDerived R X} {l m n : M}

/-- The maps from the inverse image of `K` to the object of a model. -/
abbrev Maps (K : SheafDerived R X) (m : M) : Type _ :=
  (derivedPullback R (A.map m)).obj K ⟶ A.obj m

/-- The inverse image of a map to the object of a model. -/
def back (g : m ⟶ n) {E : SheafDerived R (A.space n)} (α : E ⟶ A.obj n) :
    (derivedPullback R (A.hom g)).obj E ⟶ A.obj m :=
  (derivedPullback R (A.hom g)).map α ≫ A.pull g

/-- The inverse image of a composite is the composite of the inverse images. -/
theorem back_comp (g : m ⟶ n) {E F : SheafDerived R (A.space n)} (f : E ⟶ F) (α : F ⟶ A.obj n) :
    A.back g (f ≫ α) = (derivedPullback R (A.hom g)).map f ≫ A.back g α := by
  simp [back]

/-- The inverse image along a composite is the inverse image in two steps. -/
theorem comp_back (f : l ⟶ m) (g : m ⟶ n) {E : SheafDerived R (A.space n)} (α : E ⟶ A.obj n) :
    (A.comp f g).hom.app E ≫ A.back (f ≫ g) α = A.back f (A.back g α) := by
  simp only [back, Functor.map_comp, Category.assoc, ← A.comp_pull]
  exact ((A.comp f g).hom.naturality_assoc α _).symm

/-- The restriction of a map along a morphism of models. -/
def restrict (g : m ⟶ n) (α : A.Maps K n) : A.Maps K m :=
  (A.iso g).inv.app K ≫ A.back g α

/-- After the comparison of the inverse images of `K`, the restriction of a map is its inverse
image. -/
theorem iso_restrict (g : m ⟶ n) (α : A.Maps K n) :
    (A.iso g).hom.app K ≫ A.restrict g α = A.back g α := by
  simp [restrict]

/-- The restriction along a composite is the restriction in two steps. -/
theorem restrict_comp (f : l ⟶ m) (g : m ⟶ n) (α : A.Maps K n) :
    A.restrict (f ≫ g) α = A.restrict f (A.restrict g α) := by
  have h := A.comp_iso f g K
  rw [← cancel_epi ((A.iso (f ≫ g)).hom.app K), iso_restrict,
    ← cancel_epi ((A.comp f g).hom.app ((derivedPullback R (A.map n)).obj K)), comp_back,
    reassoc_of% h, iso_restrict, ← back_comp, iso_restrict]

/-- The restriction of the composite with a map of `X`. -/
theorem restrict_map_comp (g : m ⟶ n) (f : K ⟶ L) (α : A.Maps L n) :
    A.restrict g ((derivedPullback R (A.map n)).map f ≫ α) =
      (derivedPullback R (A.map m)).map f ≫ A.restrict g α := by
  rw [restrict, restrict, back_comp]
  exact ((A.iso g).inv.naturality_assoc f _).symm

/-- Morphisms of models that are open embeddings and along which the objects restrict to each
other. -/
structure IsOpenImmersion (g : m ⟶ n) : Prop where
  isOpenEmbedding : IsOpenEmbedding (A.hom g)
  isIso_pull : IsIso (A.pull g)

variable {A}

/-- The composite of two open immersions is an open immersion. -/
theorem IsOpenImmersion.comp {f : l ⟶ m} {g : m ⟶ n} (hf : A.IsOpenImmersion f)
    (hg : A.IsOpenImmersion g) : A.IsOpenImmersion (f ≫ g) where
  isOpenEmbedding := by
    rw [A.hom_comp]
    exact hg.isOpenEmbedding.comp hf.isOpenEmbedding
  isIso_pull := by
    have := hf.isIso_pull
    have := hg.isIso_pull
    have : IsIso ((A.comp f g).hom.app (A.obj n) ≫ A.pull (f ≫ g)) := by
      rw [A.comp_pull]
      infer_instance
    exact IsIso.of_isIso_comp_left ((A.comp f g).hom.app (A.obj n)) _

/-- The image of an open immersion. -/
abbrev IsOpenImmersion.image {g : m ⟶ n} (hg : A.IsOpenImmersion g) : Opens (A.space n) :=
  imageOpens hg.isOpenEmbedding

variable [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- Maps over a part of the image of an open immersion agree when their inverse images do. -/
theorem IsOpenImmersion.eq_of_back_eq {g : m ⟶ n} (hg : A.IsOpenImmersion g)
    {W : Opens (A.space n)} (hW : W ≤ hg.image) {E : SheafDerived R (A.space n)}
    {φ ψ : (derivedCut R W).obj E ⟶ A.obj n} (h : A.back g φ = A.back g ψ) : φ = ψ :=
  have := hg.isIso_pull
  eq_of_pullback_eq hg.isOpenEmbedding hW ((cancel_mono (A.pull g)).1 h)

/-- Every map on the source of an open immersion is the inverse image of one over its image. -/
theorem IsOpenImmersion.exists_back_eq {g : m ⟶ n} (hg : A.IsOpenImmersion g)
    (β : A.Maps K m) :
    ∃ φ : (derivedCut R hg.image).obj ((derivedPullback R (A.map n)).obj K) ⟶ A.obj n,
      A.back g φ = (derivedPullback R (A.hom g)).map
        ((derivedCutMap R hg.image).app ((derivedPullback R (A.map n)).obj K)) ≫
          (A.iso g).hom.app K ≫ β := by
  have := hg.isIso_pull
  obtain ⟨φ, hφ⟩ := exists_of_pullback hg.isOpenEmbedding
    ((A.iso g).hom.app K ≫ β ≫ inv (A.pull g))
  exact ⟨φ, by simp [back, hφ]⟩

/-- The restriction of a map over the image of an open immersion along a second morphism. -/
theorem back_derivedCutLE_comp {b : l ⟶ m} {a : m ⟶ n} {c : l ⟶ n} (w : b ≫ a = c)
    {V W : Opens (A.space n)} (h : W ≤ V)
    {φ : (derivedCut R V).obj ((derivedPullback R (A.map n)).obj K) ⟶ A.obj n} {β : A.Maps K m}
    (hφ : A.back a φ = (derivedPullback R (A.hom a)).map
      ((derivedCutMap R V).app ((derivedPullback R (A.map n)).obj K)) ≫
        (A.iso a).hom.app K ≫ β) :
    A.back c ((derivedCutLE h).app _ ≫ φ) = (derivedPullback R (A.hom c)).map
      ((derivedCutMap R W).app ((derivedPullback R (A.map n)).obj K)) ≫
        (A.iso c).hom.app K ≫ A.restrict b β := by
  subst w
  have h₁ := (A.comp b a).hom.naturality
    ((derivedCutMap R W).app ((derivedPullback R (A.map n)).obj K))
  have h₂ := A.comp_iso b a K
  rw [← cancel_epi ((A.comp b a).hom.app _), comp_back, back_comp, hφ, ← Functor.map_comp_assoc,
    derivedCutLE_comp, back_comp, back_comp, ← iso_restrict, ← reassoc_of% h₂]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (A.iso (b ≫ a)).hom.app K ≫ A.restrict b β) h₁).trans
      (Category.assoc _ _ _))

section Sheaf

variable [SecondCountableTopology (A.space m)] {U : Opens X} (hK : HasStalksIn (U : Set X) K)
  (hneg : ∀ (W : Opens (A.space m))
    (f : ((derivedCut R W).obj ((derivedPullback R (A.map m)).obj K))⟦(1 : ℤ)⟧ ⟶ A.obj m), f = 0)
include hK hneg

/-- **Separation.** Maps agree when they agree near the points above the stalks of `K`. -/
theorem eq_of_restrict_eq {α β : A.Maps K m}
    (h : ∀ s, A.map m s ∈ U → ∃ (l : M) (a : l ⟶ m), A.IsOpenImmersion a ∧
      s ∈ Set.range (A.hom a) ∧ A.restrict a α = A.restrict a β) : α = β := by
  have := isIso_derivedCutMap ((Opens.map (A.map m)).obj U) (hK.derivedPullback (A.map m))
  rw [← cancel_epi ((derivedCutMap R ((Opens.map (A.map m)).obj U)).app
    ((derivedPullback R (A.map m)).obj K))]
  refine eq_of_locally hneg fun s hs ↦ ?_
  obtain ⟨l, a, ha, hsa, e⟩ := h s hs
  refine ⟨ha.image ⊓ (Opens.map (A.map m)).obj U, inf_le_right, ⟨hsa, hs⟩,
    ha.eq_of_back_eq inf_le_left ?_⟩
  rw [derivedCutLE_comp_assoc, derivedCutLE_comp_assoc]
  exact (A.back_comp a _ α).trans ((congrArg _ ((A.iso_restrict a α).symm.trans
    ((congrArg _ e).trans (A.iso_restrict a β)))).trans (A.back_comp a _ β).symm)

/-- **Gluing.** Maps on the sources of open immersions that agree near the common points are the
restrictions of one map. -/
theorem exists_restrict_eq {Λ : Type*} {l : Λ → M} (a : ∀ i, l i ⟶ m)
    (ha : ∀ i, A.IsOpenImmersion (a i))
    (hcov : ∀ s, A.map m s ∈ U → ∃ i, s ∈ Set.range (A.hom (a i))) (β : ∀ i, A.Maps K (l i))
    (hβ : ∀ i j s t, A.hom (a i) s = A.hom (a j) t → ∃ (k : M) (b : k ⟶ l i) (b' : k ⟶ l j),
      b ≫ a i = b' ≫ a j ∧ A.IsOpenImmersion b ∧ s ∈ Set.range (A.hom b) ∧
        A.restrict b (β i) = A.restrict b' (β j)) :
    ∃ α : A.Maps K m, ∀ i, A.restrict (a i) α = β i := by
  choose φ hφ using fun i ↦ (ha i).exists_back_eq (β i)
  obtain ⟨ψ, hψ⟩ := exists_glue hneg (fun i ↦ (ha i).image) φ (by
    rintro i j _ ⟨⟨s, rfl⟩, t, ht⟩
    obtain ⟨k, b, b', w, hb, ⟨r, rfl⟩, e⟩ := hβ i j s t ht.symm
    have hc := hb.comp (ha i)
    have hi : hc.image ≤ (ha i).image := by
      rintro _ ⟨r, rfl⟩
      exact ⟨A.hom b r, by rw [A.hom_comp]; rfl⟩
    have hj : hc.image ≤ (ha j).image := by
      rintro _ ⟨r, rfl⟩
      exact ⟨A.hom b' r, by rw [w, A.hom_comp]; rfl⟩
    refine ⟨hc.image, hi, hj, ⟨r, by rw [A.hom_comp]; rfl⟩, hc.eq_of_back_eq le_rfl ?_⟩
    rw [A.back_derivedCutLE_comp rfl hi (hφ i), e, A.back_derivedCutLE_comp w.symm hj (hφ j)])
  have := isIso_derivedCutMap (⨆ i, (ha i).image) (K := (derivedPullback R (A.map m)).obj K)
    fun s hs ↦ hK.derivedPullback (A.map m) s fun h ↦ hs (Opens.mem_iSup.2 (hcov s h))
  refine ⟨inv ((derivedCutMap R (⨆ i, (ha i).image)).app ((derivedPullback R (A.map m)).obj K)) ≫ ψ,
    fun i ↦ ?_⟩
  have := isIso_pullback_derivedCutMap (R := R) (ha i).isOpenEmbedding
    ((derivedPullback R (A.map m)).obj K)
  have e : (derivedCutMap R (ha i).image).app ((derivedPullback R (A.map m)).obj K) ≫
      inv ((derivedCutMap R (⨆ i, (ha i).image)).app ((derivedPullback R (A.map m)).obj K)) ≫ ψ =
        φ i := by
    rw [← hψ, ← derivedCutLE_comp (le_iSup (fun i ↦ (ha i).image) i), Category.assoc]
    exact congrArg _ (IsIso.hom_inv_id_assoc _ _)
  rw [← cancel_epi ((A.iso (a i)).hom.app K), iso_restrict, ← cancel_epi ((derivedPullback R
    (A.hom (a i))).map ((derivedCutMap R (ha i).image).app ((derivedPullback R (A.map m)).obj K))),
    ← hφ, ← e]
  exact (A.back_comp _ _ _).symm

end Sheaf

end Models

end Models

/-!
### Descent for models of a sheaf

A category of spaces over `X` carries objects of the derived categories of sheaves without
endomorphisms of negative degree. Some of the spaces are open in `X` and cover it, every model maps
to each of these charts near the points above it, and two such maps induce the same maps of objects
near every point. Then the objects are the inverse images of one object on `X`.
-/

section Descent

universe w w' u

open CategoryTheory Limits Pretriangulated TopologicalSpace Topology
open TopCat.Sheaf.Microlocal FurtherNotions.VanishingExt

namespace Models

variable {R : Type u} [Ring R] {X : TopCat.{u}}
variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
variable {M : Type*} [Category* M] {ι : Type*}

/-- The charts `c i` cover `X`, and near the points above a chart every model maps to it, locally in
one way. The class `P` consists of open immersions that can be pulled back, such as the inclusions
of open subsets. -/
structure IsCovered (A : Models R X M) (P : MorphismProperty M) (c : ι → M) : Prop where
  isOpenEmbedding : ∀ i, IsOpenEmbedding (A.map (c i))
  exists_mem : ∀ x, ∃ i, x ∈ Set.range (A.map (c i))
  isIso_pull : ∀ {m i} (g : m ⟶ c i), IsIso (A.pull g)
  isOpenImmersion : ∀ {m n} (a : m ⟶ n), P a → A.IsOpenImmersion a
  exists_lift : ∀ {l m n} {a : n ⟶ m} (g : l ⟶ m) {s}, P a → A.hom g s ∈ Set.range (A.hom a) →
    ∃ (k : M) (b : k ⟶ l) (g' : k ⟶ n), P b ∧ s ∈ Set.range (A.hom b) ∧ b ≫ g = g' ≫ a
  exists_hom : ∀ {m i s}, A.map m s ∈ Set.range (A.map (c i)) → ∃ (l : M) (a : l ⟶ m),
    P a ∧ s ∈ Set.range (A.hom a) ∧ Nonempty (l ⟶ c i)
  exists_restrict_eq : ∀ {m i} (g g' : m ⟶ c i) (s : A.space m), ∃ (l : M) (a : l ⟶ m),
    P a ∧ s ∈ Set.range (A.hom a) ∧
      ∀ (K : SheafDerived R X) (α : A.Maps K (c i)), A.restrict (a ≫ g) α = A.restrict (a ≫ g') α

/-- A point of a model that lies over a member of the cover has an open immersion round it from a
model with a morphism to this member. -/
theorem IsCovered.exists_isOpenImmersion {A : Models R X M} {P : MorphismProperty M} {c : ι → M}
    (hA : A.IsCovered P c) {m : M} {i : ι} {s : A.space m}
    (hs : A.map m s ∈ Set.range (A.map (c i))) : ∃ (l : M) (a : l ⟶ m),
      A.IsOpenImmersion a ∧ s ∈ Set.range (A.hom a) ∧ Nonempty (l ⟶ c i) :=
  let ⟨l, a, ha, h⟩ := hA.exists_hom hs
  ⟨l, a, hA.isOpenImmersion a ha, h⟩

variable [HasDerivedCategory.{w'} (ModuleCat.{u} R)] {A : Models R X M} {K : SheafDerived R X}
  {m : M} {P : MorphismProperty M}

/-- The open subset of `X` of a chart. -/
abbrev IsCovered.opens {c : ι → M} (h : A.IsCovered P c) (i : ι) : Opens X :=
  imageOpens (h.isOpenEmbedding i)

/-- A map over an open subset that is invertible on the stalks there identifies the cuts. -/
theorem nonempty_derivedCut_iso {S : TopCat.{u}} {V W : Opens S} (h : W ≤ V)
    {E F : SheafDerived R S} (φ : (derivedCut R V).obj E ⟶ F)
    (hφ : ∀ s ∈ W, IsIso ((derivedStalk R s).map φ)) :
    Nonempty ((derivedCut R W).obj E ≅ (derivedCut R W).obj F) := by
  obtain ⟨e, -⟩ := exists_iso_derivedCut (hasStalksIn_derivedCut W E)
    ((derivedCutLE h).app E ≫ φ) fun s hs ↦ by
      have := isIso_stalk_derivedCutLE h hs E
      have := hφ s hs
      rw [Functor.map_comp]
      exact IsIso.comp_isIso
  exact ⟨e⟩

/-- An inverse image that is locally isomorphic to an object without endomorphisms of negative
degree has no maps of negative degree to it. -/
theorem hasNoHomBelow [SecondCountableTopology (A.space m)]
    (hB : ∀ W : Opens (A.space m), HasNoHomBelow 0 ((derivedCut R W).obj (A.obj m)) (A.obj m))
    {U : Opens X} (hK : HasStalksIn (U : Set X) K)
    (h : ∀ s, A.map m s ∈ U → ∃ (l : M) (a : l ⟶ m), A.IsOpenImmersion a ∧
      s ∈ Set.range (A.hom a) ∧ ∃ β : A.Maps K l, IsIso β) (W : Opens (A.space m)) :
    HasNoHomBelow 0 ((derivedCut R W).obj ((derivedPullback R (A.map m)).obj K)) (A.obj m) := by
  intro j hj f
  have : IsIso ((derivedCutLE (inf_le_left : W ⊓ (Opens.map (A.map m)).obj U ≤ W)).app
      ((derivedPullback R (A.map m)).obj K)) := (isIso_iff_derivedStalk _).2 fun s ↦ by
    by_cases hs : s ∈ W ⊓ (Opens.map (A.map m)).obj U
    · exact isIso_stalk_derivedCutLE _ hs _
    · exact ⟨0, (hasStalksIn_derivedCut _ _ s hs).eq_of_src _ _,
        (hasStalksIn_inter_derivedCut (hK.derivedPullback (A.map m)) W s
          fun h ↦ hs ⟨h.2, h.1⟩).eq_of_src _ _⟩
  rw [← cancel_epi ((derivedCutLE (inf_le_left : W ⊓ (Opens.map (A.map m)).obj U ≤ W)).app
      ((derivedPullback R (A.map m)).obj K)), comp_zero]
  refine eq_zero_of_forall_neg (fun s hs ↦ ?_) hj _
  obtain ⟨l, a, ha, hsa, β, hβ⟩ := h s hs.2
  obtain ⟨φ, hφ⟩ := ha.exists_back_eq β
  refine ⟨ha.image, hsa, fun V hV j hj f ↦ ?_⟩
  have : IsIso ((derivedPullback R (A.hom a)).map φ) := by
    have := ha.isIso_pull
    have := isIso_pullback_derivedCutMap (R := R) ha.isOpenEmbedding
      ((derivedPullback R (A.map m)).obj K)
    have : IsIso ((derivedPullback R (A.hom a)).map φ ≫ A.pull a) := by
      rw [← back, hφ]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (A.pull a)
  obtain ⟨e⟩ := nonempty_derivedCut_iso hV φ fun t ht ↦ by
    obtain ⟨r, rfl⟩ := hV ht
    exact (isIso_derivedPullback_map_iff φ).1 this r
  exact (hB V).of_iso_source e.symm j hj f

/-- There are no maps from the cut of an inverse image if there are none from the inverse image. -/
theorem hasNoHomBelow_derivedCut {S : TopCat.{u}} {p : S ⟶ X} {V : SheafDerived R S} {a : ℤ}
    (h : ∀ W, HasNoHomBelow a ((derivedCut R W).obj ((derivedPullback R p).obj K)) V)
    (U : Opens X) (W : Opens S) :
    HasNoHomBelow a
      ((derivedCut R W).obj ((derivedPullback R p).obj ((derivedCut R U).obj K))) V := by
  obtain ⟨e, -⟩ := exists_iso_derivedCut (U := W ⊓ (Opens.map p).obj U)
    (K := (derivedPullback R p).obj K)
    ((hasStalksIn_inter_derivedCut ((hasStalksIn_derivedCut U K).derivedPullback p) W).mono
      fun x hx ↦ ⟨hx.2, hx.1⟩)
    ((derivedCutMap R W).app _ ≫ (derivedPullback R p).map ((derivedCutMap R U).app K))
    fun s hs ↦ by
      have := isIso_stalk_derivedCutMap W hs.1
        ((derivedPullback R p).obj ((derivedCut R U).obj K))
      have := isIso_stalk_derivedPullback_map p _ (isIso_stalk_derivedCutMap U hs.2 K)
      rw [Functor.map_comp]
      exact IsIso.comp_isIso
  exact (h _).of_iso_source e.symm

/-- There are no maps of degree `-j` if there are none of negative degree. -/
theorem eq_zero_of_hasNoHomBelow {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] {E F : C} (h : HasNoHomBelow 0 E F) {j : ℤ} (hj : 0 < j)
    (f : E⟦j⟧ ⟶ F) : f = 0 := by
  rw [← cancel_mono ((shiftFunctorZero C ℤ).inv.app F), zero_comp]
  exact HasNoHomBelow.shift_source (a := j) (n := j) (by rwa [sub_self]) 0 hj _

omit [HasDerivedCategory.{w'} (ModuleCat.{u} R)] in
/-- The restriction of an invertible map along a morphism that induces an isomorphism. -/
theorem isIso_restrict {l : M} (g : l ⟶ m) [IsIso (A.pull g)] (α : A.Maps K m) [IsIso α] :
    IsIso (A.restrict g α) := by
  unfold restrict back
  infer_instance

section Charts

variable [∀ m, SecondCountableTopology (A.space m)]
  (hB : ∀ m W, HasNoHomBelow 0 ((derivedCut R W).obj (A.obj m)) (A.obj m))
  {c : ι → M} (hA : A.IsCovered P c) {E : ι → SheafDerived R X}
  (hE : ∀ i, HasStalksIn (hA.opens i : Set X) (E i)) (ε : ∀ i, A.Maps (E i) (c i))
  [hε : ∀ i, IsIso (ε i)]
include hB hE hε

/-- There are no maps of negative degree from the inverse images of the chart objects. -/
theorem hasNoHomBelow_chart (i : ι) (m : M) (W : Opens (A.space m)) :
    HasNoHomBelow 0 ((derivedCut R W).obj ((derivedPullback R (A.map m)).obj (E i))) (A.obj m) :=
  hasNoHomBelow (hB m) (hE i) (fun s hs ↦ by
    obtain ⟨l, a, ha, hsa, ⟨b⟩⟩ := hA.exists_isOpenImmersion hs
    have := hA.isIso_pull b
    exact ⟨l, a, ha, hsa, _, isIso_restrict b (ε i)⟩) W

omit hB hE hε [HasDerivedCategory.{w'} (ModuleCat.{u} R)]
  [∀ m, SecondCountableTopology (A.space m)] in
include hA in
/-- Two ways from a model to a chart, one of them by an open immersion to a second model, agree
near every point. -/
theorem exists_lift_restrict_eq {i : ι} {l m n : M} {a : n ⟶ m} (ha : P a)
    (b : n ⟶ c i) (g : l ⟶ m) (b' : l ⟶ c i) {s : A.space l}
    (hs : A.hom g s ∈ Set.range (A.hom a)) : ∃ (k : M) (d : k ⟶ l) (g' : k ⟶ n),
      A.IsOpenImmersion d ∧ s ∈ Set.range (A.hom d) ∧ d ≫ g = g' ≫ a ∧
        ∀ (K : SheafDerived R X) (α : A.Maps K (c i)),
          A.restrict d (A.restrict b' α) = A.restrict g' (A.restrict b α) := by
  obtain ⟨k, d, g', hd, ⟨r, rfl⟩, w⟩ := hA.exists_lift g ha hs
  obtain ⟨k', e, he, ⟨t, rfl⟩, h⟩ := hA.exists_restrict_eq (d ≫ b') (g' ≫ b) r
  refine ⟨k', e ≫ d, e ≫ g', (hA.isOpenImmersion e he).comp (hA.isOpenImmersion d hd),
    ⟨t, by rw [A.hom_comp]; rfl⟩, ?_, fun K α ↦ ?_⟩
  · rw [Category.assoc, w, Category.assoc]
  · simpa only [restrict_comp] using h K α

/-- The comparison maps of the charts come from one map on each model. -/
theorem exists_comparison (i : ι) (m : M) : ∃ γ : A.Maps (E i) m,
    ∀ {l : M} (a : l ⟶ m) (b : l ⟶ c i), A.restrict a γ = A.restrict b (ε i) := by
  let Λ := Σ l : M, {a : l ⟶ m // P a} × (l ⟶ c i)
  obtain ⟨γ, hγ⟩ := exists_restrict_eq (hE i) (fun W ↦ eq_zero_of_hasNoHomBelow
      (hasNoHomBelow_chart hB hA hE ε i m W) one_pos)
    (Λ := Λ) (fun x ↦ x.2.1.1) (fun x ↦ hA.isOpenImmersion _ x.2.1.2) (fun s hs ↦ by
      obtain ⟨l, a, ha, hsa, ⟨b⟩⟩ := hA.exists_hom hs
      exact ⟨⟨l, ⟨a, ha⟩, b⟩, hsa⟩) (fun x ↦ A.restrict x.2.2 (ε i))
    fun x y s t hst ↦ by
      obtain ⟨k, d, g', hd, hs, w, h⟩ := exists_lift_restrict_eq hA y.2.1.2 y.2.2 x.2.1.1 x.2.2
        (s := s) ⟨t, hst.symm⟩
      exact ⟨k, d, g', w, hd, hs, h _ _⟩
  refine ⟨γ, fun {l} g b ↦ eq_of_restrict_eq (hE i) (fun W ↦ eq_zero_of_hasNoHomBelow
    (hasNoHomBelow_chart hB hA hE ε i l W) one_pos)
    fun s hs ↦ ?_⟩
  have hs' : A.map m (A.hom g s) ∈ Set.range (A.map (c i)) := by
    rwa [← ConcreteCategory.comp_apply, A.hom_map]
  obtain ⟨n, a, ha, hsa, ⟨b'⟩⟩ := hA.exists_hom hs'
  obtain ⟨k, d, g', hd, hsd, w, h⟩ := exists_lift_restrict_eq hA ha b' g b hsa
  refine ⟨k, d, hd, hsd, ?_⟩
  rw [h, ← restrict_comp, w, restrict_comp]
  exact congrArg _ (hγ ⟨n, ⟨a, ha⟩, b'⟩)

/-- The chart objects have no endomorphisms of negative degree over the charts. -/
theorem hasNoHomBelow_chart_self (i : ι) {W : Opens X} (hW : W ≤ hA.opens i) :
    HasNoHomBelow 0 ((derivedCut R W).obj (E i)) (E i) := fun _ hj ↦
  eq_zero_of_pullback (hA.isOpenEmbedding i) hW
    (((hasNoHomBelow_chart hB hA hE ε i (c i) _).of_iso_target (asIso (ε i)).symm) _ hj)

variable {γ : ∀ i m, A.Maps (E i) m}
  (hγ : ∀ i m {l : M} (a : l ⟶ m) (b : l ⟶ c i), A.restrict a (γ i m) = A.restrict b (ε i))
include hγ

/-- The comparison maps restrict to each other. -/
theorem restrict_comparison (i : ι) {l m : M} (g : l ⟶ m) : A.restrict g (γ i m) = γ i l :=
  eq_of_restrict_eq (hE i) (fun W ↦ eq_zero_of_hasNoHomBelow
    (hasNoHomBelow_chart hB hA hE ε i l W) one_pos) fun s hs ↦ by
      obtain ⟨n, a, ha, hsa, ⟨b⟩⟩ := hA.exists_isOpenImmersion hs
      exact ⟨n, a, ha, hsa, by rw [← restrict_comp, hγ _ _ _ b, hγ _ _ _ b]⟩

omit hB hE [∀ m, SecondCountableTopology (A.space m)] in
include hA in
/-- The comparison maps are invertible above the charts. -/
theorem isIso_stalk_comparison (i : ι) {m : M} {s : A.space m} (hs : A.map m s ∈ hA.opens i) :
    IsIso ((derivedStalk R s).map (γ i m)) := by
  obtain ⟨n, a, ha, ⟨t, rfl⟩, ⟨b⟩⟩ := hA.exists_isOpenImmersion hs
  have := hA.isIso_pull b
  have := ha.isIso_pull
  have := isIso_restrict b (ε i)
  have : IsIso ((derivedPullback R (A.hom a)).map (γ i m) ≫ A.pull a) := by
    rw [← back, ← iso_restrict, hγ _ _ a b]
    infer_instance
  exact (isIso_derivedPullback_map_iff _).1 (IsIso.of_isIso_comp_right _ (A.pull a)) t

variable {φ : ∀ i j, (derivedCut R (hA.opens j)).obj (E i) ⟶ E j}
  (hφ : ∀ i j, (derivedPullback R (A.map (c j))).map (φ i j) ≫ ε j =
    (derivedPullback R (A.map (c j))).map ((derivedCutMap R (hA.opens j)).app (E i)) ≫ γ i (c j))
include hφ

/-- The maps between the chart objects are compatible with the comparison maps. -/
theorem map_comp_comparison (i j : ι) (m : M) :
    (derivedPullback R (A.map m)).map (φ i j) ≫ γ j m =
      (derivedPullback R (A.map m)).map ((derivedCutMap R (hA.opens j)).app (E i)) ≫ γ i m :=
  eq_of_restrict_eq (hasStalksIn_derivedCut (hA.opens j) (E i))
    (fun W ↦ eq_zero_of_hasNoHomBelow (hasNoHomBelow_derivedCut
      (hasNoHomBelow_chart hB hA hE ε i m) (hA.opens j) W) one_pos) fun s hs ↦ by
        obtain ⟨n, a, ha, hsa, ⟨b⟩⟩ := hA.exists_isOpenImmersion hs
        refine ⟨n, a, ha, hsa, ?_⟩
        rw [restrict_map_comp, restrict_map_comp, hγ _ _ a b, ← restrict_map_comp, hφ,
          restrict_map_comp, restrict_comparison hB hA hE ε hγ, restrict_comparison hB hA hE ε hγ]

omit hB hE [∀ m, SecondCountableTopology (A.space m)] in
/-- The maps between the chart objects are invertible over the common points. -/
theorem isIso_stalk_chart_map (i j : ι) {x : X} (hx : x ∈ hA.opens i ⊓ hA.opens j) :
    IsIso ((derivedStalk R x).map (φ i j)) := by
  obtain ⟨s, rfl⟩ := hx.2
  have h₁ := isIso_stalk_comparison hA ε hγ i hx.1
  have h₂ := isIso_stalk_derivedPullback_map (A.map (c j)) _
    (isIso_stalk_derivedCutMap (hA.opens j) hx.2 (E i))
  have : IsIso ((derivedStalk R s).map ((derivedPullback R (A.map (c j))).map (φ i j)) ≫
      (derivedStalk R s).map (ε j)) := by
    rw [← Functor.map_comp, hφ, Functor.map_comp]
    exact IsIso.comp_isIso
  have h : IsIso ((derivedStalk R s).map ((derivedPullback R (A.map (c j))).map (φ i j))) :=
    IsIso.of_isIso_comp_right _ ((derivedStalk R s).map (ε j))
  exact (NatIso.isIso_map_iff (derivedPullbackStalkIso (A.map (c j)) s) _).1 h

/-- The maps between the chart objects satisfy the cocycle condition. -/
theorem chart_map_map (i j k : ι) : (derivedCut R (hA.opens k)).map (φ i j) ≫ φ j k =
    (derivedCut R (hA.opens k)).map ((derivedCutMap R (hA.opens j)).app (E i)) ≫ φ i k := by
  refine (derivedPullback_map_bijective (hA.isOpenEmbedding k) (hasStalksIn_derivedCut
    (hA.opens k) ((derivedCut R (hA.opens j)).obj (E i)))).1 ?_
  have h₁ : (derivedCut R (hA.opens k)).map (φ i j) ≫ (derivedCutMap R (hA.opens k)).app (E j) =
      (derivedCutMap R (hA.opens k)).app _ ≫ φ i j := (derivedCutMap R (hA.opens k)).naturality _
  have h₂ : (derivedCut R (hA.opens k)).map ((derivedCutMap R (hA.opens j)).app (E i)) ≫
      (derivedCutMap R (hA.opens k)).app (E i) = (derivedCutMap R (hA.opens k)).app _ ≫
        (derivedCutMap R (hA.opens j)).app (E i) := (derivedCutMap R (hA.opens k)).naturality _
  rw [← cancel_mono (ε k), Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    hφ, hφ, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, h₁, h₂, Functor.map_comp_assoc,
    Functor.map_comp_assoc, map_comp_comparison hB hA hE ε hγ hφ]

end Charts

/-- A map from the inverse image of an object that is a chart object over the chart. -/
theorem exists_isIso_maps {c : ι → M} (hA : A.IsCovered P c) {i : ι} (b : m ⟶ c i)
    {E : SheafDerived R X} {ε : A.Maps E (c i)} [IsIso ε]
    (ζ : (derivedCut R (hA.opens i)).obj K ⟶ E)
    (hζ : ∀ x ∈ hA.opens i, IsIso ((derivedStalk R x).map ζ)) : ∃ β : A.Maps K m, IsIso β := by
  have hm : ∀ s, A.map m s ∈ hA.opens i := fun s ↦ ⟨A.hom b s, by
    rw [← ConcreteCategory.comp_apply, A.hom_map]⟩
  have h₁ : IsIso ((derivedPullback R (A.map m)).map ((derivedCutMap R (hA.opens i)).app K)) :=
    (isIso_derivedPullback_map_iff _).2 fun s ↦ isIso_stalk_derivedCutMap (hA.opens i) (hm s) K
  have h₂ : IsIso ((derivedPullback R (A.map m)).map ζ) :=
    (isIso_derivedPullback_map_iff _).2 fun s ↦ hζ _ (hm s)
  have := hA.isIso_pull b
  have := isIso_restrict b ε
  exact ⟨inv ((derivedPullback R (A.map m)).map ((derivedCutMap R (hA.opens i)).app K)) ≫
    (derivedPullback R (A.map m)).map ζ ≫ A.restrict b ε, inferInstance⟩

/-- **Descent.** The objects of the models are the inverse images of one object on `X`. -/
theorem exists_descent [SecondCountableTopology X] [∀ m, SecondCountableTopology (A.space m)]
    (hB : ∀ m W, HasNoHomBelow 0 ((derivedCut R W).obj (A.obj m)) (A.obj m))
    {c : ι → M} (hA : A.IsCovered P c) :
    ∃ (K : SheafDerived R X) (θ : ∀ m, A.Maps K m), (∀ m, IsIso (θ m)) ∧
      ∀ {m n : M} (g : m ⟶ n), A.restrict g (θ n) = θ m := by
  choose E hE e using fun i ↦ exists_hasStalksIn_extension (hA.isOpenEmbedding i) (A.obj (c i))
  let ε : ∀ i, A.Maps (E i) (c i) := fun i ↦ (e i).some.hom
  have hε : ∀ i, IsIso (ε i) := fun i ↦ inferInstanceAs (IsIso (e i).some.hom)
  choose γ hγ using exists_comparison hB hA hE ε
  choose φ hφ using fun i j ↦ (derivedPullback_map_bijective (hA.isOpenEmbedding j)
    (hasStalksIn_derivedCut (hA.opens j) (E i))).2 ((derivedPullback R (A.map (c j))).map
      ((derivedCutMap R (hA.opens j)).app (E i)) ≫ γ i (c j) ≫ inv (ε j))
  have hφ' : ∀ i j, (derivedPullback R (A.map (c j))).map (φ i j) ≫ ε j =
      (derivedPullback R (A.map (c j))).map ((derivedCutMap R (hA.opens j)).app (E i)) ≫
        γ i (c j) := fun i j ↦ by simp [hφ]
  let D : GluingDatum R X ι :=
    { opens := hA.opens
      obj := E
      map := φ
      isIso_map := fun i j x hx ↦ isIso_stalk_chart_map hA ε hγ hφ' i j hx
      map_map := chart_map_map hB hA hE ε hγ hφ' }
  have hcov : ∀ x : X, ∃ i, x ∈ D.opens i := hA.exists_mem
  obtain ⟨K, ζ, hK⟩ := GluingDatum.exists_isSolution (D := D) (fun i W hW n f ↦
    eq_zero_of_hasNoHomBelow (hasNoHomBelow_chart_self hB hA hE ε i hW) (by positivity) f)
    (W := ⊤) fun x _ ↦ Opens.mem_iSup.2 (hcov x)
  have hN : ∀ m W, HasNoHomBelow 0 ((derivedCut R W).obj ((derivedPullback R (A.map m)).obj K))
      (A.obj m) := fun m W ↦ hasNoHomBelow (hB m) (U := ⊤) hK.hasStalksIn (fun s _ ↦ by
    obtain ⟨i, hi⟩ := hcov (A.map m s)
    obtain ⟨l, a, ha, hsa, ⟨b⟩⟩ := hA.exists_isOpenImmersion hi
    exact ⟨l, a, ha, hsa, exists_isIso_maps hA b (ε := ε i) (ζ i)
      fun x hx ↦ hK.isIso i x ⟨trivial, hx⟩⟩) W
  choose θ hθ hθ' using fun m ↦ GluingDatum.IsCocone.existsUnique (D := D) (p := A.map m)
    (γ := fun i ↦ γ i m) hcov (fun W ↦ eq_zero_of_hasNoHomBelow (hN m W) one_pos)
      (fun i j ↦ map_comp_comparison hB hA hE ε hγ hφ' i j m) hK.isCompatible
  refine ⟨K, θ, fun m ↦ (hθ m).isIso hcov hK fun i s hs ↦ isIso_stalk_comparison hA ε hγ i hs,
    fun {m n} g ↦ hθ' m _ fun i ↦ ?_⟩
  rw [← restrict_map_comp, hθ n i, restrict_map_comp, restrict_comparison hB hA hE ε hγ]

end Models

end Descent

end FurtherNotions.PerverseDescent

end
