/-
Morphisms in the derived category of sheaves over open subsets, and how they are glued.
-/
import Canon.Lemmas.MicrolocalSheaf.Assembly.Exhaustion
import Canon.Lemmas.MicrolocalSheaf.Assembly.OpensInduction
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus

/-!
# Gluing morphisms in the derived category of sheaves

Morphisms from the restriction of `K` to an open subset `U` to that of `L` are the morphisms to `L`
from the open cut of `K` to `U`.  They form a sheaf if there are no morphisms of negative degree.
-/

noncomputable section

namespace FurtherNotions.PerverseDescent

/-!
### Open cuts on derived categories of sheaves

Restriction to an open subset followed by extension by zero is an exact functor on sheaves of
modules, and so it acts on their derived category. Morphisms from the cut of `K` to `L` are the
morphisms between the restrictions of `K` and `L` to the open subset.
-/

section Cut

universe w w' u

open CategoryTheory Limits Pretriangulated TopologicalSpace Topology
open TopCat.Sheaf.Microlocal

variable {R : Type u} [Ring R] {X : TopCat.{u}}
variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

variable (R) in
/-- The open cut on the derived category. -/
abbrev derivedCut (U : Opens X) : SheafDerived R X ⥤ SheafDerived R X :=
  (cutOpen R U).mapDerivedCategory

variable (R) in
/-- The map from the open cut to the identity. -/
def derivedCutMap (U : Opens X) : derivedCut R U ⟶ 𝟭 (SheafDerived R X) :=
  NatTrans.mapDerived (cutOpenMap R U) ≫ Functor.mapDerivedId.hom

/-- An open cut has stalks in the open subset. -/
theorem hasStalksIn_derivedCut (U : Opens X) (K : SheafDerived R X) :
    HasStalksIn (U : Set X) ((derivedCut R U).obj K) :=
  fun x hx ↦ isZero_mapDerived_obj (moduleStalk R x)
    (fun G ↦ isSupportedIn_cutOpen U G x hx) K

/-- On the open subset, the map from the open cut is invertible on stalks. -/
theorem isIso_stalk_derivedCutMap (U : Opens X) {x : X} (hx : x ∈ U) (K : SheafDerived R X) :
    IsIso ((derivedStalk R x).map ((derivedCutMap R U).app K)) := by
  have := isIso_map_mapDerived (moduleStalk R x) (cutOpenMap R U)
    (fun G ↦ isIso_stalk_cutOpenMap U hx G) K
  rw [derivedCutMap, NatTrans.comp_app, Functor.map_comp]
  infer_instance

/-- The cut of an object has stalks where the object has. -/
theorem hasStalksIn_inter_derivedCut {S : Set X} {K : SheafDerived R X} (h : HasStalksIn S K)
    (U : Opens X) : HasStalksIn (S ∩ U) ((derivedCut R U).obj K) := by
  intro x hx
  by_cases hU : x ∈ U
  · have := isIso_stalk_derivedCutMap U hU K
    exact (h x fun hS ↦ hx ⟨hS, hU⟩).of_iso
      (asIso ((derivedStalk R x).map ((derivedCutMap R U).app K)))
  · exact hasStalksIn_derivedCut U K x hU

/-- An object with stalks in an open subset is its own open cut. -/
theorem isIso_derivedCutMap (U : Opens X) {K : SheafDerived R X} (h : HasStalksIn (U : Set X) K) :
    IsIso ((derivedCutMap R U).app K) :=
  (isIso_iff_derivedStalk _).2 fun x ↦ by
    by_cases hx : x ∈ U
    · exact isIso_stalk_derivedCutMap U hx K
    · exact ⟨0, (hasStalksIn_derivedCut U K x hx).eq_of_src _ _, (h x hx).eq_of_src _ _⟩

/-- A map invertible on the stalks in an open subset becomes invertible after the cut. -/
theorem isIso_derivedCut_map (U : Opens X) {K L : SheafDerived R X} (f : K ⟶ L)
    (hf : ∀ x ∈ U, IsIso ((derivedStalk R x).map f)) : IsIso ((derivedCut R U).map f) :=
  (isIso_iff_derivedStalk _).2 fun x ↦ by
    by_cases hx : x ∈ U
    · have := hf x hx
      have := isIso_stalk_derivedCutMap U hx K
      have := isIso_stalk_derivedCutMap U hx L
      have : IsIso ((derivedStalk R x).map ((derivedCut R U).map f) ≫
          (derivedStalk R x).map ((derivedCutMap R U).app L)) := by
        rw [← Functor.map_comp, (derivedCutMap R U).naturality f, Functor.map_comp]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_stalk_derivedCutMap U hx K) (hf x hx)
      exact IsIso.of_isIso_comp_right _ ((derivedStalk R x).map ((derivedCutMap R U).app L))
    · exact ⟨0, (hasStalksIn_derivedCut U K x hx).eq_of_src _ _,
        (hasStalksIn_derivedCut U L x hx).eq_of_src _ _⟩

/-- Morphisms out of an object with stalks in an open subset do not see the other stalks of the
target. -/
theorem comp_bijective {U : Opens X} {E K L : SheafDerived R X} (hE : HasStalksIn (U : Set X) E)
    (f : K ⟶ L) (hf : ∀ x ∈ U, IsIso ((derivedStalk R x).map f)) :
    Function.Bijective fun φ : E ⟶ K ↦ φ ≫ f :=
  comp_bijective_of_hasStalksIn U.isOpenEmbedding
    (hE.mono fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩) f fun x ↦ hf _ x.2

/-- An object that maps to `K` and is its restriction to an open subset is the cut of `K`. -/
theorem exists_iso_derivedCut {U : Opens X} {E K : SheafDerived R X}
    (hE : HasStalksIn (U : Set X) E) (f : E ⟶ K)
    (hf : ∀ x ∈ U, IsIso ((derivedStalk R x).map f)) :
    ∃ e : E ≅ (derivedCut R U).obj K, e.hom ≫ (derivedCutMap R U).app K = f := by
  obtain ⟨g, hg⟩ := (comp_bijective hE ((derivedCutMap R U).app K)
    fun x hx ↦ isIso_stalk_derivedCutMap U hx K).2 f
  have : IsIso g := (isIso_iff_derivedStalk g).2 fun x ↦ by
    by_cases hx : x ∈ U
    · have := isIso_stalk_derivedCutMap U hx K
      have : IsIso ((derivedStalk R x).map g ≫
          (derivedStalk R x).map ((derivedCutMap R U).app K)) := by
        rw [← Functor.map_comp]
        exact (congrArg (fun h ↦ IsIso ((derivedStalk R x).map h)) hg).mpr (hf x hx)
      exact IsIso.of_isIso_comp_right _ ((derivedStalk R x).map ((derivedCutMap R U).app K))
    · exact ⟨0, (hE x hx).eq_of_src _ _, (hasStalksIn_derivedCut U K x hx).eq_of_src _ _⟩
  exact ⟨asIso g, hg⟩

/-- The cut to an open subset inside `U` does not see the cut to `U`. -/
theorem isIso_derivedCut_map_derivedCutMap {U W : Opens X} (h : W ≤ U) (K : SheafDerived R X) :
    IsIso ((derivedCut R W).map ((derivedCutMap R U).app K)) :=
  isIso_derivedCut_map W _ fun _ hx ↦ isIso_stalk_derivedCutMap U (h hx) K

/-! ### Restriction to a smaller open subset -/

/-- The map from the cut to an open subset to the cut to a larger one. -/
def derivedCutLE {W U : Opens X} (h : W ≤ U) : derivedCut R W ⟶ derivedCut R U where
  app K := haveI := isIso_derivedCut_map_derivedCutMap h K
    inv ((derivedCut R W).map ((derivedCutMap R U).app K)) ≫
      (derivedCutMap R W).app ((derivedCut R U).obj K)
  naturality K L f := by
    have := isIso_derivedCut_map_derivedCutMap h K
    have := isIso_derivedCut_map_derivedCutMap h L
    have e : (derivedCut R W).map f ≫ inv ((derivedCut R W).map ((derivedCutMap R U).app L)) =
        inv ((derivedCut R W).map ((derivedCutMap R U).app K)) ≫
          (derivedCut R W).map ((derivedCut R U).map f) := by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← Functor.map_comp,
        ← Functor.map_comp]
      exact congrArg _ ((derivedCutMap R U).naturality f).symm
    rw [reassoc_of% e, Category.assoc]
    exact congrArg _ ((derivedCutMap R W).naturality ((derivedCut R U).map f))

/-- The map between the cuts is a map over the object. -/
@[reassoc (attr := simp)]
theorem derivedCutLE_comp {W U : Opens X} (h : W ≤ U) (K : SheafDerived R X) :
    (derivedCutLE h).app K ≫ (derivedCutMap R U).app K = (derivedCutMap R W).app K := by
  have := isIso_derivedCut_map_derivedCutMap h K
  dsimp only [derivedCutLE]
  rw [Category.assoc, IsIso.inv_comp_eq]
  exact ((derivedCutMap R W).naturality ((derivedCutMap R U).app K)).symm

/-- Morphisms to a cut agree when they agree after the map to the object. -/
theorem derivedCut_hom_ext {U : Opens X} {E K : SheafDerived R X} (hE : HasStalksIn (U : Set X) E)
    {f g : E ⟶ (derivedCut R U).obj K}
    (h : f ≫ (derivedCutMap R U).app K = g ≫ (derivedCutMap R U).app K) : f = g :=
  (comp_bijective hE ((derivedCutMap R U).app K)
    fun _ hx ↦ isIso_stalk_derivedCutMap U hx K).1 h

/-- The maps between the cuts to three open subsets in a row compose. -/
@[reassoc (attr := simp)]
theorem derivedCutLE_derivedCutLE {W U V : Opens X} (h : W ≤ U) (h' : U ≤ V)
    (K : SheafDerived R X) :
    (derivedCutLE h).app K ≫ (derivedCutLE h').app K = (derivedCutLE (h.trans h')).app K :=
  derivedCut_hom_ext ((hasStalksIn_derivedCut W K).mono fun _ hx ↦ h' (h hx)) (by simp)

/-- The map between cuts is invertible on the stalks in the smaller open subset. -/
theorem isIso_stalk_derivedCutLE {W U : Opens X} (h : W ≤ U) {x : X} (hx : x ∈ W)
    (K : SheafDerived R X) : IsIso ((derivedStalk R x).map ((derivedCutLE h).app K)) := by
  have := isIso_stalk_derivedCutMap W hx K
  have := isIso_stalk_derivedCutMap U (h hx) K
  have : IsIso ((derivedStalk R x).map ((derivedCutLE h).app K) ≫
      (derivedStalk R x).map ((derivedCutMap R U).app K)) := by
    rw [← Functor.map_comp, derivedCutLE_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((derivedStalk R x).map ((derivedCutMap R U).app K))

end Cut

/-!
### Triangles for unions of open subsets

The cuts of an object to two open subsets, to their intersection and to their union form the
Mayer–Vietoris triangle. For an increasing sequence of open subsets the cut to the union is the
telescope of the cuts.
-/

section CutTriangles

universe w w' u

open CategoryTheory Limits Pretriangulated TopologicalSpace Topology
open TopCat.Sheaf.Microlocal

/-- The third object of a triangle may be replaced by one that the second maps to. -/
theorem exists_triangle_of_isIso {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {S T G K : C}
    {d : S ⟶ T} {g : T ⟶ G} {δ : G ⟶ S⟦(1 : ℤ)⟧} (hT : Triangle.mk d g δ ∈ distTriang C)
    (ψ : T ⟶ K) (h0 : d ≫ ψ = 0) (h : ∀ θ : G ⟶ K, g ≫ θ = ψ → IsIso θ) :
    ∃ δ' : K ⟶ S⟦(1 : ℤ)⟧, Triangle.mk d ψ δ' ∈ distTriang C := by
  obtain ⟨θ', hθ'⟩ := Triangle.yoneda_exact₂ _ hT ψ h0
  let θ : G ⟶ K := θ'
  have hθ : g ≫ θ = ψ := hθ'.symm
  have := h θ hθ
  refine ⟨inv θ ≫ δ, isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    (asIso θ).symm ?_ ?_ ?_)⟩
  · exact (Category.comp_id d).trans (Category.id_comp d).symm
  · change ψ ≫ inv θ = 𝟙 T ≫ g
    rw [← hθ, Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · change (inv θ ≫ δ) ≫ (𝟙 S)⟦(1 : ℤ)⟧' = inv θ ≫ δ
    rw [CategoryTheory.Functor.map_id, Category.comp_id]

section Sum

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B] {J : Type*}
  [HasColimitsOfShape (Discrete J) A] [HasExactColimitsOfShape (Discrete J) A]
  [HasColimitsOfShape (Discrete J) B] [HasExactColimitsOfShape (Discrete J) B]
  (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesColimitsOfShape (Discrete J) G]

/-- The functor on derived categories of an exact functor that preserves sums preserves sums. -/
theorem isSumOf_mapDerivedCategory {E : J → DerivedCategory A} {S : DerivedCategory A}
    {ι : ∀ j, E j ⟶ S} (h : IsSumOf ι) : IsSumOf fun j ↦ G.mapDerivedCategory.map (ι j) := by
  let K := fun j ↦ DerivedCategory.Q.objPreimage (E j)
  let e : ∀ j, DerivedCategory.Q.obj (K j) ≅ E j := fun j ↦ DerivedCategory.Q.objObjPreimageIso _
  have hK := DerivedCategory.isSumOf_sumInclusion K
  obtain ⟨f, hf⟩ := hK.exists_desc fun j ↦ (e j).hom ≫ ι j
  obtain ⟨g, hg⟩ := h.exists_desc fun j ↦
    (e j).inv ≫ DerivedCategory.Q.map (CochainComplex.sumInclusion K j)
  refine (DerivedCategory.isSumOf_map_sumInclusion G K).of_iso
    (fun j ↦ G.mapDerivedCategory.mapIso (e j)) (G.mapDerivedCategory.mapIso
      ⟨f, g, hK.hom_ext fun j ↦ ?_, h.hom_ext fun j ↦ ?_⟩) fun j ↦ ?_
  · simp [reassoc_of% hf j, hg]
  · simp [reassoc_of% hg j, hf]
  · simp [← Functor.map_comp, hf]

end Sum

variable {R : Type u} [Ring R] {X : TopCat.{u}}
variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- A direct sum has stalks where the summands have. -/
theorem hasStalksIn_biprod {S : Set X} {K L : SheafDerived R X} (hK : HasStalksIn S K)
    (hL : HasStalksIn S L) : HasStalksIn S (K ⊞ L) := fun x hx ↦ by
  rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← biprod.total, Functor.map_add,
    Functor.map_comp, Functor.map_comp, (hK x hx).eq_of_tgt ((derivedStalk R x).map biprod.fst) 0,
    (hL x hx).eq_of_tgt ((derivedStalk R x).map biprod.snd) 0, zero_comp, zero_comp, add_zero]

/-- The third object of a triangle has stalks where the two others have. -/
theorem hasStalksIn_obj₃ {S : Set X} (T : Triangle (SheafDerived R X)) (hT : T ∈ distTriang _)
    (h₁ : HasStalksIn S T.obj₁) (h₂ : HasStalksIn S T.obj₂) : HasStalksIn S T.obj₃ :=
  fun x hx ↦ Triangle.isZero₃_of_isZero₁₂ _ ((derivedStalk R x).map_distinguished _ hT)
    (h₁ x hx) (h₂ x hx)

/-- The **Mayer–Vietoris triangle** of two open subsets. -/
theorem exists_mayerVietoris (U V : Opens X) (K : SheafDerived R X) :
    ∃ δ, Triangle.mk
      (biprod.lift ((derivedCutLE (inf_le_left : U ⊓ V ≤ U)).app K)
        (-(derivedCutLE (inf_le_right : U ⊓ V ≤ V)).app K))
      (biprod.desc ((derivedCutLE (le_sup_left : U ≤ U ⊔ V)).app K)
        ((derivedCutLE (le_sup_right : V ≤ U ⊔ V)).app K)) δ ∈ distTriang (SheafDerived R X) := by
  obtain ⟨G, g, δ, hT, hU, hV⟩ := exists_triangle_of_pieces (W := (U ⊓ V : Opens X)) rfl
    (hasStalksIn_derivedCut U K) (hasStalksIn_derivedCut V K) (hasStalksIn_derivedCut (U ⊓ V) K)
    ((derivedCutLE inf_le_left).app K) ((derivedCutLE inf_le_right).app K)
    (fun x hx ↦ isIso_stalk_derivedCutLE _ hx K) (fun x hx ↦ isIso_stalk_derivedCutLE _ hx K)
  refine exists_triangle_of_isIso hT _ (by simp) fun θ hθ ↦ ?_
  refine (isIso_iff_derivedStalk θ).2 fun x ↦ ?_
  by_cases hx : x ∈ U ⊔ V
  · rcases hx with hx | hx
    · have := hU x hx
      have : IsIso ((derivedStalk R x).map (biprod.inl ≫ g) ≫ (derivedStalk R x).map θ) := by
        rw [← Functor.map_comp, Category.assoc, hθ, biprod.inl_desc]
        exact isIso_stalk_derivedCutLE _ hx K
      exact IsIso.of_isIso_comp_left ((derivedStalk R x).map (biprod.inl ≫ g)) _
    · have := hV x hx
      have : IsIso ((derivedStalk R x).map (biprod.inr ≫ g) ≫ (derivedStalk R x).map θ) := by
        rw [← Functor.map_comp, Category.assoc, hθ, biprod.inr_desc]
        exact isIso_stalk_derivedCutLE _ hx K
      exact IsIso.of_isIso_comp_left ((derivedStalk R x).map (biprod.inr ≫ g)) _
  · have hG : HasStalksIn (U ⊔ V : Opens X) G := hasStalksIn_obj₃ _ hT
      ((hasStalksIn_derivedCut (U ⊓ V) K).mono fun y hy ↦ Or.inl hy.1)
      (hasStalksIn_biprod ((hasStalksIn_derivedCut U K).mono fun y hy ↦ Or.inl hy)
        ((hasStalksIn_derivedCut V K).mono fun y hy ↦ Or.inr hy))
    exact ⟨0, (hG x hx).eq_of_src _ _, (hasStalksIn_derivedCut _ K x hx).eq_of_src _ _⟩

instance cutOpen_preservesColimitsOfShape (U : Opens X) :
    PreservesColimitsOfShape (Discrete ℕ) (cutOpen R U) :=
  haveI : PreservesColimitsOfShape (Discrete ℕ)
      (TopCat.Sheaf.pullback (ModuleCat.{u} R) U.inclusion') :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R)
      U.inclusion').leftAdjoint_preservesColimits.1
  haveI : PreservesColimitsOfShape (Discrete ℕ) (extendByZero (R := R) U.isOpenEmbedding) :=
    (extendByZeroAdjunction (R := R) U.isOpenEmbedding).leftAdjoint_preservesColimits.1
  comp_preservesColimitsOfShape _ _

/-- An open subset as a patch of the identity. -/
def openPatch (U : Opens X) : SlicePatch (𝟙 X) where
  source := (Opens.toTopCat X).obj U
  target := (Opens.toTopCat X).obj U
  incl := U.inclusion'
  incl' := U.inclusion'
  slice := 𝟙 _
  isOpenEmbedding_incl := U.isOpenEmbedding
  isOpenEmbedding_incl' := U.isOpenEmbedding
  comm := rfl
  preimage_range := subset_rfl

omit [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)] in
/-- The carrier of the patch of an open subset is this subset. -/
theorem mem_carrier_openPatch {U : Opens X} {x : X} : x ∈ (openPatch U).carrier ↔ x ∈ U :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- A sum has stalks where the summands have. -/
theorem hasStalksIn_sum {S : Set X} {E : ℕ → SheafDerived R X} {T : SheafDerived R X}
    {ι : ∀ n, E n ⟶ T} (h : IsSumOf ι) (hE : ∀ n, HasStalksIn S (E n)) : HasStalksIn S T :=
  fun x hx ↦ (IsZero.iff_id_eq_zero _).2
    ((isSumOf_mapDerivedCategory (moduleStalk R x) h).hom_ext
      fun n ↦ (hE n x hx).eq_of_src _ _)

variable {U : ℕ → Opens X} (hU : Monotone U)
include hU

/-- The **telescope** of a sequence of objects with stalks in the members of an increasing sequence
of open subsets, whose maps are invertible over them. -/
theorem exists_telescope_opens {E : ℕ → SheafDerived R X}
    (hE : ∀ n, HasStalksIn (U n : Set X) (E n)) (b : ∀ n, E n ⟶ E (n + 1))
    (hb : ∀ n, ∀ x ∈ U n, IsIso ((derivedStalk R x).map (b n))) :
    ∃ (S G : SheafDerived R X) (ι : ∀ n, E n ⟶ S) (d : S ⟶ S) (g : S ⟶ G) (δ : G ⟶ S⟦(1 : ℤ)⟧),
      IsSumOf ι ∧ Triangle.mk d g δ ∈ distTriang _ ∧
      (∀ n, ι n ≫ d = ι n - b n ≫ ι (n + 1)) ∧
      (∀ n, ∀ x ∈ U n, IsIso ((derivedStalk R x).map (ι n ≫ g))) ∧
      HasStalksIn (⨆ n, U n : Opens X) G := by
  obtain ⟨S, G, ι, d, g, δ, hι, -, hT, hd, hg⟩ := exists_telescope (fun n ↦ openPatch (U n))
    (fun n x hx ↦ mem_carrier_openPatch.2 (hU n.le_succ (mem_carrier_openPatch.1 hx))) E b
    fun n x hx ↦ hb n x (mem_carrier_openPatch.1 hx)
  have hS : HasStalksIn (⨆ n, U n : Opens X) S := hasStalksIn_sum hι fun n ↦
    (hE n).mono fun x hx ↦ Opens.mem_iSup.2 ⟨n, hx⟩
  exact ⟨S, G, ι, d, g, δ, hι, hT, hd, fun n x hx ↦ hg n x (mem_carrier_openPatch.2 hx),
    hasStalksIn_obj₃ _ hT hS hS⟩

/-- The cut to the union of an increasing sequence of open subsets is the telescope of the cuts. -/
theorem exists_telescope_derivedCut (K : SheafDerived R X) :
    ∃ (S : SheafDerived R X) (ι : ∀ n, (derivedCut R (U n)).obj K ⟶ S) (d : S ⟶ S)
      (g : S ⟶ (derivedCut R (⨆ n, U n)).obj K)
      (δ : (derivedCut R (⨆ n, U n)).obj K ⟶ S⟦(1 : ℤ)⟧),
      IsSumOf ι ∧ Triangle.mk d g δ ∈ distTriang _ ∧
      (∀ n, ι n ≫ d = ι n - (derivedCutLE (hU n.le_succ)).app K ≫ ι (n + 1)) ∧
      ∀ n, ι n ≫ g = (derivedCutLE (le_iSup U n)).app K := by
  obtain ⟨S, G, ι, d, g, δ, hι, hT, hd, hg, hG⟩ := exists_telescope_opens hU
    (fun n ↦ hasStalksIn_derivedCut (U n) K) (fun n ↦ (derivedCutLE (hU n.le_succ)).app K)
    fun n x hx ↦ isIso_stalk_derivedCutLE _ hx K
  obtain ⟨ψ, hψ⟩ := hι.exists_desc fun n ↦ (derivedCutLE (le_iSup U n)).app K
  obtain ⟨δ', hδ'⟩ := exists_triangle_of_isIso hT ψ
    (hι.hom_ext fun n ↦ by simp [reassoc_of% hd n, Preadditive.sub_comp, hψ]) fun θ hθ ↦ by
      refine (isIso_iff_derivedStalk θ).2 fun x ↦ ?_
      by_cases hx : x ∈ ⨆ n, U n
      · obtain ⟨n, hn⟩ := Opens.mem_iSup.1 hx
        have := hg n x hn
        have : IsIso ((derivedStalk R x).map (ι n ≫ g) ≫ (derivedStalk R x).map θ) := by
          rw [← Functor.map_comp, Category.assoc, hθ, hψ]
          exact isIso_stalk_derivedCutLE _ hn K
        exact IsIso.of_isIso_comp_left ((derivedStalk R x).map (ι n ≫ g)) _
      · exact ⟨0, (hG x hx).eq_of_src _ _, (hasStalksIn_derivedCut _ K x hx).eq_of_src _ _⟩
  exact ⟨S, ι, d, ψ, δ', hι, hδ', hd, hψ⟩

end CutTriangles

/-!
### Gluing morphisms in the derived category of sheaves

Morphisms in the derived category do not form a sheaf in general. They do, if there are no morphisms
of degree `-1` over any open subset: then morphisms over the members of an open cover that agree
near every point of the intersections come from exactly one morphism over the union.
-/

section Morphisms

universe w w' u

open CategoryTheory Limits Pretriangulated TopologicalSpace Topology
open TopCat.Sheaf.Microlocal

section Triangle

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {A B D Y : C} {f : A ⟶ B} {g : B ⟶ D} {h : D ⟶ A⟦(1 : ℤ)⟧}
  (hT : Triangle.mk f g h ∈ distTriang C)
include hT

/-- A morphism out of the second object of a triangle that vanishes on the first one factors through
the third one. -/
theorem exists_factor_mor₂ (φ : B ⟶ Y) (hφ : f ≫ φ = 0) : ∃ ψ : D ⟶ Y, g ≫ ψ = φ :=
  (Triangle.yoneda_exact₂ _ hT φ hφ).imp fun _ ↦ Eq.symm

/-- A morphism out of the third object of a triangle that vanishes on the second one vanishes if
there are no morphisms out of the shift of the first one. -/
theorem eq_zero_of_mor₂_comp (φ : D ⟶ Y) (hφ : g ≫ φ = 0) (h₀ : ∀ ψ : A⟦(1 : ℤ)⟧ ⟶ Y, ψ = 0) :
    φ = 0 := by
  obtain ⟨ψ, hψ⟩ := Triangle.yoneda_exact₃ _ hT φ hφ
  exact hψ.trans ((congrArg (h ≫ ·) (h₀ ψ)).trans comp_zero)

end Triangle

variable {R : Type u} [Ring R] {X : TopCat.{u}}
variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)] {K L : SheafDerived R X}

/-- The map from a cut to itself is the identity. -/
@[simp]
theorem derivedCutLE_refl (U : Opens X) (K : SheafDerived R X) :
    (derivedCutLE (le_refl U)).app K = 𝟙 _ :=
  derivedCut_hom_ext (hasStalksIn_derivedCut U K) (by simp)

/-- The cut to the empty set vanishes. -/
theorem isZero_derivedCut_bot (K : SheafDerived R X) : IsZero ((derivedCut R ⊥).obj K) :=
  (isZero_iff_derivedStalk _).2 fun x ↦ hasStalksIn_derivedCut ⊥ K x fun h ↦ h

/-- Morphisms that agree over an open subset agree over a smaller one. -/
theorem derivedCutLE_comp_congr {V W U U' : Opens X} (hVW : V ≤ W) {h : W ≤ U} {h' : W ≤ U'}
    {φ : (derivedCut R U).obj K ⟶ L} {ψ : (derivedCut R U').obj K ⟶ L}
    (e : (derivedCutLE h).app K ≫ φ = (derivedCutLE h').app K ≫ ψ) :
    (derivedCutLE (hVW.trans h)).app K ≫ φ = (derivedCutLE (hVW.trans h')).app K ≫ ψ := by
  rw [← derivedCutLE_derivedCutLE hVW h, ← derivedCutLE_derivedCutLE hVW h', Category.assoc, e,
    Category.assoc]

/-- A morphism over the union of two open subsets vanishes if it vanishes over both of them and
there are no morphisms of degree `-1` over the intersection. -/
theorem eq_zero_sup {U V : Opens X}
    (h : ∀ f : ((derivedCut R (U ⊓ V)).obj K)⟦(1 : ℤ)⟧ ⟶ L, f = 0)
    (φ : (derivedCut R (U ⊔ V)).obj K ⟶ L) (hU : (derivedCutLE le_sup_left).app K ≫ φ = 0)
    (hV : (derivedCutLE le_sup_right).app K ≫ φ = 0) : φ = 0 := by
  obtain ⟨δ, hT⟩ := exists_mayerVietoris U V K
  exact eq_zero_of_mor₂_comp hT φ (by ext <;> simp [hU, hV]) h

/-- Morphisms over two open subsets that agree over the intersection extend to the union. -/
theorem exists_sup {U V : Opens X} (φ : (derivedCut R U).obj K ⟶ L)
    (ψ : (derivedCut R V).obj K ⟶ L)
    (h : (derivedCutLE inf_le_left).app K ≫ φ = (derivedCutLE inf_le_right).app K ≫ ψ) :
    ∃ χ : (derivedCut R (U ⊔ V)).obj K ⟶ L, (derivedCutLE le_sup_left).app K ≫ χ = φ ∧
      (derivedCutLE le_sup_right).app K ≫ χ = ψ := by
  obtain ⟨δ, hT⟩ := exists_mayerVietoris U V K
  obtain ⟨χ, hχ⟩ := exists_factor_mor₂ hT (biprod.desc φ ψ) (by simp [h])
  exact ⟨χ, by simpa using congrArg (biprod.inl ≫ ·) hχ,
    by simpa using congrArg (biprod.inr ≫ ·) hχ⟩

/-- A morphism over the union of an increasing sequence of open subsets vanishes if it vanishes over
each of them and there are no morphisms of degree `-1` over them. -/
theorem eq_zero_iSup {U : ℕ → Opens X} (hU : Monotone U)
    (h : ∀ n, ∀ f : ((derivedCut R (U n)).obj K)⟦(1 : ℤ)⟧ ⟶ L, f = 0)
    (φ : (derivedCut R (⨆ n, U n)).obj K ⟶ L)
    (hφ : ∀ n, (derivedCutLE (le_iSup U n)).app K ≫ φ = 0) : φ = 0 := by
  obtain ⟨S, ι, d, g, δ, hι, hT, -, hg⟩ := exists_telescope_derivedCut hU K
  exact eq_zero_of_mor₂_comp hT φ (hι.hom_ext fun n ↦ by rw [reassoc_of% hg n, hφ, comp_zero])
    fun f ↦ (hι.shift 1).hom_ext fun n ↦ (h n _).trans comp_zero.symm

/-- Compatible morphisms over an increasing sequence of open subsets extend to the union. -/
theorem exists_iSup {U : ℕ → Opens X} (hU : Monotone U)
    (φ : ∀ n, (derivedCut R (U n)).obj K ⟶ L)
    (hφ : ∀ n, (derivedCutLE (hU n.le_succ)).app K ≫ φ (n + 1) = φ n) :
    ∃ χ : (derivedCut R (⨆ n, U n)).obj K ⟶ L,
      ∀ n, (derivedCutLE (le_iSup U n)).app K ≫ χ = φ n := by
  obtain ⟨S, ι, d, g, δ, hι, hT, hd, hg⟩ := exists_telescope_derivedCut hU K
  obtain ⟨ψ, hψ⟩ := hι.exists_desc φ
  obtain ⟨χ, hχ⟩ := exists_factor_mor₂ hT ψ (hι.hom_ext fun n ↦ by
    rw [reassoc_of% hd n, Preadditive.sub_comp, Category.assoc, hψ, hψ, hφ, sub_self, comp_zero])
  exact ⟨χ, fun n ↦ by rw [← hg, Category.assoc, hχ, hψ]⟩

variable [SecondCountableTopology X]
  (hneg : ∀ (W : Opens X) (f : ((derivedCut R W).obj K)⟦(1 : ℤ)⟧ ⟶ L), f = 0)
include hneg

/-- Morphisms that agree near every point agree, if there are none of degree `-1`. -/
theorem eq_of_locally {U : Opens X} {φ ψ : (derivedCut R U).obj K ⟶ L}
    (h : ∀ x ∈ U, ∃ (W : Opens X) (hW : W ≤ U), x ∈ W ∧
      (derivedCutLE hW).app K ≫ φ = (derivedCutLE hW).app K ≫ ψ) : φ = ψ := by
  let Q : Opens X → Prop := fun V ↦ ∀ hV : V ≤ U,
    (derivedCutLE hV).app K ≫ φ = (derivedCutLE hV).app K ≫ ψ
  have hQ : Q U := by
    refine Opens.induction_of_inf (B := {V | V ≤ U ∧ Q V}) ?_ (fun V hV ↦ hV.2)
      (fun V hV W hW ↦ ⟨inf_le_left.trans hV.1, fun _ ↦
        derivedCutLE_comp_congr inf_le_left (hV.2 hV.1)⟩)
      (fun V W hV hW _ hVW ↦ ?_) (fun V hmono hV hVU ↦ ?_) fun x hx ↦ ?_
    · exact fun _ ↦ (isZero_derivedCut_bot K).eq_of_src _ _
    · rw [← sub_eq_zero, ← Preadditive.comp_sub]
      refine eq_zero_sup (hneg _) _ ?_ ?_
      · have := hV (le_sup_left.trans hVW)
        simp [Preadditive.comp_sub, this]
      · have := hW (le_sup_right.trans hVW)
        simp [Preadditive.comp_sub, this]
    · rw [← sub_eq_zero, ← Preadditive.comp_sub]
      refine eq_zero_iSup hmono (fun _ ↦ hneg _) _ fun n ↦ ?_
      have := hV n ((le_iSup V n).trans hVU)
      simp [Preadditive.comp_sub, this]
    · obtain ⟨W, hW, hxW, e⟩ := h x hx
      exact ⟨W, ⟨hW, fun _ ↦ e⟩, hxW, hW⟩
  simpa using hQ le_rfl

/-- **Gluing of morphisms.** Morphisms over the members of an open cover that agree near every point
of the intersections extend to a morphism over the union. -/
theorem exists_glue {ι : Type*} (U : ι → Opens X) (φ : ∀ i, (derivedCut R (U i)).obj K ⟶ L)
    (h : ∀ i j, ∀ x ∈ U i ⊓ U j, ∃ (W : Opens X) (hi : W ≤ U i) (hj : W ≤ U j), x ∈ W ∧
      (derivedCutLE hi).app K ≫ φ i = (derivedCutLE hj).app K ≫ φ j) :
    ∃ ψ : (derivedCut R (⨆ i, U i)).obj K ⟶ L,
      ∀ i, (derivedCutLE (le_iSup U i)).app K ≫ ψ = φ i := by
  have h' : ∀ i j W (hi : W ≤ U i) (hj : W ≤ U j),
      (derivedCutLE hi).app K ≫ φ i = (derivedCutLE hj).app K ≫ φ j := fun i j W hi hj ↦
    eq_of_locally hneg fun x hx ↦ by
      obtain ⟨V, hi', hj', hxV, e⟩ := h i j x ⟨hi hx, hj hx⟩
      refine ⟨V ⊓ W, inf_le_right, ⟨hxV, hx⟩, ?_⟩
      simpa using derivedCutLE_comp_congr (inf_le_left : V ⊓ W ≤ V) e
  let Q : Opens X → Prop := fun V ↦ V ≤ ⨆ i, U i → ∃ ψ : (derivedCut R V).obj K ⟶ L,
    ∀ i W (hV : W ≤ V) (hi : W ≤ U i),
      (derivedCutLE hV).app K ≫ ψ = (derivedCutLE hi).app K ≫ φ i
  have hQ : Q (⨆ i, U i) := by
    refine Opens.induction_of_inf (B := {V | ∃ i, V ≤ U i}) ?_ ?_ ?_ ?_ ?_ ?_
    · refine fun _ ↦ ⟨0, fun i W hV hi ↦ ?_⟩
      obtain rfl := le_bot_iff.1 hV
      exact (isZero_derivedCut_bot K).eq_of_src _ _
    · rintro V ⟨i, hi⟩ -
      exact ⟨(derivedCutLE hi).app K ≫ φ i, fun j W hV hj ↦ by simpa using h' i j W _ hj⟩
    · rintro V ⟨i, hi⟩ W -
      exact ⟨i, inf_le_left.trans hi⟩
    · intro V V' hV hV' _ hVV'
      obtain ⟨ψ, hψ⟩ := hV (le_sup_left.trans hVV')
      obtain ⟨ψ', hψ'⟩ := hV' (le_sup_right.trans hVV')
      obtain ⟨χ, hχ, hχ'⟩ := exists_sup ψ ψ' (eq_of_locally hneg fun x hx ↦ by
        obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hVV' (le_sup_left (a := V) hx.1))
        refine ⟨V ⊓ V' ⊓ U i, inf_le_left, ⟨hx, hi⟩, ?_⟩
        simpa using (hψ i (V ⊓ V' ⊓ U i) (inf_le_left.trans inf_le_left) inf_le_right).trans
          (hψ' i _ (inf_le_left.trans inf_le_right) inf_le_right).symm)
      refine ⟨χ, fun i W hW hi ↦ eq_of_locally hneg fun x hx ↦ ?_⟩
      rcases hW hx with hxV | hxV
      · refine ⟨W ⊓ V, inf_le_left, ⟨hx, hxV⟩, ?_⟩
        have := hψ i (W ⊓ V) inf_le_right (inf_le_left.trans hi)
        simpa [← hχ] using this
      · refine ⟨W ⊓ V', inf_le_left, ⟨hx, hxV⟩, ?_⟩
        have := hψ' i (W ⊓ V') inf_le_right (inf_le_left.trans hi)
        simpa [← hχ'] using this
    · intro V hmono hV hVU
      choose ψ hψ using fun n ↦ hV n ((le_iSup V n).trans hVU)
      obtain ⟨χ, hχ⟩ := exists_iSup hmono ψ fun n ↦ eq_of_locally hneg fun x hx ↦ by
        obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hVU (le_iSup V n hx))
        refine ⟨V n ⊓ U i, inf_le_left, ⟨hx, hi⟩, ?_⟩
        simpa using (hψ (n + 1) i (V n ⊓ U i) (inf_le_left.trans (hmono n.le_succ))
          inf_le_right).trans (hψ n i _ inf_le_left inf_le_right).symm
      refine ⟨χ, fun i W hW hi ↦ eq_of_locally hneg fun x hx ↦ ?_⟩
      obtain ⟨n, hn⟩ := Opens.mem_iSup.1 (hW hx)
      refine ⟨W ⊓ V n, inf_le_left, ⟨hx, hn⟩, ?_⟩
      have := hψ n i (W ⊓ V n) inf_le_right (inf_le_left.trans hi)
      simpa [← hχ] using this
    · intro x hx
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
      exact ⟨U i, ⟨i, le_rfl⟩, hi, le_iSup U i⟩
  obtain ⟨ψ, hψ⟩ := hQ le_rfl
  exact ⟨ψ, fun i ↦ by simpa using hψ i (U i) (le_iSup U i) le_rfl⟩

end Morphisms

/-!
### Vanishing of morphisms of negative degree is local

If two objects of the derived category of sheaves have no morphisms of negative degree near every
point, then they have none over any open subset.
-/

section Vanishing

universe w w' u

open CategoryTheory Limits Pretriangulated TopologicalSpace Topology
open TopCat.Sheaf.Microlocal

/-- Vanishing of the morphisms from `A` to a shift of `L` gives that of the morphisms from the shift
of `A` to the next shift of `L`. -/
theorem eq_zero_of_shift {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] {A L : C} {m n : ℤ} (hmn : m + 1 = n)
    (h : ∀ f : A ⟶ L⟦m⟧, f = 0) (f : A⟦(1 : ℤ)⟧ ⟶ L⟦n⟧) : f = 0 := by
  obtain ⟨g, hg⟩ := (shiftFunctor C (1 : ℤ)).map_surjective
    (f ≫ (shiftFunctorAdd' C m 1 n hmn).hom.app L)
  rw [← cancel_mono ((shiftFunctorAdd' C m 1 n hmn).hom.app L), ← hg, h g, Functor.map_zero,
    zero_comp]

variable {R : Type u} [Ring R] {X : TopCat.{u}}
variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)] {K L : SheafDerived R X}

omit [HasDerivedCategory.{w'} (ModuleCat.{u} R)] in
/-- A cut has cohomology where the object has. -/
theorem isLE_derivedCut (U : Opens X) (K : SheafDerived R X) (a : ℤ) [K.IsLE a] :
    ((derivedCut R U).obj K).IsLE a :=
  (DerivedCategory.isLE_iff _ a).2 fun i hi ↦
    (Functor.map_isZero (cutOpen R U) (K.isZero_of_isLE a i hi)).of_iso
      (((cutOpen R U).mapDerivedHomologyIso i).app K)

variable [SecondCountableTopology X]

/-- **Vanishing is local.** If every point of an open subset has a neighbourhood over whose open
subsets there are no morphisms of negative degree, then there are none over the open subset. -/
theorem eq_zero_of_forall_neg {U : Opens X}
    (h : ∀ x ∈ U, ∃ V : Opens X, x ∈ V ∧ ∀ W ≤ V, ∀ n : ℤ, n < 0 →
      ∀ f : (derivedCut R W).obj K ⟶ L⟦n⟧, f = 0)
    {n : ℤ} (hn : n < 0) (f : (derivedCut R U).obj K ⟶ L⟦n⟧) : f = 0 := by
  refine Opens.induction_of_inf (B := {W | ∀ V ≤ W, ∀ n : ℤ, n < 0 →
      ∀ f : (derivedCut R V).obj K ⟶ L⟦n⟧, f = 0})
    (Q := fun V ↦ ∀ n : ℤ, n < 0 → ∀ f : (derivedCut R V).obj K ⟶ L⟦n⟧, f = 0)
    (fun _ _ _ ↦ (isZero_derivedCut_bot K).eq_of_src _ _) (fun V hV ↦ hV V le_rfl)
    (fun V hV W _ V' hV' ↦ hV V' (hV'.trans inf_le_left)) (fun V W hV hW hVW n hn f ↦ ?_)
    (fun V hmono hV n hn f ↦ ?_) (fun x hx ↦ ?_) n hn f
  · exact eq_zero_sup (eq_zero_of_shift (sub_add_cancel n 1) (hVW _ (by omega))) f (hV n hn _)
      (hW n hn _)
  · exact eq_zero_iSup hmono (fun i ↦ eq_zero_of_shift (sub_add_cancel n 1) (hV i _ (by omega))) f
      fun i ↦ hV i n hn _
  · obtain ⟨V, hxV, hV⟩ := h x hx
    exact ⟨V ⊓ U, fun W hW ↦ hV W (hW.trans inf_le_left), ⟨hxV, hx⟩, inf_le_right⟩

/-- **Vanishing is local**, for `K` bounded above and `L` bounded below: if every morphism of
negative degree vanishes near every point, then it vanishes. -/
theorem eq_zero_of_locally (a b : ℤ) [K.IsLE a] [L.IsGE b]
    (h : ∀ (U : Opens X) (n : ℤ), n < 0 → ∀ f : (derivedCut R U).obj K ⟶ L⟦n⟧, ∀ x ∈ U,
      ∃ (W : Opens X) (hW : W ≤ U), x ∈ W ∧ (derivedCutLE hW).app K ≫ f = 0)
    {U : Opens X} {n : ℤ} (hn : n < 0) (f : (derivedCut R U).obj K ⟶ L⟦n⟧) : f = 0 := by
  have h0 : ∀ (W : Opens X) (n : ℤ), n < b - a → ∀ f : (derivedCut R W).obj K ⟶ L⟦n⟧, f = 0 :=
    fun W n hn f ↦ by
      have := isLE_derivedCut W K a
      have := DerivedCategory.TStructure.t.isGE_shift L b n (b - n)
      exact DerivedCategory.TStructure.t.zero f a (b - n)
  by_cases hnab : n < b - a
  · exact h0 U n hnab f
  replace hnab : b - a - 1 ≤ n := by omega
  induction n, hnab using Int.leInduction generalizing U with
  | base => exact h0 U _ (by omega) f
  | succ n _ ih =>
    refine eq_of_locally (L := L⟦n + 1⟧) (fun W ↦ eq_zero_of_shift rfl fun g ↦ ih (by omega) g)
      fun x hx ↦ ?_
    obtain ⟨W, hW, hxW, e⟩ := h U _ hn f x hx
    exact ⟨W, hW, hxW, e.trans comp_zero.symm⟩

end Vanishing

/-!
### Gluing morphisms of inverse images along open embeddings

Open embeddings `i a : S a ⟶ X` that cover `X` are given, and objects `K`, `L` of the derived
category of sheaves on `X` without morphisms of negative degree. Morphisms between the inverse
images of `K` and `L` on the spaces `S a` that agree near the common points come from exactly one
morphism `K ⟶ L`.
-/

section PullbackMorphisms

universe w w' u

open CategoryTheory Limits Pretriangulated TopologicalSpace Topology
open TopCat.Sheaf.Microlocal

variable {R : Type u} [Ring R] {X : TopCat.{u}}
variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)] {K L : SheafDerived R X}

section OpenEmbedding

variable {S : TopCat.{u}} {i : S ⟶ X} (hi : IsOpenEmbedding i)

/-- The image of an open embedding. -/
def imageOpens : Opens X :=
  ⟨Set.range i, hi.isOpen_range⟩

/-- The inverse image along an open embedding does not see the cut to its image. -/
theorem isIso_pullback_derivedCutMap (K : SheafDerived R X) :
    IsIso ((derivedPullback R i).map ((derivedCutMap R (imageOpens hi)).app K)) :=
  (isIso_derivedPullback_map_iff _).2 fun s ↦
    isIso_stalk_derivedCutMap (imageOpens hi) (Set.mem_range_self s) K

/-- Morphisms over a part of the image of an open embedding agree when their inverse images do. -/
theorem eq_of_pullback_eq {W : Opens X} (hW : W ≤ imageOpens hi)
    {φ ψ : (derivedCut R W).obj K ⟶ L}
    (h : (derivedPullback R i).map φ = (derivedPullback R i).map ψ) : φ = ψ :=
  (derivedPullback_map_bijective hi ((hasStalksIn_derivedCut W K).mono hW)).1 h

/-- A morphism between the inverse images along an open embedding is a morphism over its image. -/
theorem exists_of_pullback (α : (derivedPullback R i).obj K ⟶ (derivedPullback R i).obj L) :
    ∃ φ : (derivedCut R (imageOpens hi)).obj K ⟶ L, (derivedPullback R i).map φ =
      (derivedPullback R i).map ((derivedCutMap R (imageOpens hi)).app K) ≫ α :=
  (derivedPullback_map_bijective hi (hasStalksIn_derivedCut (imageOpens hi) K)).2 _

/-- If there are no morphisms of some degree between the inverse images along an open embedding,
over the preimage of an open subset `W` of its image, then there are none over `W`. -/
theorem eq_zero_of_pullback {n : ℤ} {W : Opens X} (hW : W ≤ imageOpens hi)
    (h : ∀ f : (derivedCut R ((Opens.map i).obj W)).obj ((derivedPullback R i).obj K) ⟶
      ((derivedPullback R i).obj L)⟦n⟧, f = 0) (f : (derivedCut R W).obj K ⟶ L⟦n⟧) : f = 0 := by
  refine eq_of_pullback_eq hi hW ?_
  obtain ⟨e, -⟩ := exists_iso_derivedCut (U := (Opens.map i).obj W)
    ((hasStalksIn_derivedCut W K).derivedPullback i)
    ((derivedPullback R i).map ((derivedCutMap R W).app K)) fun s hs ↦
      (NatIso.isIso_map_iff (derivedPullbackStalkIso i s) _).2 (isIso_stalk_derivedCutMap W hs K)
  rw [← cancel_mono (((derivedPullback R i).commShiftIso n).hom.app L), ← cancel_epi e.inv,
    Functor.map_zero, zero_comp, comp_zero]
  exact h _

end OpenEmbedding

variable {ι : Type*} {S : ι → TopCat.{u}} {i : ∀ a, S a ⟶ X} (hi : ∀ a, IsOpenEmbedding (i a))
  (hcov : ∀ x, ∃ a, x ∈ Set.range (i a))
include hcov

omit hi in
/-- A morphism is invertible when its inverse images on a cover are. -/
theorem isIso_of_pullback (φ : K ⟶ L) (h : ∀ a, IsIso ((derivedPullback R (i a)).map φ)) :
    IsIso φ :=
  (isIso_iff_derivedStalk φ).2 fun x ↦ by
    obtain ⟨a, s, rfl⟩ := hcov x
    exact (isIso_derivedPullback_map_iff φ).1 (h a) s

variable [SecondCountableTopology X]
include hi

/-- If there are no morphisms of negative degree between the inverse images on a cover, over any
open subset, then there are none over the open subsets of the space. -/
theorem eq_zero_of_cover (h : ∀ a (V : Opens (S a)) (n : ℤ), n < 0 →
      ∀ f : (derivedCut R V).obj ((derivedPullback R (i a)).obj K) ⟶
        ((derivedPullback R (i a)).obj L)⟦n⟧, f = 0)
    {U : Opens X} {n : ℤ} (hn : n < 0) (f : (derivedCut R U).obj K ⟶ L⟦n⟧) : f = 0 :=
  eq_zero_of_forall_neg (fun x _ ↦ by
    obtain ⟨a, ha⟩ := hcov x
    exact ⟨imageOpens (hi a), ha, fun W hW n hn ↦
      eq_zero_of_pullback (hi a) hW (h a _ n hn)⟩) hn f

variable (hneg : ∀ (W : Opens X) (f : ((derivedCut R W).obj K)⟦(1 : ℤ)⟧ ⟶ L), f = 0)
include hneg

/-- **Gluing of morphisms.** Morphisms between the inverse images on a cover that agree near every
common point come from one morphism. -/
theorem exists_glue_pullback
    (α : ∀ a, (derivedPullback R (i a)).obj K ⟶ (derivedPullback R (i a)).obj L)
    (h : ∀ a b s t, i a s = i b t → ∃ (W : TopCat.{u}) (l : W ⟶ S a) (l' : W ⟶ S b)
      (w : l ≫ i a = l' ≫ i b), IsOpenEmbedding l ∧ s ∈ Set.range l ∧
        (derivedPullback R l).map (α a) ≫ (derivedPullbackSquareIso w).hom.app L =
          (derivedPullbackSquareIso w).hom.app K ≫ (derivedPullback R l').map (α b)) :
    ∃ φ : K ⟶ L, ∀ a, (derivedPullback R (i a)).map φ = α a := by
  choose β hβ using fun a ↦ exists_of_pullback (hi a) (α a)
  obtain ⟨ψ, hψ⟩ := exists_glue hneg (fun a ↦ imageOpens (hi a)) β (by
    rintro a b _ ⟨⟨s, rfl⟩, t, ht⟩
    obtain ⟨W, l, l', w, hl, ⟨r, rfl⟩, e⟩ := h a b s t ht.symm
    have hli : IsOpenEmbedding (l ≫ i a) := (hi a).comp hl
    have ha : imageOpens hli ≤ imageOpens (hi a) := by
      rintro _ ⟨r, rfl⟩
      exact ⟨l r, rfl⟩
    have hb : imageOpens hli ≤ imageOpens (hi b) := by
      rintro _ ⟨r, rfl⟩
      exact ⟨l' r, (ConcreteCategory.congr_hom w r).symm⟩
    refine ⟨imageOpens hli, ha, hb, ⟨r, rfl⟩, eq_of_pullback_eq hli le_rfl ?_⟩
    have key : ∀ c (hc : imageOpens hli ≤ imageOpens (hi c)),
        (derivedPullback R (i c)).map ((derivedCutLE hc).app K ≫ β c) =
          (derivedPullback R (i c)).map ((derivedCutMap R (imageOpens hli)).app K) ≫ α c :=
      fun c hc ↦ by rw [Functor.map_comp, hβ, ← Functor.map_comp_assoc, derivedCutLE_comp]
    rw [← NatIso.naturality_1 (derivedPullbackCompIso (R := R) l (i a)),
      ← NatIso.naturality_1 (derivedPullbackCompIso (R := R) l (i a)) ((derivedCutLE hb).app K ≫ _)]
    refine congrArg (fun f ↦ _ ≫ f ≫ _) ?_
    have ea := (derivedPullbackSquareIso (R := R) w).hom.naturality
      ((derivedCutLE hb).app K ≫ β b)
    have ec := (derivedPullbackSquareIso (R := R) w).hom.naturality
      ((derivedCutMap R (imageOpens hli)).app K)
    rw [← cancel_mono ((derivedPullbackSquareIso (R := R) w).hom.app L), ea]
    simp only [Functor.comp_map, key, Functor.map_comp, Category.assoc, e] at ec ⊢
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (derivedPullback R l').map (α b))
      ec).trans (Category.assoc _ _ _)))
  have := isIso_derivedCutMap (R := R) (⨆ a, imageOpens (hi a)) (K := K) fun x hx ↦
    (hx (Opens.mem_iSup.2 (hcov x))).elim
  refine ⟨inv ((derivedCutMap R _).app K) ≫ ψ, fun a ↦ ?_⟩
  have := isIso_pullback_derivedCutMap (hi a) K
  rw [← cancel_epi ((derivedPullback R (i a)).map ((derivedCutMap R (imageOpens (hi a))).app K)),
    ← hβ, ← hψ, ← Functor.map_comp]
  congr 1
  rw [← derivedCutLE_comp (le_iSup (fun a ↦ imageOpens (hi a)) a), Category.assoc,
    IsIso.hom_inv_id_assoc]

end PullbackMorphisms

end FurtherNotions.PerverseDescent

end
