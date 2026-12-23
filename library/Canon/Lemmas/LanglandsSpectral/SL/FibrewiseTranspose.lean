import Canon.Lemmas.InfinityCat.AdjunctionOverFibreClasses
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.RelativeAdjoint.AdjunctionExtension
import Canon.Lemmas.InfinityCat.RelativeAdjoint.RightAdjunctionOver

/-!
# Invertible transposes detected on fibres

An arrow `m : F x ⟶ c` has an invertible transpose along an adjunction exactly when composition
with it identifies the maps into `x` with those into `c` out of the images under `F`, which does
not depend on the adjunction.  For a map of coCartesian fibrations with right adjoints on the
fibres this is seen on the fibre, for every right adjoint of the map on the total categories.

## Main results

* `LanglandsSpectral.isIso_homEquiv_iff`: the criterion for categories.
* `LanglandsSpectral.isIso_transpose_of_fibre`: detection on a fibre.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

open InfinityCat

/-- **An arrow has an invertible transpose exactly when it is couniversal.** -/
theorem isIso_homEquiv_iff {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C}
    (a : F ⊣ G) {x : C} {c : D} (m : F.obj x ⟶ c) :
    IsIso (a.homEquiv x c m) ↔ ∀ Z, Function.Bijective fun φ : Z ⟶ x => F.map φ ≫ m := by
  rw [isIso_iff_yoneda_map_bijective]
  refine forall_congr' fun Z => ?_
  have h : (fun φ : Z ⟶ x => F.map φ ≫ m) =
      (a.homEquiv Z c).symm ∘ fun φ => φ ≫ a.homEquiv x c m := funext fun φ =>
    ((Equiv.symm_apply_apply _ _).symm.trans
      (congrArg (a.homEquiv Z c).symm (a.homEquiv_naturality_left φ m)))
  rw [h, Equiv.comp_bijective]

variable {M N : SSet.QCat.{u}}

/-- Components of a transposed transformation are the transposes of its components. -/
theorem isIso_component_of_transpose {F : M ⟶ N} {G : N ⟶ M} (adj : InfinityCat.Adjunction F G)
    {K : SSet.{u}} {σ : K ⟶ M.obj} {f : K ⟶ N.obj} {a : K ⊗ Δ[1] ⟶ N.obj}
    (a₀ : ι₀ ≫ a = σ ≫ F.hom) (a₁ : ι₁ ≫ a = f) {τ : K ⊗ Δ[1] ⟶ M.obj} (τ₀ : ι₀ ≫ τ = σ)
    (τ₁ : ι₁ ≫ τ = f ≫ G.hom)
    (hτ : MapEdge.cls (σ ▷ Δ[1] ≫ adj.unit) (adj.ι₀_whisker_unit σ) (adj.ι₁_whisker_unit σ) ≫
      MapEdge.cls (f := (σ ≫ F.hom) ≫ G.hom) (g := f ≫ G.hom) (a ≫ G.hom)
        (by rw [← Category.assoc, a₀]) (by rw [← Category.assoc, a₁]) =
      MapEdge.cls τ τ₀ τ₁) (v : K _⦋0⦌)
    (h : IsIso (adj.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk (σ.app _ v))
      (HomotopyCategory.mk (f.app _ v))
      (HomotopyCategory.homMk (MapEdge.component a a₀ a₁ v).toTruncated))) :
    IsIso (HomotopyCategory.homMk (MapEdge.component τ τ₀ τ₁ v).toTruncated) := by
  have := M.property
  refine (congrArg (fun t => IsIso t) ?_).mp h
  refine (CategoryTheory.Adjunction.homEquiv_unit _ _ _ _).trans
    (Eq.trans ?_ (homMk_component_of_cls_comp hτ v))
  refine congrArg₂ (· ≫ ·) ?_ ?_
  · exact congrArg (fun d => HomotopyCategory.homMk d)
      (Truncated.Edge.ext (HoCat.component_whiskerRight adj.unit σ v).symm)
  · exact congrArg (fun d => HomotopyCategory.homMk d)
      (Truncated.Edge.ext (HoCat.component_comp_map a G.hom v).symm)

variable {S : SSet.{u}} [Quasicategory S]

/-- **Invertible transposes are detected on the fibres.** -/
theorem isIso_transpose_of_fibre (F : M ⟶ N) {p : M.obj ⟶ S} {q : N.obj ⟶ S}
    (hFq : F.hom ≫ q = p) (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    (hF : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (F.hom.app _ e))
    (hfib : ∀ s, ∃ (_ : Quasicategory (fibre p s : SSet.{u}))
      (_ : Quasicategory (fibre q s : SSet.{u}))
      (G : (⟨(fibre q s : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨(fibre p s : SSet.{u}), inferInstance⟩),
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap F.hom hFq s)) G))
    {G : N ⟶ M} (adj : InfinityCat.Adjunction F G) {s : S _⦋0⦌}
    {x : (fibre p s : SSet.{u}) _⦋0⦌} {c : (fibre q s : SSet.{u}) _⦋0⦌}
    (e : Edge ((fibreMap F.hom hFq s).app _ x) c)
    (f : Edge (F.hom.app _ x.1) c.1) (hf : f.edge = e.edge.1)
    (h : ∀ Z : ((truncation 2).obj (fibre p s : SSet.{u})).HomotopyCategory,
      Function.Bijective fun φ : Z ⟶ HomotopyCategory.mk x =>
        (Truncated.mapHomotopyCategory ((truncation 2).map (fibreMap F.hom hFq s))).map φ ≫
          HomotopyCategory.homMk e.toTruncated) :
    IsIso (adj.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk x.1)
      (HomotopyCategory.mk c.1) (HomotopyCategory.homMk f.toTruncated)) := by
  subst hFq
  have := hp.1
  have := hq.1
  obtain ⟨G', adj', hadj⟩ := exists_adjunction_isOver_of_fibres (r := q) (ρ := 𝟙 S) F
    (Category.comp_id q) rfl (isIsofibration_of_isCoCartesianFibration hp) hp hq hF fun s => by
      obtain ⟨h₁, h₂, G₀, ⟨a⟩⟩ := hfib s
      exact ⟨h₁, h₂, G₀, a, fun y => by
        refine isInvertibleEdge_of_edge_eq (f := Edge.id _) ?_ (isInvertibleEdge_id s)
        refine Eq.trans ?_
          (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp q s) _) _).symm
        exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => S.map θ.op s) (Subsingleton.elim _ _)⟩
  obtain ⟨a, ha, -⟩ := hadj.exists_fibreAdjunction_unit s
  refine (isIso_homEquiv_iff adj.homotopyCategoryAdjunction _).2
    ((isIso_homEquiv_iff adj'.homotopyCategoryAdjunction _).1 ?_)
  have key := InfinityCat.Adjunction.isIso_unit_comp_of_fibre hadj a ha e (Edge.id c) f
    (Edge.id c.1) hf rfl ?_
  · refine (congrArg (fun t => IsIso t) ?_).mp key
    refine Eq.trans ?_ (CategoryTheory.Adjunction.homEquiv_unit _ _ _ _).symm
    refine congrArg (_ ≫ ·) ?_
    rw [show (Edge.id c.1).map G'.hom = Edge.id (G'.hom.app _ c.1) from Edge.ext
      (congrArg (fun t => t) (NatTrans.naturality_apply G'.hom _ _))]
    exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)
  · refine (congrArg (fun t => IsIso (a.homotopyCategoryAdjunction.homEquiv _ _ t)) ?_).mpr
      ((isIso_homEquiv_iff a.homotopyCategoryAdjunction _).2 h)
    exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)

/-- An edge read between equal ends has the class of the edge. -/
theorem homMk_eqToHom_comp {B : SSet.{u}} {a a' b : B _⦋0⦌} (h : a' = a) (e : Edge a b)
    (e' : Edge a' b) (he : e'.edge = e.edge)
    (H : HomotopyCategory.mk (V := (truncation 2).obj B) a' = HomotopyCategory.mk a) :
    eqToHom H ≫ HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated := by
  subst h
  rw [Edge.ext he, eqToHom_refl]
  exact Category.id_comp _

/-- Bijectivity of composition after a functor passes through isomorphisms of the categories. -/
theorem bijective_map_comp_of_conj {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D]
    [Category* D'] {F : C ⥤ D} {F' : C' ⥤ D'} {U : C ⥤ C'} {V : D ⥤ D'} [U.IsEquivalence]
    [V.IsEquivalence] (e : F ⋙ V ≅ U ⋙ F') {x : C} {c : D} (m : F.obj x ⟶ c)
    (h : ∀ Z, Function.Bijective fun φ : Z ⟶ x => F.map φ ≫ m) (Z : C') :
    Function.Bijective fun φ : Z ⟶ U.obj x => F'.map φ ≫ e.inv.app x ≫ V.map m := by
  let u := U.objObjPreimageIso Z
  have h₁ : Function.Bijective fun ψ : U.objPreimage Z ⟶ x =>
      F'.map (u.inv ≫ U.map ψ) ≫ e.inv.app x ≫ V.map m := by
    have : (fun ψ : U.objPreimage Z ⟶ x => F'.map (u.inv ≫ U.map ψ) ≫ e.inv.app x ≫ V.map m) =
        (fun t => F'.map u.inv ≫ e.inv.app _ ≫ V.map t) ∘ fun ψ => F.map ψ ≫ m :=
      funext fun ψ => by
        have hn := e.inv.naturality ψ
        dsimp at hn
        simp [reassoc_of% hn]
    rw [this]
    refine Function.Bijective.comp ?_ (h _)
    refine ⟨fun t t' ht => V.map_injective ?_, fun t => ?_⟩
    · exact (cancel_epi (e.inv.app _)).1 ((cancel_epi (F'.map u.inv)).1 ht)
    · obtain ⟨ψ, hψ⟩ := V.map_surjective (e.hom.app _ ≫ F'.map u.hom ≫ t)
      exact ⟨ψ, by simp [hψ, ← Functor.map_comp_assoc]⟩
  refine (Function.Bijective.of_comp_iff
    (g := fun ψ : U.objPreimage Z ⟶ x => u.inv ≫ U.map ψ) _ ?_).1 h₁
  refine ⟨fun a b hab => U.map_injective ((cancel_epi _).1 hab), fun t => ?_⟩
  obtain ⟨ψ, hψ⟩ := U.map_surjective (u.hom ≫ t)
  exact ⟨ψ, by simp [hψ]⟩

/-- The functor on homotopy categories of an isomorphism is an equivalence. -/
theorem isEquivalence_mapHomotopyCategory {A B : SSet.{u}} (i : A ≅ B) :
    (Truncated.mapHomotopyCategory ((truncation 2).map i.hom)).IsEquivalence :=
  (Cat.equivOfIso ((truncation 2 ⋙ Truncated.hoFunctor₂).mapIso i)).isEquivalence_functor

/-- **Invertible transposes are detected on models of the fibres.** -/
theorem isIso_transpose_of_fibre_iso (F : M ⟶ N) {p : M.obj ⟶ S} {q : N.obj ⟶ S}
    (hFq : F.hom ≫ q = p) (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    (hF : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (F.hom.app _ e))
    (hfib : ∀ s, ∃ (_ : Quasicategory (fibre p s : SSet.{u}))
      (_ : Quasicategory (fibre q s : SSet.{u}))
      (G : (⟨(fibre q s : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨(fibre p s : SSet.{u}), inferInstance⟩),
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap F.hom hFq s)) G))
    {G : N ⟶ M} (adj : InfinityCat.Adjunction F G) {s : S _⦋0⦌} {A A' : SSet.{u}}
    (i : A ≅ (fibre p s : SSet.{u})) (i' : A' ≅ (fibre q s : SSet.{u})) (φ : A ⟶ A')
    (hφ : φ ≫ i'.hom = i.hom ≫ fibreMap F.hom hFq s) {x : A _⦋0⦌} {c : A' _⦋0⦌}
    (m : Edge (φ.app _ x) c)
    (h : ∀ Z : ((truncation 2).obj A).HomotopyCategory,
      Function.Bijective fun ψ : Z ⟶ HomotopyCategory.mk x =>
        (Truncated.mapHomotopyCategory ((truncation 2).map φ)).map ψ ≫
          HomotopyCategory.homMk m.toTruncated)
    {x' : M.obj _⦋0⦌} (hx' : (i.hom.app _ x).1 = x') {c' : N.obj _⦋0⦌}
    (f : Edge (F.hom.app _ x') c') (hf : f.edge = (i'.hom.app _ m.edge).1) :
    IsIso (adj.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk x')
      (HomotopyCategory.mk c') (HomotopyCategory.homMk f.toTruncated)) := by
  subst hx'
  obtain rfl : c' = (i'.hom.app _ c).1 :=
    f.tgt_eq.symm.trans ((congrArg _ hf).trans (congrArg Subtype.val (m.map i'.hom).tgt_eq))
  have hx : (fibreMap F.hom hFq s).app _ (i.hom.app _ x) = i'.hom.app _ (φ.app _ x) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hφ _) x).symm
  let e : Edge ((fibreMap F.hom hFq s).app _ (i.hom.app _ x)) (i'.hom.app _ c) :=
    Edge.mk (i'.hom.app _ m.edge) ((m.map i'.hom).src_eq.trans hx.symm) (m.map i'.hom).tgt_eq
  refine isIso_transpose_of_fibre F hFq hp hq hF hfib adj e f hf ?_
  have := isEquivalence_mapHomotopyCategory i
  have := isEquivalence_mapHomotopyCategory i'
  have hE : Truncated.mapHomotopyCategory ((truncation 2).map φ) ⋙
      Truncated.mapHomotopyCategory ((truncation 2).map i'.hom) =
      Truncated.mapHomotopyCategory ((truncation 2).map i.hom) ⋙
        Truncated.mapHomotopyCategory ((truncation 2).map (fibreMap F.hom hFq s)) :=
    (((congrArg Cat.Hom.toFunctor ((truncation 2 ⋙ Truncated.hoFunctor₂).map_comp _ _))
      |>.symm).trans ((congrArg (fun g : A ⟶ _ =>
        ((truncation 2 ⋙ Truncated.hoFunctor₂).map g).toFunctor) hφ).trans
          (congrArg Cat.Hom.toFunctor ((truncation 2 ⋙ Truncated.hoFunctor₂).map_comp _ _))))
  have key := bijective_map_comp_of_conj (eqToIso hE) _ h
  refine fun Z => (congrArg Function.Bijective (funext fun ψ => congrArg (_ ≫ ·) ?_)).mp (key Z)
  exact (congrArg (· ≫ _) (eqToHom_app hE.symm _)).trans
    (homMk_eqToHom_comp hx (m.map i'.hom) e rfl _)

/-- **Invertible transposes of components, detected on models of the fibres.** -/
theorem isIso_transpose_component_of_fibre_iso (F : M ⟶ N) {p : M.obj ⟶ S} {q : N.obj ⟶ S}
    (hFq : F.hom ≫ q = p) (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    (hF : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (F.hom.app _ e))
    (hfib : ∀ s, ∃ (_ : Quasicategory (fibre p s : SSet.{u}))
      (_ : Quasicategory (fibre q s : SSet.{u}))
      (G : (⟨(fibre q s : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨(fibre p s : SSet.{u}), inferInstance⟩),
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap F.hom hFq s)) G))
    {G : N ⟶ M} (adj : InfinityCat.Adjunction F G) {s : S _⦋0⦌} {A A' : SSet.{u}}
    (i : A ≅ (fibre p s : SSet.{u})) (i' : A' ≅ (fibre q s : SSet.{u})) (φ : A ⟶ A')
    (hφ : φ ≫ i'.hom = i.hom ≫ fibreMap F.hom hFq s) {x : A _⦋0⦌} {c : A' _⦋0⦌}
    (m : Edge (φ.app _ x) c)
    (h : ∀ Z : ((truncation 2).obj A).HomotopyCategory,
      Function.Bijective fun ψ : Z ⟶ HomotopyCategory.mk x =>
        (Truncated.mapHomotopyCategory ((truncation 2).map φ)).map ψ ≫
          HomotopyCategory.homMk m.toTruncated)
    {K : SSet.{u}} {σ : K ⟶ M.obj} {g : K ⟶ N.obj} {a : K ⊗ Δ[1] ⟶ N.obj}
    (a₀ : ι₀ ≫ a = σ ≫ F.hom) (a₁ : ι₁ ≫ a = g) (v : K _⦋0⦌)
    (hσ : (i.hom.app _ x).1 = σ.app _ v)
    (ha : SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ a) = (i'.hom.app _ m.edge).1) :
    IsIso (adj.homotopyCategoryAdjunction.homEquiv (HomotopyCategory.mk (σ.app _ v))
      (HomotopyCategory.mk (g.app _ v))
      (HomotopyCategory.homMk (MapEdge.component a a₀ a₁ v).toTruncated)) :=
  isIso_transpose_of_fibre_iso F hFq hp hq hF hfib adj i i' φ hφ m h hσ
    (MapEdge.component a a₀ a₁ v) ha

end LanglandsSpectral

end
