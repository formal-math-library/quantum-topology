/-
Lemmas only: equivalences of sheaves on the strata of two spaces, read on representations.
-/
import Canon.Lemmas.CategoryTheory.NaturalBijection
import Canon.Lemmas.Knot.ConormalSheaf.BoundaryPart
import Canon.Lemmas.MicrolocalSheaf.Strata.Monodromy

/-!
# From sheaves on strata to representations

Let `Z` be closed, for instance a knot. The sheaves on `Z` are representations of `ℤ`, those on the
complement are representations of its fundamental group, and the extensions of the former by the
latter are maps to the invariants of a meridian. So equivalences of such sheaves for two closed sets
that keep the extensions and a stalk are equivalences of representations.

## Main results

* `MicrolocalSheaf.nonempty_stratumStalkIso`: the stalks at two points of a stratum.
* `Knot.ConormalSheaf.exists_extensionEquiv`: extensions are maps of representations.
* `Knot.ConormalSheaf.exists_openRepresentationEquiv`, `exists_representationEquiv`
-/

universe w u

open CategoryTheory Limits DerivedCategory TopCat.Sheaf TopCat.Sheaf.Microlocal MicrolocalSheaf

noncomputable section

namespace TopCat

variable {k : Type u} [Field k] {X : TopCat.{u}} {x y : X}

/-- Transport along a path, as an isomorphism. -/
def Sheaf.Transport.equiv {F : X.Sheaf (ModuleCat.{u} k)} (T : F.Transport)
    (p : Path.Homotopic.Quotient x y) : F.presheaf.stalk x ≃ₗ[k] F.presheaf.stalk y :=
  .ofLinearMap (T.map p) (T.map p.symm) (by rw [← T.map_trans]; simp [T.map_refl])
    (by rw [← T.map_trans]; simp [T.map_refl])

/-- Transport along a path between the stalks of locally constant sheaves. -/
def monodromyForgetIso (p : Path.Homotopic.Quotient x y) :
    monodromyFunctor k x ⋙ forget₂ _ (ModuleCat.{u} k) ≅
      monodromyFunctor k y ⋙ forget₂ _ (ModuleCat.{u} k) :=
  NatIso.ofComponents (fun F ↦ (F.property.transport.equiv p).toModuleIso)
    fun {F G} f ↦ ModuleCat.hom_ext (LinearMap.ext fun a ↦
      F.property.transport.map_stalkMap G.property.transport F.property f.hom p a)

end TopCat

/-- The stalks of the sheaves on a stratum at two of its points are isomorphic. -/
theorem MicrolocalSheaf.nonempty_stratumStalkIso (k : Type u) [Field k] {X : TopCat.{u}} {S : Set X}
    [PathConnectedSpace S] (x y : S) : Nonempty ((stratumSheaves k S).ι ⋙ moduleStalk k x.1 ≅
      (stratumSheaves k S).ι ⋙ moduleStalk k y.1) :=
  ⟨(stratumMonodromyForget k x).symm ≪≫ Functor.isoWhiskerLeft (stratumRestriction k S)
    (TopCat.monodromyForgetIso (X := TopCat.of S) (.mk (PathConnectedSpace.somePath x y))) ≪≫
      stratumMonodromyForget k y⟩

namespace Knot.ConormalSheaf

variable {k : Type} [Field k] {X : TopCat.{0}} {Z Z' : Set X}

/-- The stalk at a common point of the complements is the vector space of the monodromy. -/
theorem nonempty_stratumMonodromyForget [PathConnectedSpace ↥Zᶜ] [PathConnectedSpace ↥Z'ᶜ] {m : X}
    (hm : m ∈ Zᶜ) (hm' : m ∈ Z'ᶜ) (b : ↥Zᶜ) (b' : ↥Z'ᶜ)
    (E : (stratumSheaves k Zᶜ).FullSubcategory ⥤ (stratumSheaves k Z'ᶜ).FullSubcategory)
    (i : E ⋙ (stratumSheaves k Z'ᶜ).ι ⋙ moduleStalk k m ≅
      (stratumSheaves k Zᶜ).ι ⋙ moduleStalk k m) :
    Nonempty (E ⋙ stratumMonodromy k b' ⋙ forget₂ _ (ModuleCat.{0} k) ≅
      stratumMonodromy k b ⋙ forget₂ _ (ModuleCat.{0} k)) := by
  obtain ⟨j⟩ := nonempty_stratumStalkIso k b ⟨m, hm⟩
  obtain ⟨j'⟩ := nonempty_stratumStalkIso k b' ⟨m, hm'⟩
  exact ⟨Functor.isoWhiskerLeft E (stratumMonodromyForget k b' ≪≫ j') ≪≫ i ≪≫ j.symm ≪≫
    (stratumMonodromyForget k b).symm⟩

/-- An equivalence of the sheaves on the complements of two closed strata that keeps the stalk at a
common point is an equivalence of the **representations of the fundamental groups** that keeps the
vector spaces. -/
theorem exists_openRepresentationEquiv [PathConnectedSpace ↥Zᶜ] [PathConnectedSpace ↥Z'ᶜ] {m : X}
    (hm : m ∈ Zᶜ) (hm' : m ∈ Z'ᶜ) (b : ↥Zᶜ) (b' : ↥Z'ᶜ) [(stratumMonodromy k b).IsEquivalence]
    [(stratumMonodromy k b').IsEquivalence]
    (E : (stratumSheaves k Zᶜ).FullSubcategory ≌ (stratumSheaves k Z'ᶜ).FullSubcategory)
    (i : E.functor ⋙ (stratumSheaves k Z'ᶜ).ι ⋙ moduleStalk k m ≅
      (stratumSheaves k Zᶜ).ι ⋙ moduleStalk k m) :
    ∃ E : Rep.{0} k (FundamentalGroup ↥Zᶜ b) ≌ Rep.{0} k (FundamentalGroup ↥Z'ᶜ b'),
      Nonempty (E.functor ⋙ forget₂ _ (ModuleCat.{0} k) ≅ forget₂ _ (ModuleCat.{0} k)) := by
  obtain ⟨ε⟩ := nonempty_stratumMonodromyForget hm hm' b b' E.functor i
  let B := (stratumMonodromy k b).asEquivalence
  exact ⟨B.symm.trans (E.trans (stratumMonodromy k b').asEquivalence),
    ⟨Functor.isoWhiskerLeft B.inverse ε ≪≫
      Functor.isoWhiskerRight B.counitIso (forget₂ _ (ModuleCat.{0} k))⟩⟩

variable [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]

/-- The **extensions** of the sheaves on a closed stratum by those on its complement are the maps
to their boundary parts. -/
theorem exists_extensionEquiv {V N : Type*} [Category* V] [Category* N]
    (M : (stratumSheaves k Z).FullSubcategory ⥤ N) [M.Full] [M.Faithful]
    {M' : (stratumSheaves k Zᶜ).FullSubcategory ⥤ V} {Q : V ⥤ N}
    {hQ : ∀ G : (stratumSheaves k Zᶜ).FullSubcategory,
      stratumSheaves k Z ((boundaryPart k Z).obj G.obj)}
    (θ : ObjectProperty.lift _ ((stratumSheaves k Zᶜ).ι ⋙ boundaryPart k Z) hQ ⋙ M ≅ M' ⋙ Q) :
    ∃ γ : ∀ Y G, ((singleFunctor _ 0).obj Y.obj ⟶ ((singleFunctor _ 0).obj G.obj)⟦(1 : ℤ)⟧) ≃
        (M.obj Y ⟶ Q.obj (M'.obj G)),
      ∀ {Y Y₁ : (stratumSheaves k Z).FullSubcategory} {G G₁ : (stratumSheaves k Zᶜ).FullSubcategory}
        (y : Y₁ ⟶ Y) (g : G ⟶ G₁) f,
        γ Y₁ G₁ ((singleFunctor _ 0).map y.hom ≫ f ≫ ((singleFunctor _ 0).map g.hom)⟦(1 : ℤ)⟧' ) =
          M.map y ≫ γ Y G f ≫ Q.map (M'.map g) := by
  let adj := pullbackPushforwardAdjunction (ModuleCat.{0} k) (subspaceInclusion Zᶜ)
  have hr : Set.range (subspaceInclusion Zᶜ) = Zᶜ := Subtype.range_coe
  have hY (Y : (stratumSheaves k Z).FullSubcategory) :
      IsSupportedIn (Set.range (subspaceInclusion Zᶜ))ᶜ Y.obj := by
    rw [hr, compl_compl]
    exact Y.property.1
  have hG (G : (stratumSheaves k Zᶜ).FullSubcategory) : Mono (adj.unit.app G.obj) :=
    IsSupportedIn.mono_unit (by rw [hr]; exact G.property.1)
  let D := ObjectProperty.lift _ ((stratumSheaves k Zᶜ).ι ⋙ boundaryPart k Z) hQ
  let e (Y G) : (Y ⟶ D.obj G) ≃ (M.obj Y ⟶ Q.obj (M'.obj G)) :=
    (Functor.FullyFaithful.ofFullyFaithful M).homEquiv.trans (θ.app G).homToEquiv
  let δ (Y G) : (Y ⟶ D.obj G) ≃ ((singleFunctor _ 0).obj Y.obj ⟶
      ((singleFunctor _ 0).obj G.obj)⟦(1 : ℤ)⟧) :=
    (ObjectProperty.fullyFaithfulι _).homEquiv.trans
      (.ofBijective _ ((hY Y).comp_unitδ_bijective G.obj))
  let γ (Y G) := (δ Y G).symm.trans (e Y G)
  have hγ {Y G} (f : Y ⟶ D.obj G) : γ Y G (δ Y G f) = M.map f ≫ θ.hom.app G :=
    congrArg (e Y G) ((δ Y G).symm_apply_apply f)
  refine ⟨γ, fun {Y Y₁ G G₁} y g f ↦ ?_⟩
  obtain ⟨f, rfl⟩ := (δ Y G).surjective f
  have h : ((singleFunctor _ 0).map y.hom ≫ δ Y G f ≫
      ((singleFunctor _ 0).map g.hom)⟦(1 : ℤ)⟧' ) = δ Y₁ G₁ (y ≫ f ≫ D.map g) := by
    change _ ≫ ((singleFunctor _ 0).map f.hom ≫ adj.unitδ G.obj) ≫ _ =
      (singleFunctor _ 0).map (y.hom ≫ f.hom ≫ adj.unitCokernel.map g.hom) ≫ adj.unitδ G₁.obj
    rw [Category.assoc, adj.unitδ_naturality, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc]
  rw [h, hγ, hγ, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  exact congrArg (fun t ↦ M.map y ≫ M.map f ≫ t) (θ.hom.naturality g)

/-- **Equivalences of sheaves are equivalences of representations.** Let equivalences between the
sheaves on two closed strata, and between those on the complements, keep the extensions and the
stalk at a common point. Then there are equivalences between the representations of `ℤ`, and
between those of the fundamental groups of the complements, that keep the vector spaces of the
latter and the maps to the invariants of a meridian. -/
theorem exists_representationEquiv [PathConnectedSpace ↥Zᶜ] [PathConnectedSpace ↥Z'ᶜ] {m : X}
    (hm : m ∈ Zᶜ) (hm' : m ∈ Z'ᶜ) {b : ↥Zᶜ} {b' : ↥Z'ᶜ} {μ l : FundamentalGroup ↥Zᶜ b}
    {μ' l' : FundamentalGroup ↥Z'ᶜ b'} {h : Commute μ l} {h' : Commute μ' l'}
    [(stratumMonodromy k b).IsEquivalence] [(stratumMonodromy k b').IsEquivalence]
    (M : (stratumSheaves k Z).FullSubcategory ≌ Rep.{0} k (Multiplicative ℤ))
    {hQ : ∀ G : (stratumSheaves k Zᶜ).FullSubcategory,
      stratumSheaves k Z ((boundaryPart k Z).obj G.obj)}
    (θ : ObjectProperty.lift _ ((stratumSheaves k Zᶜ).ι ⋙ boundaryPart k Z) hQ ⋙ M.functor ≅
      stratumMonodromy k b ⋙ fixedPart k h)
    (M' : (stratumSheaves k Z').FullSubcategory ≌ Rep.{0} k (Multiplicative ℤ))
    {hQ' : ∀ G : (stratumSheaves k Z'ᶜ).FullSubcategory,
      stratumSheaves k Z' ((boundaryPart k Z').obj G.obj)}
    (θ' : ObjectProperty.lift _ ((stratumSheaves k Z'ᶜ).ι ⋙ boundaryPart k Z') hQ' ⋙ M'.functor ≅
      stratumMonodromy k b' ⋙ fixedPart k h')
    {E : (stratumSheaves k Zᶜ).FullSubcategory ≌ (stratumSheaves k Z'ᶜ).FullSubcategory}
    {F : (stratumSheaves k Z).FullSubcategory ≌ (stratumSheaves k Z').FullSubcategory}
    {α : ∀ (Y : (stratumSheaves k Z).FullSubcategory) (G : (stratumSheaves k Zᶜ).FullSubcategory),
      ((singleFunctor _ 0).obj Y.obj ⟶ ((singleFunctor _ 0).obj G.obj)⟦(1 : ℤ)⟧) ≃
        ((singleFunctor _ 0).obj (F.functor.obj Y).obj ⟶
          ((singleFunctor _ 0).obj (E.functor.obj G).obj)⟦(1 : ℤ)⟧)}
    (i : E.functor ⋙ (stratumSheaves k Z'ᶜ).ι ⋙ moduleStalk k m ≅
      (stratumSheaves k Zᶜ).ι ⋙ moduleStalk k m)
    (hα : ∀ {Y₁ Y₂ : (stratumSheaves k Z).FullSubcategory} (g : Y₁ ⟶ Y₂) (G f),
      α Y₁ G ((singleFunctor _ 0).map g.hom ≫ f) =
        (singleFunctor _ 0).map (F.functor.map g).hom ≫ α Y₂ G f)
    (hα' : ∀ (Y) {G₁ G₂ : (stratumSheaves k Zᶜ).FullSubcategory} (g : G₁ ⟶ G₂) (f),
      α Y G₂ (f ≫ ((singleFunctor _ 0).map g.hom)⟦(1 : ℤ)⟧' ) =
        α Y G₁ f ≫ ((singleFunctor _ 0).map (E.functor.map g).hom)⟦(1 : ℤ)⟧' ) :
    ∃ (E : Rep.{0} k (FundamentalGroup ↥Zᶜ b) ≌ Rep.{0} k (FundamentalGroup ↥Z'ᶜ b'))
      (_ : E.functor ⋙ forget₂ _ (ModuleCat.{0} k) ≅ forget₂ _ (ModuleCat.{0} k))
      (F : Rep.{0} k (Multiplicative ℤ) ≌ Rep.{0} k (Multiplicative ℤ))
      (α : ∀ N V, (N ⟶ (fixedPart k h).obj V) ≃
        (F.functor.obj N ⟶ (fixedPart k h').obj (E.functor.obj V))),
      (∀ {N N'} (f : N' ⟶ N) {V} (g : N ⟶ (fixedPart k h).obj V),
        α N' V (f ≫ g) = F.functor.map f ≫ α N V g) ∧
      ∀ {N V V'} (g : N ⟶ (fixedPart k h).obj V) (f : V ⟶ V'),
        α N V' (g ≫ (fixedPart k h).map f) = α N V g ≫ (fixedPart k h').map (E.functor.map f) := by
  let B := (stratumMonodromy k b).asEquivalence
  let B' := (stratumMonodromy k b').asEquivalence
  obtain ⟨γ, hγ⟩ := exists_extensionEquiv M.functor θ
  obtain ⟨γ', hγ'⟩ := exists_extensionEquiv M'.functor θ'
  obtain ⟨β, hβ₁, hβ₂⟩ := exists_natural_equiv
    (a := (stratumSheaves k Z).ι ⋙ singleFunctor _ 0)
    (b := (stratumSheaves k Zᶜ).ι ⋙ singleFunctor _ 0 ⋙ shiftFunctor _ (1 : ℤ))
    (a' := (stratumSheaves k Z').ι ⋙ singleFunctor _ 0)
    (b' := (stratumSheaves k Z'ᶜ).ι ⋙ singleFunctor _ 0 ⋙ shiftFunctor _ (1 : ℤ))
    M B (A' := M'.functor) (B' := B'.functor) (e := F.functor) (f := E.functor) (β := α)
    (fun y g f ↦ (hα y _ _).trans (congrArg _ (hα' _ g f))) hγ hγ'
  obtain ⟨ε⟩ := nonempty_stratumMonodromyForget hm hm' b b' E.functor i
  exact ⟨B.symm.trans (E.trans B'), Functor.isoWhiskerLeft B.inverse ε ≪≫
    Functor.isoWhiskerRight B.counitIso (forget₂ _ (ModuleCat.{0} k)),
    M.symm.trans (F.trans M'), β, hβ₁, hβ₂⟩

end Knot.ConormalSheaf
