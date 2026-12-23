import Canon.Lemmas.DefectTQFT.Orbifold.DecorationUnique
import Canon.Lemmas.FurtherTheory.DefectMap.Datum
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Orbifold theories along injective morphisms of defect data

Let `h` be a morphism of defect data that is injective on labels, and let a theory `Z` on its source
agree with a theory `Z'` on its target, for instance by a monoidal isomorphism of `Z` with the
pullback of `Z'`.  The orbifold data of `Z` are those of `Z'` whose labels come from the source
(`Comparison.exists_datum` and `Comparison.exists_datum_of_labels`), and they have the same orbifold
theories.

* `FurtherTheory.DefectMap.Comparison.ofIso`: isomorphic theories agree.
* `FurtherTheory.DefectMap.exists_decoration_eq`: decorations come from the source.
* `FurtherTheory.DefectMap.Comparison.isOrbifoldTheory_iff`: the same orbifold theories.
* `FurtherTheory.DefectMap.exists_datum_of_iso`, `isOrbifoldTheory_iff_of_iso`:
  the case of two isomorphic theories on the same data.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex
open Functor.LaxMonoidal

noncomputable section

universe u w

namespace FurtherTheory

/-- An injective change of labels is injective on complexes. -/
theorem mapLabel_injective {n c : ℕ} {L L' : Fin (n + 1) → Type u} {f : ∀ i, L i → L' i}
    (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective fun K : StratifiedComplex L c => K.mapLabel f := fun _ _ e =>
  StratifiedComplex.ext
    (funext fun s => Option.map_injective (sigmaMap_injective hf)
      (congrFun (congrArg (fun P : StratifiedComplex L' c => P.label) e) s))
    (congrArg (fun P : StratifiedComplex L' c => P.orient) e)

namespace DefectMap

variable {m : ℕ} {D D' : DefectData.{u} (m + 1)} {k : Type w} [Field k] (h : DefectMap D D')

/-- The decoration by the images of the labels. -/
def decoration {L : OrbifoldLabels D} (Δ : L.Decoration) : (h.labels L).Decoration where
  obj τ := h.obj (Δ.obj τ)
  obj_complex τ := (congrArg _ (Δ.obj_complex τ)).trans (h.dualComplex_labels _ _ _ _).symm
  bordism t := h.bordism (Δ.bordism t)
  bordism_complex t := (congrArg _ (Δ.bordism_complex t)).trans (h.dualComplex_labels _ _ _ _).symm
  bordism_inMap t := Δ.bordism_inMap t
  bordism_outMap t := Δ.bordism_outMap t

variable {h}

/-- An injective morphism is injective on objects. -/
theorem obj_injective (hf : ∀ i, Function.Injective (h.label i)) : Function.Injective h.obj := by
  rintro ⟨K, hK⟩ ⟨K', hK'⟩ e
  obtain rfl : K = K' := mapLabel_injective hf (congrArg DefectObj.complex e)
  rfl

/-- Every decoration by the images of labels of an injective morphism comes from one by the
labels. -/
theorem exists_decoration_eq (hf : ∀ i, Function.Injective (h.label i)) {L : OrbifoldLabels D}
    (Δ' : (h.labels L).Decoration) : ∃ Δ : L.Decoration, h.decoration Δ = Δ' := by
  have ho : ∀ {X : BordismB.ClosedOrientedManifold m} (τ : OrderedTriangulation X),
      ∃ E : DefectObj D, E.complex = L.dualObjectComplex τ ∧ h.obj E = Δ'.obj τ := fun τ =>
    h.exists_obj_eq hf ((Δ'.obj_complex τ).trans (h.dualComplex_labels _ _ _ _))
  have hb : ∀ {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
      {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
      (t : BordismTriangulation W τ₁ τ₂),
      ∃ V : DefectBordism (ho τ₁).choose (ho τ₂).choose, V.complex = L.dualBordismComplex t ∧
        V.inMap = OrbifoldLabels.endBarycentre t.inVertex ∧
        V.outMap = OrbifoldLabels.endBarycentre t.outVertex := by
    intro X Y W τ₁ τ₂ t
    have key : ∀ {E F : DefectObj D} {E' F' : DefectObj D'} (V' : DefectBordism E' F'),
        h.obj E = E' → h.obj F = F' → V'.complex = (L.dualBordismComplex t).mapLabel h.label →
        ∃ V : DefectBordism E F, V.complex = L.dualBordismComplex t ∧ V.inMap = V'.inMap ∧
          V.outMap = V'.outMap := by
      rintro E F _ _ V' rfl rfl hV'
      obtain ⟨V, hV, rfl⟩ := h.exists_bordism_eq hf hV'
      exact ⟨V, hV, rfl, rfl⟩
    obtain ⟨V, hV, hi, ho'⟩ := key (Δ'.bordism t) (ho τ₁).choose_spec.2 (ho τ₂).choose_spec.2
      ((Δ'.bordism_complex t).trans (h.dualComplex_labels _ _ _ _))
    exact ⟨V, hV, hi.trans (Δ'.bordism_inMap t), ho'.trans (Δ'.bordism_outMap t)⟩
  exact ⟨⟨fun τ => (ho τ).choose, fun τ => (ho τ).choose_spec.1, fun t => (hb t).choose,
    fun t => (hb t).choose_spec.1, fun t => (hb t).choose_spec.2.1,
    fun t => (hb t).choose_spec.2.2⟩, Subsingleton.elim _ _⟩

namespace Comparison

variable {Z : DefectObj D ⥤ ModuleCat.{w} k} [Z.Braided]
  {Z' : DefectObj D' ⥤ ModuleCat.{w} k} [Z'.Braided]

variable (h) in
/-- A theory with a monoidal isomorphism to the pullback of `Z'` agrees with `Z'` on the duals for
all labels. -/
def ofIso (L : OrbifoldLabels D) (e : Z ≅ h.functor ⋙ Z') [NatTrans.IsMonoidal e.hom] :
    Comparison h L Z Z' where
  iso X := e.app X
  map_dual W _ _ _ _ := e.hom.naturality W.toHom
  map_rename f hf hY := e.hom.naturality (DefectObj.renameHom f hf hY)
  unit := (NatTrans.IsMonoidal.unit (τ := e.hom)).trans (Functor.LaxMonoidal.comp_ε _ _)
  tensor X Y := (NatTrans.IsMonoidal.tensor (τ := e.hom) X Y).trans
    (congrArg (_ ≫ ·) (Functor.LaxMonoidal.comp_μ _ _ _ _))

/-- An orbifold theory of a datum of `Z'` whose labels are the images, under an injective morphism,
of those of a datum of `Z` is one of the latter. -/
theorem isOrbifoldTheory_of_labels (hf : ∀ i, Function.Injective (h.label i)) (A : OrbifoldDatum Z)
    (e : Comparison h A.toOrbifoldLabels Z Z') {A' : OrbifoldDatum Z'}
    (hA' : A'.toOrbifoldLabels = h.labels A.toOrbifoldLabels)
    {T : BordismB.TQFT m (ModuleCat.{w} k)} (hT : IsOrbifoldTheory A' T) :
    IsOrbifoldTheory A T := by
  obtain ⟨A', hm, hmove⟩ := A'
  obtain rfl : A' = h.labels A.toOrbifoldLabels := hA'
  obtain ⟨Δ', ι', h'⟩ := hT
  obtain ⟨Δ, rfl⟩ := exists_decoration_eq hf Δ'
  obtain ⟨ι, h1, h2, h3, h4, h5⟩ : ∃ ι : ∀ {X : BordismB.ClosedOrientedManifold m}
      (τ : OrderedTriangulation X), T.obj X ⟶ Z'.obj (h.functor.obj (Δ.obj τ)),
      (∀ {X : BordismB.ClosedOrientedManifold m} {τ : OrderedTriangulation X} (W : BordismB X X)
        (t : BordismTriangulation W τ τ), BordismB.Hom.mk W = 𝟙 X →
        Function.Injective (ι τ).hom ∧ LinearMap.range (ι τ).hom =
          LinearMap.range (Z'.map (h.functor.map (Δ.bordism t).toHom)).hom) ∧
      (∀ {X : BordismB.ClosedOrientedManifold m} {τ τ' : OrderedTriangulation X}
        (W : BordismB X X) (t : BordismTriangulation W τ τ'), BordismB.Hom.mk W = 𝟙 X →
        ι τ ≫ Z'.map (h.functor.map (Δ.bordism t).toHom) = ι τ') ∧
      (∀ {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
        {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
        (t : BordismTriangulation W τ₁ τ₂), T.map (BordismB.Hom.mk W) ≫ ι τ₂ =
          ι τ₁ ≫ Z'.map (h.functor.map (Δ.bordism t).toHom)) ∧
      (∀ τ : OrderedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold m)),
        ∃ h₀ : 𝟙_ (DefectObj D) = Δ.obj τ, ε T.toFunctor ≫ ι τ =
          ε Z' ≫ Z'.map (eqToHom (congrArg h.functor.obj h₀))) ∧
      ∀ {X Y : BordismB.ClosedOrientedManifold m} {τ₁ : OrderedTriangulation X}
        {τ₂ : OrderedTriangulation Y} {τ : OrderedTriangulation (X ⊗ Y)}
        (f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices)
        (f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices),
        τ.IsSum τ₁ τ₂ f₁ f₂ →
        ∃ (hi : Set.InjOn (sumBarycentre f₁ f₂) (Δ.obj τ₁ ⊗ Δ.obj τ₂).complex.vertices)
          (hN : (Δ.obj τ).complex = (Δ.obj τ₁ ⊗ Δ.obj τ₂).complex.map (sumBarycentre f₁ f₂)),
          μ T.toFunctor X Y ≫ ι τ = (ι τ₁ ⊗ₘ ι τ₂) ≫ μ Z' _ _ ≫ Z'.map (μ h.functor _ _) ≫
            Z'.map (h.functor.map (DefectObj.renameHom (sumBarycentre f₁ f₂) hi hN)) := by
    refine ⟨ι', h'.1, h'.2.1, h'.2.2.1, fun τ => ?_, fun {X Y τ₁ τ₂ τ} f₁ f₂ hτ => ?_⟩
    · obtain ⟨hτ, hε⟩ := h'.2.2.2.1 τ
      exact ⟨obj_injective hf hτ, hε⟩
    · obtain ⟨hi', hN', hμ⟩ := h'.2.2.2.2 f₁ f₂ hτ
      have hc := h.complex_tensor (Δ.obj τ₁) (Δ.obj τ₂)
      have hi : Set.InjOn (sumBarycentre f₁ f₂) (Δ.obj τ₁ ⊗ Δ.obj τ₂).complex.vertices :=
        vertices_mapLabel h.label (Δ.obj τ₁ ⊗ Δ.obj τ₂).complex ▸
          (congrArg StratifiedComplex.vertices hc).symm ▸ hi'
      have hN : (Δ.obj τ).complex =
          (Δ.obj τ₁ ⊗ Δ.obj τ₂).complex.map (sumBarycentre f₁ f₂) :=
        mapLabel_injective hf ((hN'.trans (congrArg (·.map (sumBarycentre f₁ f₂)) hc.symm)).trans
          (map_mapLabel h.label _ _))
      have hr : μ h.functor (Δ.obj τ₁) (Δ.obj τ₂) ≫
          h.functor.map (DefectObj.renameHom (sumBarycentre f₁ f₂) hi hN) =
            DefectObj.renameHom (sumBarycentre f₁ f₂) hi' hN' := by
        rw [map_renameHom]
        exact DefectObj.renameHom_comp _ _ _ _
      exact ⟨hi, hN, hμ.trans (congrArg (fun g => (ι' τ₁ ⊗ₘ ι' τ₂) ≫ μ Z' _ _ ≫ g)
        ((congrArg Z'.map hr.symm).trans (Z'.map_comp _ _)))⟩
  have hnat : ∀ {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
      {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
      (t : BordismTriangulation W τ₁ τ₂), (e.iso _).inv ≫ Z.map (Δ.bordism t).toHom =
        Z'.map (h.functor.map (Δ.bordism t).toHom) ≫ (e.iso _).inv := fun t => by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact e.map_dual _ _ _ (Δ.bordism_complex t)
  have heq : ∀ {X Y : DefectObj D} (hXY : X = Y), (e.iso X).inv ≫ Z.map (eqToHom hXY) =
      Z'.map (eqToHom (congrArg h.functor.obj hXY)) ≫ (e.iso Y).inv := by
    rintro X _ rfl
    simp
  refine ⟨Δ, fun τ => ι τ ≫ (e.iso _).inv, ?_, ?_, ?_, ?_, ?_⟩
  · intro X τ W t hW
    obtain ⟨hinj, hran⟩ := h1 W t hW
    refine ⟨(e.iso _).symm.toLinearEquiv.injective.comp hinj, ?_⟩
    have hn := congrArg (fun g => LinearMap.range g.hom) (hnat t)
    simp only [ModuleCat.hom_comp, LinearMap.range_comp] at hn
    rw [show LinearMap.range (e.iso (Δ.obj τ)).inv.hom = ⊤ from
      LinearMap.range_eq_top.2 (e.iso (Δ.obj τ)).symm.toLinearEquiv.surjective,
      Submodule.map_top] at hn
    exact ((LinearMap.range_comp _ _).trans (congrArg _ hran)).trans hn.symm
  · intro X τ τ' W t hW
    rw [Category.assoc, hnat, ← Category.assoc, h2 W t hW]
  · intro X Y W τ₁ τ₂ t
    rw [Category.assoc, hnat, ← Category.assoc, ← Category.assoc, h3 t]
  · intro τ
    obtain ⟨hτ, hε⟩ := h4 τ
    refine ⟨hτ, ?_⟩
    have hid : ε h.functor = 𝟙 (𝟙_ (DefectObj D')) := objIso_self_hom rfl
    have hu : ε Z' ≫ (e.iso (𝟙_ (DefectObj D))).inv = ε Z :=
      (Iso.comp_inv_eq _).2 ((e.unit.trans (congrArg (ε Z' ≫ ·) (congrArg Z'.map hid))).trans
        ((congrArg (ε Z' ≫ ·) (Z'.map_id _)).trans (Category.comp_id _))).symm
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (e.iso (Δ.obj τ)).inv) hε)).trans
      ((Category.assoc _ _ _).trans ((congrArg (ε Z' ≫ ·) (heq hτ).symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Z.map (eqToHom hτ)) hu))))
  · intro X Y τ₁ τ₂ τ f₁ f₂ hτ
    obtain ⟨hi, hN, hμ⟩ := h5 f₁ f₂ hτ
    refine ⟨hi, hN, ?_⟩
    have hr :
        Z'.map (h.functor.map (DefectObj.renameHom (sumBarycentre f₁ f₂) hi hN)) ≫ (e.iso _).inv =
          (e.iso _).inv ≫ Z.map (DefectObj.renameHom (sumBarycentre f₁ f₂) hi hN) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (e.map_rename _ hi hN).symm
    have ht : μ Z' _ _ ≫ Z'.map (μ h.functor (Δ.obj τ₁) (Δ.obj τ₂)) ≫ (e.iso _).inv =
        ((e.iso _).inv ⊗ₘ (e.iso _).inv) ≫ μ Z _ _ := by
      rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, e.tensor, ← Category.assoc,
        tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id,
        Category.id_comp]
    show μ T.toFunctor X Y ≫ ι τ ≫ (e.iso _).inv = _
    rw [← Category.assoc, hμ]
    simp only [Category.assoc]
    rw [hr, ← tensorHom_comp_tensorHom, Category.assoc, ← Category.assoc (_ ⊗ₘ _) (μ Z _ _), ← ht]
    simp only [Category.assoc]

/-- A datum of `Z` and one of `Z'` whose labels are its images under an injective morphism have the
same orbifold theories. -/
theorem isOrbifoldTheory_iff (hf : ∀ i, Function.Injective (h.label i)) (A : OrbifoldDatum Z)
    (e : Comparison h A.toOrbifoldLabels Z Z') {A' : OrbifoldDatum Z'}
    (hA' : A'.toOrbifoldLabels = h.labels A.toOrbifoldLabels)
    {T : BordismB.TQFT m (ModuleCat.{w} k)} : IsOrbifoldTheory A' T ↔ IsOrbifoldTheory A T :=
  ⟨isOrbifoldTheory_of_labels hf A e hA', isOrbifoldTheory A e hA'⟩

end Comparison

/-- A complex with its labels changed by the identity. -/
theorem mapLabel_id {n c : ℕ} {L : Fin (n + 1) → Type u} (K : StratifiedComplex L c) :
    K.mapLabel (fun _ x => x) = K :=
  StratifiedComplex.ext (funext fun s => Option.map_id' (x := K.label s)) rfl

/-- The identity of defect data. -/
def refl {n : ℕ} (D : DefectData.{u} n) : DefectMap D D where
  label _ x := x
  mk_mapLabel _ _ _ S hS := (congrArg Class.mk (mapLabel_id S)).trans hS

/-- An object is itself with its labels changed by the identity. -/
def reflIso {n : ℕ} {D : DefectData.{u} n} (X : DefectObj D) :
    X ≅ (DefectMap.refl D).functor.obj X :=
  objIso (mapLabel_id X.complex)

theorem toHom_comp_reflIso {n : ℕ} {D : DefectData.{u} n} {X Y : DefectObj D}
    (W : DefectBordism X Y) : W.toHom ≫ (reflIso Y).hom =
      (reflIso X).hom ≫ (DefectMap.refl D).functor.map W.toHom :=
  toHom_comp_objIso W ((DefectMap.refl D).bordism W) _ _ (mapLabel_id W.complex).symm rfl rfl

/-- Isomorphic theories agree on all duals. -/
def Comparison.ofIsoRefl {Z Z' : DefectObj D ⥤ ModuleCat.{w} k} [Z.Braided] [Z'.Braided]
    (L : OrbifoldLabels D) (e : Z ≅ Z') [NatTrans.IsMonoidal e.hom] :
    Comparison (DefectMap.refl D) L Z Z' where
  iso X := e.app X ≪≫ Z'.mapIso (reflIso X)
  map_dual {X Y} W _ _ _ _ := by
    have h₁ := congrArg Z'.map (toHom_comp_reflIso W)
    rw [Functor.map_comp, Functor.map_comp] at h₁
    simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
    rw [← h₁, ← Category.assoc, e.hom.naturality, Category.assoc]
  map_rename {X Y} f hf hY := by
    obtain ⟨W, hW⟩ := DefectBordism.exists_toHom_eq (DefectObj.renameHom f hf hY)
    have h₁ := congrArg Z'.map (toHom_comp_reflIso W)
    rw [Functor.map_comp, Functor.map_comp] at h₁
    rw [← hW]
    simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
    rw [← h₁, ← Category.assoc, e.hom.naturality, Category.assoc]
  unit := by
    simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
    rw [← Category.assoc, NatTrans.IsMonoidal.unit (τ := e.hom)]
    rfl
  tensor X Y := by
    have hr : ((reflIso X).hom ⊗ₘ (reflIso Y).hom) ≫ μ (DefectMap.refl D).functor X Y =
        (reflIso (X ⊗ Y)).hom := by
      show DefectObj.tensorMor (DefectObj.renameHom id _ _) (DefectObj.renameHom id _ _) ≫
        DefectObj.renameHom id _ _ = DefectObj.renameHom id _ _
      rw [DefectObj.tensorMor_renameHom, DefectObj.renameHom_comp]
      exact DefectObj.renameHom_congr fun v _ => by simp [pairMap_id]
    simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
    rw [← Category.assoc, NatTrans.IsMonoidal.tensor (τ := e.hom), ← tensorHom_comp_tensorHom,
      Category.assoc, Category.assoc, ← hr, Functor.map_comp, μ_natural_assoc]

/-- An orbifold datum of a theory is one of every isomorphic theory. -/
theorem exists_datum_of_iso {Z Z' : DefectObj D ⥤ ModuleCat.{w} k} [Z.Braided] [Z'.Braided]
    (e : Z ≅ Z') [NatTrans.IsMonoidal e.hom] (A : OrbifoldDatum Z) :
    ∃ A' : OrbifoldDatum Z', A'.toOrbifoldLabels = A.toOrbifoldLabels :=
  Comparison.exists_datum A (Comparison.ofIsoRefl _ e)

/-- Isomorphic theories have the same orbifold theories. -/
theorem isOrbifoldTheory_iff_of_iso {Z Z' : DefectObj D ⥤ ModuleCat.{w} k} [Z.Braided]
    [Z'.Braided] (e : Z ≅ Z') [NatTrans.IsMonoidal e.hom] {A : OrbifoldDatum Z}
    {A' : OrbifoldDatum Z'} (hA : A'.toOrbifoldLabels = A.toOrbifoldLabels)
    {T : BordismB.TQFT m (ModuleCat.{w} k)} : IsOrbifoldTheory A' T ↔ IsOrbifoldTheory A T :=
  Comparison.isOrbifoldTheory_iff (fun _ => Function.injective_id) A
    (Comparison.ofIsoRefl _ e) hA

end DefectMap

end FurtherTheory
