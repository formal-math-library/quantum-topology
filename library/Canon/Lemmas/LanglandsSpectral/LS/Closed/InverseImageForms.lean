import Canon.Lemmas.LanglandsSpectral.LS.ConnectionTransport
import Canon.Lemmas.LanglandsSpectral.LS.ResidueDuality

/-!
# Inverse images of the one-forms with values in an associated bundle

The inverse image of a one-form with values in an associated bundle along a map of torsors over
a map of parameters is unique, additive and semilinear, commutes with restriction and, when the
map commutes with connections, with the derivatives.  So it carries the relations of two charts
to relations.

## Main results

* `LanglandsSpectral.IsPullbackForm.derivativeApp`: the derivative of an inverse image.
* `LanglandsSpectral.IsInverseImageForm.mem_overlapRelations`: relations go to relations.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood
open ClassicalLanglands hiding associatedBundle
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]

section Torsors

variable {S S' : Over (Spec (CommRingCat.of k))} {q : S' ⟶ S}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  {P' : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S')}
  {V : FDComod.{u, u} k H} (m : MapOver (X ◁ q) P' P) {W : (X ⊗ S).left.Opens}
  {W' : (X ⊗ S').left.Opens} (h : W' ≤ (X ◁ q).left ⁻¹ᵁ W)

/-- `μ` is the inverse image of the one-form `x` along the map of torsors `m`. -/
def IsPullbackForm (x : Γ(formsModule P V, W)) (μ : Γ(formsModule P' V, W')) : Prop :=
  formValue V μ = ((P'.pullback (firstFst X ▷ S')).associatedBundle V).presheaf.map
    (homOfLE (preimage_firstFst_le h)).op (pullSection (neighbourhoodMap q m) V (formValue V x))

variable {m h} {x y : Γ(formsModule P V, W)} {μ ν : Γ(formsModule P' V, W')}

omit [SmoothOfRelativeDimension 1 X.hom] in
/-- Inverse images are unique. -/
theorem IsPullbackForm.unique (hμ : IsPullbackForm m h x μ) (hν : IsPullbackForm m h x ν) :
    μ = ν :=
  formValue_injective V W' (hμ.trans hν.symm)

omit [SmoothOfRelativeDimension 1 X.hom] in
/-- Inverse images are additive. -/
theorem IsPullbackForm.add (hμ : IsPullbackForm m h x μ) (hν : IsPullbackForm m h y ν) :
    IsPullbackForm m h (x + y) (μ + ν) :=
by
  unfold IsPullbackForm at *
  rw [map_add, map_add, hμ, hν, ← map_add]
  exact congrArg _ (map_add ((bundleComparison (neighbourhoodMap q m) V).app _).hom _ _).symm

omit [SmoothOfRelativeDimension 1 X.hom] in
/-- Inverse images are semilinear. -/
theorem IsPullbackForm.smul (hμ : IsPullbackForm m h x μ) (a : Γ((X ⊗ S).left, W)) :
    IsPullbackForm m h (a • x) ((X ◁ q).left.appLE W W' h a • μ) := by
  refine (formValue_smul V _ μ).trans ?_
  rw [hμ, formValue_smul V a x]
  refine (Eq.trans (congrArg _ (Scheme.Modules.Hom.app_smul
    (bundleComparison (neighbourhoodMap q m) V) _ _))
      ((((P'.pullback (firstFst X ▷ S')).associatedBundle V).map_smul
        (homOfLE (preimage_firstFst_le h)) _ _).trans (congrArg (· • _) ?_))).symm
  have e : ∀ (hS : (firstFst X ▷ S).left ⁻¹ᵁ W ≤ (firstFst X ▷ S).left ⁻¹ᵁ W)
      (hS' : (firstFst X ▷ S').left ⁻¹ᵁ W' ≤ (firstFst X ▷ S').left ⁻¹ᵁ W'),
      (firstFst X ▷ S).left.appLE W _ hS ≫ (firstOver X ◁ q).left.app _ ≫
        (firstOver X ⊗ S').left.presheaf.map (homOfLE (preimage_firstFst_le h)).op =
      (X ◁ q).left.appLE W W' h ≫ (firstFst X ▷ S').left.appLE W' _ hS' := fun hS hS' => by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_comp_appLE]
    congr 1
    exact congrArg CommaMorphism.left (whisker_exchange (firstFst X) q)
  exact ConcreteCategory.congr_hom (e le_rfl le_rfl) a

omit [SmoothOfRelativeDimension 1 X.hom] in
/-- Inverse images commute with restriction. -/
theorem IsPullbackForm.map (hμ : IsPullbackForm m h x μ) {U : (X ⊗ S).left.Opens}
    {U' : (X ⊗ S').left.Opens} (hU : U ≤ W) (hU' : U' ≤ W')
    (h' : U' ≤ (X ◁ q).left ⁻¹ᵁ U) :
    IsPullbackForm m h' ((formsModule P V).presheaf.map (homOfLE hU).op x)
      ((formsModule P' V).presheaf.map (homOfLE hU').op μ) := by
  refine (formValue_map V hU' μ).trans ((congrArg _ hμ).trans (Eq.symm ?_))
  refine (congrArg _ ((congrArg (pullSection (neighbourhoodMap q m) V) (formValue_map V hU x)).trans
    (pullSection_map V (neighbourhoodMap q m) _ (formValue V x)))).trans ?_
  show ((P'.pullback (firstFst X ▷ S')).associatedBundle V).presheaf.map _
      (((P'.pullback (firstFst X ▷ S')).associatedBundle V).presheaf.map _ _) =
    ((P'.pullback (firstFst X ▷ S')).associatedBundle V).presheaf.map _
      (((P'.pullback (firstFst X ▷ S')).associatedBundle V).presheaf.map _ _)
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp]
  rfl

variable {c : P.ConnectionAlongFst} {c' : P'.ConnectionAlongFst}
  {A A' : CommRingCat.{u}} {sA : S.left ⟶ Spec A} {sA' : S'.left ⟶ Spec A'}

omit [SmoothOfRelativeDimension 1 X.hom] in
/-- **The derivative of an inverse image is the inverse image of the derivative.** -/
theorem IsPullbackForm.derivativeApp
    (hm : (neighbourhoodMap q m).hom ≫ c.transport.hom = c'.transport.hom ≫ m.hom)
    (s : Γ(P.associatedBundle V, W)) :
    IsPullbackForm m h (c.derivativeApp sA V W s)
      (c'.derivativeApp sA' V W'
        ((P'.associatedBundle V).presheaf.map (homOfLE h).op (pullSection m V s))) := by
  refine (formValue_derivativeApp c' sA' V _).trans (Eq.trans ?_
    ((congrArg (fun z => ((P'.pullback (firstFst X ▷ S')).associatedBundle V).presheaf.map
      (homOfLE (preimage_firstFst_le h)).op
        ((bundleComparison (neighbourhoodMap q m) V).app ((firstFst X ▷ S).left ⁻¹ᵁ W) z))
      (formValue_derivativeApp c sA V s)).trans
        ((congrArg _ (map_sub ((bundleComparison (neighbourhoodMap q m) V).app
          ((firstFst X ▷ S).left ⁻¹ᵁ W)).hom _ _)).trans (map_sub _ _ _))).symm)
  have key : ∀ {p : firstOver X ⊗ S ⟶ X ⊗ S} {p' : firstOver X ⊗ S' ⟶ X ⊗ S'}
      (n : MapOver p (P.pullback (firstFst X ▷ S)) P)
      (n' : MapOver p' (P'.pullback (firstFst X ▷ S')) P')
      (_ : n'.hom ≫ m.hom = (neighbourhoodMap q m).hom ≫ n.hom)
      (h₁ : (firstFst X ▷ S').left ⁻¹ᵁ W' ≤ p'.left ⁻¹ᵁ W')
      (h₂ : (firstFst X ▷ S).left ⁻¹ᵁ W ≤ p.left ⁻¹ᵁ W),
      ((P'.pullback (firstFst X ▷ S')).associatedBundle V).presheaf.map (homOfLE h₁).op
          (pullSection n' V ((P'.associatedBundle V).presheaf.map (homOfLE h).op
            (pullSection m V s))) =
        ((P'.pullback (firstFst X ▷ S')).associatedBundle V).presheaf.map
          (homOfLE (preimage_firstFst_le h)).op (pullSection (neighbourhoodMap q m) V
            (((P.pullback (firstFst X ▷ S)).associatedBundle V).presheaf.map (homOfLE h₂).op
              (pullSection n V s))) := fun {p p'} n n' hn h₁ h₂ => by
    rw [pullSection_map, pullSection_map, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
    exact bundleComparison_square m n' n (neighbourhoodMap q m) hn V W _ _ s
  refine congrArg₂ (· - ·) (key c.transport c'.transport hm.symm
    (preimage_firstSnd_whisker W') (preimage_firstSnd_whisker W)) ?_
  have e := key (MapOver.ofPullback P (firstFst X ▷ S)) (MapOver.ofPullback P' (firstFst X ▷ S'))
    (neighbourhoodMap_ofPullback m) le_rfl le_rfl
  refine Eq.trans ?_ (e.trans ?_)
  · rw [show (homOfLE (le_refl ((firstFst X ▷ S').left ⁻¹ᵁ W'))).op = 𝟙 _ from rfl,
      CategoryTheory.Functor.map_id]
    rfl
  · rw [show (homOfLE (le_refl ((firstFst X ▷ S).left ⁻¹ᵁ W))).op = 𝟙 _ from rfl,
      CategoryTheory.Functor.map_id]
    rfl

end Torsors

/-- A map that commutes with connections carries the one transport to the other. -/
theorem pulledBack_comp_transport {B : Scheme.{u}} {G : Over B} [GrpObj G] {X S T : Over B}
    [IsSeparated X.hom] {P : SchemeTorsor G (X ⊗ S)} {Q : SchemeTorsor G (X ⊗ T)} {h : T ⟶ S}
    (m : MapOver (X ◁ h) Q P) (c : P.ConnectionAlongFst) (c' : Q.ConnectionAlongFst)
    (hm : m.Commutes (firstOver X ◁ h) (whisker_exchange (firstSnd X) h)
      (whisker_exchange (firstFst X) h) c'.iso c.iso) :
    (m.pulledBack (firstFst X ▷ T) (firstFst X ▷ S) (firstOver X ◁ h)
        (whisker_exchange (firstFst X) h)).hom ≫ c.transport.hom = c'.transport.hom ≫ m.hom := by
  have hi : c'.iso.inv.hom ≫ c'.iso.hom.hom = 𝟙 _ := by
    rw [← SchemeTorsor.comp_hom, c'.iso.inv_hom_id, SchemeTorsor.id_hom]
  have hj : c.iso.hom.hom ≫ c.iso.inv.hom = 𝟙 _ := by
    rw [← SchemeTorsor.comp_hom, c.iso.hom_inv_id, SchemeTorsor.id_hom]
  rw [MapOver.Commutes] at hm
  rw [connectionTransport_hom, connectionTransport_hom, Category.assoc, ← MapOver.pulledBack_fst m
    (firstSnd X ▷ T) (firstSnd X ▷ S) _ (whisker_exchange (firstSnd X) h)]
  simp only [← Category.assoc]
  refine congrArg (· ≫ _) ((Category.id_comp _).symm.trans ?_)
  rw [← hi, Category.assoc, reassoc_of% hm, hj, Category.comp_id]


variable {A A' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
  {C : ClassicalLanglands.Picard.TwoChartCover X.hom} {V : FDComod.{u, u} k H}

/-- A morphism of local systems carries the one transport to the other. -/
theorem neighbourhoodMap_transport (m : A ⟶ A') :
    (neighbourhoodMap ((algSpec (CommRingCat.of k)).map m.toBunHom.map.op)
        m.toBunHom.torsor).hom ≫ A.connection.transport.hom =
      A'.connection.transport.hom ≫ m.toBunHom.torsor.hom := by
  have h := pulledBack_comp_transport m.toBunHom.torsor A.connection A'.connection m.comm
  refine Eq.trans (congrArg (· ≫ A.connection.transport.hom) ?_) h
  refine (A.toBunPoint.torsor.isPullback_pullbackFst _).hom_ext ?_ ?_
  · exact (MapOver.restrict_hom_fst m.toBunHom.torsor _ _).trans
      (MapOver.pulledBack_fst _ _ _ _ _).symm
  · exact (neighbourhoodMap ((algSpec (CommRingCat.of k)).map m.toBunHom.map.op)
      m.toBunHom.torsor).isPullback.w.trans (MapOver.pulledBack_proj _ _ _ _ _).symm

/-- A form has one inverse image. -/
theorem IsInverseImageForm.unique {m : A ⟶ A'} {x : overlapForms C V A}
    {μ ν : overlapForms C V A'} (hμ : IsInverseImageForm C V m x μ)
    (hν : IsInverseImageForm C V m x ν) : μ = ν :=
  IsPullbackForm.unique (m := m.toBunHom.torsor)
    (h := preimage_fst_le_whiskerLeft ((algSpec (CommRingCat.of k)).map m.toBunHom.map.op)
      (C.U₀ ⊓ C.U₁)) hμ hν

/-- Inverse images are additive. -/
theorem IsInverseImageForm.add {m : A ⟶ A'} {x y : overlapForms C V A}
    {μ ν : overlapForms C V A'} (hμ : IsInverseImageForm C V m x μ)
    (hν : IsInverseImageForm C V m y ν) : IsInverseImageForm C V m (x + y) (μ + ν) :=
  IsPullbackForm.add (m := m.toBunHom.torsor)
    (h := preimage_fst_le_whiskerLeft ((algSpec (CommRingCat.of k)).map m.toBunHom.map.op)
      (C.U₀ ⊓ C.U₁)) hμ hν

/-- Inverse images are semilinear over the map of rings. -/
theorem IsInverseImageForm.smul {m : A ⟶ A'} {x : overlapForms C V A}
    {μ : overlapForms C V A'} (hμ : IsInverseImageForm C V m x μ)
    (t : A.toBunPoint.algebra) :
    IsInverseImageForm C V m (t • x) (m.toBunHom.map.hom t • μ) := by
  let SA := (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)
  let SA' := (algSpec (CommRingCat.of k)).obj (op A'.toBunPoint.algebra)
  let q := (algSpec (CommRingCat.of k)).map m.toBunHom.map.op
  have hW : chartPreimage A' C.U₀ ⊓ chartPreimage A' C.U₁ ≤
      (X ◁ q).left ⁻¹ᵁ (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁) :=
    preimage_fst_le_whiskerLeft q (C.U₀ ⊓ C.U₁)
  have h := IsPullbackForm.smul (m := m.toBunHom.torsor) (h := hW) hμ
    ((X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)).left.presheaf.map
      (homOfLE le_top).op (Scheme.Modules.globalScalars (R := CommRingCat.of A.toBunPoint.algebra)
        ((CartesianMonoidalCategory.snd X SA).left ≫ 𝟙 _) t))
  have e : (Scheme.ΓSpecIso (CommRingCat.of A.toBunPoint.algebra)).inv ≫
      ((CartesianMonoidalCategory.snd X SA).left ≫ 𝟙 _).appTop ≫
        (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)).left.presheaf.map
          (homOfLE le_top).op ≫ (X ◁ q).left.appLE _ _ hW =
      CommRingCat.ofHom m.toBunHom.map.hom.toRingHom ≫
        (Scheme.ΓSpecIso (CommRingCat.of A'.toBunPoint.algebra)).inv ≫
          ((CartesianMonoidalCategory.snd X SA').left ≫ 𝟙 _).appTop ≫
            (X ⊗ (algSpec (CommRingCat.of k)).obj (op A'.toBunPoint.algebra)).left.presheaf.map
              (homOfLE le_top).op := by
    rw [Category.comp_id, Category.comp_id, Scheme.Hom.map_appLE]
    refine Eq.trans ?_ (Scheme.ΓSpecIso_inv_naturality_assoc
      (CommRingCat.ofHom m.toBunHom.map.hom.toRingHom) _).symm
    refine congrArg ((Scheme.ΓSpecIso (CommRingCat.of A.toBunPoint.algebra)).inv ≫ ·) ?_
    have key : ∀ {Y Y' T T' : Scheme.{u}} (f : Y ⟶ T) (g : Y' ⟶ Y) (f' : Y' ⟶ T') (j : T' ⟶ T),
        g ≫ f = f' ≫ j → ∀ (U : Y'.Opens) (hU : U ≤ g ⁻¹ᵁ ⊤),
          f.appTop ≫ g.appLE ⊤ U hU =
            j.appTop ≫ f'.appTop ≫ Y'.presheaf.map (homOfLE le_top).op :=
        fun f g f' j hgj U hU => by
      rw [← Category.assoc j.appTop, ← Scheme.Hom.comp_appTop, ← hgj, Scheme.Hom.comp_appTop,
        Category.assoc]
      refine congrArg (f.appTop ≫ ·) ?_
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      exact (g.appLE_map _ (homOfLE le_top).op).symm
    exact key _ _ _ _ (congrArg CommaMorphism.left (whiskerLeft_snd X q)) _ _
  refine Eq.trans (congrArg (fun r : Γ((X ⊗ (algSpec (CommRingCat.of k)).obj
    (op A'.toBunPoint.algebra)).left, chartPreimage A' C.U₀ ⊓ chartPreimage A' C.U₁) =>
      SchemeTorsor.ConnectionAlongFst.formValue V (r • sectionsOf μ))
        (ConcreteCategory.congr_hom e t).symm) h

/-- **Inverse images carry relations to relations.** -/
theorem IsInverseImageForm.mem_overlapRelations {m : A ⟶ A'} {x : overlapForms C V A}
    {μ : overlapForms C V A'} (hμ : IsInverseImageForm C V m x μ)
    (hx : x ∈ overlapRelations C V A) : μ ∈ overlapRelations C V A' := by
  let q := (algSpec (CommRingCat.of k)).map m.toBunHom.map.op
  let W := chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁
  let W' := chartPreimage A' C.U₀ ⊓ chartPreimage A' C.U₁
  have hW : W' ≤ (X ◁ q).left ⁻¹ᵁ W := preimage_fst_le_whiskerLeft _ (C.U₀ ⊓ C.U₁)
  obtain ⟨x', hx', z, ⟨s, hs⟩, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨x₀, ⟨a, ha⟩, x₁, ⟨b, hb⟩, rfl⟩ := Submodule.mem_sup.1 hx'
  obtain ⟨α, hα⟩ := exists_pullbackForm (q := q) (m := m.toBunHom.torsor)
    (h := preimage_fst_le_whiskerLeft q C.U₀) (W := chartPreimage A C.U₀)
    (W' := chartPreimage A' C.U₀) a
  obtain ⟨β, hβ⟩ := exists_pullbackForm (q := q) (m := m.toBunHom.torsor)
    (h := preimage_fst_le_whiskerLeft q C.U₁) (W := chartPreimage A C.U₁)
    (W' := chartPreimage A' C.U₁) b
  let t : Γ(A'.toBunPoint.torsor.associatedBundle V, W') :=
    (A'.toBunPoint.torsor.associatedBundle V).presheaf.map (homOfLE hW).op
      (pullSection m.toBunHom.torsor V s)
  have hd : IsPullbackForm m.toBunHom.torsor hW
      (A.connection.derivativeApp (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _) V W s)
      (A'.connection.derivativeApp (A := CommRingCat.of A'.toBunPoint.algebra) (𝟙 _) V W' t) :=
    IsPullbackForm.derivativeApp (neighbourhoodMap_transport m) s
  have h₀ := IsPullbackForm.map (m := m.toBunHom.torsor)
    (h := preimage_fst_le_whiskerLeft q C.U₀) hα
    (inf_le_left : W ≤ chartPreimage A C.U₀) (inf_le_left : W' ≤ chartPreimage A' C.U₀) hW
  have h₁ := IsPullbackForm.map (m := m.toBunHom.torsor)
    (h := preimage_fst_le_whiskerLeft q C.U₁) hβ
    (inf_le_right : W ≤ chartPreimage A C.U₁) (inf_le_right : W' ≤ chartPreimage A' C.U₁) hW
  subst ha hb hs
  refine (congrArg (fun z => z ∈ overlapRelations C V A')
    (IsPullbackForm.unique (m := m.toBunHom.torsor) (h := hW) hμ ((h₀.add h₁).add hd))).mpr ?_
  exact add_mem (add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨α, rfl⟩))
    (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨β, rfl⟩)))
    (Submodule.mem_sup_right ⟨t, rfl⟩)

end LanglandsSpectral

end
