/-
Functors of complexes that induce functors of derived categories.
-/
import Canon.Lemmas.Algebra.Homology.AlternatingCech.ConnectingMaps
import Canon.Lemmas.Algebra.Homology.AlternatingCech.TotalPreserves
import Canon.Lemmas.Algebra.Homology.DerivedCategory.Descend
import Canon.Lemmas.Algebra.Homology.IteratedTotal
import Canon.Lemmas.Algebra.Homology.TotalConnectingMaps
import Canon.Lemmas.Algebra.Homology.TotalisationAdditive
import Canon.Lemmas.Algebra.Homology.TotalisationDerived
import Canon.Lemmas.Algebra.Homology.TotalisationShortExact
import Canon.Lemmas.FloerLinks.Homology.DerivedStep

/-!
# Functors of complexes that induce functors of derived categories

An additive functor of complexes that commutes with shifts, keeps short exact sequences and
respects connecting maps, with a comparison compatible with shifts, induces a functor of derived
categories.  Totalisations are such; composites and isomorphic derived functors inherit the
structure, and so do natural maps.  Everything is done for abelian categories in general, so that
concrete functors of complexes are never compared by unfolding.

## Main definitions and results

* `KhovanovStudies.KernelTransform.Induced`, `Induced.comp`, `Induced.ofIso`
* `KhovanovStudies.KernelTransform.Induced.ofTotalisation`, `Induced.ofTotalOn`
* `KhovanovStudies.KernelTransform.Induced.Maps`: maps of complexes inducing derived maps
* `KhovanovStudies.KernelTransform.Induced.derivedStep`: the step of such a map
-/

open CategoryTheory Category Limits ComplexShape

noncomputable section

namespace KhovanovStudies.KernelTransform

universe w w' w'' v v' v'' u u' u''

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
  {C : Type u''} [Category.{v''} C] [Abelian C] [HasDerivedCategory.{w''} C]

/-- A functor of complexes that induces a functor of derived categories. -/
structure Induced (F : DerivedCategory A ⥤ DerivedCategory B) [F.CommShift ℤ] where
  /-- The functor of complexes. -/
  functor : CochainComplex A ℤ ⥤ CochainComplex B ℤ
  [additive : functor.Additive]
  [commShift : functor.CommShift ℤ]
  /-- It induces the derived functor. -/
  iso : DerivedCategory.Q ⋙ F ≅ functor ⋙ DerivedCategory.Q
  commShift_iso : NatTrans.CommShift iso.hom ℤ
  shortExact : ∀ S : ShortComplex (CochainComplex A ℤ), S.ShortExact → (S.map functor).ShortExact
  connecting : CochainComplex.MapsConnectingMaps functor

namespace Induced

instance {F : DerivedCategory A ⥤ DerivedCategory B} [F.CommShift ℤ] (s : Induced F) :
    s.functor.Additive :=
  s.additive

instance {F : DerivedCategory A ⥤ DerivedCategory B} [F.CommShift ℤ] (s : Induced F) :
    s.functor.CommShift ℤ :=
  s.commShift

instance {F : DerivedCategory A ⥤ DerivedCategory B} [F.CommShift ℤ] (s : Induced F) :
    NatTrans.CommShift s.iso.hom ℤ :=
  s.commShift_iso

variable {F F' : DerivedCategory A ⥤ DerivedCategory B} [F.CommShift ℤ] [F'.CommShift ℤ]
  {H H' : DerivedCategory B ⥤ DerivedCategory C} [H.CommShift ℤ] [H'.CommShift ℤ]

/-- Composites of induced functors are induced. -/
def comp (s : Induced F) (t : Induced H) : Induced (F ⋙ H) where
  functor := s.functor ⋙ t.functor
  iso := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight s.iso H ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft s.functor t.iso ≪≫
      (Functor.associator _ _ _).symm
  commShift_iso := by
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom]
    infer_instance
  shortExact S hS := t.shortExact _ (s.shortExact S hS)
  connecting := s.connecting.comp t.connecting

/-- A functor isomorphic to an induced one is induced. -/
def ofIso (s : Induced F) (a : F' ≅ F) [NatTrans.CommShift a.hom ℤ] : Induced F' where
  functor := s.functor
  iso := Functor.isoWhiskerLeft DerivedCategory.Q a ≪≫ s.iso
  commShift_iso :=
    inferInstanceAs (NatTrans.CommShift (Functor.whiskerLeft DerivedCategory.Q a.hom ≫ s.iso.hom) ℤ)
  shortExact := s.shortExact
  connecting := s.connecting

section Totalisation

attribute [local instance] HomologicalComplex₂.totalFunctorCommShift

variable [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ n, HasColimitsOfShape (Discrete (HomologicalComplex₂.totalDegree n)) B]
  [∀ n, HasExactColimitsOfShape (Discrete (HomologicalComplex₂.totalDegree n)) B]

/-- A totalisation of a functor exact in every degree induces the derived totalisation. -/
def ofTotalisation (Φ : A ⥤ CochainComplex B ℤ) [Φ.Additive]
    (h : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy
      -- the instance is the one of derived totalisations
      (@HomologicalComplex₂.totalisation A _ _ B _ _ _ Φ
        (Functor.preservesZeroMorphisms_of_additive Φ) ⋙ DerivedCategory.Q))
    (hl : ∀ q, PreservesFiniteLimits (Φ ⋙ HomologicalComplex.eval B (up ℤ) q))
    (hr : ∀ q, PreservesFiniteColimits (Φ ⋙ HomologicalComplex.eval B (up ℤ) q)) :
    Induced (HomologicalComplex₂.derivedTotalisation Φ h) where
  functor := HomologicalComplex₂.totalisation Φ
  iso := HomologicalComplex₂.derivedTotalisationFactors Φ h
  commShift_iso := inferInstance
  shortExact _ hS := HomologicalComplex₂.shortExact_map_totalisation Φ hS
  connecting := HomologicalComplex₂.mapsConnectingMaps_totalisation Φ

/-- A natural map of functors gives one of their totalisations. -/
def mapOfTotalisation {Φ Φ' : A ⥤ CochainComplex B ℤ} [Φ.Additive] [Φ'.Additive]
    {h : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy
      (HomologicalComplex₂.totalisation Φ ⋙ DerivedCategory.Q)}
    {h' : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy
      (HomologicalComplex₂.totalisation Φ' ⋙ DerivedCategory.Q)} {hl hr hl' hr'}
    (τ : Φ ⟶ Φ') : (ofTotalisation Φ h hl hr).functor ⟶ (ofTotalisation Φ' h' hl' hr').functor :=
  HomologicalComplex₂.totalisationMap τ

instance commShift_mapOfTotalisation {Φ Φ' : A ⥤ CochainComplex B ℤ} [Φ.Additive] [Φ'.Additive]
    {h : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy
      (HomologicalComplex₂.totalisation Φ ⋙ DerivedCategory.Q)}
    {h' : (HomologicalComplex.quasiIso A (up ℤ)).IsInvertedBy
      (HomologicalComplex₂.totalisation Φ' ⋙ DerivedCategory.Q)} {hl hr hl' hr'} (τ : Φ ⟶ Φ') :
    NatTrans.CommShift
      (mapOfTotalisation (h := h) (h' := h') (hl := hl) (hr := hr) (hl' := hl') (hr' := hr') τ) ℤ :=
  inferInstanceAs (NatTrans.CommShift (HomologicalComplex₂.totalisationMap τ) ℤ)

end Totalisation

/-- An alternating Čech totalisation of exact functors keeping quasi-isomorphisms induces the
functor it descends to. -/
def ofTotalOn {ι : Type*} [LinearOrder ι] (Φ : A ⥤ Finset ι ⥤ B) [Φ.Additive]
    {U : Finset (Finset ι)} (hU : AlternatingCech.IsUpperFamily U)
    [CochainComplex.MapsQuasiIsos (AlternatingCech.totalOn Φ hU)]
    [∀ s, PreservesFiniteLimits (Φ ⋙ (evaluation (Finset ι) B).obj s)]
    [∀ s, PreservesFiniteColimits (Φ ⋙ (evaluation (Finset ι) B).obj s)] :
    Induced (CochainComplex.descend (AlternatingCech.totalOn Φ hU)) where
  functor := AlternatingCech.totalOn Φ hU
  iso := CochainComplex.descendFactors _
  commShift_iso := inferInstance
  shortExact S hS := HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => by
    let G := AlternatingCech.totalOn Φ hU ⋙ HomologicalComplex.eval B (up ℤ) n
    have : PreservesFiniteLimits G :=
      AlternatingCech.preservesFiniteLimits_comp_totalOn_eval _ hU n (𝟭 _) fun _ _ _ =>
        inferInstance
    have : PreservesFiniteColimits G := ⟨fun J _ _ =>
      AlternatingCech.preservesColimitsOfShape_comp_totalOn_eval _ hU n (𝟭 _) J
        fun _ _ _ => inferInstance⟩
    exact hS.map_of_exact G
  connecting := AlternatingCech.mapsConnectingMaps_totalOn Φ hU

/-- A map of functors of complexes induces a map of the derived functors. -/
def Maps (s : Induced F) (t : Induced F') (θ : F ⟶ F') (η : s.functor ⟶ t.functor) : Prop :=
  ∀ K, θ.app (DerivedCategory.Q.obj K) ≫ t.iso.hom.app K =
    s.iso.hom.app K ≫ DerivedCategory.Q.map (η.app K)

/-- A map of the second functors gives one of composites. -/
def mapLeft (r : Induced F) {s : Induced H} {t : Induced H'} (η : s.functor ⟶ t.functor) :
    (r.comp s).functor ⟶ (r.comp t).functor :=
  Functor.whiskerLeft r.functor η

/-- A map of the first functors gives one of composites. -/
def mapRight {s : Induced F} {t : Induced F'} (η : s.functor ⟶ t.functor) (r : Induced H) :
    (s.comp r).functor ⟶ (t.comp r).functor :=
  Functor.whiskerRight η r.functor

theorem Maps.comp_left {r : Induced F} {s : Induced H} {t : Induced H'} {θ : H ⟶ H'}
    {η : s.functor ⟶ t.functor} (h : s.Maps t θ η) :
    (r.comp s).Maps (r.comp t) (Functor.whiskerLeft F θ) (r.mapLeft η) :=
  fun K => by
    have hn := θ.naturality (r.iso.hom.app K)
    dsimp [comp, mapLeft] at hn ⊢
    simp only [Category.id_comp, Category.comp_id, Category.assoc]
    rw [← reassoc_of% hn, h (r.functor.obj K)]

theorem Maps.comp_right {s : Induced F} {t : Induced F'} {θ : F ⟶ F'}
    {η : s.functor ⟶ t.functor} (h : s.Maps t θ η) (r : Induced H) :
    (s.comp r).Maps (t.comp r) (Functor.whiskerRight θ H) (mapRight η r) :=
  fun K => by
    have hn := r.iso.hom.naturality (η.app K)
    dsimp [comp, mapRight] at hn ⊢
    simp only [Category.id_comp, Category.comp_id, Category.assoc]
    rw [← reassoc_of% H.map_comp, h K, H.map_comp, Category.assoc, hn]

variable {F₁ F₁' : DerivedCategory A ⥤ DerivedCategory B} [F₁.CommShift ℤ] [F₁'.CommShift ℤ]

theorem Maps.ofIso {s : Induced F} {t : Induced F₁} {θ : F ⟶ F₁} {η : s.functor ⟶ t.functor}
    (h : s.Maps t θ η) (a : F' ≅ F) (a₁ : F₁' ≅ F₁) [NatTrans.CommShift a.hom ℤ]
    [NatTrans.CommShift a₁.hom ℤ] {θ' : F' ⟶ F₁'} (hθ : θ' ≫ a₁.hom = a.hom ≫ θ) :
    (s.ofIso a).Maps (t.ofIso a₁) θ' η := fun K => by
  have hn := NatTrans.congr_app hθ (DerivedCategory.Q.obj K)
  dsimp [Induced.ofIso] at hn ⊢
  rw [reassoc_of% hn, h K, Category.assoc]

/-- A map of functors of complexes read through isomorphisms with them. -/
def mapOfIso {s : Induced F} {t : Induced F₁} {G G₁ : CochainComplex A ℤ ⥤ CochainComplex B ℤ}
    (b : s.functor ≅ G) (b₁ : t.functor ≅ G₁) (η : G ⟶ G₁) : s.functor ⟶ t.functor :=
  b.hom ≫ η ≫ b₁.inv

omit [F'.CommShift ℤ] [F₁'.CommShift ℤ] in
/-- Comparisons through functors of complexes isomorphic to the inducing ones, compatible with
derived maps, give maps of induced functors. -/
theorem maps_conj {s : Induced F} {t : Induced F₁} (a : F ≅ F') (a₁ : F₁ ≅ F₁')
    {G G₁ : CochainComplex A ℤ ⥤ CochainComplex B ℤ} (b : s.functor ≅ G) (b₁ : t.functor ≅ G₁)
    (e : DerivedCategory.Q ⋙ F' ≅ G ⋙ DerivedCategory.Q)
    (e₁ : DerivedCategory.Q ⋙ F₁' ≅ G₁ ⋙ DerivedCategory.Q)
    (he : ∀ K, a.hom.app (DerivedCategory.Q.obj K) =
      s.iso.hom.app K ≫ DerivedCategory.Q.map (b.hom.app K) ≫ e.inv.app K)
    (he₁ : ∀ K, a₁.hom.app (DerivedCategory.Q.obj K) =
      t.iso.hom.app K ≫ DerivedCategory.Q.map (b₁.hom.app K) ≫ e₁.inv.app K)
    {θ : F' ⟶ F₁'} {η : G ⟶ G₁}
    (h : ∀ K, θ.app (DerivedCategory.Q.obj K) ≫ e₁.hom.app K =
      e.hom.app K ≫ DerivedCategory.Q.map (η.app K)) :
    s.Maps t (a.hom ≫ θ ≫ a₁.inv) (mapOfIso b b₁ η) := fun K => by
  have h₁ : a₁.inv.app (DerivedCategory.Q.obj K) ≫ t.iso.hom.app K =
      e₁.hom.app K ≫ DerivedCategory.Q.map (b₁.inv.app K) := by
    rw [← cancel_epi (a₁.hom.app (DerivedCategory.Q.obj K)), Iso.hom_inv_id_app_assoc, he₁]
    simp [← Functor.map_comp]
  dsimp [mapOfIso]
  simp only [Category.assoc, h₁]
  rw [reassoc_of% (h K), he]
  simp [← Functor.map_comp]

/-- A derived map induced by a map compatible with shifts is compatible with shifts. -/
theorem Maps.commShift {s : Induced F} {t : Induced F'} {θ : F ⟶ F'}
    {η : s.functor ⟶ t.functor} (h : s.Maps t θ η) [NatTrans.CommShift η ℤ] :
    NatTrans.CommShift θ ℤ := by
  refine CochainComplex.commShift_of_whiskerLeft_Q θ ?_
  rw [show Functor.whiskerLeft DerivedCategory.Q θ =
    s.iso.hom ≫ Functor.whiskerRight η DerivedCategory.Q ≫ t.iso.inv from NatTrans.ext <| funext
      fun K => ((Iso.eq_comp_inv (t.iso.app K)).2 (h K)).trans (Category.assoc _ _ _)]
  infer_instance

/-- The step of a map of induced functors. -/
def derivedStep [F.Additive] [F'.Additive] (s : Induced F) (t : Induced F') {θ : F ⟶ F'}
    (hθ : NatTrans.CommShift θ ℤ) {η : s.functor ⟶ t.functor} (h : s.Maps t θ η) :
    FloerLinks.DerivedStep A B where
  G₀ := s.functor
  L := t.functor
  additive₀ := inferInstance
  additiveL := inferInstance
  exact₀ := s.shortExact
  exactL := t.shortExact
  η := η
  F₀ := F
  F₁ := F'
  commShift₀ := inferInstance
  commShift₁ := inferInstance
  additiveF₀ := inferInstance
  additiveF₁ := inferInstance
  γ₀ := s.iso
  γ₁ := t.iso
  maps₀ T x y := T.map_component _ _ s.connecting s.iso.hom x y
  mapsL T x y := T.map_component _ _ t.connecting t.iso.hom x y
  θ := θ
  commShiftθ := hθ
  compat K := (h K).symm

end Induced

end KhovanovStudies.KernelTransform

end
