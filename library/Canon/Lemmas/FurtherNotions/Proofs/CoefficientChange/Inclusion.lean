/-
Changes of coefficients on factorisation homology and inclusions of surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.CoconeIso
import Canon.Lemmas.FurtherNotions.Proofs.CoefficientChange.InducedFunctor

/-!
# Changes of coefficients and inclusions of surfaces

Let `N` be an open part of a surface `M`.  The discs of `N` are discs of `M`, so the factorisation
homology of `N` has a functor to that of `M`, which takes the distinguished object of `N` to the one
of `M`.  It commutes with the functors that a braided functor `H : A ⥤ B` with the same twists
induces.  So the map that `H` gives on the endomorphisms of the distinguished object of `M` is known
on those that come from `N`.

## Main definitions

* `FurtherNotions.CoefficientChange.discsMap`: the discs of an open part as discs of the surface.
* `FurtherNotions.CoefficientChange.inclusionEnd`: the map of the endomorphisms of the distinguished
  objects that an inclusion gives.
* `FurtherNotions.CoefficientChange.changeEnd`: the map that a change of coefficients gives.

## Main results

* `FurtherNotions.CoefficientChange.changeEnd_inclusionEnd`: the two maps commute.
-/

open CategoryTheory Limits MonoidalCategory Canon Topology
open FactorizationHomology.Bridge (DiscSystem)
open FactorizationHomology.Bridge.DiscSystem (piMap disc discEquivalence comapFunctor)

noncomputable section

namespace FurtherNotions.CoefficientChange

universe w v u u' uD uM uN

variable {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M}
  {N : Type uN} [TopologicalSpace N] {o' : SurfaceOrientation N}

/-- The discs of a surface as discs of another one, along an open embedding that preserves the
orientations. -/
def discsMap (f : C(N, M)) (hf : IsOpenEmbedding f)
    (ho : ∀ (c : ℂ → N) (p : ℂ), o'.IsPositiveAt c p → o.IsPositiveAt (f ∘ c) p) :
    DiscSystem.Map (disc o') (disc o) where
  toMap r :=
    { toFun := fun e => ⟨f.comp e.1, hf.comp e.2.1, fun i z hz => by
        have h : discToPlane (fun w => (f.comp e.1) (i, w)) = f ∘ discToPlane fun w => e.1 (i, w) :=
          funext fun w => by
            unfold Function.comp discToPlane
            split_ifs <;> rfl
        exact h ▸ ho _ z (e.2.2 i z hz)⟩
      continuous_toFun :=
        (f.continuous_postcomp.comp continuous_subtype_val).subtype_mk _ }
  toMap_pre _ _ := rfl

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v} B]
  [MonoidalCategory A] [MonoidalCategory B] {k : Type w} [CommRing k] [BraidedCategory A]
  [BraidedCategory B] [BalancedBraided A] [BalancedBraided B] [Preadditive A] [Preadditive B]
  [Linear k A] [Linear k B] {D E : PresentableLinearCategory.{w, v, uD} k}
  (φ : DiscSystem.Map (disc o') (disc o))

/-- The values of a cocone at the images of the discs. -/
abbrev pullback : DiscCocone k A D o ⥤ DiscCocone k A D o' :=
  (discEquivalence o).inverse ⋙ comapFunctor φ ⋙ (discEquivalence o').functor

/-- An isomorphism of cocones followed by a functor. -/
def postcompHom {σ σ' : DiscCocone k A D o} (f : σ ⟶ σ') (Φ : D ⟶ E) :
    (σ.postcompFunctor E).obj Φ ⟶ (σ'.postcompFunctor E).obj Φ where
  iso r := Functor.isoWhiskerRight (f.iso r) ((Functor.whiskeringRight _ _ _).obj Φ.functor)
  relabel_comm g := by
    ext x X
    exact ((Φ.functor.map_comp _ _).symm.trans (congrArg Φ.functor.map
      (congr_app (congr_app (f.relabel_comm g) x) X))).trans (Φ.functor.map_comp _ _)
  fuse_comm r := by
    ext x X
    exact ((Φ.functor.map_comp _ _).symm.trans (congrArg Φ.functor.map
      (congr_app (congr_app (f.fuse_comm r) x) X))).trans (Φ.functor.map_comp _ _)
  unit_comm r := by
    ext x X
    exact ((Φ.functor.map_comp _ _).symm.trans (congrArg Φ.functor.map
      (congr_app (congr_app (f.unit_comm r) x) X))).trans (Φ.functor.map_comp _ _)

/-- Pullback commutes with functors. -/
def pullbackPostcomp (σ : DiscCocone k A D o) (Φ : D ⟶ E) :
    (((pullback φ).obj σ).postcompFunctor E).obj Φ ⟶
      (pullback φ).obj ((σ.postcompFunctor E).obj Φ) :=
  haveI := Φ.linear
  haveI := Φ.preservesColimits
  (discEquivalence o').functor.map
    (DiscSystem.Cocone.comapPostcompIso Φ.functor φ ((discEquivalence o).inverse.obj σ)).inv

/-- The value at no discs is the distinguished object. -/
def atNoDiscs (σ : DiscCocone k A D o) (e : DiscEmbeddings o 0) (X : Fin 0 → A) :
    σ.value.obj e X ≅ σ.distinguished :=
  σ.value.cast (Subtype.ext (ContinuousMap.ext fun p => p.1.elim0)) (Subsingleton.elim _ _)

variable {φ} in
/-- The map of the endomorphisms of the distinguished objects that the functor of an inclusion
gives. -/
def inclusionEnd {σ' : DiscCocone k A D o'} {σ : DiscCocone k A E o} {j : D ⟶ E}
    (ι : (σ'.postcompFunctor E).obj j ⟶ (pullback φ).obj σ) :
    End σ'.distinguished →* End σ.distinguished :=
  MonoidHom.comp (((ι.iso 0).app ⟨DiscEmbeddings.empty _⟩).app Fin.elim0 ≪≫
    atNoDiscs σ _ _).conj.toMonoidHom (j.functor.mapEnd σ'.distinguished)

variable {H : A ⥤ B} [H.Braided] [H.Additive] [H.Linear k] [PreservesColimitsOfSize.{v, v} H]
  (hH : ∀ a : A, H.map (BalancedBraided.twist a).hom = (BalancedBraided.twist (H.obj a)).hom)

/-- An isomorphism of cocones after a change of coefficients. -/
def restrictHom {τ τ' : DiscCocone k B D o} (f : τ ⟶ τ') : restrict hH τ ⟶ restrict hH τ' where
  iso r := Functor.isoWhiskerRight (f.iso r) ((Functor.whiskeringLeft _ _ _).obj (piMap H r))
  relabel_comm g := by
    ext x X
    exact congr_app (congr_app (f.relabel_comm g) x) ((piMap H _).obj X)
  fuse_comm r := by
    ext x X
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (((f.iso (r + 1)).hom.app x).naturality ((mergeIso H r).hom.app X))).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (congr_app (congr_app
          (f.fuse_comm r) x) ((piMap H _).obj X))).trans (Category.assoc _ _ _))))
  unit_comm r := by
    ext x X
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (((f.iso (r + 1)).hom.app x).naturality ((addUnitIso H r).hom.app X))).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (congr_app (congr_app
          (f.unit_comm r) x) ((piMap H _).obj X))).trans (Category.assoc _ _ _))))

/-- A change of coefficients commutes with functors. -/
def restrictPostcomp (τ : DiscCocone k B D o) (i : D ⟶ E) :
    ((restrict hH τ).postcompFunctor E).obj i ⟶ restrict hH ((τ.postcompFunctor E).obj i) where
  iso r := Iso.refl _
  relabel_comm g := by
    ext x X
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  fuse_comm r := by
    ext x X
    exact (Category.comp_id _).trans ((i.functor.map_comp _ _).trans (Category.id_comp _).symm)
  unit_comm r := by
    ext x X
    exact (Category.comp_id _).trans ((i.functor.map_comp _ _).trans (Category.id_comp _).symm)

/-- A change of coefficients commutes with pullback. -/
def pullbackRestrict (τ : DiscCocone k B D o) :
    (pullback φ).obj (restrict hH τ) ⟶ restrict hH ((pullback φ).obj τ) where
  iso r := Iso.refl _
  relabel_comm g := by
    ext x X
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    simp [comapFunctor, discEquivalence, DiscSystem.Cocone.comap, DiscSystem.Ops.pullback,
      restrict, relabel, DiscSystem.Map.preIso, eqToHom_app, eqToHom_map]
    rfl
  fuse_comm r := by
    ext x X
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    simp [comapFunctor, discEquivalence, DiscSystem.Cocone.comap, DiscSystem.Ops.pullback,
      restrict, fuse, DiscSystem.Map.preIso, eqToHom_app, eqToHom_map]
  unit_comm r := by
    ext x X
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    simp [comapFunctor, discEquivalence, DiscSystem.Cocone.comap, DiscSystem.Ops.pullback,
      restrict, unit, DiscSystem.Map.preIso, eqToHom_app, eqToHom_map]

/-- The map of the endomorphisms of the distinguished objects that a change of coefficients
gives. -/
def changeEnd {σ : DiscCocone k A D o} {τ : DiscCocone k B E o} {Φ : D ⟶ E}
    (ω : (σ.postcompFunctor E).obj Φ ⟶ restrict hH τ) :
    End σ.distinguished →* End τ.distinguished :=
  MonoidHom.comp (((ω.iso 0).app ⟨DiscEmbeddings.empty _⟩).app Fin.elim0 ≪≫
    atNoDiscs τ _ _).conj.toMonoidHom (Φ.functor.mapEnd σ.distinguished)

/-- Comparisons of the values at no discs agree with the one at the distinguished object. -/
theorem map_atNoDiscs {σ : DiscCocone k A D o'} {τ : DiscCocone k B E o} (Ψ : D ⟶ E)
    {a : DiscEmbeddings o' 0 → DiscEmbeddings o 0} {b : (Fin 0 → A) → (Fin 0 → B)}
    (θ : ∀ e X, Ψ.functor.obj (σ.value.obj e X) ⟶ τ.value.obj (a e) (b X))
    (e : DiscEmbeddings o' 0) (X : Fin 0 → A) :
    Ψ.functor.map (atNoDiscs σ e X).hom ≫ θ (DiscEmbeddings.empty _) Fin.elim0 ≫
      (atNoDiscs τ _ _).hom = θ e X ≫ (atNoDiscs τ _ _).hom := by
  obtain rfl : e = DiscEmbeddings.empty _ := Subtype.ext (ContinuousMap.ext fun p => p.1.elim0)
  obtain rfl : X = Fin.elim0 := Subsingleton.elim _ _
  exact (congrArg (· ≫ _) (Ψ.functor.map_id _)).trans (Category.id_comp _)

/-- **Changes of coefficients are natural for inclusions of surfaces.**  Let `σ'` and `τ'` be
cocones on an open part with values in the categories `D'` and `E'`, and let `σ` and `τ` be cocones
on the surface, with functors `D' ⟶ D` and `E' ⟶ E` of the inclusion.  On the endomorphisms of the
distinguished object that come from the open part, the map that a change of coefficients gives for
the surface is the map that it gives for the open part. -/
theorem changeEnd_inclusionEnd {φ : DiscSystem.Map (disc o') (disc o)}
    {D' E' : PresentableLinearCategory.{w, v, uD} k}
    {σ' : DiscCocone k A D' o'} (hσ' : σ'.IsFactorizationHomology)
    {σ : DiscCocone k A D o} {τ' : DiscCocone k B E' o'} {τ : DiscCocone k B E o}
    {j : D' ⟶ D} (ι : (σ'.postcompFunctor D).obj j ⟶ (pullback φ).obj σ)
    {i : E' ⟶ E} (κ : (τ'.postcompFunctor E).obj i ⟶ (pullback φ).obj τ)
    {Φ' : D' ⟶ E'} (ω' : (σ'.postcompFunctor E').obj Φ' ⟶ restrict hH τ')
    {Φ : D ⟶ E} (ω : (σ.postcompFunctor E).obj Φ ⟶ restrict hH τ) (f : End σ'.distinguished) :
    changeEnd hH ω (inclusionEnd ι f) = inclusionEnd κ (changeEnd hH ω' f) := by
  let c₁ : (σ'.postcompFunctor E).obj (j ≫ Φ) ⟶ restrict hH ((pullback φ).obj τ) :=
    postcompHom ι Φ ≫ pullbackPostcomp φ σ Φ ≫ (pullback φ).map ω ≫ pullbackRestrict φ hH τ
  let c₂ : (σ'.postcompFunctor E).obj (Φ' ≫ i) ⟶ restrict hH ((pullback φ).obj τ) :=
    postcompHom ω' i ≫ restrictPostcomp hH τ' i ≫ restrictHom hH κ
  have := hσ' E
  obtain ⟨η, hη⟩ := (σ'.postcompFunctor E).map_surjective (c₁ ≫ c₂.symm)
  have h : η.iso.hom.app σ'.distinguished ≫
      ((c₂.iso 0).hom.app ⟨DiscEmbeddings.empty _⟩).app Fin.elim0 =
        ((c₁.iso 0).hom.app ⟨DiscEmbeddings.empty _⟩).app Fin.elim0 :=
    (congrArg (· ≫ _) (congrArg (fun t : (σ'.postcompFunctor E).obj (j ≫ Φ) ⟶
      (σ'.postcompFunctor E).obj (Φ' ≫ i) =>
        ((t.iso 0).hom.app ⟨DiscEmbeddings.empty _⟩).app Fin.elim0) hη)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (congr_app ((c₂.iso 0).inv_hom_id_app _) _)).trans (Category.comp_id _)))
  have h₁ := map_atNoDiscs (τ := τ) (b := (piMap H 0).obj) Φ (fun e X =>
    ((ω.iso 0).hom.app ⟨e⟩).app X) (φ.toMap 0 (DiscEmbeddings.empty _)) Fin.elim0
  have h₂ := map_atNoDiscs (τ := τ) (a := φ.toMap 0) (b := id) i (fun e X =>
    ((κ.iso 0).hom.app ⟨e⟩).app X) (DiscEmbeddings.empty _) ((piMap H 0).obj Fin.elim0)
  have key : ∀ {P Q Z : E} {F : P ⟶ P} {F' : Q ⟶ Q} {e : P ⟶ Q} (t : P ≅ Z) (t' : Q ≅ Z),
      F ≫ e = e ≫ F' → e ≫ t'.hom = t.hom → t.inv ≫ F ≫ t.hom = t'.inv ≫ F' ≫ t'.hom := by
    intro P Q Z F F' e t t' hF ht
    rw [← ht, reassoc_of% hF, Iso.inv_comp_eq, ← ht]
    simp
  have conj : ∀ {C : PresentableLinearCategory.{w, v, uD} k} {Ψ : C ⟶ E} {P Q : C} {Z : E}
      (t : P ≅ Q) (s : Ψ.functor.obj Q ≅ Z) (f : P ⟶ P),
      s.inv ≫ Ψ.functor.map (t.inv ≫ f ≫ t.hom) ≫ s.hom =
        (Ψ.functor.mapIso t ≪≫ s).inv ≫ Ψ.functor.map f ≫ (Ψ.functor.mapIso t ≪≫ s).hom := by
    intros
    simp
  have map : ∀ {C : PresentableLinearCategory.{w, v, uD} k} {Ψ : C ⟶ E} {P P' Q : C} {X Y Z : E}
      {a : P ⟶ P'} {b : P' ⟶ Q} {c : Ψ.functor.obj Q ⟶ X} {d : X ⟶ Z} {a' : Ψ.functor.obj P' ⟶ Y}
      {d' : Y ⟶ Z}, Ψ.functor.map b ≫ c ≫ d = a' ≫ d' →
        Ψ.functor.map (a ≫ b) ≫ c ≫ d = (Ψ.functor.map a ≫ a') ≫ d' := by
    intro C Ψ P P' Q X Y Z a b c d a' d' h
    rw [Functor.map_comp, Category.assoc, h, Category.assoc]
  refine (conj (((ι.iso 0).app ⟨DiscEmbeddings.empty _⟩).app Fin.elim0 ≪≫ atNoDiscs σ _ _)
    (((ω.iso 0).app ⟨DiscEmbeddings.empty _⟩).app Fin.elim0 ≪≫ atNoDiscs τ _ _)
    (j.functor.map f)).trans ((key _ _ (η.iso.hom.naturality f) ?_).trans
      (conj (((ω'.iso 0).app ⟨DiscEmbeddings.empty _⟩).app Fin.elim0 ≪≫ atNoDiscs τ' _ _)
        (((κ.iso 0).app ⟨DiscEmbeddings.empty _⟩).app Fin.elim0 ≪≫ atNoDiscs τ _ _)
        (Φ'.functor.map f)).symm)
  refine ((congrArg (_ ≫ ·) (map h₂)).trans ?_).trans (map h₁).symm
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    ((congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.id_comp _).symm)).trans
      (h.trans (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))))))

end FurtherNotions.CoefficientChange

end
