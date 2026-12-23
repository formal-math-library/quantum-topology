import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.FirstNeighbourhood
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Transport of points along close points

A transport on a scheme `Z` over `X` carries a point of `Z` over a point of `X` to one over
every point related to it, functorially and transitively; the first order kind only uses the
first neighbourhood of the diagonal, as a connection does. Over an affine chart a transport on an
affine morphism is a crystal structure on its algebra of functions.

## Main definitions

* `DeRhamCrystal.Transport`, `DeRhamCrystal.FirstTransport`: the two kinds of transport.
* `DeRhamCrystal.IsCloseIn`: close points in a chart.

## Main results

* `DeRhamCrystal.exists_affine_model`: the algebra of an affine morphism over a chart.
* `DeRhamCrystal.Transport.exists_crystal`: transports are crystals on the model.
* `DeRhamCrystal.Crystal.exists_transport`: crystals on the model are transports.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd firstDiag)

namespace DeRhamCrystal

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))}

/-- A transport on `Z` over `X` along related points of `X`. -/
@[ext]
structure Transport (π : Z ⟶ X) (R : ∀ (T : Type u) [CommRing T] [Algebra k T],
    ((Spec (.of T)).asOver (Spec (.of k)) ⟶ X) →
      ((Spec (.of T)).asOver (Spec (.of k)) ⟶ X) → Prop) where
  /-- The point over `b` related to `p`. -/
  map : ∀ {T : Type u} [CommRing T] [Algebra k T] (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z)
    (b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X), R T (p ≫ π) b →
      ((Spec (.of T)).asOver (Spec (.of k)) ⟶ Z)
  /-- It lies over `b`. -/
  map_proj : ∀ {T : Type u} [CommRing T] [Algebra k T] (p) (b) (h : R T (p ≫ π) b),
    map p b h ≫ π = b
  /-- It is functorial. -/
  comp_map : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
    (φ : T →ₐ[k] T') (p) (b) (h : R T (p ≫ π) b) (h'),
    algHomEquivSpec φ ≫ map p b h = map (algHomEquivSpec φ ≫ p) (algHomEquivSpec φ ≫ b) h'
  /-- Over the same point nothing moves. -/
  map_self : ∀ {T : Type u} [CommRing T] [Algebra k T] (p) (h : R T (p ≫ π) (p ≫ π)),
    map p (p ≫ π) h = p
  /-- It is transitive. -/
  map_map : ∀ {T : Type u} [CommRing T] [Algebra k T] (p) (b b') (h : R T (p ≫ π) b) (h') (h''),
    map (map p b h) b' h' = map p b' h''

/-- A transport along the first neighbourhood of the diagonal, from the second point to the
first. -/
structure FirstTransport [IsSeparated X.hom] (π : Z ⟶ X) where
  /-- The point over the first projection related to a point over the second. -/
  map : ∀ {T : Type u} [CommRing T] [Algebra k T]
    (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ firstOver X)
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z), p ≫ π = c ≫ firstSnd X →
      ((Spec (.of T)).asOver (Spec (.of k)) ⟶ Z)
  /-- It lies over the first projection. -/
  map_proj : ∀ {T : Type u} [CommRing T] [Algebra k T]
    (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ firstOver X) (p) (h),
    map c p h ≫ π = c ≫ firstFst X
  /-- It is functorial. -/
  comp_map : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
    (φ : T →ₐ[k] T') (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ firstOver X) (p) (h) (h'),
    algHomEquivSpec φ ≫ map c p h = map (algHomEquivSpec φ ≫ c) (algHomEquivSpec φ ≫ p) h'
  /-- On the diagonal nothing moves. -/
  map_diag : ∀ {T : Type u} [CommRing T] [Algebra k T]
    (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X) (p) (h : p ≫ π = (a ≫ firstDiag X) ≫ firstSnd X),
    map (a ≫ firstDiag X) p h = p

variable {π : Z ⟶ X} {R R' : ∀ (T : Type u) [CommRing T] [Algebra k T],
    ((Spec (.of T)).asOver (Spec (.of k)) ⟶ X) →
      ((Spec (.of T)).asOver (Spec (.of k)) ⟶ X) → Prop}

/-- The value depends only on the two points. -/
theorem Transport.map_congr (τ : Transport π R) {T : Type u} [CommRing T] [Algebra k T]
    {p p' : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z}
    {b b' : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X} (hp : p = p') (hb : b = b') {h h'} :
    τ.map p b h = τ.map p' b' h' := by
  subst hp hb; rfl

/-- Restriction to fewer pairs. -/
def Transport.restrict (τ : Transport π R)
    (hR : ∀ (T : Type u) [CommRing T] [Algebra k T] (a b), R' T a b → R T a b) :
    Transport π R' where
  map p b h := τ.map p b (hR _ _ _ h)
  map_proj p b _ := τ.map_proj p b _
  comp_map φ p b _ _ := τ.comp_map φ p b _ _
  map_self p _ := τ.map_self p _
  map_map p b b' _ _ _ := τ.map_map p b b' _ _ _

/-- A transport extends first order data if it agrees with them wherever both are defined. -/
def Transport.Extends [IsSeparated X.hom] (τ : Transport π R) (τ₁ : FirstTransport π) : Prop :=
  ∀ {T : Type u} [CommRing T] [Algebra k T]
    (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ firstOver X) (p) (hp : p ≫ π = c ≫ firstSnd X)
    (h : R T (p ≫ π) (c ≫ firstFst X)), τ.map p (c ≫ firstFst X) h = τ₁.map c p hp

variable {S : Type u} [CommRing S] [Algebra k S]
  (j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X)

/-- Two close points, the first of which lies in the chart. -/
def IsCloseIn (T : Type u) [CommRing T] [Algebra k T]
    (a b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X) : Prop :=
  IsClose a b ∧ ∃ f : S →ₐ[k] T, algHomEquivSpec f ≫ j = a

/-- **An affine morphism has a model over an affine chart.** -/
theorem exists_affine_model (π : Z ⟶ X) [IsAffineHom π.left] :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra S A)
      (_ : IsScalarTower k S A) (q : (Spec (.of A)).asOver (Spec (.of k)) ⟶ Z),
      IsPullback q (algHomEquivSpec (IsScalarTower.toAlgHom k S A)) π j := by
  let j₀ : Spec (.of S) ⟶ X.left := j.left
  let W := pullback π.left j₀
  let f : W ⟶ Spec (.of S) := pullback.snd π.left j₀
  have : IsAffineHom f := inferInstanceAs (IsAffineHom (pullback.snd π.left j₀))
  have : IsAffine W := isAffine_of_isAffineHom f
  let φ : CommRingCat.of S ⟶ Γ(W, ⊤) := (Scheme.ΓSpecIso (.of S)).inv ≫ f.appTop
  let _ : Algebra S Γ(W, ⊤) := φ.hom.toAlgebra
  let _ : Algebra k Γ(W, ⊤) := (φ.hom.comp (algebraMap k S)).toAlgebra
  have : IsScalarTower k S Γ(W, ⊤) := .of_algebraMap_eq fun _ ↦ rfl
  have hφ : W.isoSpec.inv ≫ f = Spec.map φ :=
    (Scheme.isoSpec_inv_naturality f).symm.trans
      ((congrArg (Spec.map f.appTop ≫ ·) (Scheme.isoSpec_Spec_inv _)).trans
        (Spec.map_comp _ _).symm)
  have hq : (W.isoSpec.inv ≫ pullback.fst π.left j₀) ≫ Z.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k Γ(W, ⊤))) := by
    rw [← Over.w π, Category.assoc, pullback.condition_assoc, ← Category.assoc, hφ]
    exact ((congrArg (Spec.map φ ≫ ·) (Over.w j)).trans
      (Spec.map_comp (CommRingCat.ofHom (algebraMap k S)) φ).symm)
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance,
    Over.homMk (W.isoSpec.inv ≫ pullback.fst π.left j₀) hq,
    IsPullback.of_map (Over.forget _) (Over.OverMorphism.ext ?_) ?_⟩
  · refine Eq.trans ?_ (congrArg (· ≫ j₀) hφ)
    exact (Category.assoc _ _ _).trans
      ((congrArg (W.isoSpec.inv ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm)
  · exact IsPullback.of_iso (IsPullback.of_hasPullback π.left j₀) W.isoSpec (Iso.refl _)
      (Iso.refl _) (Iso.refl _)
      ((Category.comp_id _).trans (Iso.hom_inv_id_assoc W.isoSpec _).symm)
      ((Category.comp_id _).trans ((Iso.hom_inv_id_assoc W.isoSpec f).symm.trans
        (congrArg (W.isoSpec.hom ≫ ·) hφ)))
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)

variable {A : Type u} [CommRing A] [Algebra k A] [Algebra S A] [IsScalarTower k S A]
  {q : (Spec (.of A)).asOver (Spec (.of k)) ⟶ Z} {j}
  (hA : IsPullback q (algHomEquivSpec (IsScalarTower.toAlgHom k S A)) π j)

include hA in
/-- A point of `Z` over a point of the chart is a point of the model. -/
theorem exists_model_point {T : Type u} [CommRing T] [Algebra k T]
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z) (f : S →ₐ[k] T)
    (hp : p ≫ π = algHomEquivSpec f ≫ j) :
    ∃ F : A →ₐ[k] T, algHomEquivSpec F ≫ q = p ∧ base k S A F = f := by
  refine ⟨algHomEquivSpec.symm (hA.lift p _ hp), ?_, algHomEquivSpec.injective ?_⟩
  · rw [Equiv.apply_symm_apply]
    exact hA.lift_fst _ _ _
  · rw [base, algHomEquivSpec_comp, Equiv.apply_symm_apply]
    exact hA.lift_snd _ _ _

include hA in
/-- The point of the chart under a point of the model. -/
theorem model_proj {T : Type u} [CommRing T] [Algebra k T] (F : A →ₐ[k] T) :
    (algHomEquivSpec F ≫ q) ≫ π = algHomEquivSpec (base k S A F) ≫ j := by
  rw [base, algHomEquivSpec_comp, Category.assoc, Category.assoc, hA.w]

include hA in
/-- Points of the model with the same image in `Z` and in the chart agree. -/
theorem model_ext {T : Type u} [CommRing T] [Algebra k T] {F F' : A →ₐ[k] T}
    (h : algHomEquivSpec F ≫ q = algHomEquivSpec F' ≫ q)
    (hb : base k S A F = base k S A F') : F = F' := by
  refine algHomEquivSpec.injective (hA.hom_ext h ?_)
  rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
  exact congrArg algHomEquivSpec hb

variable [IsOpenImmersion j.left]

include hA in
/-- A close pair of points of the chart. -/
theorem isCloseIn_model {T : Type u} [CommRing T] [Algebra k T] {F : A →ₐ[k] T} {g : S →ₐ[k] T}
    (h : IsNilClose (base k S A F) g) :
    IsCloseIn j T ((algHomEquivSpec F ≫ q) ≫ π) (algHomEquivSpec g ≫ j) := by
  rw [model_proj hA]
  exact ⟨(isClose_comp_iff j).2 h, _, rfl⟩

include hA in
/-- **A transport in a chart is a crystal on the model.** -/
theorem Transport.exists_crystal (τ : Transport π (IsCloseIn j)) :
    ∃ c : Crystal k S A, ∀ {T : Type u} [CommRing T] [Algebra k T] (F : A →ₐ[k] T)
      (g : S →ₐ[k] T) (h : IsNilClose (base k S A F) g),
      algHomEquivSpec (c.map F g h) ≫ q =
        τ.map (algHomEquivSpec F ≫ q) (algHomEquivSpec g ≫ j) (isCloseIn_model hA h) := by
  have key : ∀ (T : Type u) [CommRing T] [Algebra k T] (F : A →ₐ[k] T) (g : S →ₐ[k] T)
      (h : IsNilClose (base k S A F) g), ∃ G : A →ₐ[k] T, algHomEquivSpec G ≫ q =
        τ.map (algHomEquivSpec F ≫ q) (algHomEquivSpec g ≫ j) (isCloseIn_model hA h) ∧
          base k S A G = g := fun T _ _ F g h =>
    exists_model_point hA _ g (τ.map_proj _ _ _)
  choose G hG hGb using key
  refine ⟨{
    map := fun {T} _ _ F g h => G T F g h
    base_map := fun {T} _ _ F g h => hGb T F g h
    comp_map := fun {T T'} _ _ _ _ φ F g h h' => model_ext hA ?_ ?_
    map_self := fun {T} _ _ F h => model_ext hA ?_ (hGb ..)
    map_map := fun {T} _ _ F g g' h h' h'' => model_ext hA ?_ ((hGb ..).trans (hGb ..).symm) },
    fun {T} _ _ F g h => hG T F g h⟩
  · rw [algHomEquivSpec_comp_assoc, hG, hG, τ.comp_map φ _ _ _ (by
      rw [← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc]
      exact isCloseIn_model hA h')]
    exact τ.map_congr (algHomEquivSpec_comp_assoc _ _ _).symm
      (algHomEquivSpec_comp_assoc _ _ _).symm
  · rw [hGb, base, AlgHom.comp_assoc]
    exact congrArg φ.comp (hGb T F g h)
  · rw [hG]
    refine (τ.map_congr rfl (model_proj hA F).symm (h' := ?_)).trans (τ.map_self _ _)
    rw [model_proj hA]
    exact ⟨.refl _, _, rfl⟩
  · refine (hG ..).trans (Eq.trans ?_ (hG ..).symm)
    refine (τ.map_congr (hG T F g h) rfl (h' := ?_)).trans (τ.map_map _ _ _ _ _ _)
    rw [τ.map_proj]
    refine ⟨(isClose_comp_iff j).2 ?_, g, rfl⟩
    simpa [hGb] using h'

include hA in
/-- **A crystal on the model is a transport in the chart.** -/
theorem Crystal.exists_transport (c : Crystal k S A) :
    ∃ τ : Transport π (IsCloseIn j), ∀ {T : Type u} [CommRing T] [Algebra k T] (F : A →ₐ[k] T)
      (g : S →ₐ[k] T) (h : IsNilClose (base k S A F) g) h',
      τ.map (algHomEquivSpec F ≫ q) (algHomEquivSpec g ≫ j) h' =
        algHomEquivSpec (c.map F g h) ≫ q := by
  have : Mono j := Over.mono_of_mono_left j
  have key : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z) b (_ : IsCloseIn j T (p ≫ π) b),
      ∃ (F : A →ₐ[k] T) (g : S →ₐ[k] T) (_ : IsNilClose (base k S A F) g),
        algHomEquivSpec F ≫ q = p ∧ algHomEquivSpec g ≫ j = b := fun T _ _ p b h => by
    obtain ⟨hc, f, hf⟩ := h
    obtain ⟨g, rfl⟩ := hc.exists_comp_eq j ⟨f, hf⟩
    obtain ⟨F, rfl, rfl⟩ := exists_model_point hA p f hf.symm
    rw [← hf, isClose_comp_iff] at hc
    exact ⟨F, g, hc, rfl, rfl⟩
  choose F g hn hF hg using key
  have huniq : ∀ (T : Type u) [CommRing T] [Algebra k T] p b h (F' : A →ₐ[k] T)
      (g' : S →ₐ[k] T) (h' : IsNilClose (base k S A F') g'),
      algHomEquivSpec F' ≫ q = p → algHomEquivSpec g' ≫ j = b →
        c.map (F T p b h) (g T p b h) (hn T p b h) = c.map F' g' h' :=
    fun T _ _ p b h F' g' h' hp hb => by
    refine c.map_congr (model_ext hA ((hF T p b h).trans hp.symm) ?_)
      (algHomEquivSpec.injective ((cancel_mono j).1 ((hg T p b h).trans hb.symm)))
    refine algHomEquivSpec.injective ((cancel_mono j).1 ?_)
    rw [← model_proj hA, ← model_proj hA, hF, hp]
  refine ⟨{
    map := fun {T} _ _ p b h => algHomEquivSpec (c.map _ _ (hn T p b h)) ≫ q
    map_proj := fun {T} _ _ p b h => by rw [model_proj hA, c.base_map, hg]
    comp_map := fun {T T'} _ _ _ _ φ p b h h' => ?_
    map_self := fun {T} _ _ p h => ?_
    map_map := fun {T} _ _ p b b' h h' h'' => ?_ }, fun {T} _ _ F' g' h h' => ?_⟩
  · have hn' : IsNilClose (base k S A (φ.comp (F T p b h))) (φ.comp (g T p b h)) := by
      simpa [base, AlgHom.comp_assoc] using (hn T p b h).comp φ
    rw [huniq T' _ _ h' (φ.comp (F T p b h)) (φ.comp (g T p b h)) hn'
      (by rw [algHomEquivSpec_comp_assoc, hF]) (by rw [algHomEquivSpec_comp_assoc, hg]),
      ← algHomEquivSpec_comp_assoc, c.comp_map φ _ _ _ hn']
  · rw [huniq T p _ h _ _ (IsNilClose.refl _) (hF T p _ h) (by rw [← model_proj hA, hF]),
      c.map_self, hF]
  · have hn' : IsNilClose (base k S A (F T p b h)) (g T _ b' h') := by
      have := hn T _ b' h'
      rw [show base k S A (F T (algHomEquivSpec (c.map _ _ (hn T p b h)) ≫ q) b' h') =
        g T p b h from algHomEquivSpec.injective ((cancel_mono j).1 (by
          rw [← model_proj hA, hF, model_proj hA, c.base_map]))] at this
      exact (hn T p b h).trans this
    rw [huniq T _ b' h' (c.map _ _ (hn T p b h)) (g T _ b' h') (by
        rw [c.base_map]; exact (hn T p b h).symm.trans hn') rfl (hg ..),
      c.map_map _ _ _ _ _ hn', huniq T p b' h'' _ _ hn' (hF ..) (hg ..)]
  · change algHomEquivSpec (c.map _ _ (hn T _ _ h')) ≫ q = _
    rw [huniq T _ _ h' F' g' h rfl rfl]

end DeRhamCrystal
