import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Enlarged
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Extension

/-!
# Restriction of equivariant functors

Restriction along an equivariant functor `p` with contractible positive slices is an equivalence of
the nerves of the categories of equivariant functors. Its inverse is extension along `p`: a functor
maps to the extension of its restriction, and the restriction of an extension and the functor itself
both map to the extension along the identity.

* `FurtherProofs.MultifusionClassification.isWeakEquivalence_nerveMap_restrict`
-/

universe u v w v' w'

open CategoryTheory HigherFusion HigherCat

noncomputable section

namespace FurtherProofs.MultifusionClassification

open PositiveSlice

section

variable {Q : Type w'} [Category.{v'} Q] {τ : IdInvolution Q} (s : Sign τ)
  {P : Type max w' v'} [SmallCategory P] {σ : IdInvolution P} {p : P ⥤ Q}
  (hp : ∀ x, p.map (σ.app x) = τ.app (p.obj x))

/-- The sign of the values of an equivariant functor. -/
def Sign.pull : Sign σ where
  sign f := s.sign (p.map f)
  sign_pow f z := by rw [p.map_comp, IdInvolution.map_pow_small hp, s.sign_pow]
  sign_id x := by rw [p.map_id, s.sign_id]

/-- Equivariant functors preserve positive partners. -/
theorem Sign.map_abs {x y : P} (f : x ⟶ y) : p.map ((s.pull hp).abs f) = s.abs (p.map f) := by
  rw [abs, p.map_comp, IdInvolution.map_pow_small hp]
  rfl

/-- The slices of the identity functor are contractible. -/
theorem contracts_positiveSlice_id (a : Q) : Contracts (PositiveSlice s (𝟭 Q) a) :=
  ⟨⟨a, 𝟙 a, s.sign_id a⟩, Zigzag.of_inv {
    app := fun x => ⟨x.hom, Category.id_comp _⟩
    naturality := fun _ _ f => Subtype.ext ((Category.id_comp _).trans f.2.symm) }⟩

/-- The values of the slices of the identity functor. -/
def sliceMap (x : P) : PositiveSlice (s.pull hp) (𝟭 P) x ⥤ PositiveSlice s p (p.obj x) where
  obj y := ⟨y.right, p.map y.hom, y.sign_hom⟩
  map {y z} f := ⟨f.1, (p.map_comp _ _).symm.trans (congrArg p.map f.2)⟩

/-- The values of slices commute with precomposition. -/
theorem sliceMap_precompose {x x' : P} (u : x ⟶ x') :
    sliceMap s hp x' ⋙ precompose hp (p.map u) =
      precompose (s := s.pull hp) (p := 𝟭 P) (fun _ => rfl) u ⋙ sliceMap s hp x :=
  functor_ext (fun y => mk_eq ((congrArg s.abs (p.map_comp u y.hom).symm).trans
    (s.map_abs hp (u ≫ y.hom)).symm) _ _) fun {y z} f => by
      change f.1 ≫ σ.pow (s.sign (p.map u ≫ p.map y.hom) * s.sign (p.map u ≫ p.map z.hom)) _ =
        𝟙 _ ≫ (f.1 ≫ σ.pow (s.sign (p.map (u ≫ y.hom)) * s.sign (p.map (u ≫ z.hom))) _) ≫ 𝟙 _
      rw [p.map_comp, p.map_comp, Category.id_comp, Category.comp_id]

variable {V : Type w} [Category.{v} V] {θ : IdInvolution V}
  (S : SmallSections.{u, v, w, max w' v'} θ) [Small.{u} P] [LocallySmall.{u} P]
  [LocallySmall.{u} Q] (h : ∀ a, Contracts (PositiveSlice s p a))

/-- The values of a functor at the objects of a slice. -/
def sliceCone (G : Q ⥤ V) (a : Q) :
    (Functor.const (PositiveSlice s p a)).obj (G.obj a) ⟶ source s p a ⋙ p ⋙ G where
  app x := G.map x.hom
  naturality x y f := by
    change 𝟙 _ ≫ G.map y.hom = G.map x.hom ≫ G.map (p.map f.1)
    rw [Category.id_comp, ← G.map_comp, f.2]

/-- Equivariant functors map to the extension of their restriction. -/
def EquivariantFunctor.extendUnit : 𝟭 (EquivariantFunctor τ θ) ⟶
    EquivariantFunctor.restrict p θ hp ⋙ extend s hp S h where
  app G := ⟨{
    app a := S.const (h a) (sliceCone s G.obj a)
    naturality a a' u := (S.comp_const _ _ _).trans <| (congrArg (S.const (h a')) (by
      ext x
      change G.obj.map u ≫ G.obj.map x.hom = G.obj.map (s.abs (u ≫ x.hom)) ≫
        G.obj.map (p.map (σ.pow (s.sign (u ≫ x.hom)) x.right))
      rw [← G.obj.map_comp, ← G.obj.map_comp, IdInvolution.map_pow_small hp, s.abs_comp_pow])).trans
        (S.const_map _ _ _ _ _).symm }⟩
  naturality F G φ := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun a =>
    (S.comp_const _ _ _).trans <| (congrArg (S.const (h a)) (by
      ext x
      exact (φ.hom.naturality x.hom).symm)).trans (S.const_map _ _ _ _ _).symm

/-- The restriction of the extension maps to the extension along the identity functor. -/
def EquivariantFunctor.extendRestrict : extend s hp S h ⋙ EquivariantFunctor.restrict p θ hp ⟶
    extend (s.pull hp) (p := 𝟭 P) (fun _ => rfl) S (contracts_positiveSlice_id (s.pull hp)) where
  app F := ⟨{
    app x := S.map (h (p.obj x)) (contracts_positiveSlice_id (s.pull hp) x) (sliceMap s hp x)
      (𝟙 (source (s.pull hp) (𝟭 P) x ⋙ F.obj))
    naturality x x' u := (S.map_comp _ _ _ _ _ _ _).trans <|
      (S.map_congr _ _ (sliceMap_precompose s hp u) fun y => by
        change 𝟙 _ ≫ F.obj.map (σ.pow (s.sign (p.map u ≫ p.map y.hom)) _) ≫ 𝟙 _ =
          𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ F.obj.map (σ.pow (s.sign (p.map (u ≫ y.hom))) _)
        rw [p.map_comp]
        simp).trans (S.map_comp _ _ _ _ _ _ _).symm }⟩
  naturality F G φ := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun x =>
    (S.map_comp _ _ _ _ _ _ _).trans <| (S.map_congr _ _
      (show sliceMap s hp x ⋙ 𝟭 _ = 𝟭 _ ⋙ sliceMap s hp x from rfl) fun y => by
        change 𝟙 _ ≫ φ.hom.app y.right ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ φ.hom.app y.right
        simp).trans (S.map_comp _ _ _ _ _ _ _).symm

end

/-- **Restriction of equivariant functors** along a functor with contractible slices is an
equivalence of nerves. -/
theorem isWeakEquivalence_nerveMap_restrict {Q V : Type w} [Category.{v} Q] [Category.{v} V]
    {τ : IdInvolution Q} {θ : IdInvolution V} (S : Sections.{u} θ) (s : Sign τ) {P : Type max w v}
    [SmallCategory P] {σ : IdInvolution P} [Small.{u} P] [LocallySmall.{u} P] [LocallySmall.{u} Q]
    (p : P ⥤ Q) (hp : ∀ x, p.map (σ.app x) = τ.app (p.obj x))
    (h : ∀ a, Contracts (PositiveSlice s p a)) :
    IsWeakEquivalence (nerveMap (EquivariantFunctor.restrict p θ hp)) := by
  obtain ⟨S⟩ := nonempty_smallSections.{u, v, w, max w v} S
  refine isWeakEquivalence_of_homotopyInverse _ (nerveMap (EquivariantFunctor.extend s hp S h))
    (homotopyClass_nerveMap_eq (EquivariantFunctor.extendUnit s hp S h)).symm ?_
  exact (homotopyClass_nerveMap_eq (EquivariantFunctor.extendRestrict s hp S h)).trans
    (homotopyClass_nerveMap_eq (EquivariantFunctor.extendUnit (s.pull hp) (p := 𝟭 P)
      (fun _ => rfl) S (contracts_positiveSlice_id _))).symm

end FurtherProofs.MultifusionClassification
