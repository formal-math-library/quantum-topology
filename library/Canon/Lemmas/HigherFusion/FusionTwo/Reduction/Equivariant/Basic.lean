/-
The bicategory of equivariant objects of a weak action.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ActionSquares
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.ModificationAt
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Pointed
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Ways
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.MergeData

/-!
# Equivariant objects of a weak action

For pseudofunctors `T g` with transformations `T g ⋙ T h ⟶ T (g * h)` and associativity cells,
an equivariant object is an object `X` with equivalences `X ⟶ T g X` and invertible 2-cells that
merge two of them into one, coherently for three.  A 1-morphism is a 1-morphism with squares
that respect the merging cells; every compatible 2-morphism is allowed.

* `HigherFusion.Reduction.MergeData.Equivariant`: the bicategory.
* `HigherFusion.Reduction.MergeData.prodTrans`: the transformation of a merged pair.
* `HigherFusion.Reduction.MergeData.Mem`, `HigherFusion.Reduction.MergeData.mem_comp`,
  `HigherFusion.Reduction.MergeData.mem_of_retract`: the condition on 1-morphisms.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction.MergeData

variable {K : Type} [Mul K] {M : Type u} [Bicategory.{w, v} M] (D : MergeData K M)

/-- The composite of the two 1-morphisms of a pointed object and the merging 1-morphism. -/
abbrev prodPath (X : Pointed D.T) {g h u : K} (p : g * h = u) : X.obj ⟶ (D.T u).obj X.obj :=
  (X.pt h ≫ (D.T h).map (X.pt g)) ≫ D.mApp p X.obj

/-- The square of a 1-morphism over the merged pair. -/
def prodSquare {X Y : Pointed D.T} {g h u : K} (p : g * h = u) (f : X ⟶ Y) :
    f.hom ≫ D.prodPath Y p ≅ D.prodPath X p ≫ (D.T u).map f.hom :=
  pasteNat (pasteNat (f.sq h) ((D.T h).mapSquare (f.sq g))) ((D.m p).naturality f.hom)

/-- The transformation of a merged pair. -/
def prodTrans {g h u : K} (p : g * h = u) :
    Pointed.forget D.T ⟶ (Pointed.forget D.T).comp (D.T u) :=
  Pseudofunctor.reassocTrans
      (Pointed.ptTrans D.T h ≫ Pseudofunctor.StrongTrans.postWhisker (Pointed.ptTrans D.T g) (D.T h)) ≫
    Pseudofunctor.StrongTrans.preWhisker (Pointed.forget D.T) (D.m p)

/-- The naturality of the transformation of a merged pair. -/
theorem prodTrans_naturality {X Y : Pointed D.T} {g h u : K} (p : g * h = u) (f : X ⟶ Y) :
    (D.prodTrans p).naturality f = D.prodSquare p f := by
  refine (naturality_comp_eq_pasteNat _ _ f).trans
    (congrArg (fun z => pasteNat z ((D.m p).naturality f.hom)) ?_)
  exact naturality_comp_eq_pasteNat (Pointed.ptTrans D.T h)
    (Pseudofunctor.StrongTrans.postWhisker (Pointed.ptTrans D.T g) (D.T h)) f

/-- A pointed object whose 1-morphisms are equivalences, with merging cells, coherently for
three. -/
structure Equivariant extends Pointed D.T where
  /-- The 1-morphisms into the images are equivalences. -/
  pt_isEquivalence (g : K) : Bicategory.IsEquivalence (pt g)
  /-- The merging cells. -/
  μ {g h u : K} (p : g * h = u) : D.prodPath toPointed p ≅ pt u
  /-- The two ways of merging three agree. -/
  coherence {g h l u v n : K} (p : g * h = u) (q : h * l = v) (r : u * l = n) (s : g * v = n) :
    wayFirst (D.T l) (μ p) (μ r) =
      waySecond (D.α p q r s obj) ((D.m q).naturality (pt g)) (μ q) (μ s)

variable {D}

/-- The squares of a 1-morphism respect the merging cells. -/
def Mem (a b : D.Equivariant) (f : a.toPointed ⟶ b.toPointed) : Prop :=
  ∀ ⦃g h u : K⦄ (p : g * h = u),
    SquareComm (D.prodSquare p f) (f.sq u) (a.μ p).hom (b.μ p).hom

/-- The condition, with the squares as naturality cells of the two transformations. -/
theorem mem_iff {a b : D.Equivariant} {f : a.toPointed ⟶ b.toPointed} :
    Mem a b f ↔ ∀ ⦃g h u : K⦄ (p : g * h = u), SquareComm ((D.prodTrans p).naturality f)
      ((Pointed.ptTrans D.T u).naturality f) (a.μ p).hom (b.μ p).hom := by
  refine forall_congr' fun g => forall_congr' fun h => forall_congr' fun u =>
    forall_congr' fun p => ?_
  rw [prodTrans_naturality]
  rfl

/-- Identities respect the merging cells. -/
theorem mem_id (a : D.Equivariant) : Mem a a (𝟙 a.toPointed) :=
  mem_iff.2 fun _ _ u p => (D.prodTrans p).squareComm_id (Pointed.ptTrans D.T u) (a.μ p).hom

/-- Composites respect the merging cells. -/
theorem mem_comp {a b c : D.Equivariant} {f : a.toPointed ⟶ b.toPointed}
    {f' : b.toPointed ⟶ c.toPointed} (hf : Mem a b f) (hf' : Mem b c f') :
    Mem a c (f ≫ f') :=
  mem_iff.2 fun _ _ u p =>
    (D.prodTrans p).squareComm_comp (Pointed.ptTrans D.T u) (mem_iff.1 hf p) (mem_iff.1 hf' p)

/-- Retracts of 1-morphisms that respect the merging cells do so. -/
theorem mem_of_retract {a b : D.Equivariant} {f f' : a.toPointed ⟶ b.toPointed} (i : f ⟶ f')
    (r : f' ⟶ f) (hir : i ≫ r = 𝟙 f) (hf : Mem a b f') : Mem a b f :=
  mem_iff.2 fun _ _ u p =>
    (D.prodTrans p).squareComm_of_retract (Pointed.ptTrans D.T u) i r hir (mem_iff.1 hf p)

/-- 1-morphisms isomorphic to ones that respect the merging cells do so. -/
theorem mem_of_iso {a b : D.Equivariant} {f f' : a.toPointed ⟶ b.toPointed} (e : f ≅ f')
    (hf : Mem a b f') : Mem a b f :=
  mem_of_retract e.hom e.inv e.hom_inv_id hf

instance categoryStruct : CategoryStruct D.Equivariant where
  Hom a b := {f : a.toPointed ⟶ b.toPointed // Mem a b f}
  id a := ⟨𝟙 a.toPointed, mem_id a⟩
  comp f f' := ⟨f.1 ≫ f'.1, mem_comp f.2 f'.2⟩

instance homCategory (a b : D.Equivariant) : Category.{w} (a ⟶ b) where
  Hom f f' := f.1 ⟶ f'.1
  id f := 𝟙 f.1
  comp η θ := η ≫ θ
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

instance bicategory : Bicategory.{w, max w v} D.Equivariant where
  homCategory := homCategory
  whiskerLeft f _ _ η := f.1 ◁ η
  whiskerRight η h := η ▷ h.1
  associator f g h := ⟨(α_ f.1 g.1 h.1).hom, (α_ f.1 g.1 h.1).inv,
    (α_ f.1 g.1 h.1).hom_inv_id, (α_ f.1 g.1 h.1).inv_hom_id⟩
  leftUnitor f := ⟨(λ_ f.1).hom, (λ_ f.1).inv, (λ_ f.1).hom_inv_id, (λ_ f.1).inv_hom_id⟩
  rightUnitor f := ⟨(ρ_ f.1).hom, (ρ_ f.1).inv, (ρ_ f.1).hom_inv_id, (ρ_ f.1).inv_hom_id⟩
  whiskerLeft_id f g := Pointed.hom₂_ext (Bicategory.whiskerLeft_id f.1.hom g.1.hom)
  whiskerLeft_comp f _ _ _ η θ :=
    Pointed.hom₂_ext (Bicategory.whiskerLeft_comp f.1.hom η.1 θ.1)
  id_whiskerLeft η := Pointed.hom₂_ext (Bicategory.id_whiskerLeft η.1)
  comp_whiskerLeft f g _ _ η :=
    Pointed.hom₂_ext (Bicategory.comp_whiskerLeft f.1.hom g.1.hom η.1)
  id_whiskerRight f g := Pointed.hom₂_ext (Bicategory.id_whiskerRight f.1.hom g.1.hom)
  comp_whiskerRight η θ i :=
    Pointed.hom₂_ext (Bicategory.comp_whiskerRight η.1 θ.1 i.1.hom)
  whiskerRight_id η := Pointed.hom₂_ext (Bicategory.whiskerRight_id η.1)
  whiskerRight_comp η g h :=
    Pointed.hom₂_ext (Bicategory.whiskerRight_comp η.1 g.1.hom h.1.hom)
  whisker_assoc f _ _ η h := Pointed.hom₂_ext (Bicategory.whisker_assoc f.1.hom η.1 h.1.hom)
  whisker_exchange η θ := Pointed.hom₂_ext (Bicategory.whisker_exchange η.1 θ.1)
  pentagon f g h i := Pointed.hom₂_ext (Bicategory.pentagon f.1.hom g.1.hom h.1.hom i.1.hom)
  triangle f g := by exact Pointed.hom₂_ext (Bicategory.triangle f.1.hom g.1.hom)

namespace Equivariant

/-- An isomorphism from one of the underlying pointed 1-morphisms. -/
@[simps]
def isoMk {a b : D.Equivariant} {f f' : a ⟶ b} (e : f.1 ≅ f'.1) : f ≅ f' :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

variable (D) in
/-- The underlying objects. -/
def forget : D.Equivariant ⥤ᵖ M where
  obj a := a.obj
  map f := f.1.hom
  map₂ η := η.1
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_whisker_right _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_associator f g h := (Pointed.forget D.T).map₂_associator f.1 g.1 h.1
  map₂_left_unitor f := (Pointed.forget D.T).map₂_left_unitor f.1
  map₂_right_unitor f := (Pointed.forget D.T).map₂_right_unitor f.1

end Equivariant

end HigherFusion.Reduction.MergeData
