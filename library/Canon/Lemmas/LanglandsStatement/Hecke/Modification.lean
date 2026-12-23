import Canon.ClassicalLanglands.GraphsComplement
import Canon.ClassicalLanglands.TorsorMap
import Canon.DerivedGeometry.SchemePoints
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points

/-!
# The modifications of a bundle

Let `x` be an `R`-point of `X^I` and `P` a torsor on `X_R`.  Over an algebra `A` under `R` a
modification of `P` is a torsor on `X_A` with an identification with `P` off the graphs of `x`.
The classes of modifications are a functor on algebras over `Spec R`: the fibre of the map `h'` of
the Hecke stack at `(P, x)`.

## Main definitions

* `ClassicalLanglands.paramTuple`, `ClassicalLanglands.offToBase`: the tuple and the complement of
  its graphs over an algebra under the parameters.
* `LanglandsStatement.Modification`: the modifications.
* `LanglandsStatement.Modification.IsPush`: one modification is the inverse image of another.
* `LanglandsStatement.modificationClasses`: the classes, with `modificationClassesProj`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open SchemeTorsor (MapOver)

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {I : Type u}
  {R : Type u} [CommRing R] [Algebra k R]
  {A : Type u} [CommRing A] [Algebra k A] {B : Type u} [CommRing B] [Algebra k B]
  (x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X))

/-- The tuple over an algebra under the parameters. -/
abbrev paramTuple (f : R →ₐ[k] A) : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X) :=
  fun j => algHomEquivSpec f ≫ x j

variable {x} in
/-- The tuples over a composite. -/
theorem paramTuple_comp {f : R →ₐ[k] A} {g : A →ₐ[k] B} {f' : R →ₐ[k] B} (hg : g.comp f = f')
    (j : I) : paramTuple x f' j = algHomEquivSpec g ≫ paramTuple x f j := by
  rw [← hg]
  exact (congrArg (· ≫ x j) (algHomEquivSpec_comp g f)).trans (Category.assoc _ _ _)

variable [Fintype I]

/-- The complement of the graphs over an algebra under the parameters maps to `X_R`. -/
def offToBase (f : R →ₐ[k] A) :
    graphsComplement (paramTuple x f) ⟶ X ⊗ (Spec (.of R)).asOver (Spec (.of k)) :=
  graphsComplementι (paramTuple x f) ≫ X ◁ algHomEquivSpec f

end ClassicalLanglands

open ClassicalLanglands

namespace LanglandsStatement

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Fintype I] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {R : Type u} [CommRing R] [Algebra k R]
  {A : Type u} [CommRing A] [Algebra k A] {B : Type u} [CommRing B] [Algebra k B]
  {C : Type u} [CommRing C] [Algebra k C]
  (x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X))

/-- The map of complements over a map of algebras under the parameters. -/
abbrev complementMap {f : R →ₐ[k] A} {f' : R →ₐ[k] B} {g : A →ₐ[k] B} (hg : g.comp f = f') :
    graphsComplement (paramTuple x f') ⟶ graphsComplement (paramTuple x f) :=
  graphsComplementMap (algHomEquivSpec g) _ _ (paramTuple_comp hg)

@[reassoc]
theorem complementMap_ι {f : R →ₐ[k] A} {f' : R →ₐ[k] B} {g : A →ₐ[k] B} (hg : g.comp f = f') :
    complementMap x hg ≫ graphsComplementι (paramTuple x f) =
      graphsComplementι (paramTuple x f') ≫ X ◁ algHomEquivSpec g :=
  graphsComplementMap_ι ..

@[reassoc]
theorem complementMap_toBase {f : R →ₐ[k] A} {f' : R →ₐ[k] B} {g : A →ₐ[k] B}
    (hg : g.comp f = f') : complementMap x hg ≫ offToBase x f = offToBase x f' := by
  rw [offToBase, offToBase, complementMap_ι_assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← algHomEquivSpec_comp, hg]

variable (P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k))))

variable (A) in
/-- A modification over `A` of the torsor `P` off the graphs of `x`. -/
structure Modification : Type (u + 1) where
  /-- The map of the parameters to `A`. -/
  map : R →ₐ[k] A
  /-- The torsor before the modification. -/
  source : SchemeTorsor G (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))
  /-- The identification with the torsor off the graphs. -/
  off : MapOver (graphsComplementι (paramTuple x map)) (P.pullback (offToBase x map)) source

/-- The map between the restrictions of the torsor to the complements. -/
def offMap {f : R →ₐ[k] A} {f' : R →ₐ[k] B} {g : A →ₐ[k] B} (hg : g.comp f = f') :
    MapOver (complementMap x hg) (P.pullback (offToBase x f')) (P.pullback (offToBase x f)) :=
  (MapOver.ofPullback P _).lift (.ofPullback P _) _ (complementMap_toBase x hg)

variable {x P}

/-- The map of restrictions lies over the torsor. -/
@[reassoc]
theorem offMap_hom_fst {f : R →ₐ[k] A} {f' : R →ₐ[k] B} {g : A →ₐ[k] B} (hg : g.comp f = f') :
    (offMap x P hg).hom ≫ P.pullbackFst (offToBase x f) = P.pullbackFst (offToBase x f') :=
  MapOver.lift_hom_fst ..

namespace Modification

/-- The modification `M'` is the inverse image of `M` along a map of algebras. -/
def IsPush (g : A →ₐ[k] B) (M : Modification A x P) (M' : Modification B x P) : Prop :=
  ∃ (hg : g.comp M.map = M'.map) (m : MapOver (X ◁ algHomEquivSpec g) M'.source M.source),
    M'.off.hom ≫ m.hom = (offMap x P hg).hom ≫ M.off.hom

/-- The inverse image of a modification. -/
def push (M : Modification A x P) (g : A →ₐ[k] B) : Modification B x P where
  map := g.comp M.map
  source := M.source.pullback (X ◁ algHomEquivSpec g)
  off := (MapOver.ofPullback M.source _).lift
    ((offMap x P rfl).compOver M.off (complementMap_ι x rfl)) _ rfl

theorem isPush_push (M : Modification A x P) (g : A →ₐ[k] B) : IsPush g M (M.push g) :=
  ⟨rfl, .ofPullback M.source _, MapOver.lift_hom_fst _ _ _ rfl⟩

omit [IsSeparated X.hom] in
theorem whiskerLeft_algHomEquivSpec_id :
    X ◁ algHomEquivSpec (AlgHom.id k A) = 𝟙 (X ⊗ (Spec (.of A)).asOver (Spec (.of k))) := by
  rw [algHomEquivSpec_id, MonoidalCategory.whiskerLeft_id]

theorem offMap_id {f : R →ₐ[k] A} (hg : (AlgHom.id k A).comp f = f) :
    (offMap x P hg).hom = 𝟙 _ := by
  refine (P.isPullback_pullbackFst (offToBase x f)).hom_ext ?_ ?_
  · exact (offMap_hom_fst hg).trans (Category.id_comp _).symm
  · rw [(offMap x P hg).isPullback.w, Category.id_comp]
    have : complementMap x hg = 𝟙 _ := graphsComplement.hom_ext (by
      rw [complementMap_ι, whiskerLeft_algHomEquivSpec_id, Category.id_comp, Category.comp_id])
    rw [this, Category.comp_id]

theorem offMap_comp {f : R →ₐ[k] A} {f' : R →ₐ[k] B} {f'' : R →ₐ[k] C} {g : A →ₐ[k] B}
    {g' : B →ₐ[k] C} (hg : g.comp f = f') (hg' : g'.comp f' = f'')
    (h : (g'.comp g).comp f = f'') :
    (offMap x P hg').hom ≫ (offMap x P hg).hom = (offMap x P h).hom := by
  refine (P.isPullback_pullbackFst (offToBase x f)).hom_ext ?_ ?_
  · rw [Category.assoc, offMap_hom_fst, offMap_hom_fst, offMap_hom_fst]
  · rw [Category.assoc, (offMap x P hg).isPullback.w,
      reassoc_of% (offMap x P hg').isPullback.w, (offMap x P h).isPullback.w]
    refine congrArg (_ ≫ ·) (graphsComplement.hom_ext ?_)
    rw [Category.assoc, complementMap_ι, complementMap_ι_assoc, complementMap_ι,
      ← MonoidalCategory.whiskerLeft_comp, ← algHomEquivSpec_comp]

theorem IsPush.refl (M : Modification A x P) : IsPush (AlgHom.id k A) M M :=
  ⟨AlgHom.id_comp _, .idMap M.source whiskerLeft_algHomEquivSpec_id, by
    rw [offMap_id, Category.id_comp, MapOver.idMap_hom, Category.comp_id]⟩

theorem IsPush.comp {g : A →ₐ[k] B} {g' : B →ₐ[k] C} {M : Modification A x P}
    {M' : Modification B x P} {M'' : Modification C x P} (h : IsPush g M M')
    (h' : IsPush g' M' M'') : IsPush (g'.comp g) M M'' := by
  obtain ⟨hg, m, hm⟩ := h
  obtain ⟨hg', m', hm'⟩ := h'
  refine ⟨by rw [AlgHom.comp_assoc, hg, hg'], m'.compOver m ?_, ?_⟩
  · rw [← MonoidalCategory.whiskerLeft_comp, ← algHomEquivSpec_comp]
  · show M''.off.hom ≫ m'.hom ≫ m.hom = _
    rw [reassoc_of% hm', hm, ← Category.assoc, offMap_comp]

theorem IsPush.unique {g : A →ₐ[k] B} {M : Modification A x P} {M' M'' : Modification B x P}
    (h : IsPush g M M') (h' : IsPush g M M'') : IsPush (AlgHom.id k B) M' M'' := by
  obtain ⟨hg, m, hm⟩ := h
  obtain ⟨hg', m', hm'⟩ := h'
  have hid : (AlgHom.id k B).comp M'.map = M''.map := by rw [AlgHom.id_comp, ← hg, hg']
  refine ⟨hid, m.lift m' _ (by rw [whiskerLeft_algHomEquivSpec_id, Category.id_comp]), ?_⟩
  apply m.isPullback.hom_ext
  · rw [Category.assoc, MapOver.lift_hom_fst, hm', Category.assoc, hm, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    exact ((offMap_comp hg hid (by rw [AlgHom.id_comp, hg'])).trans
      (by congr 2)).symm
  · rw [Category.assoc, (m.lift m' _ _).isPullback.w, reassoc_of% M''.off.isPullback.w,
      Category.assoc, M'.off.isPullback.w, reassoc_of% (offMap x P hid).isPullback.w,
      complementMap_ι]

theorem IsPush.symm {M M' : Modification A x P} (h : IsPush (AlgHom.id k A) M M') :
    IsPush (AlgHom.id k A) M' M :=
  h.unique (.refl M)

theorem IsPush.trans {M M' M'' : Modification A x P} (h : IsPush (AlgHom.id k A) M M')
    (h' : IsPush (AlgHom.id k A) M' M'') : IsPush (AlgHom.id k A) M M'' := by
  simpa using h.comp h'

theorem IsPush.of_iso {g : A →ₐ[k] B} {M N : Modification A x P} {M' : Modification B x P}
    (h : IsPush g N M') (e : IsPush (AlgHom.id k A) M N) : IsPush g M M' := by
  simpa using e.comp h

variable (A x P) in
/-- Two modifications are isomorphic when either is the inverse image of the other along the
identity. -/
instance setoid : Setoid (Modification A x P) where
  r := IsPush (AlgHom.id k A)
  iseqv := ⟨IsPush.refl, IsPush.symm, IsPush.trans⟩

end Modification

open Modification (IsPush)

variable (x P) in
/-- The classes of modifications of `P`, on algebras. -/
def modificationClasses : CommAlgCat.{u} k ⥤ Type (u + 1) where
  obj A := Quotient (Modification.setoid A x P)
  map {A B} g := TypeCat.ofHom (Quotient.lift (fun M ↦ ⟦M.push g.hom⟧) fun M N h ↦
    Quotient.sound ((M.isPush_push g.hom).unique ((N.isPush_push g.hom).of_iso h)))
  map_id A := by
    ext a
    induction a using Quotient.inductionOn with
    | _ M => exact Quotient.sound ((M.isPush_push _).unique (IsPush.refl M))
  map_comp {A B C} g g' := by
    ext a
    induction a using Quotient.inductionOn with
    | _ M =>
      exact Quotient.sound ((M.isPush_push _).unique
        ((M.isPush_push g.hom).comp ((M.push g.hom).isPush_push g'.hom)))

/-- A class maps to the class of an inverse image. -/
theorem modificationClasses_map_mk_eq_iff {A B : CommAlgCat.{u} k} {g : A ⟶ B}
    {M : Modification A x P} {M' : Modification B x P} :
    (modificationClasses x P).map g ⟦M⟧ = ⟦M'⟧ ↔ IsPush g.hom M M' := by
  refine ⟨fun h ↦ ?_, fun h ↦ Quotient.sound ((M.isPush_push g.hom).unique h)⟩
  simpa using (M.isPush_push g.hom).comp (Quotient.exact h)

variable (x P) in
/-- The map of the classes of modifications to the points of the parameters. -/
def modificationClassesProj :
    modificationClasses x P ⟶
      (Scheme.schemePoints (CommRingCat.of k)).obj ((Spec (.of R)).asOver (Spec (.of k))) ⋙
        uliftFunctor.{u + 1} where
  app A := TypeCat.ofHom (Quotient.lift (fun M ↦ ULift.up (algHomEquivSpec M.map))
    fun M N h ↦ by
      obtain ⟨hg, -⟩ := h
      rw [← hg, AlgHom.id_comp])
  naturality A B g := by
    ext a
    induction a using Quotient.inductionOn with
    | _ M => exact congrArg ULift.up ((algHomEquivSpec_comp g.hom M.map).trans
        (congrArg (· ≫ _) (Over.OverMorphism.ext rfl)))

end LanglandsStatement
