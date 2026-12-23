import Canon.ClassicalLanglands.BunStack
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Induced
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.InducedExists
import Canon.FurtherNotions.BorelBundle
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-!
# The bundles induced from a fixed torsor

An affine group over a field that has a torsor on a nonempty scheme is locally of finite
presentation, so torsors of other groups induce torsors of it. Inducing the inverse images of a
fixed torsor on `X` gives a functor on the bundles over algebras that keeps only the algebra.

## Main definitions

* `ClassicalLanglands.BunPoint.inducedFixed`: the functor that replaces a bundle by the one induced
  from a fixed torsor.
* `HopfAlgebra.BorelTorus.inducedFromTorus`: its case of a fixed torus bundle.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits MorphismProperty Opposite

namespace AlgebraicGeometry.SchemeTorsor

section Field

variable {k : Type u} [Field k] {T G Y : Over (Spec (CommRingCat.of k))} [GrpObj T] [GrpObj G]

/-- A group over a field with a torsor on a nonempty scheme is locally of finite presentation. -/
theorem locallyOfFinitePresentation_hom [Nonempty Y.left] (E : SchemeTorsor G Y) :
    LocallyOfFinitePresentation G.hom := by
  have hfst : LocallyOfFinitePresentation (fst E.tot G).left :=
    of_isPullback (E.isPullback.map (Over.forget _)) E.locallyOfFinitePresentation
  obtain ⟨e, -⟩ := E.surjective.surj (Classical.arbitrary Y.left)
  obtain ⟨U, hU, he, -⟩ := exists_isAffineOpen_mem_and_subset (x := e) (U := ⊤) (by simp)
  have : IsAffine U := hU
  have : Nonempty U := ⟨⟨e, he⟩⟩
  have H : IsPullback (fst E.tot G).left (snd E.tot G).left E.tot.hom G.hom :=
    IsPullback.of_hasPullback _ _
  have H' := (IsPullback.of_hasPullback U.ι (fst E.tot G).left).paste_vert H
  refine of_isPullback_of_descendsAlong (P := @LocallyOfFinitePresentation)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) H' ⟨⟨?_, ?_⟩, ?_⟩
    (of_isPullback (IsPullback.of_hasPullback U.ι (fst E.tot G).left).flip hfst)
  · exact ⟨fun x => ⟨⟨e, he⟩, Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
  · show Flat (U.ι ≫ E.tot.hom)
    infer_instance
  · show QuasiCompact (U.ι ≫ E.tot.hom)
    infer_instance

/-- Torsors can be induced to an affine group over a field that has a torsor on their base. -/
theorem exists_induced_of_torsor (π : T ⟶ G) [IsMonHom π] [IsAffineHom G.hom]
    (E : SchemeTorsor T Y) (E' : SchemeTorsor G Y) :
    ∃ (Q : SchemeTorsor G Y) (t : E.tot ⟶ Q.tot), t ≫ Q.proj = E.proj ∧
      E.act ≫ t = lift (fst E.tot T ≫ t) (snd E.tot T ≫ π) ≫ Q.act := by
  rcases isEmpty_or_nonempty Y.left with hY | hY
  · have h : IsEmpty E.tot.left := ⟨fun x => hY.false (E.proj.left x)⟩
    have h' : IsEmpty (E.tot ⊗ T).left := ⟨fun x => h.false ((fst E.tot T).left x)⟩
    exact ⟨E', Over.homMk (isInitialOfIsEmpty.to _) (isInitialOfIsEmpty.hom_ext _ _),
      Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _),
      Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)⟩
  · have := E'.locallyOfFinitePresentation_hom
    exact E.exists_induced_of_monHom π

end Field

/-- A map of torsors extends to the torsors induced from them. -/
theorem existsUnique_mapOver_induced {B : Scheme.{u}} {T G Y Y' : Over B} [GrpObj T] [GrpObj G]
    (π : T ⟶ G) {E : SchemeTorsor T Y} {E' : SchemeTorsor T Y'} {Q : SchemeTorsor G Y}
    {Q' : SchemeTorsor G Y'} {t : E.tot ⟶ Q.tot} {t' : E'.tot ⟶ Q'.tot}
    (h : t ≫ Q.proj = E.proj ∧ E.act ≫ t = lift (fst E.tot T ≫ t) (snd E.tot T ≫ π) ≫ Q.act)
    (h' : t' ≫ Q'.proj = E'.proj ∧
      E'.act ≫ t' = lift (fst E'.tot T ≫ t') (snd E'.tot T ≫ π) ≫ Q'.act)
    {f : Y' ⟶ Y} (m : MapOver f E' E) :
    ∃! θ : MapOver f Q' Q, t' ≫ θ.hom = m.hom ≫ t := by
  obtain ⟨θ, ⟨h₁, h₂, h₃⟩, hu⟩ := existsUnique_induced_desc π t' h'.1 h'.2 (q := f) (F := Q)
    (m.hom ≫ t) (by rw [Category.assoc, h.1, m.isPullback.w]) (by
      rw [reassoc_of% m.act_hom, h.2, comp_lift_assoc]
      simp)
  exact ⟨⟨θ, isPullback_of_equivariant θ h₂ h₃, h₃⟩, h₁,
    fun θ' h => MapOver.ext (hu θ'.hom ⟨h, θ'.isPullback.w, θ'.act_hom⟩)⟩

end AlgebraicGeometry.SchemeTorsor

namespace ClassicalLanglands.BunPoint

open AlgebraicGeometry SchemeTorsor

variable {k : Type u} [Field k] {X T G : Over (Spec (CommRingCat.of k))} [GrpObj T] [GrpObj G]

/-- The map between the inverse images of a torsor on `X` over a map of algebras. -/
def constantMap (F : SchemeTorsor T X) {R R' : CommAlgCat.{u} k} (f : R ⟶ R') :
    MapOver (X ◁ (algSpec (.of k)).map f.op) (F.pullback (fst X ((algSpec (.of k)).obj (op R'))))
      (F.pullback (fst X ((algSpec (.of k)).obj (op R)))) :=
  (MapOver.ofPullback F _).lift (MapOver.ofPullback F _) _ (whiskerLeft_fst _ _)

theorem constantMap_id (F : SchemeTorsor T X) (R : CommAlgCat.{u} k) :
    (constantMap F (𝟙 R)).hom = 𝟙 _ :=
  (MapOver.ofPullback F _).isPullback.hom_ext
    ((MapOver.lift_hom_fst _ _ _ _).trans (Category.id_comp _).symm)
    ((constantMap F (𝟙 R)).isPullback.w.trans (by simp))

theorem constantMap_comp (F : SchemeTorsor T X) {R R' R'' : CommAlgCat.{u} k} (f : R ⟶ R')
    (g : R' ⟶ R'') :
    (constantMap F (f ≫ g)).hom = (constantMap F g).hom ≫ (constantMap F f).hom := by
  refine (MapOver.ofPullback F _).isPullback.hom_ext ?_ ?_
  · simp [constantMap, MapOver.lift_hom_fst]
  · simp [(constantMap F (f ≫ g)).isPullback.w, reassoc_of% (constantMap F g).isPullback.w,
      (constantMap F f).isPullback.w]

variable (π : T ⟶ G) [IsMonHom π] [IsAffineHom G.hom] (F : SchemeTorsor T X)

/-- The functor that replaces a bundle by the one induced from a fixed torsor on `X`. -/
def inducedFixed : BunPoint X G ⥤ BunPoint X G :=
  let Q (A : BunPoint X G) := exists_induced_of_torsor π (F.pullback (fst X _)) A.torsor
  let θ {A A' : BunPoint X G} (f : A.algebra ⟶ A'.algebra) :=
    existsUnique_mapOver_induced π (Q A).choose_spec.choose_spec (Q A').choose_spec.choose_spec
      (constantMap F f)
  { obj A := ⟨A.algebra, (Q A).choose⟩
    map m := ⟨m.map, (θ m.map).choose⟩
    map_id A := Hom.ext rfl <| congrArg MapOver.hom <|
      (θ (𝟙 A.algebra)).unique (θ _).choose_spec.1 <| (Category.comp_id _).trans <|
        (Category.id_comp _).symm.trans <| congrArg (· ≫ _) (constantMap_id F _).symm
    map_comp m n := Hom.ext rfl <| congrArg MapOver.hom <|
      (θ (m.map ≫ n.map)).unique (θ _).choose_spec.1 <|
        (Category.assoc _ _ _).symm.trans <| ((θ n.map).choose_spec.1 =≫ _).trans <|
          (Category.assoc _ _ _).trans <| (_ ≫= (θ m.map).choose_spec.1).trans <|
            (Category.assoc _ _ _).symm.trans <| congrArg (· ≫ _) (constantMap_comp F _ _).symm }

/-- The bundles induced from a fixed torsor depend on the map of algebras alone. -/
theorem inducedFixed_map_congr {A A' : BunPoint X G} {m n : A ⟶ A'} (h : m.map = n.map) :
    (inducedFixed π F).map m = (inducedFixed π F).map n := by
  obtain ⟨f, _⟩ := m
  obtain ⟨g, _⟩ := n
  obtain rfl : f = g := h
  rfl

end ClassicalLanglands.BunPoint

namespace HopfAlgebra.BorelTorus

open AlgebraicGeometry ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)
  {C : Over (Spec (CommRingCat.of k))} (F : SchemeTorsor P.torusGroup C)

attribute [local instance] StatementNotions.isAffineHom_asOver in
/-- The functor that replaces a bundle of the group by the one induced from a fixed bundle of the
maximal torus. -/
def inducedFromTorus : BunPoint C P.ambientGroup ⥤ BunPoint C P.ambientGroup :=
  BunPoint.inducedFixed (P.torusInclusion ≫ P.borelInclusion) F

end HopfAlgebra.BorelTorus

end
