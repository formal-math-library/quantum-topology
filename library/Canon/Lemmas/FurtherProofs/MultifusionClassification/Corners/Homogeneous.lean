/-
Homogeneous objects of a multifusion 2-category, with the matrices over its corners.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.DualPair
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.TwoOfThree
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Constant
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.DiagonalCentral
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Duals
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.ReflectContext
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Related.Functor

/-!
# A multifusion 2-category and the monomial matrices over its corners

Both are weakly equivalent to the linear Gray monoid of the homogeneous objects of the multifusion
2-category: an object `x` is sent to `x`, and to the constant matrix with entries `x`.

## Main definitions

* `Diagonal.homogeneous S`: the linear Gray monoids of homogeneous objects, as a functor.

## Main results

* `isPremultifusion_of_isWeakEquivalence`: a linear Gray monoid with duals that is weakly equivalent
  to a multifusion 2-category is premultifusion.
* `exists_homogeneous`: the two weak equivalences.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

/-- The source of a weak equivalence to a multifusion 2-category is premultifusion if it has
duals. -/
theorem isPremultifusion_of_isWeakEquivalence {k : Type w} [Field k] [IsAlgClosed k]
    {D D' : LinearGrayCat.{w, u} k (Fin 1)} {Φ : LinearGrayCat.Functor D D'}
    (hΦ : Φ.IsWeakEquivalence) (hD' : D'.IsMultifusion) (hD : D.HasDuals) : IsPremultifusion D where
  isFiniteSemisimple x y := by
    have := hΦ.isEquivalence 0 0 x y
    obtain ⟨h₁, h₂⟩ := (Φ.fn 0 0).linear x y
    let e := ((Φ.fn 0 0).map x y).asEquivalence
    have : e.functor.Additive := h₁
    have : e.functor.Linear k := h₂
    exact isFiniteSemisimple_of_isEquivalence e.inverse
      (hD'.isFiniteSemisimpleTwoCategory.isFiniteSemisimple _ _)
  hasAdjoints f := hasAdjoints_of_map (Φ.fn 0 0) (hΦ.isEquivalence 0 0)
    (hD'.isFiniteSemisimpleTwoCategory.hasAdjoints _)
  hasDuals := hD
  exists_generates := by
    obtain ⟨a, ha⟩ := hD'.isFiniteSemisimpleTwoCategory.exists_forall_retract
    obtain ⟨n, b, h⟩ := hΦ.generates 0 0 a
    have h₁ : (D'.hom 0 0).Generates fun _ : Fin 1 => a := fun y => by
      obtain ⟨l, r, η, ε, h⟩ := ha y
      exact ⟨1, id, fun _ => r, fun _ => l, fun _ => η, fun _ => ε, (Fin.sum_univ_one _).trans h⟩
    exact ⟨n, b, fun x => isCondensate_of_map (Φ.fn 0 0) (hΦ.isEquivalence 0 0)
      (h₁.trans (fun _ => ⟨n, id, h⟩) _)⟩

variable {k : Type w} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type u₁}
  [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E]

namespace Diagonal

open Cells GrayCategories.Monomial

variable (S : Submonoid (Function.End ι))

/-- The relations between objects and their constant matrices over the corners, as a functor. -/
def relations : Framed.{w, u} k ι E ⥤ Related.{w, u} k (Fin 1) E where
  obj X := related S X.part
  map {X Y} Ψ := relatedMap S X.part Y.part Ψ.1 (Framed.obj_map Ψ) fun _ _ => Framed.ideal_map Ψ
  map_id X := Related.Hom.ext rfl (congrArg Subtype.val ((Framed.corners ⋙ monomial S).map_id X))
  map_comp Ψ Ψ' := Related.Hom.ext rfl
    (congrArg Subtype.val ((Framed.corners ⋙ monomial S).map_comp Ψ Ψ'))

/-- The linear Gray monoids of homogeneous objects. -/
def homogeneous : Framed.{w, u} k ι E ⥤ Framed.{w, u} k ι E where
  obj X := ⟨Related.total.obj ((relations S).obj X), X.frame⟩
  map {X Y} Ψ := ⟨Related.total.map ((relations S).map Ψ), fun i => by
    let Φ := (relations S).map Ψ
    refine (Cells.cell_endMap Φ.grayMap _).symm.trans (GrayRelation.cell_of_fst rfl rfl
      (heq_of_eq (Φ.grayMap.endMap_id 0)) (heq_of_eq (Φ.grayMap.endMap_id 0)) ?_)
    exact (congrArg (mapFun _) (Cells.cell_endMap Φ.grayMap _)).trans
      ((Φ.fst_mapFun _).trans (Ψ.2 i))⟩
  map_id X := Subtype.ext ((relations S ⋙ Related.total).map_id X)
  map_comp Ψ Ψ' := Subtype.ext ((relations S ⋙ Related.total).map_comp Ψ Ψ')

/-- The underlying objects. -/
def objects : homogeneous S ⟶ 𝟭 (Framed.{w, u} k ι E) where
  app X := ⟨Related.fst.app ((relations S).obj X), fun _ => rfl⟩
  naturality _ _ Ψ := Subtype.ext (Related.fst.naturality ((relations S).map Ψ))

variable {X : Framed.{w, u} k ι E} (hX : X.IsSplit)

/-- The constant matrices. -/
noncomputable def constants : (homogeneous S).obj X ⟶ (Framed.corners ⋙ monomial S).obj X :=
  ⟨Related.snd.app ((relations S).obj X), fun i => by
    refine (mapFun_cell _ _).symm.trans (congrArg Cells.cell (GrayRelation.second_eq
      ((two_ofHom X.part (hx := X.part.unit) (hx' := X.part.unit)).2 (funext fun l => ?_))))
    refine Eq.trans (b := if l = i then 𝟙 (𝟙 (X.part.toGrayCat.unit l)) else 0) rfl ?_
    have h (a b : 𝟙 (X.toCentralCat.toGrayCat.unit 0) ⟶ 𝟙 _) (h : X.frame l ≫ a = X.frame l ≫ b) :
        (killed _ (X.frame l) 0).proj a = (killed _ (X.frame l) 0).proj b := by
      rwa [proj_eq_iff, scaled_id_unit]
    split
    · subst l
      exact h _ _ ((Category.comp_id _).trans (hX.idempotent i).symm)
    · exact h _ _ (Limits.comp_zero.trans (hX.orthogonal ‹_›).symm)⟩

variable {S} (hS : IsRegular S)

include hS hX

/-- The homogeneous objects are weakly equivalent to all objects. -/
theorem isWeakEquivalence_objects :
    LinearGrayCat.Functor.IsWeakEquivalence ((objects S).app X).1.functor := by
  refine Related.isWeakEquivalence_fst ((relations S).obj X) (fun {i j a b} f => ?_) fun i j => ?_
  all_goals
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
  · obtain ⟨σ, x, hx, rfl⟩ := exists_diag a
    obtain ⟨τ, y, hy, rfl⟩ := exists_diag b
    by_cases h : σ = τ
    · subst h
      exact ⟨ofHom f, ⟨Iso.refl _⟩⟩
    · exact ⟨zeroHom f (isZero_of_ne hX hS h hx hy f), ⟨Iso.refl _⟩⟩
  · intro x
    obtain ⟨n, a, f, g, s, p, h⟩ := generates_cutDown
      hX.isMultifusion.isFiniteSemisimpleTwoCategory hX.idempotent hX.sum_eq hX.idempotent
      hX.sum_eq x
    choose b c hb hc using fun t => (a t).2
    choose σ hσ using fun t => (hS (b t) (c t)).exists
    exact ⟨n, fun t => diag (σ t) (a t).1 (obj_of_scalar hX hS (hb t) (hσ t ▸ hc t)), f, g, s, p, h⟩

/-- The homogeneous objects are weakly equivalent to the monomial matrices over the corners. -/
theorem isWeakEquivalence_constants :
    LinearGrayCat.Functor.IsWeakEquivalence (constants S hX).1.functor := by
  refine Related.isWeakEquivalence_snd ((relations S).obj X) (fun {i j a b} f g κ => ?_)
    (fun {i j a b} f => ?_) fun i j => ?_
  all_goals
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
  · exact existsUnique_two hX f g κ
  · exact exists_hom_snd hX f
  · exact generates_snd hX hS

/-- Homogeneous objects have homogeneous duals. -/
theorem hasDuals_homogeneous : ((homogeneous S).obj X).toCentralCat.toGrayCat.HasDuals := by
  intro i j a
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  obtain ⟨σ, x, hx, rfl⟩ := exists_diag a
  obtain ⟨⟨y, hy⟩, z, hz⟩ := hX.isMultifusion.hasDuals x
  obtain ⟨τ, -, hτ⟩ := hS.exists_mul_eq_one σ
  have h (l : ι) : σ.1 (τ.1 l) = l := congrFun (congrArg Subtype.val hτ) l
  have hΦ := (isWeakEquivalence_objects hX hS).isEquivalence
  refine ⟨⟨diag τ y fun l => ?_, isDualPair_of_map _ hΦ hy⟩, diag τ z fun l => ?_,
    isDualPair_of_map _ hΦ hz⟩
  · have h' := tensorRight_eq_of_isDualPair _ hy (hx (τ.1 l))
    rwa [h] at h'
  · have h' := tensorRight_eq_of_isDualPair' _ hz (hx (τ.1 l))
    rwa [h] at h'

end Diagonal

/-- **A multifusion 2-category is weakly equivalent to the monomial matrices over its corners**,
through a premultifusion 2-category that depends functorially on it. -/
theorem exists_homogeneous [IsAlgClosed k] {S : Submonoid (Function.End ι)} (hS : IsRegular S) :
    ∃ (R : ObjectProperty.FullSubcategory (C := Framed.{w, u} k ι E) Framed.IsSplit ⥤
        Framed.{w, u} k ι E) (p : R ⟶ ObjectProperty.ι _)
      (q : R ⟶ ObjectProperty.ι _ ⋙ Framed.corners ⋙ monomial S), ∀ X,
        IsPremultifusion (R.obj X).toCentralCat.toGrayCat ∧
          LinearGrayCat.Functor.IsWeakEquivalence (p.app X).1.functor ∧
            LinearGrayCat.Functor.IsWeakEquivalence (q.app X).1.functor :=
  ⟨ObjectProperty.ι _ ⋙ Diagonal.homogeneous S,
    Functor.whiskerLeft (ObjectProperty.ι _) (Diagonal.objects S),
    { app := fun X => Diagonal.constants S X.property
      naturality := fun _ _ Ψ => Subtype.ext
        (Related.snd.naturality ((Diagonal.relations S).map Ψ.hom)) },
    fun X =>
      have h := Diagonal.isWeakEquivalence_objects X.property hS
      ⟨isPremultifusion_of_isWeakEquivalence h X.property.isMultifusion
        (Diagonal.hasDuals_homogeneous X.property hS), h,
        Diagonal.isWeakEquivalence_constants X.property hS⟩⟩

end FurtherProofs.MultifusionClassification
