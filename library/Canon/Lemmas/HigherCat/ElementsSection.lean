import Canon.Lemmas.HigherCat.AlgUpleElements
import Canon.Lemmas.InfinityCat.TrivialDelta

/-!
# Algebras over the base in a category of elements

Let `F` be a functor from the opposite of `Δⁿ` to sets.  The maps from the base
`N((Δⁿ)ᵒᵖ)` to the nerve of the category of elements of `F` that lie over the identity are
the families of restrictions of the elements of `F([0], …, [0])`, because `([0], …, [0])` is a
terminal object of `Δⁿ`.

## Main definitions and results

* `HigherCat.elementsSection F x`: the map from the base given by an element `x` of
  `F([0], …, [0])`.
* `HigherCat.exists_eq_elementsSection`: every map from the base over the identity is one.
* `HigherCat.objMap_elementsEmbedding`: the vertex of the space of all maps that the embedding
  of the levels of `F` assigns to `x` is the constant chain at the map given by `x`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace HigherCat

open InfinityCat NUpleSimplicialSpace

variable {n : ℕ} (F : (DeltaN.{u} n)ᵒᵖ ⥤ Type u)

/-- A map from the nerve of the opposite of `Δⁿ_{/I}` to the nerve of the category of elements
of `F` that lies over the projection is the algebra of an element of `F(I)`. -/
theorem exists_elementsAlg_eq_of_comp_eq (I : Fin n → SimplexCategory)
    (M : NDelta.over.{u} I ⟶ nerve F.Elements)
    (hp : M ≫ elementsDeltaProj F = NDelta.overProj.{u} I) :
    ∃ x : F.obj (op (DeltaN.of I)), M = elementsAlg F I x := by
  obtain ⟨⟨b, x⟩, hbx⟩ := ComposableArrows.mk₀_surjective
    (M.app (op ⦋0⦌) (ComposableArrows.mk₀ (op (Over.mk (𝟙 (DeltaN.of.{u} I))))))
  have hb : b = op (DeltaN.of.{u} I) :=
    (congrArg (fun s : ComposableArrows F.Elements 0 => (s.obj 0).1) hbx).symm.trans
      (congrArg (fun φ : NDelta.over.{u} I ⟶ NDelta.{u} n =>
        (φ.app (op ⦋0⦌) (ComposableArrows.mk₀ (op (Over.mk (𝟙 (DeltaN.of.{u} I)))))).obj 0) hp)
  subst hb
  refine ⟨x, elements_hom_ext F hp fun v => ?_⟩
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective v
  let φ : op (Over.mk (𝟙 (DeltaN.of.{u} I))) ⟶ a :=
    (Over.homMk a.unop.hom : a.unop ⟶ Over.mk (𝟙 (DeltaN.of.{u} I))).op
  have h0 : M.app (op ⦋0⦌) (ComposableArrows.mk₀ (op (Over.mk (𝟙 (DeltaN.of.{u} I))))) =
      (elementsAlg F I x).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (op (Over.mk (𝟙 (DeltaN.of.{u} I))))) := by
    refine hbx.trans (Eq.trans ?_ (elementsAlg_app_mk₀ F I x _).symm)
    refine congrArg (fun y => ComposableArrows.mk₀ (F.elementsMk (op (DeltaN.of.{u} I)) y)) ?_
    change x = F.map (𝟙 (DeltaN.of.{u} I)).op x
    simp
  have h1 := elements_app_eq_of_edge F (f := M) (g := elementsAlg F I x) hp
    (nerve.edgeMk φ).edge (by rw [(nerve.edgeMk φ).src_eq]; exact h0)
  rw [(nerve.edgeMk φ).tgt_eq] at h1
  exact h1

/-- The map from the base to the nerve of the category of elements of `F` given by an element
`x` of `F([0], …, [0])`: the family of the restrictions of `x`, that is, the algebra of `x`
over `Δⁿ_{/([0], …, [0])}` carried to the base along the projection, which is an
isomorphism. -/
noncomputable def elementsSection (x : F.obj (op (DeltaN.of (zeroIndex n)))) :
    NDelta.{u} n ⟶ nerve F.Elements :=
  haveI := NDelta.isIso_overProj_zero.{u} n
  inv (NDelta.overProj.{u} (zeroIndex n)) ≫ elementsAlg F (zeroIndex n) x

/-- The map from the base given by `x`, composed with the projection from the nerve of the
opposite of `Δⁿ_{/([0], …, [0])}`, is the algebra of `x`. -/
theorem overProj_comp_elementsSection (x : F.obj (op (DeltaN.of (zeroIndex n)))) :
    NDelta.overProj.{u} (zeroIndex n) ≫ elementsSection F x = elementsAlg F (zeroIndex n) x := by
  have := NDelta.isIso_overProj_zero.{u} n
  exact IsIso.hom_inv_id_assoc _ _

/-- The map from the base given by an element determines the element. -/
theorem elementsSection_injective : Function.Injective (elementsSection F) := fun x y h =>
  elementsAlg_injective F (zeroIndex n)
    ((overProj_comp_elementsSection F x).symm.trans
      ((congrArg (NDelta.overProj.{u} (zeroIndex n) ≫ ·) h).trans
        (overProj_comp_elementsSection F y)))

/-- The map from the base given by an element is an algebra with `n` compatible
multiplications. -/
theorem isDeltaAlg_elementsSection (x : F.obj (op (DeltaN.of (zeroIndex n)))) :
    IsDeltaAlg (𝟙 (NDelta.{u} n)) (elementsDeltaProj F) (elementsSection F x) :=
  (isDeltaAlg_overProj_zero_comp_iff (elementsDeltaProj F) (elementsSection F x)).1
    ((overProj_comp_elementsSection F x).symm ▸ isDeltaAlg_elementsAlg F (zeroIndex n) x)

/-- Every map from the base to the nerve of the category of elements of `F` that lies over the
identity is the map given by an element of `F([0], …, [0])`. -/
theorem exists_eq_elementsSection {A : NDelta.{u} n ⟶ nerve F.Elements}
    (hA : A ≫ elementsDeltaProj F = 𝟙 _) : ∃ x, A = elementsSection F x := by
  have := NDelta.isIso_overProj_zero.{u} n
  obtain ⟨x, hx⟩ := exists_elementsAlg_eq_of_comp_eq F (zeroIndex n)
    (NDelta.overProj.{u} (zeroIndex n) ≫ A)
    ((Category.assoc _ _ _).trans ((congrArg (NDelta.overProj.{u} (zeroIndex n) ≫ ·) hA).trans
      (Category.comp_id _)))
  exact ⟨x, (cancel_epi (NDelta.overProj.{u} (zeroIndex n))).1
    (hx.trans (overProj_comp_elementsSection F x).symm)⟩

/-- The embedding of the levels of `F` into the uple space of all maps sends an element `x` of
`F([0], …, [0])`, an object of the levels, to the constant chain at the map from the base given
by `x`, composed with the projection from the nerve of the opposite of
`Δⁿ_{/([0], …, [0])}`. -/
theorem objMap_elementsEmbedding (x : Obj (n := n + 1) (elementsLevels F ⋙ discrete)) :
    objMap (elementsEmbedding F) x =
      homVertexEquiv _ _ (SSet.const (homVertexEquiv _ _
        (NDelta.overProj.{u} (zeroIndex n) ≫ elementsSection F x))) := by
  refine (discreteVertexMap_app_zero (elementsVertex F (zeroIndex (n + 1))) x).trans ?_
  exact congrArg (fun M : NDelta.over.{u} (zeroIndex n) ⟶ nerve F.Elements =>
      homVertexEquiv (stdSimplex.{u}.obj ⦋0⦌) _ (SSet.const (homVertexEquiv _ _ M)))
    (overProj_comp_elementsSection F x).symm

end HigherCat
