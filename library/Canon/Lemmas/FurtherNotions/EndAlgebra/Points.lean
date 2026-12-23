/-
The points of the algebra object of endomorphisms of a 1-morphism.
-/
import Canon.Lemmas.FurtherTheory.FusionLoops.Arrows.Vertical
import Canon.Lemmas.FurtherTheory.GappedBoundary.ChainWitness
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.ChainFunctors

/-!
# The points of an algebra object of endomorphisms

Let `f` be a 1-morphism from `a` to `b` of a complete `n`-fold Segal space whose composition functor
`L = f ∘ -` has a right adjoint `R`. The maps from the identity of `a` to `R (f ∘ 1)` are the
transposes of the 2-morphisms from `f` to `f`, so they are the objects up to isomorphism of any
category of endomorphisms of `f`.

* `FurtherNotions.EndAlgebra.exists_points_of_endMap`: transposition along an adjunction.
* `FurtherNotions.EndAlgebra.exists_witnesses_iff`: composition with `f`, read off witnesses, is the
  composition functor.
* `FurtherNotions.EndAlgebra.exists_endMap`: the endomorphisms of an object in the homotopy category.
* `FurtherNotions.EndAlgebra.exists_points`: the points of the algebra object.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion FurtherTheory FurtherTheory.FusionLoops.BraidedDualizability.Reading
  FurtherTheory.FusionLoops.HigherCat FurtherTheory.FusionLoops.HigherFusion

noncomputable section

namespace FurtherNotions.EndAlgebra

universe u v w

variable {B : Type w} [Category.{v} B] [MonoidalCategory B]

section Transpose

variable {M : Type*} [Category* M] {N : Type*} [Category* N] {L : M ⥤ N} {R : N ⥤ M}

/-- A map of `B` onto the endomorphisms of `f ≅ L o` that sends tensor products to composites gives,
by transposition, one onto the maps from `o` to `R (L o)`. -/
theorem exists_points_of_endMap (adj : L ⊣ R) {o : M} {f : N} (i : L.obj o ≅ f)
    (h : ∃ ψ : B → (f ⟶ f), Function.Surjective ψ ∧ (∀ x y, ψ x = ψ y ↔ Nonempty (x ≅ y)) ∧
      ψ (𝟙_ B) = 𝟙 f ∧ ∀ x y, ψ (x ⊗ y) = ψ y ≫ ψ x) :
    ∃ P : B → (o ⟶ R.obj (L.obj o)), Function.Surjective P ∧
      (∀ x y, P x = P y ↔ Nonempty (x ≅ y)) ∧ P (𝟙_ B) = adj.unit.app o ∧
        ∀ x y, P (x ⊗ y) = P y ≫ R.map (L.map (P x) ≫ adj.counit.app (L.obj o)) := by
  obtain ⟨ψ, hs, hi, h₁, hm⟩ := h
  let e : (f ⟶ f) ≃ (o ⟶ R.obj (L.obj o)) :=
    (i.symm.homCongr i.symm).trans (adj.homEquiv o (L.obj o))
  refine ⟨fun x => e (ψ x), e.surjective.comp hs, fun x y => e.injective.eq_iff.trans (hi x y),
    ?_, fun x y => ?_⟩
  · simp [e, h₁, Iso.homCongr, Adjunction.homEquiv_unit]
  · simp [e, hm, Iso.homCongr, Adjunction.homEquiv_unit]

end Transpose

section Postcomposition

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsCompleteNFoldSegal X)
  {z a b : X.Obj} (f : (X.homSpace a b).Obj)
  {L : hoCat (X.homSpace z a) ⥤ hoCat (X.homSpace z b)}

/-- A functor is the long side of witnesses with short sides `g` and `f`, chosen functorially in
`g`, exactly if it is the composition functor with `f` as its second factor. -/
theorem exists_witnesses_iff :
    (∃ W : hoCat (X.homSpace z a) ⥤ hoCat (X.compSpace z a b),
      Nonempty (W ⋙ hoCat.map (X.compFirst z a b) ≅ 𝟭 _) ∧
        Nonempty (W ⋙ hoCat.map (X.compSecond z a b) ≅ (Functor.const _).obj (hoCat.mk f)) ∧
          Nonempty (W ⋙ hoCat.map (X.compComposite z a b) ≅ L)) ↔
      Nonempty (Prod.sectL (hoCat (X.homSpace z a)) (hoCat.mk f) ⋙ compFunctor hX z a b ≅ L) := by
  let S := Prod.sectL (hoCat (X.homSpace z a)) (hoCat.mk f)
  constructor
  · rintro ⟨W, ⟨i₁⟩, ⟨i₂⟩, ⟨i₃⟩⟩
    let e : S ≅ W ⋙ Functor.prod' (hoCat.map (X.compFirst z a b))
        (hoCat.map (X.compSecond z a b)) :=
      NatIso.ofComponents (fun p => (i₁.symm.app p).prod (i₂.symm.app p)) fun g =>
        Prod.ext (i₁.inv.naturality g) (i₂.inv.naturality g)
    exact ⟨Functor.isoWhiskerRight e _ ≪≫ Functor.isoWhiskerLeft W (compFunctorIso hX z a b) ≪≫ i₃⟩
  · rintro ⟨i⟩
    let E := sidesEquivalence hX z a b
    let e : S ⋙ E.inverse ⋙ E.functor ≅ S := Functor.isoWhiskerLeft S E.counitIso
    exact ⟨S ⋙ E.inverse, ⟨Functor.isoWhiskerRight e (CategoryTheory.Prod.fst _ _)⟩,
      ⟨Functor.isoWhiskerRight e (CategoryTheory.Prod.snd _ _)⟩, ⟨i⟩⟩

end Postcomposition

section Endomorphisms

variable {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 2)} {y : Y.Obj}

/-- In a complete space two arrows are one morphism exactly when they are isomorphic. -/
theorem homMk_eq_iff (hY : IsCompleteNFoldSegal Y) {x : Y.Obj} {g g' : (Y.homSpace x y).Obj} :
    hoCat.homMk g = hoCat.homMk g' ↔ Nonempty (hoCat.mk g ≅ hoCat.mk g') :=
  ⟨nonempty_iso_of_homMk_eq hY, fun ⟨i⟩ => hoCat.homMk_eq_of_isEquivalentObj
    (isEquivalentObj_of_hoCat_iso (isCompleteNFoldSegal_homSpace hY _ _) i)⟩

/-- A category of endomorphisms of `y` under composition maps onto the endomorphisms of `y` in the
homotopy category, isomorphism classes to single ones, `x ⊗ x'` to `x'` followed by `x`. -/
theorem exists_endMap (hY : IsCompleteNFoldSegal Y) (c : EndComparisons Y y B) :
    ∃ ψ : B → (hoCat.mk y ⟶ hoCat.mk y), Function.Surjective ψ ∧
      (∀ x x', ψ x = ψ x' ↔ Nonempty (x ≅ x')) ∧ ψ (𝟙_ B) = 𝟙 (hoCat.mk y) ∧
        ∀ x x', ψ (x ⊗ x') = ψ x' ≫ ψ x := by
  have := c.isEquivalence
  let G := c.realize
  let g : B → (Y.homSpace y y).Obj := fun x => (G.objPreimage x).as
  have key : ∀ x h, Nonempty (G.obj (hoCat.mk h) ≅ x) → hoCat.homMk (g x) = hoCat.homMk h :=
    fun x h ⟨i⟩ => (homMk_eq_iff hY).2 ⟨G.preimageIso (G.objObjPreimageIso x ≪≫ i.symm)⟩
  refine ⟨fun x => hoCat.homMk (g x), fun p => ?_, fun x x' => ⟨fun h => ?_, fun ⟨i⟩ => ?_⟩, ?_,
    fun x x' => ?_⟩
  · obtain ⟨h, rfl⟩ := hoCat.exists_homMk_eq (IsNFoldSegal.isSegalSpace_zeroSlice hY.1) p
    exact ⟨G.obj (hoCat.mk h), key _ h ⟨Iso.refl _⟩⟩
  · obtain ⟨i⟩ := (homMk_eq_iff hY).1 h
    exact ⟨(G.objObjPreimageIso x).symm ≪≫ G.mapIso i ≪≫ G.objObjPreimageIso x'⟩
  · exact key x (g x') ⟨G.objObjPreimageIso x' ≪≫ i.symm⟩
  · refine (key _ _ ⟨(c.unitIso.app (hoCat.mk (idChain Y y ⦋0⦌))).symm⟩).trans ?_
    exact (congrArg hoCat.homMk (objMap_chainEdge_idChain y (SimplexCategory.σ (0 : Fin 1)))).trans
      (hoCat.homMk_idHom y)
  · have := (isSegalChains y hY).pair
    obtain ⟨⟨T⟩, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := edgePair Y y)
      (hoCat.mk (g x), hoCat.mk (g x'))
    have i₁ := G.mapIso ((CategoryTheory.Prod.fst _ _).mapIso i) ≪≫ G.objObjPreimageIso x
    have i₂ := G.mapIso ((CategoryTheory.Prod.snd _ _).mapIso i) ≪≫ G.objObjPreimageIso x'
    refine (key (x ⊗ x') _ ⟨(c.tensorIso.app ⟨T⟩).symm ≪≫ (i₁ ⊗ᵢ i₂)⟩).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (key x' _ ⟨i₂⟩).symm (key x _ ⟨i₁⟩).symm)
    obtain ⟨h₁, h₂, h₃⟩ := chainTwoToComp_sides Y y
    rw [← h₁, ← h₂, ← h₃]
    exact (hoCat.homMk_comp (objMap (chainTwoToComp Y y) T)).symm

end Endomorphisms

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {a b : X.Obj} {f : (X.homSpace a b).Obj}
  {L : hoCat (X.homSpace a a) ⥤ hoCat (X.homSpace a b)}
  {R : hoCat (X.homSpace a b) ⥤ hoCat (X.homSpace a a)}

/-- **The points of the algebra object of endomorphisms.** Let `L` be composition with `f` and `R`
a right adjoint of it. The objects of a category of endomorphisms of `f` under composition, up to
isomorphism, are the maps from the identity to `R (L 1)`; the unit is the unit of the adjunction
and the product is formed with the counit. -/
theorem exists_points (hX : IsCompleteNFoldSegal X) (c : EndComparisons (X.homSpace a b) f B)
    (adj : L ⊣ R)
    (hL : ∃ W : hoCat (X.homSpace a a) ⥤ hoCat (X.compSpace a a b),
      Nonempty (W ⋙ hoCat.map (X.compFirst a a b) ≅ 𝟭 _) ∧
        Nonempty (W ⋙ hoCat.map (X.compSecond a a b) ≅ (Functor.const _).obj (hoCat.mk f)) ∧
          Nonempty (W ⋙ hoCat.map (X.compComposite a a b) ≅ L)) :
    ∃ P : B → (hoCat.mk (X.idHom a) ⟶ R.obj (L.obj (hoCat.mk (X.idHom a)))),
      Function.Surjective P ∧ (∀ x y, P x = P y ↔ Nonempty (x ≅ y)) ∧
        P (𝟙_ B) = adj.unit.app (hoCat.mk (X.idHom a)) ∧
          ∀ x y, P (x ⊗ y) =
            P y ≫ R.map (L.map (P x) ≫ adj.counit.app (L.obj (hoCat.mk (X.idHom a)))) := by
  obtain ⟨i⟩ := (exists_witnesses_iff hX f).1 hL
  obtain ⟨u⟩ := nonempty_compFunctor_leftUnit hX (a := a) (b := b)
  exact exists_points_of_endMap adj (i.symm.app _ ≪≫ u.app (hoCat.mk f))
    (exists_endMap (isCompleteNFoldSegal_homSpace hX a b) c)

end FurtherNotions.EndAlgebra
