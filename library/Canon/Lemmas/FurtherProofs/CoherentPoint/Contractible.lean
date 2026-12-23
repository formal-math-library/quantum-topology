import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.FurtherProofs.CoherentPoint.Chains
import Canon.Lemmas.FurtherProofs.CoherentPoint.Degeneracies
import Canon.Lemmas.SSet.ContractibleKan
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Contractible functors from coherent families of simplices

A coherent family of simplices of a functor `X` from a small category `E` to Kan complexes, one for
every chain of arrows of `E`, is a natural map to `X` from the semisimplicial nerves of the
categories over the objects of `E`. With new degenerate simplices these are weakly contractible
simplicial sets, and the natural map factors through a functor with contractible Kan complexes as
values.

## Main definitions

* `CoherentPoint.chainsOver`: the nerves of the categories over the objects of `E`.
* `CoherentPoint.IsCoherent.over`: the map given by a coherent family.

## Main results

* `CoherentPoint.exists_contractible_of_isCoherent`: a functor with contractible values over `X`.

See more: Goerss and Jardine, Simplicial homotopy theory, Chapter VI (obstruction theory).
-/

open CategoryTheory Simplicial Opposite SSet

namespace CoherentPoint

variable {E : Type} [SmallCategory E] {X : E ⥤ SSet.{0}}
  {x : ∀ n, ∀ s : ComposableArrows Eᵒᵖ n, (X.obj s.left.unop) _⦋n⦌}

private theorem map_id_eq {n : ℕ} (s : ComposableArrows Eᵒᵖ n) :
    (X.obj s.left.unop).map (𝟙 (⦋n⦌ : SimplexCategory)).op (x n s) =
      (X.map (s.map (𝟙 _)).unop).app _ (x n s) := by
  rw [s.map_id]
  exact ((X.obj s.left.unop).map_id_apply _ _).trans congr(($((X.map_id _)).app _ _)).symm

/-- All faces of the simplices of a coherent family, not only those of codimension one, belong to
the family. -/
theorem IsCoherent.map (hx : IsCoherent X x) {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (hθ : Mono θ)
    (s : ComposableArrows Eᵒᵖ n) :
    (X.obj s.left.unop).map θ.op (x n s) =
      (X.map (s.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))).unop).app _
        (x m ((nerve Eᵒᵖ).map θ.op s)) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.1 (SimplexCategory.len_le_of_mono θ)
    obtain rfl : θ = 𝟙 _ := SimplexCategory.eq_id_of_mono θ
    exact map_id_eq s
  | succ n ih =>
    by_cases h : m = n + 1
    · subst h
      obtain rfl : θ = 𝟙 _ := SimplexCategory.eq_id_of_mono θ
      exact map_id_eq s
    · have : ¬ Function.Surjective θ.toOrderHom := fun hs =>
        h (le_antisymm (SimplexCategory.len_le_of_mono θ)
          (@SimplexCategory.len_le_of_epi _ _ θ (SimplexCategory.epi_iff_surjective.2 hs)))
      obtain ⟨i, θ', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ this
      refine ((X.obj s.left.unop).map_comp_apply (SimplexCategory.δ i).op θ'.op _).trans ?_
      refine (congrArg ((X.obj s.left.unop).map θ'.op) (hx n s i)).trans ?_
      refine (NatTrans.naturality_apply (X.map (faceHom s i)) θ'.op _).symm.trans ?_
      refine (congrArg ((X.map (faceHom s i)).app _)
        (ih θ' (mono_of_mono θ' (SimplexCategory.δ i)) _)).trans ?_
      refine congr(($(X.map_comp _ _)).app _ _).symm.trans ?_
      exact congr((X.map ($(s.map_comp _ _)).unop).app _ _).symm

/-- The simplices of a coherent family at the chains over an object `e`, moved to `e`. -/
def IsCoherent.overObj (hx : IsCoherent X x) (e : E) :
    faces.obj (nerve (Under (op e))) ⟶ faces.obj (X.obj e) where
  app n := ↾fun F : ComposableArrows (Under (op e)) n.unop.len =>
    (X.map F.left.hom.unop).app _ (x n.unop.len (F ⋙ Under.forget _))
  naturality n m f := by
    ext F
    let θ := SemiSimplexCategory.toSimplexCategory.map f.unop
    refine Eq.trans ?_ (NatTrans.naturality_apply (X.map F.left.hom.unop) θ.op _)
    refine Eq.trans ?_ (congrArg ((X.map F.left.hom.unop).app _)
      (hx.map θ (inferInstanceAs (Mono (SemiSimplexCategory.toSimplexCategory.map f.unop)))
        (F ⋙ Under.forget _))).symm
    refine Eq.trans ?_ congr(($(X.map_comp _ _)).app _ _)
    exact congr((X.map (Quiver.Hom.unop
      $(Under.w (F.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))))).app _ _).symm

/-- The nerves of the categories over the objects of `E`, with reversed arrows. -/
def chainsOver (E : Type) [SmallCategory E] : E ⥤ SSet.{0} :=
  opOp E ⋙ Under.mapFunctor Eᵒᵖ ⋙ nerveFunctor

/-- The simplices of a coherent family, as a natural map from the chains over the objects. -/
def IsCoherent.over (hx : IsCoherent X x) : chainsOver E ⋙ faces ⟶ X ⋙ faces where
  app e := hx.overObj e
  naturality e e' f := by
    ext n F
    exact congr(($(X.map_comp _ _)).app _ _)

open MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- A functor to Kan complexes with a coherent family of simplices receives a natural map from a
functor all of whose values are contractible Kan complexes. -/
theorem exists_contractible_of_isCoherent (hX : ∀ e, SSet.KanComplex (X.obj e))
    (hx : IsCoherent X x) :
    ∃ Q : E ⥤ SSet.{0}, (∀ e n, ∀ f : (∂Δ[n] : SSet.{0}) ⟶ Q.obj e,
      ∃ g : Δ[n] ⟶ Q.obj e, ∂Δ[n].ι ≫ g = f) ∧ Nonempty (Q ⟶ X) := by
  let α : (chainsOver E ⋙ faces) ⋙ withDegeneracies ⟶ X :=
    Functor.whiskerRight hx.over withDegeneracies ≫ Functor.whiskerLeft X facesAdj.counit
  let data := MorphismProperty.functorialFactorizationData
    SSet.modelCategoryQuillen.J.{0}.rlp.llp SSet.modelCategoryQuillen.J.{0}.rlp
  let F : E ⥤ Arrow SSet.{0} :=
    { obj e := Arrow.mk (α.app e)
      map f := Arrow.homMk (((chainsOver E ⋙ faces) ⋙ withDegeneracies).map f) (X.map f)
        (α.naturality f) }
  refine ⟨F ⋙ data.Z, fun e => ?_, ⟨Functor.whiskerLeft F data.p⟩⟩
  let Q := data.Z.obj (F.obj e)
  have : KanComplex Q := by
    have : Fibration (data.p.app (F.obj e)) := (fibration_iff _).2 (data.hp (F.obj e))
    have : IsFibrant (Arrow.rightFunc.obj (F.obj e)) := hX e
    exact isFibrant_of_fibration (data.p.app (F.obj e))
  have hi : HigherCat.IsWeakEquivalence (data.i.app (F.obj e)) :=
    HigherCat.IsWeakEquivalence.of_anodyneExtensions (data.hi (F.obj e))
  have hQ : HigherCat.IsWeakEquivalence (toUnit Q) := by
    refine hi.of_comp_left ?_
    rw [toUnit_unique (data.i.app (F.obj e) ≫ toUnit Q) (toUnit _)]
    exact isWeakEquivalence_toUnit_withDegeneracies_nerve (Under.mkIdInitial (X := op e))
  exact (trivialFibrations_toUnit_iff_boundary Q).1
    (trivialFibrations_toUnit_of_isWeakEquivalence ((Ulift.isWeakEquivalence_iff_higherCat _).2 hQ))

end CoherentPoint
