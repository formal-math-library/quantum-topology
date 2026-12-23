/-
Condensation of connected étale algebras in Morita contexts.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.ExistsAlgebra
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.SmallerCategory
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.UnitFusion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Completion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.WordDuals
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.WittGroup.CenterCancellation

/-!
# Condensation of connected étale algebras

Let `B` be the braided category of a Morita context with one object.  A connected étale algebra of
`B`, other than the unit, gives a Morita context on two objects: the braided category of the first
is `B`, and that of the second one is smaller.

## Main results

* `BimoduleContext.exists_isMultifusion`: Morita contexts with one object have multifusion models.
* `BimoduleContext.exists_condensed`: the context on two objects.
-/

universe w u

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

namespace SplitAlgebra

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)}

/-- The identity monad and a split algebra, with products in both orders. -/
theorem exists_pair (T : SplitAlgebra D) [IsIdempotentComplete (D.tensor T.obj T.obj ⟶ T.obj)] :
    ∃ (S : Fin 2 → SplitAlgebra D) (P : ∀ i, (S i).Product) (P' : ∀ i, (S i).reverse.Product),
      S 0 = trivial D ∧ S 1 = T ∧ (P 0).algebroid.IsTrivial PUnit.unit ∧
        ∀ i, (P' i).prod = (P i).prod := by
  obtain ⟨Q⟩ := T.nonempty_product
  let S : Fin 2 → SplitAlgebra D := ![trivial D, T]
  let P : ∀ i, (S i).Product := fun
    | 0 => trivialProduct D
    | 1 => Q
  choose P' hP' using fun i => (P i).exists_reverse
  exact ⟨S, P, P', rfl, rfl, isTrivial_algebroid D, fun i => (hP' i).1⟩

/-- The value of the unit. -/
theorem wordValue_unit {ι : Type} {S : ι → SplitAlgebra D} (P : ∀ i, (S i).Product) (i : ι) :
    wordValue P ((gray P).unit i) = (S i).obj := D.tensor_unit _

/-- The value of the free modules over the trivial algebra. -/
theorem wordValue_freeWord {S : Fin 2 → SplitAlgebra D} (P : ∀ i, (S i).Product)
    (h : S 0 = trivial D) (i : Fin 2) : wordValue P (freeWord P i) = (S i).obj := by
  change D.tensor (S i).obj (D.tensor (D.unit 0) (D.tensor (S 0).obj (D.unit 0))) = _
  rw [D.unit_tensor, D.tensor_unit, h]
  exact D.tensor_unit _

end SplitAlgebra

section

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- Morita contexts with one object have multifusion models. -/
theorem BimoduleContext.exists_isMultifusion (B : BimoduleContext k 0) :
    ∃ (z : BimoduleContext k 0) (_ : B ⟶ z), z.toCentralCat.toGrayCat.IsMultifusion := by
  obtain ⟨K, η, -, hη⟩ := exists_multifusion_completion.{u} k (SuperVec k).1
  obtain ⟨h₁, h₂⟩ := hη B.toCentralCat (isPremultifusion_context B)
  have h := h₂.isFiniteSemisimpleTwoCategory
  refine ⟨⟨K.obj B.toCentralCat, InvertibleContext.of_isWeakEquivalence_source B.isInvertible
    (η.app B.toCentralCat) h₁ (fun i j => ?_) (fun {i j} => ?_) h₂.hasDuals⟩,
      ⟨η.app B.toCentralCat, h₁⟩, h₂⟩
  · obtain rfl := Fin.eq_zero i
    obtain rfl := Fin.eq_zero j
    exact h.isFiniteSemisimple
  · obtain rfl := Fin.eq_zero i
    obtain rfl := Fin.eq_zero j
    exact h.hasAdjoints

/-- The endomorphisms of the units of a Morita context form fusion categories. -/
instance BimoduleContext.isFusion_endUnit {n : ℕ} (W : BimoduleContext k n) (i : Fin (n + 1)) :
    IsFusion k (W.toCentralCat.toGrayCat.EndUnit i) := W.isInvertible.isFusion i

omit [CharZero k] in
/-- Weak equivalences keep the dimensions of the endomorphisms of the units. -/
theorem FPdimCat_endUnit_eq {ι : Type} {D D' : LinearGrayCat.{u, u} k ι} {Φ : D ⟶ D'}
    (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ) (i : ι) [IsFusion k (D.EndUnit i)]
    [IsFusion k (D'.EndUnit i)] :
    FPdimCat k (D.EndUnit i) = FPdimCat k (D'.EndUnit i) :=
  have h := isEquivalence_endMap hΦ i
  FPdimCat_eq_of_isTensorEquivalent k ⟨Φ.endMap i, inferInstance, .of_isEquivalence _, h⟩

namespace SplitAlgebra

open scoped CategoryTheory.Obj

/-- **Condensation in a multifusion 2-category.** A connected étale algebra of endomorphisms of the
unit, other than the unit, gives a context on two objects. -/
theorem exists_smaller (z : BimoduleContext k 0) (hz : z.toCentralCat.toGrayCat.IsMultifusion)
    (R : z.toCentralCat.toGrayCat.EndUnit 0) [MonObj R] (hR : IsCondensable k R)
    (hi : IsEmpty (R ≅ 𝟙 (z.toCentralCat.toGrayCat.unit 0))) :
    ∃ (W : BimoduleContext k 1) (_ : (BimoduleContext.reindex fun _ => 0).obj W ⟶ z),
      2 * FPdimCat k (W.toCentralCat.toGrayCat.EndUnit 1) ≤
        FPdimCat k (W.toCentralCat.toGrayCat.EndUnit 0) := by
  have h := hz.isFiniteSemisimpleTwoCategory
  have := hR.1
  obtain ⟨T, hT⟩ := exists_splitAlgebra h.separableMonadsSplit R hR.2.1
  have := (h.isFiniteSemisimple (z.toCentralCat.toGrayCat.tensor T.obj T.obj)
    T.obj).1.toIsIdempotentComplete
  obtain ⟨S, P, P', h₀, h₁, he, hP⟩ := exists_pair T
  have hf (i) : Module.finrank k (𝟙 (z.toCentralCat.toGrayCat.unit 0) ⟶ (S i).mon) = 1 := by
    match i with
    | 0 =>
      rw [h₀]
      exact ((LinearEquiv.ofBijective (Algebra.linearMap k _)
        (z.isInvertible.isFusion 0).unit_end).finrank_eq).symm.trans (Module.finrank_self k)
    | 1 =>
      rw [h₁, hT]
      exact hR.2.2
  have hS (i) : 𝟙 (S i).mon ≠ 0 := fun h' => by
    have : Subsingleton (𝟙 (z.toCentralCat.toGrayCat.unit 0) ⟶ (S i).mon) :=
      subsingleton_of_forall_eq 0 fun t => by rw [← Category.comp_id t, h', Limits.comp_zero]
    exact zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k)).symm.trans (hf i))
  have h₂ (x y : z.toCentralCat.toGrayCat.hom 0 0) := h.isFiniteSemisimple x y
  have h₃ {x y : z.toCentralCat.toGrayCat.hom 0 0} (f : x ⟶ y) : HasAdjoints f := h.hasAdjoints f
  have h₄ (i) : IsFusion k ((gray P).EndUnit i) :=
    isFusion_end P P' hP h₂ h₃ (hf i) (wordValue_unit P i)
  have h₅ : IsFusion k (freeWord P 1 ⟶ freeWord P 1) :=
    isFusion_end P P' hP h₂ h₃ (hf 1) (wordValue_freeWord P h₀ 1)
  have hW := invertibleContext z.isInvertible (J := z.toCentralCat.central) hP he
    (fun i h' => hS i (h'.eq_of_src _ _)) (fun x => Algebroid.hasDuals_wordGray he
      hz.hasDuals (hasAdjoints_gray hP h₃) x) h₄
  have := IsFusion.simple_unit k (z.toCentralCat.toGrayCat.EndUnit 0)
  exact ⟨⟨_, hW⟩, ⟨Algebroid.cornerHom _ _ _ _ he,
    Algebroid.isWeakEquivalence_unitValueFunctor _ _ _ he⟩,
      two_mul_FPdimCat_le (J := (centralCat P z.toCentralCat.central).central) hW he (P' 1) (hS 1)
        (by rwa [h₁, hT])⟩

end SplitAlgebra

open MonoidalCategory

open scoped CategoryTheory.Obj in
/-- **Condensation in a Morita context.** A connected étale algebra of the braided category of a
context, other than the unit, gives a context on two objects: that at the first object has the same
completion, and the braided category of the second one is smaller. -/
theorem BimoduleContext.exists_condensed (B : BimoduleContext k 0)
    (R : B.toCentralCat.toGrayCat.EndUnit 0) [MonObj R] (hR : IsCondensable k R)
    (hi : IsEmpty (R ≅ 𝟙_ (B.toCentralCat.toGrayCat.EndUnit 0))) :
    ∃ (z : BimoduleContext k 0) (_ : B ⟶ z) (W : BimoduleContext k 1)
      (_ : (BimoduleContext.reindex fun _ => 0).obj W ⟶ z),
      2 * FPdimCat k (W.toCentralCat.toGrayCat.EndUnit 1) ≤
        FPdimCat k (B.toCentralCat.toGrayCat.EndUnit 0) := by
  obtain ⟨z, η, hz⟩ := B.exists_isMultifusion
  let G := η.1.functor.endMap 0
  have hG : G.IsEquivalence := isEquivalence_endMap η.2 0
  obtain ⟨W, Φ, hW⟩ := SplitAlgebra.exists_smaller z hz (G.obj R) (isCondensable_map R k G hR)
    ⟨fun e => hi.false (G.preimageIso (e ≪≫ Functor.Monoidal.εIso G))⟩
  exact ⟨z, η, W, Φ, hW.trans_eq
    ((FPdimCat_endUnit_eq Φ.2 0).trans (FPdimCat_endUnit_eq η.2 0).symm)⟩

end

end FurtherProofs.MultifusionClassification
