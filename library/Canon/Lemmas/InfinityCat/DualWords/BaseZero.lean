import Canon.Lemmas.InfinityCat.DualWords.CellPair
import Canon.Lemmas.InfinityCat.LeftTensoredHomotopy

/-!
# The objects over `[0]` of a monoidal infinity-category

The fibre over `[0]` of a monoidal infinity-category is contractible, so in the homotopy category
there is one arrow over the identity between any two objects over `[0]`.

## Main results

* `Supplements.isTrivialAtZero_baseFunctor`
-/

universe u

open CategoryTheory SSet Simplicial Limits
open InfinityCat InfinityCat.HomotopyAction
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace Supplements

/-- **There is one arrow between two objects over `[0]`** of a monoidal infinity-category. -/
theorem isTrivialAtZero_baseFunctor {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
    (hp : IsDeltaMonoidal 1 p) : CellReading.IsTrivialAtZero (baseFunctor p) := by
  have := hp.isCoCartesianFibration.quasicategory_nDelta
  obtain ⟨F, -, hE⟩ := hp.segal fun _ => ⦋0⦌
  have : IsEmpty (DeltaN.Cell fun _ : Fin 1 => ⦋0⦌) := ⟨fun c => (c 0).elim0⟩
  have : Quasicategory (∏ᶜ fun _ : DeltaN.Cell (fun _ : Fin 1 => ⦋0⦌) =>
    (fibre p (NDelta.corolla 1) : SSet.{u})) := hE.2.1
  have hT : ∀ (n : ℕ) (x y : (∏ᶜ fun _ : DeltaN.Cell (fun _ : Fin 1 => ⦋0⦌) =>
      (fibre p (NDelta.corolla 1) : SSet.{u})) _⦋n⦌), x = y := fun n x y =>
    SSet.yonedaEquiv.symm.injective (Pi.hom_ext _ _ fun c => isEmptyElim c)
  have h₁ : (toBaseHo (Pi.lift F)).IsEquivalence := isEquivalence_hoFunctor_map hE
  have : InnerFibration (show A ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from p) := hp.isCoCartesianFibration.1
  have h₂ : (baseFibreHo p 0).IsEquivalence :=
    isEquivalence_fibreToFiber (D := (DeltaN.{u} 1)ᵒᵖ) p _
  let K := (baseFibreHo p 0).inv ⋙ toBaseHo (Pi.lift F)
  have hK : K.IsEquivalence := inferInstance
  have key : ∀ a b : ((truncation 2).obj (∏ᶜ fun _ : DeltaN.Cell (fun _ : Fin 1 => ⦋0⦌) =>
      (fibre p (NDelta.corolla 1) : SSet.{u}))).HomotopyCategory,
      Nonempty (a ⟶ b) ∧ Subsingleton (a ⟶ b) := fun a b => by
    obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
    obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective b
    obtain rfl : a = b := hT 0 a b
    refine ⟨⟨𝟙 _⟩, ⟨fun f g => ?_⟩⟩
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq g
    exact congrArg (fun e : Edge a a => HomotopyCategory.homMk e.toTruncated)
      (Edge.ext (hT 1 _ _))
  intro x y hx hy
  let a : (baseFunctor p).Fiber (ordinal 0) := ⟨x, hx⟩
  let b : (baseFunctor p).Fiber (ordinal 0) := ⟨y, hy⟩
  have := (key (K.obj a) (K.obj b)).2
  obtain ⟨f⟩ := (key (K.obj a) (K.obj b)).1
  let g : a ⟶ b := K.preimage f
  exact ⟨g.1, g.2, fun h hh => congrArg Subtype.val
    (K.map_injective (Subsingleton.elim (K.map (⟨h, hh⟩ : a ⟶ b)) (K.map g)))⟩

end Supplements

end
