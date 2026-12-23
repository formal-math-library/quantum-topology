import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Parts
import Canon.Lemmas.InfinityCat.CommutativeModuleReading.Basic

/-!
# The algebra part of a reading

Let the infinity-category `M` over the marked sets be read as an object `X` of `Mod_B(Pr^L)^⊗`.  The
part of an object of `M` in the algebra is its transport along the map that forgets the marked
points.

## Main results

* `InfinityCat.PrLTensor.IsReading.exists_forgetMarks`: the algebra part as a transport.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite
open FurtherTheory SatakeTheory

namespace InfinityCat

namespace SemiInertFrom

variable {ι : Type} {k : ℕ}

/-- If the marked points have different numbers, then maps of sets with marked points are determined
by the maps with the points added. -/
theorem mono_nerveMap_marked {p : ι → Fin k} (hp : Function.Injective p) :
    Mono (nerveMap (marked.{u} p)) := by
  have h₁ : Function.Injective (marked.{u} p).obj := fun x y h =>
    ULift.ext _ _ (Nat.add_right_cancel (congrArg (fun a => a.obj.right.down) h))
  have h₂ : (marked.{u} p).Faithful := ⟨fun {x y f g} h => funext fun i => by
    have hn : Function.Injective
        (Sum.elim (fun a => Fin.natAdd y.card (p a)) (Fin.castAdd k)) :=
      (Function.Injective.comp (Fin.natAdd_injective _ _) hp).sumElim (Fin.castAdd_injective _ _)
        fun a b hab => by
          have : y.card + (p a : ℕ) = b := congrArg Fin.val hab
          omega
    have e : keepMap p f = keepMap p g := congrArg (fun a => a.hom.right) h
    refine Option.map_injective hn ?_
    exact (Fin.addCases_left i).symm.trans ((congrFun e _).trans (Fin.addCases_left i))⟩
  have : ∀ n, Mono ((nerveMap (marked.{u} p)).app n) := fun n => (mono_iff_injective _).2
    fun x y h => by
      refine CategoryTheory.Functor.ext (fun i => h₁ (CategoryTheory.Functor.congr_obj h i))
        fun i j f => (marked.{u} p).map_injective ?_
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      exact CategoryTheory.Functor.congr_hom h f
  exact NatTrans.mono_of_mono_app _

/-- A null map is determined by its target. -/
theorem mono_nerveMap_nullMap (k : ℕ) : Mono (nerveMap (nullMap.{u} k)) :=
  (SplitMono.mk (SemiInertOver.target _) rfl).mono

end SemiInertFrom

namespace PrLTensor

variable {B : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌} {k : ℕ}
  {X : (commutativeModulesOver proj.{w, u} B : SSet.{u + 1}) _⦋0⦌}
  {hX : (commutativeModulesOver.proj proj.{w, u} B).app _ X = NFin.pt k} {ι : Type} {p : ι → Fin k}
  {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {c : catElements (algebraDiagram B) ⟶ V}
  {s : M ⟶ NMarked.{u} ι} {r : M ⟶ V} {m : catElements (markedDiagram X hX p) ⟶ M}

/-- **The algebra part of a reading.**  The functor `r` agrees with a functor `g` that transports
along the maps that forget the marked points.  The transport may be taken in every diagram `χ` of
which the infinity-categories of `X` are a part. -/
theorem IsReading.exists_forgetMarks (hp : Function.Injective p) (h : IsReading X hX p q c s r m)
    {O : Type u} [Category.{0} O] {J : SemiInertFrom.{u} k ⥤ O}
    {χ : SSet.uliftFunctor.{u + 1, u}.obj (nerve O) ⟶ CatInfty.{u}}
    (hJ : valuesDiagram (σ := ComposableArrows.mk₀ (FinPtd.of k)) X hX =
      SSet.uliftFunctor.{u + 1, u}.map (nerveMap J) ≫ χ)
    (h₀ : markedDiagram X hX p =
      SSet.uliftFunctor.{u + 1, u}.map (nerveMap (SemiInertFrom.marked p ⋙ J)) ≫ χ)
    (h₁ : algebraDiagram B =
      SSet.uliftFunctor.{u + 1, u}.map (nerveMap (SemiInertFrom.nullMap k ⋙ J)) ≫ χ) :
    ∃ g : catElements (markedDiagram X hX p) ⟶ catElements (algebraDiagram B),
      g ≫ catElements.proj _ = catElements.proj _ ≫ NMarked.collapse ∧
        IsTransportOf (catElements.proj χ) (Functor.whiskerRight (SemiInertFrom.forgetMarks p) J)
          (catElements.proj _) (partOf h₀) (g ≫ partOf h₁) ∧
            AreNaturallyEquivalentOver q (m ≫ r) (g ≫ c) := by
  obtain ⟨-, a, z, ha, hz, he⟩ := h
  have := SemiInertFrom.mono_nerveMap_marked.{u} hp
  have := SemiInertFrom.mono_nerveMap_nullMap.{u} k
  obtain ⟨v, hv, hg, hT⟩ := coCartesianArrowsOver.exists_section_of_parts
    (isCoCartesianFibration_catElementsProj _) (isPullback_partOf (rfl : markedDiagram X hX p = _))
    (isPullback_partOf (algebraDiagram_eq X hX)) (MonoidalClosed.uncurry_curry _) ha hz
  refine ⟨v ≫ z, hg, ?_, ?_⟩
  · have hJ' := isPullback_partOf hJ
    have := hT.comp_right hJ'.w fun e he =>
      (Straightening.isCoCartesianEdge_app_iff_of_isPullback
        (isCoCartesianFibration_catElementsProj χ) hJ' e).2 he
    have e₀ : partOf (rfl : markedDiagram X hX p = _) ≫ partOf hJ = partOf h₀ := partOf_comp _ _
    have e₁ : ((v ≫ z) ≫ partOf (algebraDiagram_eq X hX)) ≫ partOf hJ = (v ≫ z) ≫ partOf h₁ :=
      (Category.assoc _ _ _).trans (congrArg ((v ≫ z) ≫ ·) (partOf_comp _ _))
    exact e₁ ▸ e₀ ▸ this
  · have e : v ≫ a ≫ m ≫ r = m ≫ r := (Category.assoc v a (m ≫ r)).symm.trans
      ((congrArg (· ≫ m ≫ r) hv).trans (Category.id_comp _))
    exact (congrArg₂ (AreNaturallyEquivalentOver q) e (Category.assoc v z c).symm).mp
      (CatTransfer.areNaturallyEquivalentOver_comp_left v he)

end PrLTensor

end InfinityCat
