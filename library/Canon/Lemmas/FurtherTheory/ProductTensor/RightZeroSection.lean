import Canon.Lemmas.FurtherTheory.ProductTensor.BarMap
import Canon.Lemmas.FurtherTheory.ProductTensor.PairSplitting
import Canon.Lemmas.FurtherTheory.RelativeTensor.ZeroFactor
import Canon.Lemmas.FurtherTheory.RelativeTensor.ZeroSection

/-!
# The zero section of a right action

The zero section of an infinity-category with an action from the right, over the monoidal
infinity-category itself, and the values of balanced functors at its objects.

## Main results

* `FurtherTheory.exists_lowerSection`: the zero section.
* `FurtherTheory.isHomInitial_app_of_hasInitialEntries`: balanced functors have initial values.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory

variable {A M N E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- Having initial entries does not depend on the order of the tensor product. -/
theorem HasInitialEntries.of_reversedMonoidal {z : M _⦋0⦌}
    (h : HasInitialEntries (reversedMonoidal p) r z) : HasInitialEntries p r z := by
  intro x e he
  obtain ⟨ε, -, hε, -, -⟩ := RightTensored.exists_fibre_iso p r 0
  have hx : (ε.hom.app _ x).1 = x.1 := 
    congrArg (fun φ : (tensoredUnderlying p r : SSet.{u}) ⟶ M => φ.app (op ⦋0⦌) x) hε
  have h' := h (ε.hom.app _ x) (e.ofEq rfl hx.symm)
    ((ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff (r ≫ p) e.edge).2 he)
  intro n σ hσ
  obtain ⟨τ, hτ⟩ := h' n (σ ≫ ε.hom) (congrArg (ε.hom.app _) hσ)
  exact ⟨τ ≫ ε.inv, by rw [reassoc_of% hτ, ε.hom_inv_id, Category.comp_id]⟩

/-- An underlying object with initial entries is initial. -/
theorem HasInitialEntries.isHomInitial [Quasicategory M] (hp : InnerFibration (r ≫ p)) {z : M _⦋0⦌}
    (hz : HasInitialEntries p r z) {x : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌} (hx : x.1 = z) :
    IsHomInitial (tensoredUnderlying p r : SSet.{u}) x := by
  subst hx
  exact (hz.isStronglyInitial hp).isHomInitial

/-- **The zero section of a right action.** -/
theorem exists_lowerSection (hr : IsPresentablyLeftTensored.{w} (reversedMonoidal p) r) :
    ∃ σ : LowerSection r,
      (∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge (r ≫ p) (σ.sec.app _ e)) ∧
        ∀ a, HasInitialEntries p r (σ.sec.app _ a) := by
  obtain ⟨s, η, hs, h₀, h₁, hη, hc, hi⟩ := exists_zeroSection hr.1
    (exists_hasInitialEntries_of_isPresentablyLeftTensored hr)
  exact ⟨⟨s, η, hs, h₀, h₁, hη⟩, fun e he =>
    (ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff (r ≫ p) _).1
      (hc e ((ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff p e).2 he)),
    fun a => (hi a).of_reversedMonoidal⟩

/-- A balanced functor has initial values at the objects whose entry in the right module has initial
entries. -/
theorem isHomInitial_app_of_hasInitialEntries [Quasicategory E]
    (hr : IsLeftTensored (reversedMonoidal p) r) (hl : IsLeftTensored p l) {G : pullback r l ⟶ E}
    (hG : IsBalancedCocontinuous.{w} p r l G) {v : (pullback r l) _⦋0⦌}
    (hv : HasInitialEntries p r ((pullback.fst r l).app _ v)) : IsHomInitial E (G.app _ v) := by
  obtain ⟨hb, hc⟩ := StableRelativeTensor.isCoCartesianFibration_and_components
    hl.isDeltaMonoidal.isCoCartesianFibration (RightTensored.isCoCartesianFibration hr)
    hl.isCoCartesianFibration (RightTensored.isCoCartesianEdge_map hr) hl.isCoCartesianEdge_map
    hl.isIsofibration
  obtain ⟨hi, H, hH, hGH⟩ := hG
  obtain ⟨y, e, he⟩ := exists_isCoCartesianEdge_zero hb v
  obtain ⟨d, hd⟩ := hGH.exists_edge y
  refine isHomInitial_of_isInvertibleEdge (e := e.map G)
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' (G.app _ e.edge)) rfl (hi _ he))
    (isHomInitial_of_isInvertibleEdge hd ?_)
  let x := (barEnds p r l).app _ y
  have hx : IsStronglyInitial x.1 := hv x.1 (e.map (pullback.fst r l)) (hc _ he).1
  have := isHomInitial_app_of_preservesSmallColimits (hH.1 x.2) hx.isHomInitial
  convert this using 1
  exact congrArg (H.app _) (Prod.ext rfl
    (SSet.const_app_vertex (Z := (tensoredUnderlying p r : SSet.{u})) x.2 x.1).symm)

end FurtherTheory
