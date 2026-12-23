import Canon.InfinityCat.TStructure
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.SectionsTStructure
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.Stable.TruncationArrow

/-!
# t-structures across equivalences

The inverse image of a t-structure along an equivalence of quasicategories is a t-structure.

## Main results

* `InfinityCat.IsTStructure.preimage`: the inverse image of a t-structure.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A B : SSet.{u}} {F : A ⟶ B} {P Q : Set (B _⦋0⦌)}

/-- **The inverse image of a t-structure along an equivalence is a t-structure.** -/
theorem IsTStructure.preimage (h : IsTStructure B P Q) (hF : IsEquivalence F) :
    IsTStructure A (F.app _ ⁻¹' P) (F.app _ ⁻¹' Q) := by
  obtain ⟨hA, hB, G, h₁, h₂⟩ := id hF
  have hG : IsEquivalence G := ⟨hB, hA, F, h₂.symm, h₁.symm⟩
  have hst : IsStableCategory A := isStableCategory_of_isEquivalence hG h.isStableCategory
  have hmap : ∀ {x y : A _⦋0⦌}, Nonempty (hoObj x ≅ hoObj y) →
      Nonempty (hoObj (F.app _ x) ≅ hoObj (F.app _ y)) := fun {x y} ⟨i⟩ =>
    ⟨(hoFunctor.map F).toFunctor.mapIso i⟩
  have hsus : ∀ {x y : A _⦋0⦌}, IsSuspension A x y → IsSuspension B (F.app _ x) (F.app _ y) :=
    fun hs => isSuspension_map (fun d v hc =>
      (preservesSmallColimits_iff _).1 hF.preservesSmallColimits.{u} (Λ[2, 0] : SSet.{u})
        (fun n => inferInstance) d v hc) (fun v hv => hF.isZeroVertex_app hv) hs
  refine ⟨hst, fun i hx => h.connective_of_iso (hmap i) hx,
    fun i hx => h.coconnective_of_iso (hmap i) hx,
    fun hs hx => h.connective_suspension (hsus hs) hx,
    fun hs hy => h.coconnective_loop (hsus hs) hy,
    fun {x y y'} hx hy hs => ?_, fun x => ?_⟩
  · have := isEquivalence_hoFunctor_map hF
    have := h.hom_subsingleton hx hy (hsus hs)
    exact ⟨fun f g => (hoFunctor.map F).toFunctor.map_injective
      (@Subsingleton.elim _ this _ _)⟩
  obtain ⟨T, ⟨h₀₁, hpo⟩, hTx, hTP, q, hq, hs⟩ := h.exists_triangle (F.app _ x)
  let z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ B := homOfVertex T
  obtain ⟨η⟩ := h₁.nonempty_iso_hoFunctor
  obtain ⟨θ⟩ := h₂.nonempty_iso_hoFunctor
  have i : hoObj ((z ≫ G).app _ (unitSquareVertex 1 0)) ≅ hoObj x :=
    eqToIso (congrArg (fun w => hoObj (G.app _ w)) hTx) ≪≫ (η.app (hoObj x)).symm
  obtain ⟨z', hz', hiso, hpo'⟩ := exists_square_corner_eq (z ≫ G) 1 0 i
  have hback : ∀ a b : Fin 2, Nonempty (hoObj (z.app _ (unitSquareVertex a b)) ≅
      hoObj (F.app _ (z'.app _ (unitSquareVertex a b)))) := fun a b => by
    obtain ⟨j⟩ := hiso (unitSquareVertex a b)
    exact ⟨(θ.app (hoObj (z.app _ (unitSquareVertex a b)))).symm ≪≫
      (hoFunctor.map F).toFunctor.mapIso j⟩
  refine ⟨diagramVertex z', ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [squareCorner, homOfVertex_diagramVertex_eq]
    exact isZeroVertex_of_iso (hiso _).some (hG.isZeroVertex_app h₀₁)
  · rw [homOfVertex_diagramVertex_eq]
    exact hpo' (hG.isPushoutSquare_comp hpo)
  · rw [squareCorner, homOfVertex_diagramVertex_eq, hz']
  · rw [squareCorner, homOfVertex_diagramVertex_eq]
    exact h.connective_of_iso (hback 0 0) hTP
  rw [squareCorner, homOfVertex_diagramVertex_eq]
  obtain ⟨y, hy⟩ := exists_isSuspension hst (z'.app _ (unitSquareVertex 1 1))
  refine ⟨y, ?_, hy⟩
  obtain ⟨q', hq', hs'⟩ := exists_isSuspension_of_iso h.coconnective_of_iso (hback 1 1).some hs hq
  exact h.coconnective_of_iso (nonempty_iso_of_isSuspension hs' (hsus hy)) hq'

end InfinityCat
