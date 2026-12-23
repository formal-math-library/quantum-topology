/-
Functors determined by a full part that detects invertibility.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.Colimits
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Formal.Uniqueness

/-!
# Functors determined by a full part

Let `π : X ⟶ N(Fin_*)` be a symmetric monoidal infinity-category with a full part from which
symmetric monoidal left Kan extensions exist, and `E` a property of symmetric monoidal functors
that the left Kan extensions from the part have.  If the part detects invertibility, that is, a
transformation between functors with the property that is invertible on the part is invertible,
then every functor with the property is a left Kan extension from the part: it receives a
transformation from the extension of its restriction.

## Main results

* `HasMonoidalExtensions.isExtendedFrom_of_detection`

See more: Ayala, Francis, *Factorization homology of topological manifolds*, proof of
Theorem 3.24.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification HomologyTheories

noncomputable section

namespace FurtherTheory.GluedHomology

variable {X V : SSet.{u + 1}} {π : X ⟶ NFin.{u + 1}} {q : V ⟶ NFin.{u + 1}}
  {P : X _⦋0⦌ → Prop} {E : (X ⟶ V) → Prop}

/-- A transformation between symmetric monoidal functors that is invertible at the objects of the
underlying infinity-category is invertible at every object. -/
theorem HasMonoidalExtensions.isEquivalenceEdge_track [hq : IsSymmetricMonoidal q]
    (h : HasMonoidalExtensions π q P) {F G : X ⟶ V} {t : X ⊗ Δ[1] ⟶ V}
    (hF : IsSymMonFunctor π q F) (hG : IsSymMonFunctor π q G) (h₀ : ι₀ ≫ t = F)
    (h₁ : ι₁ ≫ t = G) (ht : t ≫ q = fst _ _ ≫ π)
    (H : ∀ x₀ : (underlying π : SSet.{u + 1}) _⦋0⦌, IsEquivalenceEdge_o (Edge.mk' (track t x₀.1)))
    (x : X _⦋0⦌) : IsEquivalenceEdge_o (Edge.mk' (track t x)) := by
  obtain ⟨m, hm, hr⟩ := h.exists_isCoCartesianEdge_member x
  refine isEquivalenceEdge_track_of_forall_rho ht x hm fun i => ?_
  obtain ⟨r, hr₁, hrp, hrc, x₀, hr₀⟩ := hr i
  exact ⟨r, hr₁, hrp, h₀.symm ▸ hF.2 _ hrc, h₁.symm ▸ hG.2 _ hrc,
    isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (congrArg (track t) hr₀.symm) (H x₀)⟩

/-- **A functor with the property is a left Kan extension from the part**, as soon as the part
detects invertibility of transformations between functors with the property. -/
theorem HasMonoidalExtensions.isExtendedFrom_of_detection [hq : IsSymmetricMonoidal q]
    (h : HasMonoidalExtensions π q P)
    (hE : ∀ {F : X ⟶ V}, IsSymMonFunctor π q F → IsExtendedFrom π q P F → E F)
    (hdetect : ∀ {F G : X ⟶ V} {t : X ⊗ Δ[1] ⟶ V}, IsSymMonFunctor π q F →
      IsSymMonFunctor π q G → E F → E G → ι₀ ≫ t = F → ι₁ ≫ t = G → t ≫ q = fst _ _ ≫ π →
      (∀ x, P x → IsEquivalenceEdge_o (Edge.mk' (track t x))) →
        ∀ x₀ : (underlying π : SSet.{u + 1}) _⦋0⦌,
          IsEquivalenceEdge_o (Edge.mk' (track t x₀.1)))
    {F : X ⟶ V} (hFs : IsSymMonFunctor π q F) (hF : E F) : IsExtendedFrom π q P F := by
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hin
  have : Quasicategory V :=
    quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  have := h.quasicategory
  obtain ⟨b, hb, hcol, hres, t, h₀, h₁, ht, hi⟩ :=
    exists_transformation_from_extension (X := X) (P := P) hq (fun l hl x hx => by
      obtain ⟨K, i, hs, hK, hK', hi⟩ := h.exists_small x hx
      exact exists_isColimitCylinder_of_rightAnodyne hq i hi hK' (h.isCompatible K hs hK) _ _)
      hFs.1
  have hG := h.isSymMonFunctor b hb hcol (isSymMonFunctor_of_areNaturallyEquivalentOver hin
    (F := (X.fullSubcomplex_o P).ι ≫ F)
    ⟨by rw [Category.assoc, hFs.1], fun e he => hFs.2 _ (h.isCoCartesianEdge_ι e he)⟩
    hres.symm_of_nerve)
  have hGk : IsExtendedFrom π q P (b ≫ elementsToTotal q) :=
    (h.isExtendedFrom_iff b hb).2 fun x₀ => hcol x₀.1
  refine hGk.of_areNaturallyEquivalentOver (areNaturallyEquivalentOver_of_transformation (q := q)
    t h₀ h₁ ?_ ((isInvertibleTransformation_iff_edges t).2
      (h.isEquivalenceEdge_track hG hFs h₀ h₁ ht
        (hdetect hG hFs (hE hG hGk) hF h₀ h₁ ht hi))))
  rw [ht, ← hG.1]

end FurtherTheory.GluedHomology

end
