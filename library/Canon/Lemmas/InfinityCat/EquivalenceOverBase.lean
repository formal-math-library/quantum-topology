/-
Equivalences of coCartesian fibrations are equivalences over the base.
-/
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.SectionsRestrictionAdjoint

/-!
# Equivalences of coCartesian fibrations over a quasicategory

A map over the base between coCartesian fibrations over a quasicategory that is an equivalence of
simplicial sets is an equivalence over the base: any inverse is moved over the base by transport
along the homotopy of the base, and the transformations are corrected by composites of coCartesian
homotopies.  In particular restriction of coCartesian sections along an equivalence is an
equivalence over the parameters.

## Main results

* `InfinityCat.IsEquivalence.isEquivalenceOver`: the criterion.
* `InfinityCat.isEquivalenceOver_coCartesianSectionsRestrict_of_isEquivalence`: restriction along
  an equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X Y S : SSet.{u}}

/-- The components of an invertible transformation are coCartesian over any base. -/
theorem isCoCartesianEdge_component_of_isInvertibleTransformation [Quasicategory S]
    {q : Y ⟶ S} (hq : IsCoCartesianFibration q) {h : X ⊗ Δ[1] ⟶ Y}
    (hh : IsInvertibleTransformation h) (k : X _⦋0⦌) :
    IsCoCartesianEdge q (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ h)) :=
  have := hq.1
  have : Quasicategory Y := quasicategory_of_innerFibration q
  isCoCartesianEdge_of_isInvertibleEdge hq.1
    (Edge.mk' (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ h))) ((isInvertibleEdge_iff_edge _).1 (hh k))

/-- **An equivalence between coCartesian fibrations over a quasicategory is an equivalence over
it.** -/
theorem IsEquivalence.isEquivalenceOver [Quasicategory S] {p : X ⟶ S} {q : Y ⟶ S} {e : X ⟶ Y}
    (h : IsEquivalence e) (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    (he : e ≫ q = p) : IsEquivalenceOver p q e := by
  have := hp.1
  have := hq.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  have : Quasicategory Y := quasicategory_of_innerFibration q
  obtain ⟨G, η, ε, η₀, η₁, ε₀, ε₁, hη, hε, σ, σ₂, σ₀, σ₁⟩ := h.exists_adjointInverse
  -- the inverse, moved over the base
  obtain ⟨L, hLp, hL₀, hLc⟩ := hp.exists_coCartesian_homotopy G (ε ≫ q) (by
    rw [← Category.assoc, ε₀, Category.assoc, he])
  refine ⟨he, ι₁ ≫ L, by rw [Category.assoc, hLp, ← Category.assoc, ε₁, Category.id_comp],
    ?_, ?_⟩
  · -- the composite of the unit and the transport is over the identity
    obtain ⟨c, c₀, c₁, cp, hc⟩ := exists_invertible_composite (G := p) hp.1 η (e ▷ Δ[1] ≫ L)
      (by rw [η₁, ι₀_comp_assoc, hL₀]) (σ ≫ q)
      (by rw [← Category.assoc, σ₂, Category.assoc, he])
      (by rw [← Category.assoc, σ₀, Category.assoc, Category.assoc, hLp])
      (by rw [← Category.assoc, σ₁, Category.assoc, he])
      (isCoCartesianEdge_component_of_isInvertibleTransformation hp hη)
      (fun k => by
        rw [lift_whiskerRight_assoc, const_comp]
        exact hLc _)
    exact areNaturallyEquivalentOver_of_transformation c (c₀.trans η₀)
      (c₁.trans (by rw [ι₁_comp_assoc])) (cp.trans (by rw [Category.id_comp])) hc
  · -- the transport and the counit have the same start and the same projection
    obtain ⟨c, c₀, c₁, cq, hc⟩ := hq.exists_invertible_between_ends (L ≫ e) ε
      (by rw [Category.assoc, he, hLp]) (by rw [← Category.assoc ι₀ L e, hL₀, ε₀])
      (fun k => by
        refine isCoCartesianEdge_of_isInvertibleEdge hq.1
          (Edge.mk' (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ L ≫ e))) ?_
        have hk : IsInvertibleEdge (Edge.mk' (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ L))) := by
          refine (isInvertibleEdge_iff_edge _).2
            (IsCoCartesianEdge.isInvertibleEdge_of_base hp.1 _ (hLc k) ?_)
          change S.IsInvertibleEdge (p.app _ (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ L)))
          rw [← SSet.yonedaEquiv_comp, Category.assoc, hLp, ← Category.assoc,
            SSet.yonedaEquiv_comp]
          exact (isInvertibleEdge_iff_edge _).1 ((hε k).map q)
        refine (congrArg Y.IsInvertibleEdge ?_).mp ((isInvertibleEdge_iff_edge _).1 (hk.map e))
        change e.app _ (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ L)) = yonedaEquiv _
        rw [← SSet.yonedaEquiv_comp, Category.assoc])
      (isCoCartesianEdge_component_of_isInvertibleTransformation hq hε)
    exact areNaturallyEquivalentOver_of_transformation c (c₀.trans (Category.assoc _ _ _).symm)
      (c₁.trans ε₁) (cq.trans (by simp only [Category.assoc])) hc

variable {P Q Z : SSet.{u}} [Quasicategory S] {q : X ⟶ S}

/-- Restriction of coCartesian sections along an equivalence of the index is an equivalence over
the parameters. -/
theorem isEquivalenceOver_coCartesianSectionsRestrict_of_isEquivalence
    (hq : IsCoCartesianFibration q) [Quasicategory Z] (g : Q ⊗ Z ⟶ S) {j : P ⟶ Q}
    (hj : IsEquivalence j) :
    IsEquivalenceOver (coCartesianSectionsProj q g) (coCartesianSectionsProj q (j ▷ Z ≫ g))
      (coCartesianSectionsRestrict q g j) := by
  obtain ⟨k, η, ε, η₀, η₁, ε₀, ε₁, -, -, σ, σ₂, σ₀, σ₁⟩ := hj.exists_adjointInverse
  exact (isEquivalence_coCartesianSectionsRestrict_of_adjoint hq g j k η η₀ η₁ ε ε₀ ε₁ σ σ₂ σ₀
    σ₁).isEquivalenceOver hq.isCoCartesianFibration_familiesProj
    hq.isCoCartesianFibration_familiesProj (coCartesianSectionsRestrict_proj q g j)

end InfinityCat
