import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.RationalVectorSpaces.Fibres

/-!
# Commutative algebras over the rational numbers as commutative algebra objects

In the rational vector spaces with the tensor product a commutative algebra over `ℚ` is an algebra
over the commutative operad: a map of pointed finite sets multiplies over its fibres.

## Main definitions

* `InfinityCat.FurtherTheory.RationalAlgebra.algebra R`: the algebra object of `R`.
-/

open CategoryTheory SSet Simplicial Opposite
open FoundationalLemmas.TensorPresentable.RatVect hiding index

noncomputable section

namespace InfinityCat.FurtherTheory.RationalAlgebra

/-- A product over the points that a composite sends to `k` as a product of products. -/
theorem prod_comp {R : Type} [CommMonoid R] {m l n : ℕ} (α : Fin m → Option (Fin l))
    (β : Fin l → Option (Fin n)) (k : Fin n) (x : Over (fun i => (α i).bind β) k → R) :
    ∏ i, x i = ∏ j : Over β k, ∏ i : Over α j.1, x ⟨i.1, by simp [i.2, j.2]⟩ := by
  refine Eq.trans (Fintype.prod_bijective (fun p : Σ j : Over β k, Over α j.1 =>
    (⟨p.2.1, by simp [p.2.2, p.1.2]⟩ : Over (fun i => (α i).bind β) k)) ⟨?_, fun i => ?_⟩ _ _
      fun _ => rfl).symm (Fintype.prod_sigma _)
  · rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ ⟨⟨j', hj'⟩, ⟨i', hi'⟩⟩ h
    obtain rfl : i = i' := congrArg Subtype.val h
    obtain rfl : j = j' := Option.some.inj (hi.symm.trans hi')
    rfl
  · obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 i.2
    exact ⟨⟨⟨j, hk⟩, ⟨i.1, hj⟩⟩, rfl⟩

variable (R : Type) [CommRing R] [Algebra ℚ R]

/-- The family of `m` copies of an algebra. -/
abbrev power (m : ℕ) : Fam :=
  ⟨m, fun _ => ModuleCat.of ℚ R⟩

/-- The powers of a commutative algebra, with products over the fibres of pointed maps. -/
def powers : FinPtd.{1} ⥤ Fam where
  obj k := power R k.card
  map α := ⟨α, fun j => MultilinearMap.mkPiAlgebra ℚ (Over α j) R⟩
  map_id k := hom_ext rfl fun j x => by
    refine (Finset.prod_eq_single (⟨j, rfl⟩ : Over some j)
      (fun i _ h => absurd (Subtype.ext (Option.some.inj i.2)) h)
      fun h => absurd (Finset.mem_univ _) h)
  map_comp α β := hom_ext rfl fun k x => prod_comp α β k x

/-- A commutative algebra carries inert maps to coCartesian edges. -/
theorem isOperadMap : IsOperadMap (𝟙 NFin.{1}) proj (nerveMap (powers R)) := by
  refine ⟨rfl, fun e he => ⟨he.1, ?_⟩⟩
  obtain ⟨a, b, α, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (congrArg (IsCoCartesianEdge proj) (nerveMap_app_mk₁ _ α)).mpr
    (isCoCartesianEdge_of_universal _ fun (j : Fin b.card) => ?_)
  obtain ⟨i, hi, hu⟩ := he.1 j
  have h : ∀ i' : Over α j, i' = ⟨i, hi⟩ := fun i' => Subtype.ext (hu _ i'.2)
  have e : ((powers R).map α).map j = ofUnique ⟨i, hi⟩ h LinearMap.id :=
    MultilinearMap.ext fun x => Finset.prod_eq_single (M := R) (⟨i, hi⟩ : Over α j)
      (fun i' _ h' => absurd (h i') h') fun h => absurd (Finset.mem_univ _) h
  exact e ▸ bijective_lift_ofUnique _ h Function.bijective_id

/-- The commutative algebra `R` as a commutative algebra object. -/
def algebra : (operadAlgebras (𝟙 NFin.{1}) proj : SSet.{1}) _⦋0⦌ :=
  ⟨homVertexEquiv NFin.{1} _ (nerveMap (powers R)),
    (vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv _ _) (isOperadMap R).1),
    (vertex_mem_fullSubcomplex_iff _).2 ((congrArg (IsOperadMap _ _)
      ((homVertexEquiv _ _).symm_apply_apply _)).mpr (isOperadMap R))⟩

end InfinityCat.FurtherTheory.RationalAlgebra
