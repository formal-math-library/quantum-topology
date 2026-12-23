/-
The ∞-category of algebras over an ∞-operad represents families of maps of ∞-operads.
-/
import Canon.AlgebraicTopology.Quasicategory.Operad.TensorProduct
import Canon.Lemmas.Links3.InfinityCat.OverMaps

/-!
# Algebras over an ∞-operad

The ∞-category `Alg_O(P)` is the full subcategory of the functors `O^⊗ ⟶ P^⊗` over `N(Fin∗)` on the
maps of ∞-operads: a map from a simplicial set `K` to it is the same as a map `O^⊗ × K ⟶ P^⊗` over
`N(Fin∗)` that is a map of ∞-operads at every vertex of `K`.

## Main result

* `SSet.existsUnique_inertPreservingFunctors_iff`
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

variable {O P K : SSet.{u}}

/-- The member at a vertex of a family of functors over a base. -/
private theorem toHom_app {p : O ⟶ finPointedNerve.{u}} {q : P ⟶ finPointedNerve.{u}}
    (b : K ⟶ relativeFunctorSpace p q) (k : K _⦋0⦌) :
    relativeFunctorSpace.toHom (b.app _ k) =
      lift (𝟙 O) (const k) ≫ uncurry (b ≫ pullback.fst ((ihom O).map q) _) := by
  have e : yonedaEquiv.symm (b.app _ k) = yonedaEquiv.symm k ≫ b :=
    (Equiv.symm_apply_eq _).2 (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply])
  rw [Published3.OverMaps.toHom_eq, Published3.OverMaps.toMap, e, Category.assoc,
    uncurry_natural_left, ← Category.assoc, lift_whiskerLeft]
  congr 2

/-- **`Alg_O(P)` is the full subcategory on the maps of ∞-operads**: a family of functors
`O^⊗ ⟶ P^⊗`, parametrised by a simplicial set `K`, comes from exactly one map `K ⟶ Alg_O(P)` if and
only if it lies over `N(Fin∗)` and its member at each vertex of `K` is a map of ∞-operads. -/
theorem existsUnique_inertPreservingFunctors_iff (p : O ⟶ finPointedNerve.{u})
    (q : P ⟶ finPointedNerve.{u}) (F : O ⊗ K ⟶ P) :
    (∃! a : K ⟶ (inertPreservingFunctors p q : SSet.{u}),
      uncurry (a ≫ (inertPreservingFunctors p q).ι ≫ pullback.fst ((ihom O).map q) _) = F) ↔
      F ≫ q = fst O K ≫ p ∧ ∀ k : K _⦋0⦌, IsOperadMap p q (lift (𝟙 O) (const k) ≫ F) := by
  constructor
  · rintro ⟨a, rfl, -⟩
    refine ⟨?_, fun k => ?_⟩
    · rw [← uncurry_natural_right, Category.assoc, Category.assoc, pullback.condition]
      exact Published3.OverMaps.uncurry_comp_const (a ≫ (inertPreservingFunctors p q).ι ≫
        pullback.snd _ _)
    · have h := (Published3.OverMaps.mem_largestWith_zero_iff _).1 (a.app _ k).2 (𝟙 _)
      rw [op_id, Functor.map_id_apply] at h
      have e := toHom_app (a ≫ (inertPreservingFunctors p q).ι) k
      rw [Category.assoc] at e
      rw [← e]
      refine ⟨?_, h⟩
      rw [Published3.OverMaps.toHom_eq, Category.assoc, Published3.OverMaps.toMap_comp,
        lift_fst_assoc, Category.id_comp]
  · rintro ⟨h, hk⟩
    let b : K ⟶ relativeFunctorSpace p q :=
      pullback.lift (curry F) (stdSimplex.isTerminalObj₀.from K) (by
        rw [← curry_natural_right, h, ← Published3.OverMaps.uncurry_comp_const
          (stdSimplex.isTerminalObj₀.from K), curry_uncurry])
    have hb : uncurry (b ≫ pullback.fst ((ihom O).map q) _) = F := by
      rw [pullback.lift_fst, uncurry_curry]
    have hmem : Subcomplex.range b ≤ inertPreservingFunctors p q := by
      rintro n _ ⟨x, rfl⟩
      refine (Published3.OverMaps.mem_largestWith_zero_iff _).2 fun θ => ?_
      rw [← NatTrans.naturality_apply, toHom_app, hb]
      exact (hk _).2
    refine ⟨Subcomplex.lift b hmem, hb, fun a ha => ?_⟩
    rw [← cancel_mono (inertPreservingFunctors p q).ι, Subcomplex.lift_ι]
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, ← ha, curry_uncurry]

end SSet
