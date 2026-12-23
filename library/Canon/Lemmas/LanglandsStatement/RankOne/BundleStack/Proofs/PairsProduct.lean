import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToPrestackProduct
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.Proofs.PairClasses

/-!
# Maps of pairs after a product with a stack

Let `P → M` be a map such that all derived stacks are local along its product with the map from a
prestack on ordinary algebras to its derived stack `G`.  Then they are local along the product with
`G` of the maps of pairs `P × V → M × V`.

## Main definitions

* `DerivedGeometry.Prestack.prod.exchange`: the exchange of two factors of a product.

## Main results

* `DerivedGeometry.ClassicalPrestack.isLocalAlong_toPrestackPairs_map`: maps of pairs.
-/

universe u

open CategoryTheory SSet InfinityCat DerivedGeometry.Prestack

noncomputable section

namespace DerivedGeometry

namespace Prestack

variable {k : Type u} [CommRing k] {Y Y' T T' : Prestack k}

/-- The exchange of the last two factors of a product. -/
def prod.exchange (Y T T' : Prestack k) : prod (prod Y T) T' ≅ prod (prod Y T') T where
  hom := prod.lift (prod.map (prod.fst Y T) (𝟙 T')) (prod.fst _ _ ≫ prod.snd _ _)
  inv := prod.lift (prod.map (prod.fst Y T') (𝟙 T)) (prod.fst _ _ ≫ prod.snd _ _)
  hom_inv_id := by
    refine prod.hom_ext (prod.hom_ext ?_ ?_) ?_ <;>
      simp [prod.map, prod.lift_fst, prod.lift_snd, reassoc_of% @prod.lift_fst]
  inv_hom_id := by
    refine prod.hom_ext (prod.hom_ext ?_ ?_) ?_ <;>
      simp [prod.map, prod.lift_fst, prod.lift_snd, reassoc_of% @prod.lift_fst]

/-- The exchange is natural in the first factor. -/
theorem prod.exchange_naturality (f : Y ⟶ Y') :
    (prod.exchange Y T T').hom ≫ prod.map (prod.map f (𝟙 T')) (𝟙 T) =
      prod.map (prod.map f (𝟙 T)) (𝟙 T') ≫ (prod.exchange Y' T T').hom := by
  refine prod.hom_ext (prod.hom_ext ?_ ?_) ?_ <;>
    simp [prod.map, prod.exchange, prod.lift_fst, prod.lift_snd, reassoc_of% @prod.lift_fst]

/-- Every prestack is local along the exchange. -/
theorem isLocalAlong_exchange {V : Over (animatedAlgebras k : SSet.{u + 1})}
    (hV : leftFibrations V.hom) : IsLocalAlong (prod.exchange Y T T').hom.hom V :=
  have : IsIso (prod.exchange Y T T').hom.hom :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _).map (prod.exchange Y T T').hom))
  isLocalAlong_of_isIso hV _

end Prestack

namespace ClassicalPrestack

variable {k : Type u} [Field k] [Algebra ℚ k] {P U : ClassicalPrestack k} {M G : Prestack k}

/-- **Maps of pairs after a product with a stack**: if derived stacks are local along the map
`P × U → M × G` of `β : P → M` and of the map `γ` from `U` to its derived stack `G`, then they are
local along `(P × V) × G → (M × V) × G`. -/
theorem isLocalAlong_toPrestackPairs_map {β : P.toPrestack ⟶ M} {γ : U.toPrestack ⟶ G}
    (hγ : IsUniversalMapTo IsDerivedStack γ.hom)
    (h : ∀ E : Over (animatedAlgebras k), IsDerivedStack E → IsLocalAlong
      (prod.lift (toPrestackMap (fiberProductFst P.toFinal U.toFinal) ≫ β)
        (toPrestackMap (fiberProductSnd P.toFinal U.toFinal) ≫ γ)).hom E)
    (V : ClassicalPrestack k) {E : Over (animatedAlgebras k)} (hE : IsDerivedStack E) :
    IsLocalAlong (prod.map (toPrestackPairs β V) (𝟙 G)).hom E := by
  have hc (V : ClassicalPrestack k) (E) (hE : IsDerivedStack E) :
      IsLocalAlong (toPrestackProd P V).hom E :=
    isLocalAlong_toPrestackProd (fun _ => inferInstance) hE.1
  have hβ (E) (hE : IsDerivedStack E) : IsLocalAlong (prod.map β (𝟙 G)).hom E := by
    have e : prod.lift (toPrestackMap (fiberProductFst P.toFinal U.toFinal) ≫ β)
        (toPrestackMap (fiberProductSnd P.toFinal U.toFinal) ≫ γ) =
          (toPrestackProd P U ≫ prod.map (𝟙 _) γ) ≫ prod.map β (𝟙 G) := by
      refine prod.hom_ext ?_ ?_ <;>
        simp [prod.map, toPrestackProd, prod.lift_fst, prod.lift_snd, reassoc_of% @prod.lift_fst,
          reassoc_of% @prod.lift_snd]
    have h' := e ▸ h E hE
    exact .of_comp_left
      ((hc U E hE).comp (isLocalAlong_prodMap _ (fun V hV => hγ.2.2 V hV.1 hV) hE)) h'
  have hβ' (E) (hE : IsDerivedStack E) :
      IsLocalAlong (prod.map (prod.map β (𝟙 V.toPrestack)) (𝟙 G)).hom E := by
    have h' := (isLocalAlong_map_id V.toPrestack hβ hE).comp
      (isLocalAlong_exchange (Y := M) (T := G) hE.1)
    rw [← ObjectProperty.FullSubcategory.comp_hom, ← prod.exchange_naturality] at h'
    exact (isLocalAlong_exchange hE.1).of_comp_left h'
  have e : prod.map (toPrestackPairs β V) (𝟙 G) =
      prod.map (toPrestackProd P V) (𝟙 G) ≫ prod.map (prod.map β (𝟙 V.toPrestack)) (𝟙 G) := by
    refine prod.hom_ext (prod.hom_ext ?_ ?_) ?_ <;>
      simp [prod.map, toPrestackPairs, toPrestackProd, prod.lift_fst, prod.lift_snd,
        reassoc_of% @prod.lift_fst]
  exact e ▸ (isLocalAlong_map_id G (hc V) hE).comp (hβ' E hE)

end ClassicalPrestack

end DerivedGeometry

end
