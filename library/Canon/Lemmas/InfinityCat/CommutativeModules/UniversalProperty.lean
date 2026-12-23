import Canon.Lemmas.InfinityCat.CommutativeModules.PairFamily

/-!
# The universal property of modules over commutative algebras

The maps from a simplicial set `K` to `Mod(C)^⊗` over given pointed finite sets and algebras are the
maps on the semi-inert maps out of these pointed sets that are given by the algebras on null maps
and carry inert morphisms to inert morphisms (Lurie, *Higher algebra*, Construction 3.3.3.1 and
Definition 3.3.3.8).

## Main result

* `InfinityCat.commutativeModules.exists_equiv_pairs`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.commutativeModules

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {K : SSet.{u}}

/-- **The universal property of `Mod(C)^⊗`.**  Let `c` be pointed finite sets and `a` commutative
algebras over a simplicial set `K`.  By their values, the maps `K ⟶ Mod(C)^⊗` over `c` and `a` are
the maps over `N(Fin_*)` to `C` from the semi-inert maps out of the sets `c` which are `a` on null
maps and, at each vertex of `K`, carry inert morphisms to inert morphisms. -/
theorem exists_equiv_pairs (c : K ⟶ NFin.{u})
    (a : K ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})) :
    ∃ e : {φ : K ⟶ commutativeModules q // φ ≫ toFinPointed q = c ∧ φ ≫ toAlgebras q = a} ≃
        {H : (matchedPairs c semiInertArrows.source : SSet.{u}) ⟶ C //
          H ≫ q = (matchedPairs c semiInertArrows.source).ι ≫ snd _ _ ≫ semiInertArrows.target ∧
          (∀ d (p : (matchedPairs c semiInertArrows.source : SSet.{u}).obj d),
            p.1.2 ∈ semiInertArrows.null.obj d → H.app d p =
              (algebraEval q).app d (a.app d p.1.1, semiInertArrows.target.app d p.1.2)) ∧
          ∀ (t : K _⦋0⦌) (p : (matchedPairs c semiInertArrows.source : SSet.{u}) _⦋1⦌),
            p.1.1 = K.σ 0 t → NFin.IsInertEdge (semiInertArrows.target.app _ p.1.2) →
              IsCoCartesianEdge q (H.app _ p)},
      ∀ φ d (k : K.obj d) (s : semiInertArrows.{u}.obj d) hx hp,
        value (φ.1.app d k) s hx = (e φ).1.app d ⟨(k, s), hp⟩ := by
  refine ⟨Equiv.ofBijective (fun φ => ⟨valueMap q ((matchedPairs c semiInertArrows.source).ι ≫
    fst _ _ ≫ φ.1) ((matchedPairs c semiInertArrows.source).ι ≫ snd _ _) ?_, ?_, fun d p hp => ?_,
      fun t p ht hp => ?_⟩) ⟨fun φ ψ h => Subtype.ext (hom_ext_value (φ.2.1.trans ψ.2.1.symm)
        (φ.2.2.trans ψ.2.2.symm) fun d k s hx hy => ?_), fun H => ?_⟩, fun φ d k s hx hp => rfl⟩
  · exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun p =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app φ.2.1 d) p.1.1).trans p.2
  · exact (valueMap_comp _ _ _).trans (Category.assoc _ _ _)
  · refine (value_of_mem_null _ _ hp _).trans (congrArg (fun x => (algebraEval q).app d (x, _)) ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app φ.2.2 d) p.1.1
  · have h : φ.1.app _ p.1.1 = (commutativeModules q).σ 0 (φ.1.app _ t) :=
      (congrArg (φ.1.app _) ht).trans (SSet.σ_naturality_apply φ.1 0 t)
    exact (congrArg (IsCoCartesianEdge q) (value_congr h rfl _)).mpr
      (isCoCartesianEdge_value (φ.1.app _ t) p.1.2 hp _)
  · have hp : c.app d k = semiInertArrows.source.app d s :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app φ.2.1 d) k).symm.trans hx
    exact congrArg (fun H => H.1.app d ⟨(k, s), hp⟩) h
  · obtain ⟨φ, hc, ha, h⟩ := exists_ofPairs c a H.1 H.2.1 H.2.2.1 H.2.2.2
    exact ⟨⟨φ, hc, ha⟩, Subtype.ext (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun p =>
      h d p.1.1 p.1.2 _ p.2)⟩

end InfinityCat.commutativeModules
