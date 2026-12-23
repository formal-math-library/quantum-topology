/-
The classes of a compact 4-manifold come from its infinite cyclic covering.
-/
import Canon.Lemmas.CyclicCover.WangFinite
import Canon.Lemmas.Knot.Blanchfield.Covering
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Lemmas.TopManifold.SphereProductHomology
import Canon.Topology.InfiniteCyclicCovering

/-!
# Classes of the infinite cyclic covering

Let `E → W` be the infinite cyclic covering of a compact manifold with infinite cyclic first
homology, and let `t` be the generating covering transformation.  By Nakayama's lemma `t` fixes no
class in `H₁(E; ℤ)` other than zero, so `H₂(E; ℤ) → H₂(W; ℤ)` is onto.

## Main results

* `Supplements.surjective_integralH2Map`
-/

open AlgebraicTopology CategoryTheory LaurentPolynomial SingularHomology CyclicCovering

namespace Supplements

section Chains

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {p : E → Y}

/-- If the covering transformation fixes no class of degree `k` other than zero, all the classes of
degree `k + 1` of the base come from the covering. -/
theorem surjective_homologyMap_proj (hp : IsAddQuotientCoveringMap p ℤ) (k : ℕ)
    (hE : ∀ z : (singularChainComplexB ℤ E).homology k,
      (HomologicalComplex.homologyMap (singularChainMap ℤ (deck hp 1)) k).hom z = z → z = 0) :
    Function.Surjective
      (HomologicalComplex.homologyMap (singularChainMap ℤ (proj hp)) (k + 1)).hom := by
  intro y
  obtain ⟨w, hw, rfl⟩ := exists_cycleClass ℤ (k + 1) y
  obtain ⟨v, rfl⟩ := surjective_singularChainMap_proj hp (k + 1) w
  -- the boundary of the lift `v` is `t u - u` for a cycle `u`
  have h1 : ((singularChainMap ℤ (proj hp)).f k).hom
      (((singularChainComplexB ℤ E).d (k + 1) k).hom v) = 0 :=
    (congrArg (fun g => g.hom v) ((singularChainMap ℤ (proj hp)).comm (k + 1) k)).symm.trans
      ((isCycle_succ_iff ℤ k _).1 hw)
  obtain ⟨u, hu⟩ := exists_eq_deck_sub_of_singularChainMap_proj_eq_zero hp k _ h1
  have hcu : IsCycle ℤ (singularChainComplexB ℤ E) k u := by
    apply eq_zero_of_singularChainMap_deck_eq hp
    have h3 := congrArg ((singularChainComplexB ℤ E).d k ((ComplexShape.down ℕ).next k)).hom hu
    have h5 : ((singularChainComplexB ℤ E).d k ((ComplexShape.down ℕ).next k)).hom
        (((singularChainComplexB ℤ E).d (k + 1) k).hom v) = 0 := isCycle_d ℤ k v
    rw [map_sub, h5] at h3
    have h6 := congrArg (fun g => g.hom u)
      ((singularChainMap ℤ (deck hp 1)).comm k ((ComplexShape.down ℕ).next k))
    exact h6.symm.trans (sub_eq_zero.1 h3.symm)
  -- its class is fixed by `t`, so `u` is a boundary
  obtain ⟨z, hz⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ k u hcu (hE _ (by
    rw [homologyMap_cycleClass ℤ _ k u hcu, ← sub_eq_zero,
      ← cycleClass_sub ℤ k _ _ (isCycle_map ℤ _ k u hcu) hcu, ← hu, cycleClass_d]))
  -- which corrects the lift
  have hc : IsCycle ℤ (singularChainComplexB ℤ E) (k + 1)
      (v - (((singularChainMap ℤ (deck hp 1)).f (k + 1)).hom z - z)) := by
    have h7 : ((singularChainComplexB ℤ E).d (k + 1) k).hom
        (((singularChainMap ℤ (deck hp 1)).f (k + 1)).hom z) =
          ((singularChainMap ℤ (deck hp 1)).f k).hom u :=
      (congrArg (fun g => g.hom z) ((singularChainMap ℤ (deck hp 1)).comm (k + 1) k)).trans
        (congrArg ((singularChainMap ℤ (deck hp 1)).f k).hom hz)
    refine (isCycle_succ_iff ℤ k _).2 ?_
    rw [map_sub, map_sub, h7, hz, hu, sub_self]
  refine ⟨cycleClass ℤ _ (k + 1) _, (homologyMap_cycleClass ℤ _ (k + 1) _ hc).trans ?_⟩
  rw [map_sub, map_sub, singularChainMap_proj_deck, sub_self, sub_zero]

end Chains

variable {E W : Type} [TopologicalSpace E] [TopologicalSpace W] {p : C(E, W)} {t : E ≃ₜ E}

/-- **The classes of degree two come from the infinite cyclic covering**, for a compact manifold
with infinite cyclic first homology. -/
theorem surjective_integralH2Map [CompactSpace W] {n : ℕ} [NeZero n]
    (hW : TopManifold.IsTopologicalManifold n W) (hp : IsInfiniteCyclicCovering p t)
    (a : integralH1 W ≃+ ℤ) : Function.Surjective (integralH2Map p) := by
  have := hp.2.2.1
  have := hp.2.1.pathConnectedSpace p.continuous
  have := hW.t2Space
  have := hW.locallyPathConnectedSpace
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  obtain ⟨hq, hψ, ⟨Φ⟩⟩ := hp.exists_linearEquiv_deckHomology e
  have : Group.FG (FundamentalGroup W (p e)) :=
    hW.semilocallySimplyConnected.fundamentalGroup_fg (p e)
  classical
  obtain ⟨S, hS, π, hπ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective.1 this
  have := hS.fintype
  have := Alexander.Module.finite_of_surjective π _ hπ hψ
  have := Module.Finite.equiv Φ
  have : IsCyclic (Abelianization (FundamentalGroup W (p e))) :=
    ((Hurewicz.hurewiczAddEquiv ULift.moduleEquiv (p e)).trans a).toMultiplicative.isCyclic.2
      inferInstance
  let f : t.homologyModule →ₗ[ℤ[T;T⁻¹]] t.homologyModule :=
    (T 1 : ℤ[T;T⁻¹]) • LinearMap.id - LinearMap.id
  have hf : Function.Surjective f := fun y => by
    obtain ⟨x, hx⟩ := Alexander.Module.surjective_T_smul_sub _ hψ
      (MonoidHom.ker_eq_commutator_of_isCyclic_abelianization _ hψ) (Φ.symm y)
    refine ⟨Φ x, ?_⟩
    show (T 1 : ℤ[T;T⁻¹]) • Φ x - Φ x = y
    rw [← map_smul, ← map_sub]
    exact (congrArg Φ hx).trans (Φ.apply_symm_apply y)
  have hi := OrzechProperty.injective_of_surjective_endomorphism f hf
  let _ := t.zpowAddAction
  refine surjective_homologyMap_proj hq 1 fun z hz => hi (a₂ := 0) ?_
  rw [map_zero]
  exact sub_eq_zero.2 ((Homeomorph.T_smul t 1 z).trans hz)

end Supplements
