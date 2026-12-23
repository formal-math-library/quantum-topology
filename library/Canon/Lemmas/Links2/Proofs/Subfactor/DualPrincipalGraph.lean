import Canon.Bridge.Proofs.Subfactor.Extremality
import Canon.Lemmas.Links2.Proofs.Subfactor.OnL2
import Canon.Lemmas.Links2.Proofs.Subfactor.PrincipalGraph
import Canon.Subfactor.SmallIndex.Proofs.Foundations.PrincipalGraph.Tower

/-!
# The dual principal graph

The proofs read the dual principal graph of a subfactor `N` of `M` off a Jones tower: it is the
Bratteli diagram of the relative commutants of `M` in the tower, without its reflected part.  The
official dual principal graph is a graph of bimodules, the irreducible `M`-`M` and `M`-`N`
bimodules in the tensor powers of `M` over `N`.  The two are isomorphic as pointed graphs, for
every subfactor of finite index and every Jones tower of it.

## Main results

* `Published2.Links.Subfactor.isDualPrincipalGraph_dualPrincipalGraph`: the graph of the tower is
  an official dual principal graph.
* `Published2.Links.Subfactor.isDualPrincipalGraph_iff`: the others are the isomorphic graphs.
-/

open Subfactor
open scoped ComplexOrder

universe u v

namespace Published2.Links.Subfactor

open SharedLemmasB (pointedGraphEquiv)
open Canon.Subfactor (self)

variable {M : Type u} [CStarAlgebra M] [Canon.FiniteVonNeumannAlgebra M] [Canon.IIOneFactor M]
  {N : Canon.Subfactor M}

/-- Given a Jones tower of a subfactor `N` of `M` in the proofs, a pointed graph is officially the
dual principal graph of the inclusion that `N` is on `L²(M)` exactly when it is isomorphic to the
dual principal graph of the tower. -/
theorem isDualPrincipalGraph_iff (T : N.JonesTower) {V : Type v} (Γ : PointedGraph V) :
    (onL2 N).IsDualPrincipalGraph (onL2 (self M)) Γ ↔
      Γ.Isomorphic (pointedGraphEquiv T.dualPrincipalGraph).2 := by
  obtain ⟨U, e, hU, he, hJ⟩ := exists_isJonesTower_union (isIIOneFactor_onL2 N)
    (isIIOneFactor_onL2 _) onL2_le_self isTrace_onL2 ((hasFiniteIndex_iff N).1 T.hasFiniteIndex)
    (onL2Equiv M) tr_eq_inner N (fun _ => leftMul_mem_onL2_iff) T
  rw [SmallIndexSubfactors.isDualPrincipalGraph_iff_isomorphic_tower hJ]
  -- the algebras of the odd row are the relative commutants in the union of the tower
  have key (k : ℕ) (X : T.obj (k + 1)) := mem_higherRelativeCommutant_iff_toUnion T hU
    (Nat.le_add_left 1 k) X
  let φ (k : ℕ) : T.oddRow k →⋆ₐ[ℂ] relativeCommutant (U 1) (U (k + 1)) :=
    ((T.toUnion (k + 1)).comp (T.higherRelativeCommutant (Nat.le_add_left 1 k)).subtype).codRestrict
      _ fun X => (key k X.1).1 X.2
  have hφ (k : ℕ) : Function.Bijective (φ k) := by
    refine ⟨fun X Y h => Subtype.ext (T.toUnion_injective (k + 1) (congrArg Subtype.val h)),
      fun y => ?_⟩
    obtain ⟨X, hX⟩ := (hU (k + 1) _).1 (Tower.mem_of_mem_relativeCommutant y.2)
    exact ⟨⟨X, (key k X).2 (hX ▸ y.2)⟩, Subtype.ext hX⟩
  let g (k : ℕ) := (StarAlgEquiv.ofBijective (φ k) (hφ k)).symm
  have hg (k : ℕ) (y : relativeCommutant (U 1) (U (k + 1))) : T.toUnion (k + 1) (g k y).1 = y.1 :=
    congrArg Subtype.val ((g k).symm_apply_apply y)
  have (k : ℕ) : FiniteDimensional ℂ (relativeCommutant (U 1) (U (k + 1))) :=
    have := T.finiteDimensional_oddRow k
    LinearEquiv.finiteDimensional (g k).symm.toAlgEquiv.toLinearEquiv
  have he₀ (k : ℕ) :
      (if k + 1 = 0 then 0 else e (k + 1 + 1)) = T.toUnion (k + 3) (T.proj (k + 1)) :=
    (if_neg k.succ_ne_zero).trans (he (k + 1))
  obtain ⟨f, -, hbase, hf⟩ := exists_equiv_principalPart
    (A₀ := fun k => relativeCommutant (U 1) (U (k + 1)))
    (e₀ := fun k => if k = 0 then 0 else e (k + 1))
    (e := fun k => T.commutantProj (Nat.le_add_left 1 k))
    (ι := fun k => T.commutantIncl (Nat.le_add_left 1 k)) (T.isMinimalProjection_one 1)
    (SmallIndexSubfactors.isMinimalProjection_one_dual hJ) T.unionTr
    (fun k x hx hx0 => by
      obtain ⟨r, hr, hxr⟩ := hJ.isAlgebraic.tr_star_mul_self_pos (k + 1) x
        (Tower.mem_of_mem_relativeCommutant hx) hx0
      exact hxr.symm ▸ Complex.zero_lt_real.2 hr)
    (if_pos rfl)
    (fun k => (if_neg k.succ_ne_zero).symm ▸ Tower.mem_relativeCommutant_iff.2
      ⟨hJ.isAlgebraic.e_mem (k + 1), fun s hs => (hJ.isAlgebraic.e_commute (k + 1)
        (hJ.isAlgebraic.mono_le (Nat.le_add_left 1 k) hs)).symm⟩)
    (fun k x hx => Tower.mem_relativeCommutant_of_le le_rfl (hJ.isAlgebraic.mono (k + 1)) hx) g
    (fun k x hx => Subtype.ext (T.toUnion_injective (k + 2)
      (((T.toUnion_incl (k + 1) _).trans (hg k x)).trans (hg (k + 1) ⟨x.1, hx⟩).symm)))
    (fun k hk => Subtype.ext (T.toUnion_injective (k + 3) ((hg (k + 2) ⟨_, hk⟩).trans (he₀ k))))
  exact ⟨fun ⟨E, hb, hE⟩ => ⟨E.trans f, (congrArg f hb).trans hbase, fun v w =>
    (hf _ _).trans (hE v w)⟩, fun ⟨E, hb, hE⟩ => ⟨E.trans f.symm,
      f.symm_apply_eq.2 (hb.trans hbase.symm), fun v w => (hf _ _).symm.trans
        ((congrArg₂ _ (f.apply_symm_apply _) (f.apply_symm_apply _)).trans (hE v w))⟩⟩

/-- The dual principal graph of a Jones tower of a subfactor `N` of `M` in the proofs is officially
the dual principal graph of the inclusion that `N` is on `L²(M)`. -/
theorem isDualPrincipalGraph_dualPrincipalGraph (T : N.JonesTower) :
    (onL2 N).IsDualPrincipalGraph (onL2 (self M)) (pointedGraphEquiv T.dualPrincipalGraph).2 :=
  (isDualPrincipalGraph_iff T _).2 ⟨Equiv.refl _, rfl, fun _ _ => rfl⟩

end Published2.Links.Subfactor
