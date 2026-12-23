import Canon.Lemmas.Links2.Proofs.EquivariantChains.ChainAction
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LiftCongr

/-!
# Translates of chains of the maximal abelian covering

`Canon.MaximalAbelianCover.translateChain` multiplies a chain of the maximal abelian covering by an
element of the group ring. This is the multiplication in the official module over the group ring.
-/

open Published2.EquivariantChains

namespace Published2.Links.EquivariantChains

/-- **The combination of translates of a chain** is its official multiple by the element of the
group ring. -/
theorem chainEquiv_translateChain {X : Type} [TopologicalSpace X] {x : X}
    (P : Canon.MaximalAbelianCover X x) {n : ℕ} (z : (Canon.singularChainsOver ℤ P.Total).X n)
    (a : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) :
    chainEquiv P n (Canon.toIntChain (P.translateChain z a)) =
      a • chainEquiv P n (Canon.toIntChain z) := by
  rw [← chainEquiv_chainAction]
  congr 1
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, map_add, ha, hb]
    rfl
  | single g m =>
    rw [Canon.MaximalAbelianCover.translateChain_single, map_zsmul,
      Canon.MaximalAbelianCover.chainAction_single, Canon.pushChain_eq_map]
    rfl

end Published2.Links.EquivariantChains
