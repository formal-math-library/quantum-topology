import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.MoritaReversals
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.Cubes
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.Reduction
import Canon.CobordismGeneral.Slices.Proofs.TruncationDuals
import Canon.Lemmas.HigherCat.MoritaRows
import Canon.TangleGeneral.Targets.Proofs.Truncation

/-!
# Duals in the higher categories of algebras, with pointings or without

The pointings play no part in the duals of the Morita category: every Morita `Γ`-object of symmetric
monoidal rows has them.  Its truncation, which keeps the invertible maps of bimodules alone, is a
symmetric monoidal (∞,n)-category with duals.

## Main results

* `HigherCat.isKDualizable_of_isMoritaRows`
* `HigherCat.hasDuals_truncation_iff`: duals of the truncation.
* `HigherCat.IsMoritaGamma.isSymmetricMonoidalComplete_and_hasDuals`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat
open HigherCat.NUpleSimplicialSpace (truncation)

namespace HigherCat

variable {n m : ℕ}

/-- Every Morita `Γ`-object of symmetric monoidal rows, that is, every Morita category of algebras
with `n` compatible multiplications, is `n`-dualizable. -/
theorem isKDualizable_of_isMoritaRows (hn : 1 ≤ n) {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (hB : IsMoritaRows π n B) :
    IsKDualizable n B :=
  Bridge.isKDualizable_of_isMoritaRows hn (hπ _) hB
    (fun _ hY => Bridge.kanComplex_of_isAlgRows hπ hY)
    (fun T hT => Bridge.admitsAdjointCells_deloopingSpace_moritaGamma T hn (hT n)
      (Bridge.hasCompositeZigzags hn))
    fun T hT _ hj hjn => Bridge.admitsAdjointCells_underlyingSegal_moritaGamma_of_cubes T hn (hT n)
      (fun r k _ hk => Bridge.admitsAdjointCells_fibre_cube T (hT 1)
        (fun p ι _ e => Bridge.hasDiagonalAdjoints_glueSndSpace T p ι (hT 1) e) r k hk) hj hjn

/-- The truncation to `n ≥ 1` directions has duals exactly when the symmetric monoidal diagram is
`n`-dualizable. -/
theorem hasDuals_truncation_iff (hn : 1 ≤ n)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} :
    HasDuals (C ⋙ truncation n 1) ↔ IsKDualizable n C := by
  unfold HasDuals IsKDualizable HasAdjoints AdmitsAdjoints
  rw [CobordismGeneral.Slices.cells_one_deloopingSpace_truncation hn]
  refine and_congr_right fun _ => forall₂_congr fun j _ => forall_congr' fun hj => ?_
  rw [show ((C ⋙ truncation n 1).obj (1 : ℕ)).cells j = (C.obj (1 : ℕ)).cells j from
    CobordismGeneral.Slices.cells_truncation hj _]

/-- The truncation of a symmetric monoidal complete (n+1)-fold Segal space is one. -/
theorem isSymmetricMonoidalComplete_truncation
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hC : IsSymmetricMonoidalComplete C) :
    IsSymmetricMonoidalComplete (C ⋙ truncation n 1) := by
  have h m : IsNFoldSegal ((truncation n 1).obj (C.obj m)) :=
    TangleGeneral.isNFoldSegal_truncation (hC.1.1 m)
  exact ⟨⟨h, fun m k => hC.1.2 m (op ((appendZeroFunctor n 1).obj k.unop))⟩, fun m =>
    ⟨h m, fun _ => (hC.2 m).2.1 _, fun i =>
      TangleGeneral.satisfiesCSS_truncation ((hC.2 m).2.2 i.castSucc)⟩⟩

/-- **The (∞,n)-category of algebras with `n` compatible multiplications** and their iterated
bimodules, in a symmetric monoidal infinity-category, is symmetric monoidal and has duals. -/
theorem IsMoritaGamma.isSymmetricMonoidalComplete_and_hasDuals (hn : 1 ≤ n) {V : SSet.{u}}
    {q : V ⟶ NFin.{u}} {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsMoritaGamma q n B) :
    IsSymmetricMonoidalComplete (B ⋙ truncation n 1) ∧ HasDuals (B ⋙ truncation n 1) :=
  have hB := isMoritaRows_constRows_zero_of_isMoritaGamma h
  ⟨isSymmetricMonoidalComplete_truncation
      (Bridge.isSymmetricMonoidalComplete_of_isMoritaRows (m := 0) hn (fun _ => h.1) hB),
    (hasDuals_truncation_iff hn).2 (isKDualizable_of_isMoritaRows (m := 0) hn (fun _ => h.1) hB)⟩

end HigherCat
