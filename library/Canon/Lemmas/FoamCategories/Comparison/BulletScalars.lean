/-
The foams from n-labelled uprights to themselves in nFoam• are the scalars.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.Scalars
import Canon.Lemmas.FoamCategories.Comparison.BulletUnit
import Canon.Lemmas.FoamCategories.SymModel.BulletValues

/-!
# Scalar foams on `n`-labelled uprights

* `FoamCat.hasScalarEnd_replicate`: over a field of characteristic zero the foams from the
  identity web of `n`-labelled uprights to itself are exactly the scalars in `nFoam•`.
-/

universe u

open PresentedBicategory

noncomputable section

namespace FoamCat

/-- **The identity web of `n`-labelled uprights has only scalar foams in `nFoam•`**, the identity
being non-zero. -/
theorem hasScalarEnd_replicate {k : Type u} [Field k] [CharZero k] {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    HasScalarEnd k n (List.replicate s n) where
  exists_scalar _ hρ := exists_sub_smul_one_mem_bulletIdeal hn hρ
  eq_zero _ hc := SymModel.eq_zero_of_smul_one_mem_bulletIdeal
    (fun _ hd _ hm hdeg => mem_ideal_of_neg_degree_closed hn hd hm hdeg) hc

end FoamCat
