import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.GroupSections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.LineUnits
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.UnitSection
import Canon.StatementNotions.WebsterWilliamson.Charts.HalfTwist

/-!
# The Tate twist as a tensor product

## Main results

* `WebsterWilliamson.exists_tateTwist_hom`: the tensor product of a sheaf with the `ℓ`-adic integers
  twisted by the roots of unity maps to the Tate twist of the sheaf.
-/

open CategoryTheory MonoidalCategory Limits Opposite

noncomputable section

namespace WebsterWilliamson

open QuotientStack Charts

variable {k F : Type} [Field k] [Fintype k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {S : QuotientStack k} (χ : Character S) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]

variable (F) in
/-- The tensor product with the twist of the `ℓ`-adic integers by the roots of unity. -/
theorem exists_tateTwist_hom :
    ∃ t : (groupTensor (etaleTopology S F) ℓ).obj
        ((χ.lineCharts F).op ⋙ LineChart.tateTwist k F ℓ) ⟶ unitTwist S F (twistUnit k ℓ 1),
      ∀ N p (r : ℤ_[ℓ]) (n : N.obj.obj p), (t.app N).hom.app p (groupSection N r n) = r • n := by
  let P := (χ.lineCharts F).op ⋙ LineChart.tateTwist k F ℓ
  have h (N : WeilSheaf S F ℤ_[ℓ]) := exists_groupTensor_hom (M := P) (N := N)
    (N' := (unitTwist S F (twistUnit k ℓ 1)).obj N) (fun p (r : ℤ_[ℓ]) ↦ r • LinearMap.id)
    (fun p (r r' : ℤ_[ℓ]) ↦ add_smul r r' LinearMap.id) fun f (r : ℤ_[ℓ]) n ↦ by
      change (((isUnit_natCard k ℓ).unit ^ (-f.unop.power) : ℤ_[ℓ]ˣ) * r : ℤ_[ℓ]) • N.obj.map f n =
        twistUnit k ℓ 1 ^ f.unop.power • N.obj.map f (r • n)
      rw [← zpow_mul, neg_one_mul, map_smul, mul_smul, Units.smul_def]
  choose t ht using h
  have comp {A B D : WeilSheaf S F ℤ_[ℓ]} (a : A ⟶ B) (b : B ⟶ D) {X} (x : A.obj.obj X) :
      (a ≫ b).hom.app X x = b.hom.app X (a.hom.app X x) := rfl
  refine ⟨⟨t, fun N N' g ↦ groupTensor_hom_ext fun p r n ↦ ?_⟩, ht⟩
  rw [comp, comp, groupTensor_obj_map_groupSection, ht, ht]
  have hs (r : ℤ_[ℓ]) : r • g.hom.app p n = g.hom.app p (r • n) :=
    (map_smul (g.hom.app p).hom r n).symm
  exact hs r

end WebsterWilliamson
