import Canon.LanglandsStatement.Satake.SchubertVariety
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Points

/-!
# Loops of level zero

The entries of a loop of level zero and of its inverse are power series and generate the
functions, so the loop is an arc and gives the base point of the affine Grassmannian.

## Main results

* `MatrixRealisation.mem_range_of_isBounded_zero`: a loop of level zero is an arc.
* `MatrixRealisation.class_eq_base_of_isBounded_zero`: its class is the base point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace LanglandsStatement.MatrixRealisation

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {g : LoopGroup k H k}

/-- A loop of level zero is an arc. -/
theorem mem_range_of_isBounded_zero (hg : ρ.IsBounded 0 g) :
    g ∈ (ArcGroup.toLoopGroup k H k).range := by
  let f := LaurentSeries.ofPowerSeriesAlgHom k k
  have hf : Function.Injective f := HahnSeries.ofPowerSeries_injective
  have hser : ∀ z : LaurentSeries k, (∀ n : ℤ, n < 0 → z.coeff n = 0) → z ∈ f.range := fun z hz =>
    ⟨PowerSeries.mk fun n => z.coeff n, HahnSeries.ext (funext fun n => by
      refine (PowerSeries.coeff_coe _ n).trans ?_
      split_ifs with h
      · exact (hz n h).symm
      · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.1 h)])⟩
  have hall : ∀ x : H, g.val.ofConv x ∈ f.range := fun x => by
    have : Algebra.adjoin k (⋃ j, ⋃ a, ⋃ b,
        ({ρ.coeff j a b, HopfAlgebra.antipode k (ρ.coeff j a b)} : Set H)) ≤
          f.range.comap g.val.ofConv := by
      refine Algebra.adjoin_le fun y hy => ?_
      simp only [Set.mem_iUnion] at hy
      obtain ⟨j, a, b, rfl | rfl⟩ := hy
      · exact hser _ fun n hn => (hg j a b n (by simpa using hn)).1
      · exact hser _ fun n hn => (hg j a b n (by simpa using hn)).2
    exact this (ρ.generates ▸ Algebra.mem_top)
  let φ : H →ₐ[k] PowerSeries k :=
    (AlgEquiv.ofInjective f hf).symm.toAlgHom.comp (g.val.ofConv.codRestrict f.range hall)
  have hφ : f.comp φ = g.val.ofConv := AlgHom.ext fun x =>
    congrArg Subtype.val ((AlgEquiv.ofInjective f hf).apply_symm_apply ⟨_, hall x⟩)
  exact ⟨HopfAlgebra.Points.ofAlgHom k H φ,
    Units.ext (WithConv.ofConv_injective hφ)⟩

/-- The class of a loop of level zero is the base point. -/
theorem class_eq_base_of_isBounded_zero [IsAlgClosed k] (hg : ρ.IsBounded 0 g) :
    loopQuotientPoint k H (CommAlgCat.of k k) g = loopQuotientPoint k H (CommAlgCat.of k k) 1 := by
  refine loopQuotientPoint_ground_eq_iff.2 ?_
  rw [mul_one]
  exact inv_mem (ρ.mem_range_of_isBounded_zero hg)

end LanglandsStatement.MatrixRealisation

end
