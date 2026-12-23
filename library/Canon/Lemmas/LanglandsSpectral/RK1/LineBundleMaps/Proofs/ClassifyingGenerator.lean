import Canon.Lemmas.LanglandsSpectral.RK1.LineBundleMaps.Proofs.ClassifyingBundle
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.WeightDetect
import Canon.Lemmas.LanglandsStatement.RankOne.WeightDecomposition.Proofs.GeneratorOrder

/-!
# Classes trivial on affine prestacks are pulled back from a generating line bundle

A line bundle on `pt/𝔾ₘ` that pulls back to every line bundle is a power of every generating one,
so it is that or inverse to it, the powers of a generator being distinct; hence every class trivial
on affine prestacks is a pullback of a generating line bundle or inverse to one.

See more: Toën–Vezzosi, *Homotopical algebraic geometry II*, 1.3.7.

## Main results

* `LanglandsSpectral.LineBundleMaps.eq_or_mul_eq_one_of_isGeneratingLineBundle`
* `LanglandsSpectral.LineBundleMaps.exists_map_pullback_generator`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral.LineBundleMaps

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

variable {Z : Prestack k} {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
  (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)

include hη in
/-- **A line bundle pulling back to every line bundle on `pt/𝔾ₘ` is any generating one, or inverse
to it.** -/
theorem eq_or_mul_eq_one_of_isGeneratingLineBundle {L₁ : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hL₁ : IsLineBundle Z L₁) (hline : ∀ M : (QCoh Z : SSet.{u + 1}) _⦋0⦌, IsLineBundle Z M →
      ∃ h : Z ⟶ Z, pullbackClass h (sheafClass L₁) = sheafClass M)
    {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : IsGeneratingLineBundle Z L) :
    sheafClass L = sheafClass L₁ ∨ sheafClass L * sheafClass L₁ = 1 := by
  obtain ⟨u, hu, hpow⟩ := hL.1.exists_sheafClass_zpow
  obtain ⟨n, hn⟩ := RK1.exists_zpow_of_isLineBundle hL hu hL₁
  obtain ⟨h, hh⟩ := hline L hL.1
  obtain ⟨j, hj⟩ := RK1.exists_zpow_of_isLineBundle hL hu (hL.1.pullback h)
  rw [← pullbackClass_sheafClass] at hj
  have hju : Units.map (pullbackClass h) u = u ^ j :=
    Units.ext ((congrArg (pullbackClass h) hu).trans hj)
  have hjn : j * n = 1 := by
    have e : u ^ (j * n) = u := by
      rw [zpow_mul, ← hju, ← map_zpow]
      refine Units.ext ?_
      exact (congrArg (pullbackClass h) hn.symm).trans (hh.trans hu.symm)
    refine sub_eq_zero.1 (LanglandsStatement.eq_zero_of_toSkeleton_zpow_eq_one hη
      (isSymmetricMonoidal_qcoh Z) hL hu ?_)
    rw [zpow_sub, e, zpow_one, mul_inv_cancel, Units.val_one]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm j n ▸ hjn) with h₁ | h₁ <;> rw [h₁] at hn
  · left
    rw [hn, zpow_one, hu]
  · right
    rw [hn, zpow_neg, zpow_one, ← hu, Units.mul_inv]

include hη in
/-- **A class trivial on affine prestacks is the pullback of every generating line bundle, or
inverse to it, along one map to `pt/𝔾ₘ`.** -/
theorem exists_map_pullback_generator {Y : Prestack k} (c : SheafClasses Y)
    (hc : ∀ (A : (animatedAlgebras k) _⦋0⦌) (f : Spec A ⟶ Y), pullbackClass f c = 1) :
    ∃ g : Y ⟶ Z, ∀ L : (QCoh Z : SSet.{u + 1}) _⦋0⦌, IsGeneratingLineBundle Z L →
      pullbackClass g (sheafClass L) = c ∨ pullbackClass g (sheafClass L) * c = 1 := by
  obtain ⟨L₁, hL₁, hlift, -, hline⟩ := exists_classifyingSheaf hη
  obtain ⟨g, -, hg⟩ := hlift c hc
  refine ⟨g, fun L hL => ?_⟩
  rw [← hg]
  exact (eq_or_mul_eq_one_of_isGeneratingLineBundle hη hL₁ hline hL).imp
    (congrArg (pullbackClass g)) fun h => by rw [← map_mul, h, map_one]

end LanglandsSpectral.LineBundleMaps

end
