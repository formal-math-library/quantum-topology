import Canon.KLR.IndecomposableProjective
import Canon.Lemmas.GradedModule.LocalEnd
import Canon.Lemmas.KTheory.GradedVectorSpace
import Canon.Lemmas.KLR.IndecomposableProjective
import Canon.Lemmas.KLR.K0.Ring
import Canon.Lemmas.KLR.Spanning

/-!
# The effective classes of the Grothendieck ring of the algebras `R(ν)`

Over a field the classes of finitely generated graded projective modules in
`K₀(R) = ⨁_ν K₀(R(ν))` are the sums of classes of indecomposable ones, by the graded
Krull–Schmidt theorem, and they are closed under the product, which is induction.

## Main definitions and results

* `KLRAlgebra.K0.effective c Q`: the sums of classes of indecomposable modules.
* `KLRAlgebra.K0.of_mem_effective`: the class of a module is effective.
* `KLRAlgebra.K0.mul_mem_effective`: effective classes are closed under products.
-/

universe u v

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

namespace KLRAlgebra.K0

variable {I : Type u} [DecidableEq I] {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- An object of the category of finitely generated graded projective modules with local
endomorphism ring is an indecomposable graded module. -/
theorem indecomposable_of_isLocalRing_end {A : Type*} [Ring A] {σ : Type*} [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℤ → σ} [GradedRing 𝒜]
    (Y : (GradedModuleCatB.isFGProjective 𝒜).FullSubcategory) (hY : IsLocalRing (End Y)) :
    Indecomposable Y.obj := by
  refine indecomposable_of_idem (fun hz => ?_) fun p hp => ?_
  · have h1 : (1 : End Y) = 0 := ObjectProperty.hom_ext _ ((IsZero.iff_id_eq_zero _).1 hz)
    exact one_ne_zero h1
  · let g : End Y := ObjectProperty.homMk p
    have hg : g * g = g := ObjectProperty.hom_ext _ hp
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel g (1 : End Y)) with h | h
    · refine Or.inr (congrArg (fun f : Y ⟶ Y => f.hom) (h.mul_left_cancel ?_ : g = 1))
      rw [hg, mul_one]
    · refine Or.inl (congrArg (fun f : Y ⟶ Y => f.hom) (h.mul_left_cancel ?_ : g = 0))
      rw [sub_mul, one_mul, hg, sub_self, mul_zero]

/-- The sums of classes of indecomposable finitely generated graded projective modules in
`K₀(R)`. -/
noncomputable def effective : AddSubmonoid (⨁ ν, K₀ c Q ν) :=
  AddSubmonoid.closure (Set.range fun P : IndecomposableProjective c Q =>
    DirectSum.of (K₀ c Q) P.ν (KTheory.GradedK0.of P.module P.isFGProjective))

variable [hd : Fact (∀ i, c i i = 2)]

/-- The class of a finitely generated graded projective module over `R(ν)` is a sum of classes
of indecomposable ones. -/
theorem of_mem_effective {ν : Multiset I} (M : GradedModuleCatB (grading c Q ν))
    (hM : GradedModuleCatB.isFGProjective (grading c Q ν) M) :
    DirectSum.of (K₀ c Q) ν (KTheory.GradedK0.of M hM) ∈ effective c Q := by
  obtain ⟨m, -, hfin⟩ := exists_grading_eq_bot_and_finite Q c (ν := ν)
    fun i _ => by rw [hd.out i]; norm_num
  obtain ⟨n, Y, hY, ⟨e⟩⟩ :=
    GradedModuleCatB.exists_iso_biproduct_isLocalRing_end (k := k) hfin ⟨M, hM⟩
  have h : (KTheory.GradedK0.of M hM : K₀ c Q ν) = ∑ i, KTheory.SplitK0.of (Y i) :=
    (KTheory.SplitK0.of_iso e).trans (KTheory.SplitK0.of_biproduct Y)
  rw [h, map_sum]
  exact sum_mem fun i _ => AddSubmonoid.subset_closure
    ⟨⟨ν, (Y i).obj, (Y i).property, indecomposable_of_isLocalRing_end _ (hY i)⟩, rfl⟩

/-- The sums of classes of indecomposable modules are closed under the product of `K₀(R)`. -/
theorem mul_mem_effective {x y : ⨁ ν, K₀ c Q ν} (hx : x ∈ effective c Q)
    (hy : y ∈ effective c Q) : x * y ∈ effective c Q := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨P, rfl⟩ := hx
      obtain ⟨P', rfl⟩ := hy
      obtain ⟨n, D, hD⟩ := KTheory.GradedK0.exists_of_eq_ofIdem
        (⟨P.module, P.isFGProjective⟩ : (GradedModuleCatB.isFGProjective
          (grading c Q P.ν)).FullSubcategory)
      obtain ⟨n', D', hD'⟩ := KTheory.GradedK0.exists_of_eq_ofIdem
        (⟨P'.module, P'.isFGProjective⟩ : (GradedModuleCatB.isFGProjective
          (grading c Q P'.ν)).FullSubcategory)
      change DirectSum.of (K₀ c Q) P.ν (KTheory.SplitK0.of _) *
        DirectSum.of (K₀ c Q) P'.ν (KTheory.SplitK0.of _) ∈ _
      rw [hD, hD', of_mul_of, ind_eq_extProd, KTheory.GradedK0.extProd_ofIdem]
      exact of_mem_effective c Q _ _
    | zero => rw [mul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb

end KLRAlgebra.K0
