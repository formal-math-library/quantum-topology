/-
The product of the two Borel subgroups is dense in a connected reductive group.
-/
import Canon.Lemmas.FurtherTheorems.OpenCell.Points

/-!
# The triangular decomposition and functions on the open cell

The products of an element of `U(𝔟₊)` and one of `U(𝔟₋)` span `U(𝔤)`, so a function on `G` that
vanishes on `B₊ B₋` is zero.

## Main results

* `FurtherTheorems.PuncturedSurface.OpenCell.mem_borel_mul_borel`: the decomposition of `U(𝔤)`.
* `FurtherTheorems.PuncturedSurface.OpenCell.injective_restriction`: restriction to `B₊ × B₋` along
  the product is injective.
-/

noncomputable section

open TensorProduct QuantumGroup QuantumGroup.ReductiveDatum
  QuantumGroup.ReductiveDatum.envelopingAlgebra ChainFactorization AffineGroup ShortProofs.GoodLocus

set_option backward.isDefEq.respectTransparency false

namespace FurtherTheorems.PuncturedSurface.OpenCell

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ)

/-- The elements of a Borel subalgebra that generate its enveloping algebra. -/
def borelGenerators (x : I → G.lieAlgebra ℂ) : Set (G.envelopingAlgebra ℂ) :=
  Set.range (fun μ => ι G ℂ (lieAlgebra.h G ℂ μ)) ∪ Set.range fun i => ι G ℂ (x i)

/-- **The triangular decomposition**: `U(𝔤) = U(𝔟₊) U(𝔟₋)`. -/
theorem mem_borel_mul_borel (a : G.envelopingAlgebra ℂ) :
    a ∈ Subalgebra.toSubmodule (Algebra.adjoin ℂ (borelGenerators G (lieAlgebra.e G ℂ))) *
      Subalgebra.toSubmodule (Algebra.adjoin ℂ (borelGenerators G (lieAlgebra.f G ℂ))) := by
  set A := Algebra.adjoin ℂ (borelGenerators G (lieAlgebra.e G ℂ)) with hA
  set B := Algebra.adjoin ℂ (borelGenerators G (lieAlgebra.f G ℂ)) with hB
  set P := Subalgebra.toSubmodule A * Subalgebra.toSubmodule B with hP
  have hleft : ∀ a ∈ A, ∀ w ∈ P, a * w ∈ P := fun a ha w hw => by
    induction hw using Submodule.mul_induction_on' with
    | mem_mul_mem u hu v hv =>
      rw [← mul_assoc]
      exact Submodule.mul_mem_mul (A.mul_mem ha hu) hv
    | add u _ v _ hu hv => rw [mul_add]; exact P.add_mem hu hv
  have hright : ∀ b ∈ B, ∀ w ∈ P, w * b ∈ P := fun b hb w hw => by
    induction hw using Submodule.mul_induction_on' with
    | mem_mul_mem u hu v hv =>
      rw [mul_assoc]
      exact Submodule.mul_mem_mul hu (B.mul_mem hv hb)
    | add u _ v _ hu hv => rw [add_mul]; exact P.add_mem hu hv
  have hA1 : ∀ a ∈ A, a ∈ P := fun a ha => by
    have h := Submodule.mul_mem_mul (show a ∈ Subalgebra.toSubmodule A from ha)
      (show 1 ∈ Subalgebra.toSubmodule B from B.one_mem)
    rwa [mul_one] at h
  have hB1 : ∀ b ∈ B, b ∈ P := fun b hb => by
    have h := Submodule.mul_mem_mul (show 1 ∈ Subalgebra.toSubmodule A from A.one_mem)
      (show b ∈ Subalgebra.toSubmodule B from hb)
    rwa [one_mul] at h
  have hhA : ∀ μ, ι G ℂ (lieAlgebra.h G ℂ μ) ∈ A := fun μ => Algebra.subset_adjoin (.inl ⟨μ, rfl⟩)
  have heA : ∀ i, ι G ℂ (lieAlgebra.e G ℂ i) ∈ A := fun i => Algebra.subset_adjoin (.inr ⟨i, rfl⟩)
  have hfB : ∀ i, ι G ℂ (lieAlgebra.f G ℂ i) ∈ B := fun i => Algebra.subset_adjoin (.inr ⟨i, rfl⟩)
  -- move an `f i` to the right through a product of generators of `A`
  have hword : ∀ a ∈ Submonoid.closure (borelGenerators G (lieAlgebra.e G ℂ)),
      a ∈ A ∧ ∀ i, ι G ℂ (lieAlgebra.f G ℂ i) * a ∈ P := by
    intro a ha
    induction ha using Submonoid.closure_induction_left with
    | one => exact ⟨A.one_mem, fun i => by rw [mul_one]; exact hB1 _ (hfB i)⟩
    | mul_left x hx y _ ih =>
      refine ⟨A.mul_mem (Algebra.subset_adjoin hx) ih.1, fun i => ?_⟩
      have hsplit : ι G ℂ (lieAlgebra.f G ℂ i) * (x * y) = x * (ι G ℂ (lieAlgebra.f G ℂ i) * y) +
          (ι G ℂ (lieAlgebra.f G ℂ i) * x - x * ι G ℂ (lieAlgebra.f G ℂ i)) * y := by
        noncomm_ring
      rw [hsplit]
      refine P.add_mem (hleft _ (Algebra.subset_adjoin hx) _ (ih.2 i)) ?_
      rcases hx with ⟨μ, rfl⟩ | ⟨j, rfl⟩
      · rw [← ι_lie, ← lie_skew, lieAlgebra.lie_h_f, neg_neg, ← ιLinear_apply, map_smul,
          smul_mul_assoc]
        exact P.smul_mem _ (ih.2 i)
      · rw [← ι_lie, ← lie_skew]
        rcases eq_or_ne j i with rfl | hij
        · rw [lieAlgebra.lie_e_f, ← ιLinear_apply, map_neg, neg_mul]
          exact P.neg_mem (hA1 _ (A.mul_mem (hhA _) ih.1))
        · rw [lieAlgebra.lie_e_f_of_ne _ _ hij, neg_zero, ← ιLinear_apply, map_zero, zero_mul]
          exact P.zero_mem
  have h := map_mem_of_generators (Algebra.lmul ℂ (G.envelopingAlgebra ℂ)) P
    (fun μ => hleft _ (hhA μ)) (fun i => hleft _ (heA i)) (fun i w hw => ?_) a (hA1 1 A.one_mem)
  · simpa using h
  · change ι G ℂ (lieAlgebra.f G ℂ i) * w ∈ P
    induction hw using Submodule.mul_induction_on' with
    | mem_mul_mem u hu v hv =>
      rw [← mul_assoc]
      refine hright v hv _ ?_
      rw [hA, Algebra.adjoin_eq_span] at hu
      induction hu using Submodule.span_induction with
      | mem u hu => exact (hword u hu).2 i
      | zero => rw [mul_zero]; exact P.zero_mem
      | add u v _ _ hu hv => rw [mul_add]; exact P.add_mem hu hv
      | smul c u _ hu => rw [mul_smul_comm]; exact P.smul_mem c hu
    | add u _ v _ hu hv => rw [mul_add]; exact P.add_mem hu hv

variable {G}

/-- The coproduct of an element of a subalgebra generated by elements of the Lie algebra is a sum
of tensors of its elements. -/
theorem comul_mem_range {s : Set (G.envelopingAlgebra ℂ)} (hs : s ⊆ Set.range (ι G ℂ))
    {a : G.envelopingAlgebra ℂ} (ha : a ∈ Algebra.adjoin ℂ s) :
    Coalgebra.comul (R := ℂ) a ∈ (Algebra.TensorProduct.map (Algebra.adjoin ℂ s).val
      (Algebra.adjoin ℂ s).val).range := by
  set A := Algebra.adjoin ℂ s with hA
  have h : A ≤ (Algebra.TensorProduct.map A.val A.val).range.comap
      (Bialgebra.comulAlgHom ℂ (G.envelopingAlgebra ℂ)) := by
    refine Algebra.adjoin_le fun x hx => ?_
    obtain ⟨y, rfl⟩ := hs hx
    have hy : ι G ℂ y ∈ A := Algebra.subset_adjoin hx
    refine ⟨⟨_, hy⟩ ⊗ₜ 1 + 1 ⊗ₜ ⟨_, hy⟩, ?_⟩
    change Algebra.TensorProduct.map A.val A.val _ = Coalgebra.comul (R := ℂ) (ι G ℂ y)
    rw [comul_ι, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    rfl
  exact h ha

/-- The functions that vanish on such a subalgebra form an ideal. -/
theorem functional_eq_zero_of_mem_span {s : Set (G.envelopingAlgebra ℂ)}
    (hs : s ⊆ Set.range (ι G ℂ)) {f : ClassicalFunctions G}
    (hf : f ∈ Ideal.span {f | ∀ a ∈ Algebra.adjoin ℂ s, functional G f a = 0}) :
    ∀ a ∈ Algebra.adjoin ℂ s, functional G f a = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact hf
  | zero => exact fun a _ => by rw [map_zero, LinearMap.zero_apply]
  | add f g _ _ hf hg => exact fun a ha => by rw [map_add, LinearMap.add_apply, hf a ha, hg a ha, add_zero]
  | smul g f _ hf =>
    intro a ha
    obtain ⟨t, ht⟩ := comul_mem_range hs ha
    rw [smul_eq_mul, functional_mul, ← ht]
    clear ht
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv, add_zero]
    | tmul u v =>
      change functional G g u.1 * functional G f v.1 = 0
      rw [hf v.1 v.2, mul_zero]

/-- The value at an element of `U(𝔤)` on a quotient of `O(G)`. -/
theorem exists_evalAt (J : Ideal (ClassicalFunctions G)) {a : G.envelopingAlgebra ℂ}
    (h : ∀ f ∈ J, functional G f a = 0) :
    ∃ L : (ClassicalFunctions G ⧸ J) →ₗ[ℂ] ℂ, ∀ f, L (Ideal.Quotient.mk J f) = functional G f a :=
  ⟨(J.restrictScalars ℂ).liftQ (evalAt G a) h ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv ℂ J).symm.toLinearMap, fun _ => rfl⟩

/-- **Restriction to the product of the Borel subgroups is injective.** -/
theorem injective_restriction :
    Function.Injective ((Algebra.TensorProduct.map
      (Ideal.Quotient.mkₐ ℂ (Ideal.span {f : ClassicalFunctions G | ∀ a ∈ Algebra.adjoin ℂ
        (borelGenerators G (lieAlgebra.e G ℂ)), functional G f a = 0}))
      (Ideal.Quotient.mkₐ ℂ (Ideal.span {f : ClassicalFunctions G | ∀ a ∈ Algebra.adjoin ℂ
        (borelGenerators G (lieAlgebra.f G ℂ)), functional G f a = 0}))).comp
          (Bialgebra.comulAlgHom ℂ (ClassicalFunctions G))) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => functional_injective G <|
    LinearMap.ext fun a => ?_
  have hs : ∀ x : I → G.lieAlgebra ℂ, borelGenerators G x ⊆ Set.range (ι G ℂ) := by
    rintro x _ (⟨μ, rfl⟩ | ⟨i, rfl⟩)
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  rw [map_zero, LinearMap.zero_apply]
  induction mem_borel_mul_borel G a using Submodule.mul_induction_on' with
  | add u _ v _ hu hv => rw [map_add, hu, hv, add_zero]
  | mem_mul_mem u hu v hv =>
    obtain ⟨L, hL⟩ := exists_evalAt _ fun g hg => functional_eq_zero_of_mem_span (hs _) hg u hu
    obtain ⟨M, hM⟩ := exists_evalAt _ fun g hg => functional_eq_zero_of_mem_span (hs _) hg v hv
    have h := congrArg (fun t => LinearMap.mul' ℂ ℂ (TensorProduct.map L M t)) hf
    rw [← mul'_map_comul]
    simp only [map_zero] at h
    rw [← h]
    change _ = LinearMap.mul' ℂ ℂ (TensorProduct.map L M (Algebra.TensorProduct.map _ _
      (Coalgebra.comul (R := ℂ) f)))
    generalize Coalgebra.comul (R := ℂ) f = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      rw [TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mkₐ_eq_mk, hL, hM]
      rfl

end FurtherTheorems.PuncturedSurface.OpenCell

end
