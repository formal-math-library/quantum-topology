/-
The multiplicities after two steps in a graph of labels.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.HomCount
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Parameters.Graph

/-!
# Multiplicities after two steps

* `TubaWenzl.IsGraphLabelling.finrank_hom_two_steps`: the product of a labelled object with two
  copies of the generator contains another one as often as they have common neighbours.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat Module

universe w v u z

namespace TubaWenzl.IsGraphLabelling

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsMultitensor k C] {ι : Type z} {nb : ι → Finset ι} {L : ι → C}
  {X : C}

open Classical in
/-- The multiplicities after one step. -/
theorem finrank_hom_step (h : IsGraphLabelling nb L X) (x y : ι) :
    finrank k (L y ⟶ L x ⊗ X) = if y ∈ nb x then 1 else 0 := by
  split_ifs with hy
  · have := h.simple y
    rw [← finrank_end_simple k (L y)]
    refine (LinearEquiv.ofLinearMap (Linear.rightComp k (L y) (h.step x ⟨y, hy⟩).i)
      (Linear.rightComp k (L y) (h.step x ⟨y, hy⟩).r) (LinearMap.ext fun f => ?_)
      (LinearMap.ext fun f => by simp)).finrank_eq.symm
    calc (f ≫ (h.step x ⟨y, hy⟩).r) ≫ (h.step x ⟨y, hy⟩).i
        = ∑ z : nb x, (f ≫ (h.step x z).r) ≫ (h.step x z).i := by
          rw [Finset.sum_eq_single ⟨y, hy⟩]
          · intro z _ hz
            rw [h.hom_eq_zero (fun e => hz (Subtype.ext e.symm)) (f ≫ (h.step x z).r), zero_comp]
          · exact fun h => absurd (Finset.mem_univ _) h
      _ = f := by
          simp only [Category.assoc]
          rw [← Preadditive.comp_sum, h.sum_step, Category.comp_id]
  · have : Subsingleton (L y ⟶ L x ⊗ X) :=
      ⟨fun f g => by rw [(h.hom_step_eq_zero hy).1 f, (h.hom_step_eq_zero hy).1 g]⟩
    exact finrank_zero_of_subsingleton

open Classical in
/-- **The multiplicities after two steps** are the numbers of common neighbours. -/
theorem finrank_hom_two_steps [IsSemisimple C] [ExactPairing X X] (h : IsGraphLabelling nb L X)
    (x y : ι) : finrank k (L y ⟶ (L x ⊗ X) ⊗ X) = (nb x ∩ nb y).card := by
  have : ∀ z : nb x, Simple (L z) := fun z => h.simple z
  rw [← finrank_hom_tensor_right k (L y) X X, finrank_hom_eq_sum_mul k (S := fun z : nb x => L z)]
  · simp only [h.finrank_hom_step k, Finset.coe_mem, if_true, mul_one]
    rw [Finset.sum_coe_sort (nb x) fun z => if z ∈ nb y then 1 else 0, Finset.sum_boole,
      Finset.filter_mem_eq_inter]
    rfl
  · intro i j ⟨e⟩
    by_contra hij
    have := h.simple i
    exact id_nonzero (L i) ((Iso.hom_inv_id e).symm.trans (by
      rw [h.hom_eq_zero (fun e => hij (Subtype.ext e)) e.hom, zero_comp]))
  · intro T _ hT
    right
    have : Subsingleton (T ⟶ L x ⊗ X) := ⟨fun f g => by
      have h0 (f : T ⟶ L x ⊗ X) : f = 0 := by
        have := IsLocallyFinite.hasKernels k C
        calc f = ∑ z : nb x, (f ≫ (h.step x z).r) ≫ (h.step x z).i := by
              simp only [Category.assoc]
              rw [← Preadditive.comp_sum, h.sum_step, Category.comp_id]
          _ = 0 := Finset.sum_eq_zero fun z _ => by
              have : f ≫ (h.step x z).r = 0 := by
                by_contra hne
                have := isIso_of_hom_simple hne
                exact (hT z).false (asIso (f ≫ (h.step x z).r))
              rw [this, zero_comp]
      rw [h0 f, h0 g]⟩
    exact finrank_zero_of_subsingleton

end TubaWenzl.IsGraphLabelling
