/-
Euler characteristics of crosswise gluings.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Algebra
import Mathlib.RingTheory.Flat.Domain

/-!
# Euler characteristics of crosswise gluings

Instanton homology turns a crosswise gluing of two closed 3-manifolds into a tensor product of
generalised eigenspaces, on which the operators of surfaces act as derivations.  So the Laurent
polynomial of Euler characteristics of the gluing is the product of those of the two manifolds, up
to one sign.

## Main definitions

* `InstantonKnot.GradedOperators.IsHomogeneous G g b m p`: a basis of the top part, of given degrees
  and parities.

## Main results

* `InstantonKnot.GradedOperators.euler_eq_mul`: the polynomial of a gluing.
-/

open scoped TensorProduct LaurentPolynomial
open Set Module InstantonFloer.Admissible LaurentPolynomial
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.InstantonKnot.GradedOperators

variable {A B P : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup P] [Module ℂ P]

/-- The vectors `b i` are a basis of the top part, of the degrees `m i` and the parities `p i`. -/
structure IsHomogeneous (G : GradedOperators A) (g : ℤ) {ι : Type*} (b : ι → A) (m : ι → ℤ)
    (p : ι → ZMod 2) : Prop where
  linearIndependent : LinearIndependent ℂ b
  span_range : Submodule.span ℂ (range b) = topEigenspace G.surface G.point g
  mem (i : ι) : b i ∈ G.summand g (m i) ⊓ G.part (p i)

variable {G : GradedOperators A} {L : GradedOperators P} {G' : GradedOperators B} {g h g' : ℤ}

/-- Bases of homogeneous vectors exist if the second surface has even integers as eigenvalues. -/
theorem exists_isHomogeneous
    (hG : ∀ z, topEigenspace G.surface G.point g ⊓ End.maxGenEigenspace G.grading z ≠ ⊥ →
      ∃ k : ℤ, z = 2 * k) [FiniteDimensional ℂ A] :
    ∃ (s : Finset A) (m : s → ℤ) (p : s → ZMod 2), G.IsHomogeneous g ((↑) : s → A) m p := by
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent ℂ
    (⋃ k : ℤ × ZMod 2, ((G.summand g k.1 ⊓ G.part k.2 : Submodule ℂ A) : Set A))
  have hf : s.Finite := hli.setFinite
  obtain ⟨s, rfl⟩ := hf.exists_finset_coe
  choose k hk using fun x : s => mem_iUnion.1 (hs x.2)
  refine ⟨s, fun x => (k x).1, fun x => (k x).2, hli, ?_, hk⟩
  rw [Subtype.range_coe, hspan, Submodule.span_iUnion]
  simp only [Submodule.span_eq]
  refine le_antisymm (iSup_le fun k => inf_le_left.trans inf_le_left) ?_
  rw [Submodule.eq_iSup_inf_genEigenspace ⊤ (p := topEigenspace G.surface G.point g)
    (fun x hx => ⟨End.mapsTo_maxGenEigenspace_of_comm G.commute_surface_grading _ hx.1,
      End.mapsTo_maxGenEigenspace_of_comm G.commute_point_grading _ hx.2⟩)
    (End.iSup_maxGenEigenspace_eq_top G.grading)]
  refine iSup_le fun z => ?_
  by_cases hz : topEigenspace G.surface G.point g ⊓ End.maxGenEigenspace G.grading z = ⊥
  · exact hz.le.trans bot_le
  obtain ⟨n, rfl⟩ := hG z hz
  exact (G.isGradedBy_summand n).2.trans (sup_le (le_iSup_of_le (n, 0) le_rfl)
    (le_iSup_of_le (n, 1) le_rfl))


/-- The number of homogeneous basis vectors of one degree and parity. -/
theorem IsHomogeneous.finrank_eq {ι : Type*} [Fintype ι] {b : ι → A}
    {m : ι → ℤ} {p : ι → ZMod 2} (hb : G.IsHomogeneous g b m p) (n : ℤ) (q : ZMod 2) :
    finrank ℂ ↥(G.summand g n ⊓ G.part q) = Fintype.card {i // m i = n ∧ p i = q} := by
  classical
  have h1 := hb.linearIndependent.comp (Subtype.val : {i // m i = n ∧ p i = q} → ι)
    Subtype.val_injective
  rw [← finrank_span_eq_card h1]
  refine congrArg (fun S : Submodule ℂ A => finrank ℂ ↥S)
    (le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_))
  swap
  · rintro _ ⟨⟨i, rfl, rfl⟩, rfl⟩
    exact hb.mem i
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hb.span_range.ge hx.1.1)
  have hu : ∑ i with m i = n, c i • b i ∈ End.maxGenEigenspace G.grading (2 * (n : ℂ)) :=
    sum_mem fun i hi => Submodule.smul_mem _ _ ((Finset.mem_filter.1 hi).2 ▸ (hb.mem i).1.2)
  have hv : ∑ i with ¬m i = n, c i • b i ∈
      ⨆ (w : ℂ) (_ : w ≠ 2 * (n : ℂ)), End.maxGenEigenspace G.grading w :=
    sum_mem fun i hi => Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (2 * (m i : ℂ))
      (Submodule.mem_iSup_of_mem (by simpa using (Finset.mem_filter.1 hi).2) (hb.mem i).1.2))
  have hx1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => m i = n)
    fun i => c i • b i
  rw [hc] at hx1
  have hv0 := Submodule.disjoint_def.1 (End.independent_maxGenEigenspace G.grading (2 * (n : ℂ)))
    _ (by
      have := sub_mem hx.1.2 hu
      rwa [← hx1, add_sub_cancel_left] at this) hv
  rw [hv0, add_zero] at hx1
  have hx2 := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun i => m i = n)
    (fun i => p i = q) fun i => c i • b i
  rw [hx1] at hx2
  have hu1 : ∑ i ∈ {i | m i = n} with p i = q, c i • b i ∈ G.part q :=
    sum_mem fun i hi => Submodule.smul_mem _ _ ((Finset.mem_filter.1 hi).2 ▸ (hb.mem i).2)
  have hu2 : ∑ i ∈ {i | m i = n} with ¬p i = q, c i • b i ∈ G.part (q + 1) :=
    sum_mem fun i hi => Submodule.smul_mem _ _
      ((show ∀ a b : ZMod 2, a ≠ b → a = b + 1 by decide) _ _ (Finset.mem_filter.1 hi).2 ▸
        (hb.mem i).2)
  have hu0 := (G.isGradedBy_summand (g := g) n).eq_zero q (by
    have := sub_mem hx.2 hu1
    rwa [← hx2, add_sub_cancel_left] at this) hu2
  rw [hu0, add_zero] at hx2
  rw [← hx2]
  refine sum_mem fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact ⟨⟨i, hi⟩, rfl⟩

/-- The Laurent polynomial of a homogeneous basis. -/
theorem IsHomogeneous.euler_eq [FiniteDimensional ℂ A] {ι : Type*} [Fintype ι] {b : ι → A}
    {m : ι → ℤ} {p : ι → ZMod 2} (hb : G.IsHomogeneous g b m p) :
    G.euler g = ∑ i, (-1 : ℤ) ^ (p i).val • T (m i) := by
  classical
  have hp (i : ι) : (-1 : ℤ) ^ (p i).val = (if p i = 0 then 1 else 0) - if p i = 1 then 1 else 0 :=
    (show ∀ q : ZMod 2, (-1 : ℤ) ^ q.val = (if q = 0 then 1 else 0) - if q = 1 then 1 else 0 by
      decide) (p i)
  refine LaurentPolynomial.ext fun n => ?_
  rw [coeff_euler, gradedDifference, hb.finrank_eq, hb.finrank_eq, Fintype.card_subtype,
    Fintype.card_subtype, Finset.natCast_card_filter, Finset.natCast_card_filter,
    ← Finset.sum_sub_distrib, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hp,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : m i = n <;> simp [h]

section Gluing

variable {e : A →ₗ[ℂ] P →ₗ[ℂ] B} {s : ZMod 2}
  (hs : ∀ p q, ∀ x ∈ G.part p, ∀ y ∈ L.part q, e x y ∈ G'.part (p + q + s))
  (hgrading : ∀ x y, G'.grading (e x y) = e (G.grading x) y + e x (L.grading y))
  (he : BijOn (TensorProduct.lift e) (Submodule.map₂ (TensorProduct.mk ℂ A P)
    (topEigenspace G.surface G.point g) (topEigenspace L.surface L.point h))
    (topEigenspace G'.surface G'.point g'))
include hs hgrading he

/-- Homogeneous bases of the factors of a gluing give one of the gluing. -/
theorem IsHomogeneous.gluing {ι κ : Type*} {b : ι → A} {m : ι → ℤ} {p : ι → ZMod 2} {c : κ → P}
    {n : κ → ℤ} {q : κ → ZMod 2} (hb : G.IsHomogeneous g b m p) (hc : L.IsHomogeneous h c n q) :
    G'.IsHomogeneous g' (fun i : ι × κ => e (b i.1) (c i.2)) (fun i => m i.1 + n i.2)
      fun i => p i.1 + q i.2 + s := by
  have hspan : Submodule.span ℂ (range fun i : ι × κ => b i.1 ⊗ₜ[ℂ] c i.2) =
      Submodule.map₂ (TensorProduct.mk ℂ A P) (topEigenspace G.surface G.point g)
        (topEigenspace L.surface L.point h) := by
    rw [← hb.span_range, ← hc.span_range, Submodule.map₂_span_span, image2_range]
    rfl
  refine ⟨(hb.linearIndependent.tmul_of_isDomain hc.linearIndependent).map_injOn
    (TensorProduct.lift e) (hspan ▸ he.injOn), SetLike.coe_injective ?_, fun i => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rw [← he.image_eq, ← hspan, ← Submodule.map_coe, Submodule.map_span, ← range_comp]
    rfl
  · exact he.mapsTo (Submodule.apply_mem_map₂ _ (hb.mem i.1).1.1 (hc.mem i.2).1.1)
  · have h1 := apply_mem_maxGenEigenspace (a := TensorProduct.lift e) (S := G'.grading)
      (fun t => ?_) (tmul_mem_maxGenEigenspace (hb.mem i.1).1.2 (hc.mem i.2).1.2)
    · rw [← mul_add, ← Int.cast_add] at h1
      exact h1
    · induction t with
      | zero => simp
      | tmul x y => simp [tensorDerivation, hgrading]
      | add t t' ht ht' => rw [map_add, map_add, map_add, map_add, ht, ht']
  · exact hs _ _ _ (hb.mem i.1).2 _ (hc.mem i.2).2

/-- **The Laurent polynomial of a gluing** is the product of those of the factors, up to one
sign. -/
theorem euler_eq_mul [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] [FiniteDimensional ℂ P]
    (hG : ∀ z, topEigenspace G.surface G.point g ⊓ End.maxGenEigenspace G.grading z ≠ ⊥ →
      ∃ k : ℤ, z = 2 * k)
    (hL : ∀ z, topEigenspace L.surface L.point h ⊓ End.maxGenEigenspace L.grading z ≠ ⊥ →
      ∃ k : ℤ, z = 2 * k) :
    G'.euler g' = (-1 : ℤ) ^ s.val • (G.euler g * L.euler h) := by
  obtain ⟨S, m, p, hb⟩ := exists_isHomogeneous hG
  obtain ⟨S', n, q, hc⟩ := exists_isHomogeneous hL
  have hsign : ∀ a b c : ZMod 2, (-1 : ℤ) ^ (a + b + c).val =
      (-1 : ℤ) ^ c.val * ((-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val) := by decide
  rw [(hb.gluing hs hgrading he hc).euler_eq, hb.euler_eq, hc.euler_eq, Finset.sum_mul_sum,
    Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsign, T_add, smul_mul_smul_comm, smul_smul]

end Gluing

end FurtherProofs.InstantonKnot.GradedOperators
