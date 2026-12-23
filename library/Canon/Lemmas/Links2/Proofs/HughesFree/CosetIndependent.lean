import Canon.Lemmas.GroupTheory.VirtualFibring.CosetSpan
import Canon.Published2.HughesFree
import Mathlib.Algebra.MonoidAlgebra.Lift

/-!
# Coset independence and the condition of Linnell

The proofs on virtual fibring ask of a homomorphism from a group to a division ring that left cosets
of subgroups be independent over division closures. The official notion, strongly Hughes-free, asks
the same of homomorphisms from the group ring over a division ring, with the coefficients in the
division closures. The two agree when the coefficients are a prime field, and every homomorphism
from a group to a division ring extends to the group ring of a prime field.

## Main results

* `Published2.Links.HughesFree.isStronglyHughesFree_iff`: homomorphisms from the group ring of a
  prime field.
* `Published2.Links.HughesFree.cosetIndependent_iff`: homomorphisms from a group.
-/

open MonoidAlgebra Published2.HughesFree VirtualFibring

namespace Published2.Links.HughesFree

variable {K G D : Type*} [DivisionRing K] [Group G] [DivisionRing D]

/-- Over a prime field, the official division closure of a subgroup is the one of the proofs. -/
theorem divisionClosure_eq (hK : (⊥ : Subfield K) = ⊤) (φ : MonoidAlgebra K G →+* D)
    (H : Subgroup G) :
    divisionClosure φ H = divClosure ((φ : MonoidAlgebra K G →* D).comp (of K G)) H := by
  refine le_antisymm (Subfield.closure_le.2 ?_) (Subfield.closure_le.2 ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have hc (S : Subfield D) (c : K) : φ (single 1 c) ∈ S :=
      (bot_le : ⊥ ≤ S.comap (φ.comp singleOneRingHom)) (hK ▸ Subfield.mem_top c)
    rw [← x.sum_coeff_single, Finsupp.sum, map_sum]
    refine sum_mem fun g hg => ?_
    rw [← mul_one (x.coeff g), ← one_mul g, ← single_mul_single, map_mul, one_mul]
    exact mul_mem (hc _ _) (Subfield.subset_closure ⟨g, hx hg, rfl⟩)
  · rintro _ ⟨g, hg, rfl⟩
    refine Subfield.subset_closure ⟨single g 1, fun h hh => ?_, rfl⟩
    rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hh)]

/-- **Coset independence is the condition of Linnell over a prime field.** A homomorphism from the
group ring of a prime field to a division ring is strongly Hughes-free exactly when its restriction
to the group is coset independent. -/
theorem isStronglyHughesFree_iff (hK : (⊥ : Subfield K) = ⊤) (φ : MonoidAlgebra K G →+* D) :
    IsStronglyHughesFree φ ↔
      CosetIndependent ((φ : MonoidAlgebra K G →* D).comp (of K G)) := by
  refine forall₃_congr fun H s a => ?_
  have hs : Set.InjOn (fun g : G => (g : G ⧸ H)) s ↔
      ∀ g ∈ s, ∀ g' ∈ s, g⁻¹ * g' ∈ H → g = g' := by
    simp only [Set.InjOn, QuotientGroup.eq]
    exact ⟨fun h g hg g' hg' => h hg hg', fun h g hg g' hg' => h g hg g' hg'⟩
  rw [divisionClosure_eq hK, hs]
  exact ⟨fun h ha hs => h hs ha, fun h hs ha => h ha hs⟩

/-- The least division ring in a division ring has no smaller one: it is a prime field. -/
theorem bot_eq_top : (⊥ : Subfield (⊥ : Subfield D)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have h : ⊥ ≤ (⊥ : Subfield (⊥ : Subfield D)).map (Subfield.subtype ⊥) := bot_le
  obtain ⟨y, hy, hyx⟩ := h x.2
  exact Subtype.ext hyx ▸ hy

/-- Every homomorphism from a group to a division ring extends to the group ring over the prime
field of the division ring. -/
theorem exists_extension (ι : G →* D) : ∃ φ : MonoidAlgebra (⊥ : Subfield D) G →+* D,
    (φ : MonoidAlgebra (⊥ : Subfield D) G →* D).comp (of (⊥ : Subfield D) G) = ι := by
  have hc (c : (⊥ : Subfield D)) (g : G) : Commute (c : D) (ι g) :=
    ((bot_le : ⊥ ≤ (⟨Subring.centralizer {ι g}, fun _ => Set.inv_mem_centralizer₀⟩ : Subfield D)) c.2
      (ι g) rfl).symm
  refine ⟨liftNCRingHom (Subfield.subtype ⊥) ι hc, MonoidHom.ext fun g => ?_⟩
  exact (liftNC_single _ _ _ _).trans (one_mul _)

/-- **Coset independence and strongly Hughes-free embeddings.** A homomorphism from a group to a
division ring is coset independent exactly when it extends to a strongly Hughes-free homomorphism
from the group ring over the prime field. -/
theorem cosetIndependent_iff (ι : G →* D) : CosetIndependent ι ↔
    ∃ φ : MonoidAlgebra (⊥ : Subfield D) G →+* D,
      (φ : MonoidAlgebra (⊥ : Subfield D) G →* D).comp (of (⊥ : Subfield D) G) = ι ∧
        IsStronglyHughesFree φ := by
  obtain ⟨φ, rfl⟩ := exists_extension ι
  exact ⟨fun h => ⟨φ, rfl, (isStronglyHughesFree_iff bot_eq_top φ).2 h⟩,
    fun ⟨ψ, hψ, h⟩ => hψ ▸ (isStronglyHughesFree_iff bot_eq_top ψ).1 h⟩

end Published2.Links.HughesFree
