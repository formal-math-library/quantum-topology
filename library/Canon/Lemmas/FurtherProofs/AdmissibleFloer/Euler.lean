/-
The Euler characteristic of the homology of an endomorphism.
-/
import Canon.InstantonFloer.Admissible.Complex

/-!
# Euler characteristics

If the differential exchanges two complementary subspaces of the chains, then the difference of
their dimensions is that of the dimensions of their parts of the homology.

## Main results

* `FurtherProofs.AdmissibleFloer.finrank_classesIn_add`: the Euler characteristic.
-/

noncomputable section

open InstantonFloer.Admissible Module LinearMap

namespace FurtherProofs.AdmissibleFloer

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W]
  [Module ℂ W] {D : V →ₗ[ℂ] V} {P Q : Submodule ℂ V}

/-- The dimension of the image of a subspace. -/
theorem finrank_map_add_finrank_inf_ker (f : V →ₗ[ℂ] W) (S : Submodule ℂ V) :
    finrank ℂ ↥(S.map f) + finrank ℂ ↥(S ⊓ ker f) = finrank ℂ S := by
  rw [← (f.domRestrict S).finrank_range_add_finrank_ker, range_domRestrict, ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq S, Submodule.map_comap_subtype]

/-- The classes of the cycles in `P`, if the boundaries there come from `Q`. -/
private theorem finrank_classesIn (h : IsCompl P Q) (hP : ∀ x ∈ P, D x ∈ Q) (hQ : ∀ x ∈ Q, D x ∈ P)
    (hD : ∀ x, D (D x) = 0) :
    finrank ℂ ↥(classesIn D P) + finrank ℂ ↥(Q.map D) = finrank ℂ ↥(P ⊓ ker D) := by
  have h1 := finrank_map_add_finrank_inf_ker (boundariesIn D).mkQ (P.comap (ker D).subtype)
  have h2 : (P.comap (ker D).subtype ⊓ boundariesIn D).map (ker D).subtype = Q.map D := by
    ext x
    constructor
    · rintro ⟨⟨x, hx⟩, ⟨hxP, y, hy⟩, rfl⟩
      obtain ⟨p, hp, q, hq, rfl⟩ :=
        Submodule.mem_sup.1 (h.sup_eq_top ▸ Submodule.mem_top : y ∈ P ⊔ Q)
      have h3 : D p = x - D q := eq_sub_of_add_eq ((map_add D p q).symm.trans hy)
      have h4 : D p = 0 := Submodule.disjoint_def.1 h.disjoint _
        (h3 ▸ sub_mem hxP (hQ q hq)) (hP p hp)
      exact ⟨q, hq, (sub_eq_zero.1 (h3.symm.trans h4)).symm⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨D q, hD q⟩, ⟨hQ q hq, q, rfl⟩, rfl⟩
  rw [Submodule.ker_mkQ, ← Submodule.finrank_map_subtype_eq (ker D) (_ ⊓ _), h2,
    ← Submodule.finrank_map_subtype_eq (ker D) (Submodule.comap _ _), Submodule.map_comap_subtype,
    inf_comm] at h1
  exact h1

/-- **The Euler characteristic** of the homology is that of the chains. -/
theorem finrank_classesIn_add (h : IsCompl P Q) (hP : ∀ x ∈ P, D x ∈ Q) (hQ : ∀ x ∈ Q, D x ∈ P)
    (hD : ∀ x, D (D x) = 0) : finrank ℂ ↥(classesIn D P) + finrank ℂ Q =
      finrank ℂ ↥(classesIn D Q) + finrank ℂ P := by
  have h1 := finrank_classesIn h hP hQ hD
  have h2 := finrank_classesIn h.symm hQ hP hD
  have h3 := finrank_map_add_finrank_inf_ker D P
  have h4 := finrank_map_add_finrank_inf_ker D Q
  omega

end FurtherProofs.AdmissibleFloer
