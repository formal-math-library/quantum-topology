/-
Lemmas only: parts of a space that carry its loops.
-/
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Connected.PathConnected

/-!
# Parts that carry loops

A path connected part of a set carries its loops if each loop of the set at a point of the part is
homotopic in the set to one in the part.  Homeomorphisms keep such parts.

## Main definitions

* `FloerLinks.Detection.IsLoopCarrier`

## Main results

* `FloerLinks.Detection.IsLoopCarrier.image`
-/

open Set

namespace FloerLinks.Detection

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {Q A : Set X}

/-- A path connected part carrying all loops of a set. -/
def IsLoopCarrier (Q A : Set X) : Prop :=
  IsPathConnected A ∧ ∀ a ∈ A, ∀ p : Path a a, range p ⊆ Q →
    ∃ q : Path a a, range q ⊆ A ∧ ∃ F : Path.Homotopy p q, range F ⊆ Q

/-- A homeomorphism keeps carriers. -/
theorem IsLoopCarrier.image (h : IsLoopCarrier Q A) (e : X ≃ₜ Y) :
    IsLoopCarrier (e '' Q) (e '' A) := by
  refine ⟨h.1.image e.continuous, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ p hp
  have he : a = e.symm (e a) := (e.symm_apply_apply a).symm
  obtain ⟨q, hq, F, hF⟩ := h.2 a ha ((p.map e.symm.continuous).cast he he) (by
    rintro _ ⟨t, rfl⟩
    obtain ⟨x, hx, hxe⟩ := hp (mem_range_self t)
    show e.symm (p t) ∈ Q
    rw [← hxe, e.symm_apply_apply]
    exact hx)
  refine ⟨q.map e.continuous, ?_, ⟨⟨⟨fun z => e (F z), by fun_prop⟩, fun t => ?_, fun t => ?_⟩,
    fun s t ht => ?_⟩, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact mem_image_of_mem e (hq (mem_range_self t))
  · show e (F (0, t)) = p t
    rw [F.apply_zero]
    exact e.apply_symm_apply (p t)
  · show e (F (1, t)) = e (q t)
    rw [F.apply_one]
    rfl
  · show e (F (s, t)) = p t
    rw [F.eq_fst s ht]
    exact e.apply_symm_apply (p t)
  · rintro _ ⟨z, rfl⟩
    exact mem_image_of_mem e (hF (mem_range_self z))

end FloerLinks.Detection
