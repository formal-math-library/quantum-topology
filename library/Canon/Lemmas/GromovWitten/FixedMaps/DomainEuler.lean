/-
The Euler classes of the deformations and automorphisms of the domains of fixed maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.ObstructionBundle

/-!
# Deformations and automorphisms of the domains

The deformations and the infinitesimal automorphisms of the domains of the fixed stable maps with a
numbered graph, without those that the torus fixes, form the bundles `defBundle` and `autBundle`.
Their Euler classes are products over the vertices.

## Main definitions

* `GromovWitten.FixedMaps.defTerm`: the part of a vertex in the class of the deformations.

## Main results

* `GromovWitten.FixedMaps.eulerClass_defBundle`, `GromovWitten.FixedMaps.eulerClass_autBundle`.
-/

open Finset FurtherTheory GromovWitten.TorusKnotBrane StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps

open StableNodalCurve (Moduli)

variable {g d h n a b e : ℕ} (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b)

open Classical in
/-- The part of a vertex in the Euler class of the deformations: the smoothings of the nodes at the
covers that end there. -/
def defTerm (t : ℂ) (v : Fin a ⊕ Fin b) :
    evenRing (∀ v, Moduli (Γ.genus v) (numPoints Γ m v)) :=
  if IsPoint Γ m v then algebraMap ℂ _ (if (coverEnds Γ m v).card = 2 then
    ∑ s ∈ coverEnds Γ m v, endWeight Γ t s else 1)
  else ∏ s ∈ coverEnds Γ m v, (algebraMap ℂ _ (endWeight Γ t s) -
    atVertex Γ m v (slotClass Γ m v (.inl s)))

/-- The **Euler class of the deformations** of the domains that the torus moves. -/
theorem eulerClass_defBundle (t : ℂ) :
    (defBundle Γ m t).eulerClass (two_lt_numPoints Γ m) = ∏ v, defTerm Γ m t v := by
  classical
  have h1 : ∀ s : CurveEnd Γ m, (TorusBundle.single (slotVertex Γ m (.inl s.1))
      (tangentBundle (endMark s)) (endWeight Γ t s.1)).eulerClass (two_lt_numPoints Γ m) =
      algebraMap ℂ _ (endWeight Γ t s.1) - atVertex Γ m (slotVertex Γ m (.inl s.1))
        (slotClass Γ m (slotVertex Γ m (.inl s.1)) (.inl s.1)) := fun s => by
    rw [TorusBundle.eulerClass_single, eulerAt_tangentBundle, map_sub, AlgHom.commutes, slotClass,
      psiAt, dif_pos (place_lt Γ m s.2)]
    rfl
  rw [defBundle, TorusBundle.eulerClass_sum, TorusBundle.eulerClass_pi, TorusBundle.eulerClass_pi,
    prod_congr rfl fun s _ => h1 s]
  simp only [TorusBundle.eulerClass_line]
  rw [prod_coe_eq (fun s : Fin e × Bool => ¬ IsPoint Γ m (slotVertex Γ m (.inl s))) fun s =>
      algebraMap ℂ _ (endWeight Γ t s) - atVertex Γ m (slotVertex Γ m (.inl s))
        (slotClass Γ m (slotVertex Γ m (.inl s)) (.inl s)),
    prod_coe_eq (fun v => IsPoint Γ m v ∧ (coverEnds Γ m v).card = 2) fun v =>
      algebraMap ℂ _ (∑ s ∈ coverEnds Γ m v, endWeight Γ t s),
    ← prod_fiberwise univ fun s => slotVertex Γ m (.inl s), ← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  have h2 (s : Fin e × Bool) (hs : s ∈ ({s | slotVertex Γ m (.inl s) = v} : Finset _)) :
      (if ¬ IsPoint Γ m (slotVertex Γ m (.inl s)) then algebraMap ℂ _ (endWeight Γ t s) -
        atVertex Γ m (slotVertex Γ m (.inl s)) (slotClass Γ m (slotVertex Γ m (.inl s)) (.inl s))
        else 1) = if ¬ IsPoint Γ m v then algebraMap ℂ _ (endWeight Γ t s) -
          atVertex Γ m v (slotClass Γ m v (.inl s)) else 1 := by
    obtain rfl := (mem_filter.1 hs).2
    rfl
  rw [prod_congr rfl h2, defTerm]
  by_cases hv : IsPoint Γ m v
  · simp only [hv, not_true, if_false, prod_const_one, one_mul, true_and, if_true]
    split_ifs
    exacts [rfl, (map_one _).symm]
  · simp only [hv, not_false_iff, if_true, false_and, if_false, mul_one]
    rfl

variable {Γ m} in
open Classical in
/-- The **Euler class of the infinitesimal automorphisms** of the domains that the torus moves: the
covers whose end is not a special point have one more. -/
theorem eulerClass_autBundle (hpt : ∀ v, IsPoint Γ m v → ∃ s, slotVertex Γ m (.inl s) = v) (t : ℂ) :
    (autBundle Γ m t).eulerClass (two_lt_numPoints Γ m) = ∏ v, algebraMap ℂ _
      (if IsPoint Γ m v ∧ (slots Γ m v).length = 1 then ∑ s ∈ coverEnds Γ m v, endWeight Γ t s
        else 1) := by
  rw [autBundle, TorusBundle.eulerClass_pi]
  simp only [TorusBundle.eulerClass_line]
  rw [prod_coe_eq (fun s : Fin e × Bool => IsPoint Γ m (slotVertex Γ m (.inl s)) ∧
      (slots Γ m (slotVertex Γ m (.inl s))).length = 1) fun s => algebraMap ℂ _ (endWeight Γ t s),
    ← prod_fiberwise univ fun s => slotVertex Γ m (.inl s)]
  refine prod_congr rfl fun v _ => ?_
  have h2 (s : Fin e × Bool) (hs : s ∈ ({s | slotVertex Γ m (.inl s) = v} : Finset _)) :
      (if IsPoint Γ m (slotVertex Γ m (.inl s)) ∧ (slots Γ m (slotVertex Γ m (.inl s))).length = 1
        then algebraMap ℂ (evenRing (∀ v, Moduli (Γ.genus v) (numPoints Γ m v))) (endWeight Γ t s)
          else 1) = if IsPoint Γ m v ∧ (slots Γ m v).length = 1 then
            algebraMap ℂ _ (endWeight Γ t s) else 1 := by
    rw [(mem_filter.1 hs).2]
  rw [prod_congr rfl h2]
  split_ifs with hv
  · obtain ⟨s, hs⟩ := hpt v hv.1
    have h3 : coverEnds Γ m v = {s} := by
      obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 hv.2
      refine eq_singleton_iff_unique_mem.2 ⟨by simpa [coverEnds] using hs, fun s' hs' => ?_⟩
      have h4 (s : Fin e × Bool) (hs : slotVertex Γ m (.inl s) = v) : .inl s = y :=
        List.mem_singleton.1 (hy ▸ mem_slots.2 hs)
      exact Sum.inl_injective ((h4 s' (by simpa [coverEnds] using hs')).trans (h4 s hs).symm)
    change ∏ s ∈ coverEnds Γ m v, _ = _
    rw [h3, prod_singleton, sum_singleton]
  · rw [prod_const_one, map_one]

end GromovWitten.FixedMaps
