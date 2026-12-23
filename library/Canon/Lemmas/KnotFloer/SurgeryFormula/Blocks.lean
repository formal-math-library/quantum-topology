/-
Blocks of maps of full knot complexes between sets of basis elements.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.InfinityMap

/-!
# Blocks of maps of full knot complexes

A linear map between the full complexes on two sets of generators has a block between any two
sets of basis elements.  Blocks compose when the second map lets nothing from outside the middle
set into the last one.

## Main results

* `SurgeryFormula.block_comp`: composing blocks; `SurgeryFormula.projection_eq_block`.
-/

noncomputable section

namespace KnotFloer.SurgeryFormula

open Finsupp

variable {G G' G'' : Type*}

/-- The block between two sets of basis elements of a map of full complexes. -/
def block (u : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G' × ℤ →₀ ZMod 2)) (P : Set (G × ℤ))
    (Q : Set (G' × ℤ)) : (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2) :=
  lsubtypeDomain Q ∘ₗ u ∘ₗ lmapDomain (ZMod 2) (ZMod 2) Subtype.val

/-- The blocks of an endomorphism are its projections. -/
theorem projection_eq_block (u : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2))
    (P Q : Set (G × ℤ)) : projection u P Q = block u P Q := rfl

variable {u : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G' × ℤ →₀ ZMod 2)} {P : Set (G × ℤ)}
  {Q : Set (G' × ℤ)}

/-- An entry of a block. -/
theorem block_apply_single (p : P) (q : Q) : block u P Q (single p 1) q = u (single p.1 1) q.1 := by
  simp [block]
  rfl

/-- The basis elements of a block image. -/
theorem mem_support_of_block {p : P} {q : Q} (h : q ∈ (block u P Q (single p 1)).support) :
    q.1 ∈ (u (single p.1 1)).support := by
  rwa [mem_support_iff, block_apply_single, ← mem_support_iff] at h

/-- Blocks compose when the second map lets nothing from outside the middle set into the last. -/
theorem block_comp {w : (G' × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G'' × ℤ →₀ ZMod 2)}
    {S : Set (G'' × ℤ)} (h : ∀ q ∉ Q, ∀ r ∈ S, w (single q 1) r = 0) :
    block w Q S ∘ₗ block u P Q = block (w ∘ₗ u) P S := by
  classical
  have key : lsubtypeDomain S ∘ₗ w ∘ₗ lmapDomain (ZMod 2) (ZMod 2) (Subtype.val : Q → G' × ℤ) ∘ₗ
      lsubtypeDomain Q = (lsubtypeDomain S : (G'' × ℤ →₀ ZMod 2) →ₗ[ZMod 2] _) ∘ₗ w := by
    refine lhom_ext_one fun q => ?_
    simp only [LinearMap.comp_apply, lmapDomain_apply]
    by_cases hq : q ∈ Q
    · rw [show (lsubtypeDomain Q : (G' × ℤ →₀ ZMod 2) →ₗ[ZMod 2] _)
          (single q (1 : ZMod 2)) = single ⟨q, hq⟩ 1 from
        Finsupp.ext fun x => single_apply_left Subtype.val_injective ⟨q, hq⟩ x 1, mapDomain_single]
    · rw [show (lsubtypeDomain Q : (G' × ℤ →₀ ZMod 2) →ₗ[ZMod 2] _) (single q (1 : ZMod 2)) = 0 from
        Finsupp.ext fun x => single_eq_of_ne fun e : x.1 = q => hq (e ▸ x.2), mapDomain_zero,
        map_zero, map_zero]
      exact Finsupp.ext fun r => (h q hq r.1 r.2).symm
  refine LinearMap.ext fun v => ?_
  exact LinearMap.congr_fun key (u (lmapDomain (ZMod 2) (ZMod 2) Subtype.val v))

/-- A block of a sum. -/
theorem block_add (w : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G' × ℤ →₀ ZMod 2)) :
    block (u + w) P Q = block u P Q + block w P Q := by
  simp only [block, LinearMap.add_comp, LinearMap.comp_add]

/-- The block of the identity is the identity. -/
theorem block_id (P : Set (G × ℤ)) : block LinearMap.id P P = LinearMap.id := by
  classical
  refine lhom_ext_one fun p => Finsupp.ext fun q => ?_
  rw [block_apply_single, LinearMap.id_apply, LinearMap.id_apply, single_apply, single_apply]
  exact if_congr Subtype.ext_iff.symm rfl rfl

end KnotFloer.SurgeryFormula

end
