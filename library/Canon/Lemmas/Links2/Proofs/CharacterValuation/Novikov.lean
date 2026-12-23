import Canon.Lemmas.GroupTheory.VirtualFibring.Seminorm
import Canon.Lemmas.Links2.Proofs.CharacterValuation.Valuation
import Canon.Published2.Novikov

/-!
# Limits of elements of the group ring

The proofs on virtual fibring call an element of a division ring approximable at a real character of
a group if it is a limit of rational combinations of elements of the group.  For the elements of the
division closure of the group this says that they belong to the official Novikov completion of the
group ring.

## Main results

* `Published2.Links.CharacterValuation.mem_range_iff`: the rational combinations.
* `Published2.Links.CharacterValuation.isNovikov_iff`: the limits.
-/

open MonoidAlgebra Published2.HughesFree VirtualFibring

namespace Published2.Links.CharacterValuation

variable {K Γ D : Type*} [DivisionRing K] [Group Γ] [DivisionRing D] {ι : Γ →* D} {H : Subgroup Γ}
  {f : MonoidAlgebra K H →+* D}

/-- The rational combinations of elements of `H` are the images of the elements of the group ring of
`H` over a prime field. -/
theorem mem_range_iff (hK : (⊥ : Subfield K) = ⊤)
    (hf : (f : MonoidAlgebra K H →* D).comp (of K H) = ι.comp H.subtype) {x : D} :
    (∃ p, f p = x) ↔ x ∈ cosetSpan ι (⊥ : Subgroup Γ) H := by
  have hs (h : H) (c : K) : f (single h c) = ι h * f (single 1 c) := by
    rw [← show f (single h 1) = ι h from DFunLike.congr_fun hf h, ← map_mul, single_mul_single,
      mul_one, one_mul]
  constructor
  · rintro ⟨p, rfl⟩
    rw [← p.sum_coeff_single, Finsupp.sum, map_sum]
    refine sum_mem fun h _ => ?_
    rw [hs]
    refine mem_cosetSpan_of h.2 ?_
    exact (bot_le : ⊥ ≤ (divClosure ι ⊥).comap (f.comp singleOneRingHom))
      (hK ▸ Subfield.mem_top (p.coeff h))
  · intro hx
    refine (AddSubgroup.closure_le f.range.toAddSubgroup).2 ?_ hx
    rintro _ ⟨h, hh, a, ha, rfl⟩
    have hle : divClosure ι ⊥ ≤ (f.comp singleOneRingHom).fieldRange := by
      refine Subfield.closure_le.2 ?_
      rintro _ ⟨g, hg, rfl⟩
      obtain rfl := Subgroup.mem_bot.1 hg
      rw [map_one]
      exact one_mem _
    obtain ⟨c, rfl⟩ := hle ha
    exact ⟨single ⟨h, hh⟩ c, hs _ _⟩

/-- **The Novikov completion.**  Let `ι` be a coset independent homomorphism from a group to a
division ring, and let `f` extend it from a subgroup `H` to the group ring of `H` over a prime
field.  For every real character `ψ` of `H` an element of the division ring belongs to the official
Novikov completion exactly when it lies in the division closure of `H` and is approximable at `ψ` in
the proofs. -/
theorem isNovikov_iff (hK : (⊥ : Subfield K) = ⊤) (hι : CosetIndependent ι)
    (hf : (f : MonoidAlgebra K H →* D).comp (of K H) = ι.comp H.subtype) (ψ : RealChars H) {x : D} :
    IsNovikov f (charEquiv H ψ) x ↔ x ∈ divClosure ι H ∧ IsValApproximable ι ψ x := by
  refine and_congr ?_ ⟨fun h r => ?_, fun h r => ?_⟩
  · rw [HughesFree.divisionClosure_eq hK, hf, divClosure_comp, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
  · obtain ⟨p, hp⟩ := h r
    exact ⟨f p, (mem_range_iff hK hf).1 ⟨p, rfl⟩, (val_eq_valuation hK hι hf ψ _).symm ▸ hp.le⟩
  · obtain ⟨b, hb, hr⟩ := h (r + 1)
    obtain ⟨p, rfl⟩ := (mem_range_iff hK hf).2 hb
    exact ⟨p, (WithTop.coe_lt_coe.2 (lt_add_one r)).trans_le
      (val_eq_valuation hK hι hf ψ _ ▸ hr)⟩

end Published2.Links.CharacterValuation
