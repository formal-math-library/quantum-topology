/-
Rational chains of subgroups and the definition of RFRS groups.
-/
import Canon.Lemmas.GroupTheory.RFRS.Chain
import Canon.Lemmas.Links2.Proofs.GroupTheory.RFRS

/-!
# Rational chains and RFRS groups

A rational chain asks that an element of one term of the chain on which every homomorphism to the
real numbers vanishes lie in the next term.  The published definition of a residually finite
rationally solvable group speaks of the kernel of the map to the abelianization modulo torsion.
These elements are the same, so a group has a rational chain exactly when it is residually finite
rationally solvable.

## Main result

* `Published2.Links.RFRS.hasRationalChain_iff`
-/

namespace Published2.Links.RFRS

open Published2.RFRS

/-- A group has a rational chain exactly when it is residually finite rationally solvable. -/
theorem hasRationalChain_iff {G : Type*} [Group G] : Group.HasRationalChain G ↔ IsRFRS G := by
  refine exists_congr fun F => ⟨fun ⟨h₀, hanti, hnormal, hfin, hsep, hstep⟩ => ?_, fun h => ?_⟩
  · exact {
      zero := h₀
      succ_le := fun i => hanti i.le_succ
      iInf_eq_bot := (Subgroup.eq_bot_iff_forall _).2 fun x hx => hsep x (Subgroup.mem_iInf.1 hx)
      normal := hnormal
      finiteIndex := hfin
      rationalKernel_le := fun i x hx => hstep i x (mem_rationalKernel_iff.1 hx) }
  · exact ⟨h.zero, antitone_nat_of_succ_le h.succ_le, h.normal, h.finiteIndex,
      fun x hx => (Subgroup.eq_bot_iff_forall _).1 h.iInf_eq_bot x (Subgroup.mem_iInf.2 hx),
      fun i x hx => h.rationalKernel_le i (mem_rationalKernel_iff.2 hx)⟩

end Published2.Links.RFRS
