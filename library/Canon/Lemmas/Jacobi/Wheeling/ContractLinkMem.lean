import Canon.Lemmas.Jacobi.Wheeling.Contract
import Canon.Lemmas.Jacobi.Wheeling.ContractLink
import Canon.Lemmas.Jacobi.Wheeling.LinkRelatorOps

/-!
# The contraction of two colours keeps the link relators at a third colour

The contraction of two plain colours `s` and `t` joins all legs of colour `s` of a diagram to
all its legs of colour `t` by edges. Merging a free leg `ℓ` into the legs of a third colour `p`
commutes with these joins, so the contraction of a link relator at `p` is a combination of link
relators at `p`: for each way of joining, the link relator of `ℓ` at `p` in the joined diagram.

## Main statement

* `Jacobi.TangleSpace.contract_linkRelator_mem`: the contraction of the link relator of a free
  leg at a third colour lies in the span of the link relators at that colour.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [Field k] {S : Type} (κ : S → SiteKind)

/-- The contraction of the plain colours `s` and `t` carries the link relator of a free leg `ℓ`
at a third colour `p` into the span of the link relators at `p`. -/
theorem contract_linkRelator_mem (s t p : S) (hs : κ s = SiteKind.asterisk)
    (ht : κ t = SiteKind.asterisk) (hps : p ≠ s) (hpt : p ≠ t) (G : TangleDiagram S) (ℓ : G.L)
    {t' : S} (ht' : κ t' = SiteKind.asterisk ∨ κ t' = SiteKind.circledAsterisk)
    (hℓ : ℓ ∈ G.legs t') :
    contract κ s t hs ht (linkRelator κ p G ℓ) ∈ linkRelators (k := k) κ p := by
  classical
  obtain ⟨ns, hns⟩ := exists_numLegs_fuse_eq G ℓ s
  obtain ⟨nt, hnt⟩ := exists_numLegs_fuse_eq G ℓ t
  have h1 : contract κ s t hs ht (linkRelator κ p G ℓ)
      = if ns = nt then (ns.factorial : k)⁻¹ •
          ∑ v : {v : G.L // v ≠ ℓ},
            (if v.1 ∈ G.legs p then
              ∑ φ : (openStruts ns).L ↪ {l : G.L // l ≠ ℓ},
                (if ∀ l, (φ l).1 ∈ G.legs (Sum.elim (fun _ => s) (fun _ => t) l) then
                  (if h : (openStruts ns).GlueAdmissible (G.fuse v.1 ℓ v.2) φ then
                    of k κ ((openStruts ns).glueInto (G.fuse v.1 ℓ v.2) φ h) else 0)
                else 0)
            else 0)
        else 0 := by
    unfold linkRelator
    rw [map_sum]
    have h2 : ∀ v : {v : G.L // v ≠ ℓ},
        contract κ s t hs ht (if v.1 ∈ G.legs p then of k κ (G.fuse v.1 ℓ v.2) else 0)
          = if ns = nt then (ns.factorial : k)⁻¹ •
              (if v.1 ∈ G.legs p then
                ∑ φ : (openStruts ns).L ↪ {l : G.L // l ≠ ℓ},
                  (if ∀ l, (φ l).1 ∈ G.legs (Sum.elim (fun _ => s) (fun _ => t) l) then
                    (if h : (openStruts ns).GlueAdmissible (G.fuse v.1 ℓ v.2) φ then
                      of k κ ((openStruts ns).glueInto (G.fuse v.1 ℓ v.2) φ h) else 0)
                  else 0)
              else 0)
            else 0 := by
      intro v
      by_cases hv : v.1 ∈ G.legs p
      · rw [if_pos hv, if_pos hv, contract_of, hns v, hnt v]
        refine if_congr Iff.rfl (congrArg _ ?_) rfl
        exact glueSum_fuse_eq _ G k κ _ v.1 ℓ v.2
      · rw [if_neg hv, if_neg hv, map_zero, smul_zero, ite_self]
    rw [Finset.sum_congr rfl fun v _ => h2 v]
    split_ifs
    · rw [Finset.smul_sum]
    · exact Finset.sum_const_zero
  rw [h1]
  split_ifs
  · refine Submodule.smul_mem _ _ ?_
    exact sum_sum_of_glueInto_fuse_mem_linkRelators (openStruts ns) κ G ℓ
      (Sum.elim (fun _ => s) (fun _ => t))
      (by rintro (i | i) <;> [exact hps.symm; exact hpt.symm]) ht' hℓ
  · exact Submodule.zero_mem _

end TangleSpace

end Jacobi

end
