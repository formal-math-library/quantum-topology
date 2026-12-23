import Canon.Lemmas.Links2.Proofs.KashiwaraVergne.Automorphisms
import Canon.Published2.KashiwaraVergne.TangentialAutomorphisms

/-!
# Maps and degrees of tangential automorphisms

The group `Canon.TangentialAut` of the proofs consists of the logarithms of the official tangential
automorphisms, so that `g` stands for the official automorphism `exp (log g)`.  The simplicial and
coproduct maps of the groups agree, and so do the subgroups of the degree filtration.

## Main results

* `Published2.Links.KashiwaraVergne.tautExp_log`: the official automorphism `exp (log g)` is the one
  of the isomorphism `tautEquiv` of the groups.
* `Published2.Links.KashiwaraVergne.tautMap_tautExp_log`: the simplicial and coproduct maps.
* `Published2.Links.KashiwaraVergne.tautExp_log_mem_tautDegreeGE_iff`: the degree filtration.
-/

namespace Published2.Links.KashiwaraVergne

open KV Published2.KashiwaraVergne

variable {K : Type*} [Field K] [CharZero K] {m n : ℕ}

/-- The official automorphism `exp (log g)` is the image of `g` under the isomorphism `tautEquiv` of
the groups of tangential automorphisms. -/
theorem tautExp_log (g : Canon.TangentialAut K n) :
    MulOpposite.unop (tautExp K n (tderEquiv g.log) : (lie K (Fin n) ≃ₗ[K] lie K (Fin n))ᵐᵒᵖ) =
      tautEquiv K n g :=
  LinearEquiv.ext fun f => Subtype.ext
    ((exists_mem_TAut_eq_tanExp (tderEquiv g.log)).choose_spec f)

/-- **Maps of tangential automorphisms.**  The simplicial and coproduct maps of the proofs are the
official ones. -/
theorem tautMap_tautExp_log (s : Fin n → Option (Fin m)) (g : Canon.TangentialAut K m) :
    tautMap K s (tautExp K m (tderEquiv g.log)) =
      tautExp K n (tderEquiv (Canon.TangentialAut.map s g).log) := by
  refine congrArg (tautExp K n) (Subtype.ext ?_)
  refine Eq.trans ?_ (tderEquiv_pullback s g.log).symm
  exact congrArg (fun u : tder K m => ins s (u : Fin m → Ass K (Fin m)))
    ((tautExp K m).symm_apply_apply _)

/-- **The degree filtration.**  The subgroups of the filtration in the proofs are the official
ones. -/
theorem tautExp_log_mem_tautDegreeGE_iff {k : ℕ} {g : Canon.TangentialAut K n} :
    tautExp K n (tderEquiv g.log) ∈ tautDegreeGE K n k ↔
      g ∈ Canon.TangentialAut.filtrationSubgroup k := by
  refine (tautExp K n).injective.mem_set_image.trans (mem_tupleDegGE_iff.trans ?_)
  exact forall_congr' fun _ => seriesEquiv_mem_degreeGE_iff

end Published2.Links.KashiwaraVergne
