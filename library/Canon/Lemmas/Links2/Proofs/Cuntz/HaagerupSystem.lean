import Canon.Lemmas.Links2.Proofs.Cuntz.Graded
import Canon.Lemmas.Links2.Proofs.Cuntz.IzumiSystem
import Canon.Published2.Haagerup.IzumiSystem

/-!
# Izumi's system for the Haagerup subfactor

The proofs define Izumi's endomorphism `ρ` and the automorphisms `α g` on the star-algebra generated
by the standard Cuntz family of the letters `s` and `t g`, for `g` in the group of order three. It is
a dense star-subalgebra of the official Cuntz algebra, and they are the restrictions of the official
endomorphism and automorphisms. The functional of the proofs is the restriction of the KMS state.

## Main results

* `Published2.Links.HaagerupSystem.toOfficial_rho`: the endomorphism.
* `Published2.Links.HaagerupSystem.toOfficial_alpha`: the automorphisms.
* `Published2.Links.HaagerupSystem.toOfficial_izumiSystem`: the whole system.
* `Published2.Links.HaagerupSystem.existsUnique_isKMSState`: its functional.
-/

noncomputable section

namespace Published2.Links.HaagerupSystem

open _root_.Haagerup Published2.Links.CuntzAlgebra

/-- **The isometry `s`** of the proofs is that of the official system of the Haagerup subfactor. -/
theorem toOfficial_S : toOfficial S = Published2.Haagerup.izumiSystem.s :=
  toOfficial_s none

/-- The generators of the dense subalgebra are those of the official Cuntz algebra. -/
theorem toOfficial_comp_s :
    toOfficial ∘ Cuntz.Alg.s = (Published2.CuntzAlgebra.gen : Letter → _) :=
  funext toOfficial_s

/-- **Izumi's automorphisms** of the proofs are the restrictions of the official ones. -/
theorem toOfficial_alpha (g : ZMod 3) (x : Cuntz.Alg Letter) :
    toOfficial (alpha g x) = Published2.Haagerup.alpha g (toOfficial x) := by
  have h : toOfficial.comp (alpha g) = (Published2.Haagerup.alpha g).comp toOfficial :=
    Cuntz.Alg.starAlgHom_ext fun i => by
      rw [StarAlgHom.comp_apply, StarAlgHom.comp_apply, alpha_s, toOfficial_s, map_alphaFam,
        toOfficial_comp_s, IzumiFormulas.alphaFam_eq]
      exact (Published2.CuntzAlgebra.lift_gen _ i).symm
  exact DFunLike.congr_fun h x

/-- **Izumi's endomorphism** of the proofs is the restriction of the official one. -/
theorem toOfficial_rho (x : Cuntz.Alg Letter) :
    toOfficial (rho x) = Published2.Haagerup.rho (toOfficial x) := by
  have h : toOfficial.comp rho = Published2.Haagerup.rho.comp toOfficial :=
    Cuntz.Alg.starAlgHom_ext fun i => by
      rw [StarAlgHom.comp_apply, StarAlgHom.comp_apply, rho_s, toOfficial_s, map_rhoFam,
        toOfficial_comp_s, IzumiFormulas.rhoFam_eq]
      exact (Published2.CuntzAlgebra.lift_gen _ i).symm
  exact DFunLike.congr_fun h x

/-- **The system of the Haagerup subfactor** in the proofs is, as an official Izumi system, the
restriction of the official one to a dense star-subalgebra of the Cuntz algebra. -/
theorem toOfficial_izumiSystem :
    toOfficial (IzumiSystem.official izumiSystem).s = Published2.Haagerup.izumiSystem.s ∧
      (∀ g, toOfficial ((IzumiSystem.official izumiSystem).t g) =
        Published2.Haagerup.izumiSystem.t g) ∧
      (∀ x, toOfficial ((IzumiSystem.official izumiSystem).rho x) =
        Published2.Haagerup.izumiSystem.rho (toOfficial x)) ∧
      ∀ g x, toOfficial ((IzumiSystem.official izumiSystem).alpha g x) =
        Published2.Haagerup.izumiSystem.alpha g (toOfficial x) :=
  ⟨toOfficial_S, fun g => toOfficial_s (some g), toOfficial_rho, toOfficial_alpha⟩

/-- **The functional** of the system of the proofs is the restriction of the only KMS state of the
official Cuntz algebra at the inverse temperature `log d`, for the gauge action with the weights of
the letters. -/
theorem existsUnique_isKMSState :
    ∃ φ, IsKMSState (Published2.CuntzAlgebra.gaugeAction fun i => (letterWeight i : ℝ))
        (Real.log (Izumi.dim (ZMod 3))) φ ∧
      φ ∘ₗ toOfficial.toAlgHom.toLinearMap = izumiSystem.ω ∧
      ∀ ψ, IsKMSState (Published2.CuntzAlgebra.gaugeAction fun i => (letterWeight i : ℝ))
        (Real.log (Izumi.dim (ZMod 3))) ψ → ψ = φ := by
  have h := Links.CuntzAlgebra.existsUnique_isKMSState (inv_pos.2 d_pos) d_inv_sum
  rw [Real.log_inv, neg_neg] at h
  rwa [← IzumiFormulas.d_eq]

end Published2.Links.HaagerupSystem
