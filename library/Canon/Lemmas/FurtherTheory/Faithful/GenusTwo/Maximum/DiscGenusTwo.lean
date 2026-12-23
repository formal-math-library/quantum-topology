/-
Discs around all reducible classes of the moduli space of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.DiscAbelian
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.DiscCentral
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.DiscLocal
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Moduli

/-!
# Discs at the reducible classes of genus two

The homogeneous coordinates by the determinants of the Szegő kernel have discs around the central
classes and around the other reducible ones, off the hyperplane of the classes with spinors.  A
change of coordinates carries the discs to all frames of theta functions without common zeros.

## Main result

* `FurtherTheory.Faithful.hasDisc_genusTwo`: frames of theta functions without common zeros have
  discs around all reducible classes.
-/

open FlatConnection QuantumRep.SUn Set
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- **Discs around all reducible classes** of the moduli space of genus two. -/
theorem hasDisc_genusTwo {Q : QuantumModuli 2 2 0} {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {f : Q.Total → Fin 4 → ℂ} (hf : Continuous f)
    (hfs : ∀ i, (fun p : IrrTotal Q => f p.1 i) ∈ Q.verlindeFibre 1 h hh) (hf0 : ∀ p, f p ≠ 0)
    {p : Q.Total} (hp : Q.proj p ∉ irreducibleModuli 2 2 0) : HasDisc Q f p := by
  have := nonempty_irrTotal Q
  obtain ⟨U, x, β, F, hU, h0, hF, hx, hs, hβ⟩ := exists_isProjectiveFamily_szego Q
    (T := ℝ) (h := fun _ => h) (fun _ => hh) (fun _ _ _ => contDiff_const) 0
  obtain ⟨P, hP⟩ := hF.exists_eq 0 h0
  obtain ⟨m, hm⟩ := hx 0 h0
  refine hasDisc_of_projectiveFrame nonempty_bundleLift_isTwist_genusTwo (P := P) (j := 0)
    (fun p hp hp0 => ?_) hf hfs hf0 hp
  rw [hP] at hp0 ⊢
  have hF0 : ContMDiff (𝓡 (moduliDim 2 2 + 1)) 𝓘(ℝ, Fin 4 → ℂ) ∞ fun q : IrrTotal Q => F 0 q.1 := by
    rw [← hP]
    exact P.contMDiff_restrict
  have hD : Q.proj p ∉ spinorLocus h := fun h1 => hp0 ((hs 0 h0 _).base_eq_zero p rfl h1)
  obtain ⟨ρ, hρ⟩ := Quotient.exists_rep (Q.proj p)
  by_cases h1 : Tip.imaginaryParts (Tip.quad ρ) = 0
  · exact hasDisc_of_central hh hm (hβ 0) (hs 0 h0) hF0 h1 hρ.symm hD
  · exact hasDisc_of_abelian hh hm (hβ 0) (hs 0 h0) hF0
      (not_not.1 fun h2 => hp (hρ ▸ Tip.mk_mem_irreducibleModuli.2 h2)) h1 hρ.symm hD

end FurtherTheory.Faithful
