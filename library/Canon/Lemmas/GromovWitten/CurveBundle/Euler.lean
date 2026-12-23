/-
Euler classes of curve bundles.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Homotopy
import Canon.Lemmas.GromovWitten.Orbibundle.Euler
import Canon.Lemmas.GromovWitten.Orbibundle.SmallCopy
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Compact
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.DiagonalSection
import Canon.Lemmas.StableMappingClass.Moduli.Maps.ModuliMaps
import Canon.Lemmas.StableMappingClass.Recon.Gysin.Transport

/-!
# Euler classes of curve bundles

The moduli spaces of stable curves are homeomorphic to spaces in `Type`, on which the equivariant
Euler classes of orbibundles are defined.  So every curve bundle with positive weights has an
equivariant Euler class, a polynomial over the cohomology of the moduli space.  Its value at one is
the Euler class of the bundle, in which the weights enter.

## Main definitions

* `GromovWitten.CurveBundle.smallOrbibundle`: the copy of the orbibundle of a curve bundle.
* `GromovWitten.CurveBundle.eulerPolynomial`: the equivariant Euler class.
* `GromovWitten.CurveBundle.euler`: its value at one.
-/

open Set Topology StableMappingClass StableMappingClass.Moduli Polynomial

noncomputable section

namespace GromovWitten

open StableNodalCurve (Moduli)

variable {g n : ℕ}

/-- There are stable curves of every stable type. -/
theorem nonempty_moduli (hg : 2 < 2 * g + n) : Nonempty (Moduli g n) := by
  induction g generalizing n with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
    have h3 : Nonempty (Moduli 0 3) := ⟨.mk exists_threePointedSphere.choose⟩
    clear hg
    induction m with
    | zero => exact h3
    | succ m ih =>
      exact ⟨glueSepMap (g₁ := 0) (n₁ := m + 2) (g₂ := 0) (n₂ := 2) rfl rfl (ih.some, h3.some)⟩
  | succ g ih => exact ⟨glueNonsepMap rfl (ih (n := n + 2) (by omega)).some⟩

instance small_moduli : Small.{0} (Moduli g n) := by
  have := t2Space g n
  have := compactSpace_moduli g n
  by_cases hg : 2 < 2 * g + n
  · exact (isOrbifoldAtlas_curveAtlas hg).small
  · have := isEmpty_moduli_of_le_two (g := g) (n := n) (not_lt.1 hg)
    exact small_of_injective (β := Empty) (f := isEmptyElim) fun x => isEmptyElim x

variable (g n) in
/-- The moduli space of stable curves as a space in `Type`. -/
abbrev SmallModuli : Type :=
  Shrink.{0} (Moduli g n)

variable (g n) in
/-- The homeomorphism to the small copy. -/
def toSmallModuli : Moduli g n ≃ₜ SmallModuli g n :=
  Shrink.homeomorph _

instance : T2Space (SmallModuli g n) :=
  have := t2Space g n
  (toSmallModuli g n).t2Space

instance : CompactSpace (SmallModuli g n) :=
  have := compactSpace_moduli g n
  (toSmallModuli g n).compactSpace

namespace CurveBundle

/-- The orbibundle of a curve bundle over the small copy of the moduli space. -/
def smallOrbibundle {r : ℕ} {w : Fin r → ℕ} (V : CurveBundle g n w) (hw : ∀ i, 0 < w i)
    (hg : 2 < 2 * g + n) : Orbibundle (fun y => (curveAtlas hg
      ((toSmallModuli g n).symm y)).mapHomeomorph (toSmallModuli g n)) w :=
  have := (V.orbibundle hw hg).small_total
  (V.orbibundle hw hg).mapHomeomorph (toSmallModuli g n)
    (Shrink.homeomorph.{0} (V.orbibundle hw hg).Total)

variable {ι : Type} [Finite ι] {w : ι → ℕ} (V : CurveBundle g n w)

/-- The **equivariant Euler class** of a curve bundle with positive weights. -/
def eulerPolynomial (hw : ∀ i, 0 < w i) (hg : 2 < 2 * g + n) :
    (ComplexCohomology (Moduli g n))[X] :=
  have := nonempty_moduli hg
  have : Nonempty (SmallModuli g n) := (toSmallModuli g n).symm.nonempty
  match h : Nat.card ι with
  | 0 => 1
  | _ + 1 => (((V.reindex (Finite.equivFinOfCardEq h).symm).smallOrbibundle (fun _ => hw _)
      hg).eulerPolynomial).map
        (cohomologyRingTransport ℂ (toSmallModuli g n : C(Moduli g n, SmallModuli g n))).toRingHom

/-- The **Euler class** of a curve bundle with positive weights: the value at one of the equivariant
Euler class. -/
def euler (hw : ∀ i, 0 < w i) (hg : 2 < 2 * g + n) : ComplexCohomology (Moduli g n) :=
  (V.eulerPolynomial hw hg).eval 1

end CurveBundle

end GromovWitten
