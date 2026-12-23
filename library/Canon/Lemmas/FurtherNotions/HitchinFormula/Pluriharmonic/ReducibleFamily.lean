/-
The families of representations at the reducible classes of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.AbelianCoordinates

/-!
# The families at the reducible classes

Near a reducible class that is not central the classes for `(2, 2, 0)` are those of a family with
six real parameters, in which the reducible classes are given by the vanishing of the last two.  Two
members have one class if and only if their parameters agree up to the sign of the last two.

## Main definitions and results

* `FurtherNotions.HitchinFormula.IsAbelianIntegrable`: functions that are integrable in the parameters.
* `FurtherNotions.HitchinFormula.mk_abelianRep_eq_iff`: the members with one class.
* `FurtherNotions.HitchinFormula.mk_abelianRep_mem_iff`: the irreducible members.
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn Metric MeasureTheory Topology
open scoped Quaternion

noncomputable section

namespace FurtherNotions.HitchinFormula

/-- A function on the moduli space is integrable near the reducible classes that are not central, in
the parameters of the families of representations at these classes. -/
def IsAbelianIntegrable (f : SpecialUnitaryModuli 2 2 0 → ℝ) : Prop :=
  ∀ (c s ε : Fin 2 × Fin 2 → ℝ) (hε : ∀ x, ε x * ε x = 1) (x₀ : Fin 2 × Fin 2) (r : ℝ)
    (G : Tip.AbelianCoord → Tip.Rep), 0 < r → (∀ x, c x ^ 2 + s x ^ 2 = 1) → 0 < s (0, 0) →
    (∀ y ∈ ball (0 : Tip.AbelianCoord) r, Tip.IsRegularCoord c s y ∧
      Tip.IsSlit (Tip.abelianFamily c s y) ∧
        Tip.quad (G y) = Tip.shift hε x₀ (Tip.toRep (Tip.abelianFamily c s y))) →
    IntegrableAtFilter (fun y => f (Quotient.mk'' (G y))) (𝓝 0)

variable {c s : Fin 2 × Fin 2 → ℝ} (hcs : ∀ x, c x ^ 2 + s x ^ 2 = 1)
include hcs

/-- Conjugate members of the family of coplanar quadruples have the same coordinates up to the
sign. -/
theorem eq_or_eq_of_conjQuad {y z : Tip.AbelianCoord} (hy : Tip.IsRegularCoord c s y)
    (hz : Tip.IsRegularCoord c s z) {k : ℍ[ℝ]} (hk : ‖k‖ = 1)
    (h : Tip.conjQuad k (Tip.abelianFamily c s y) = Tip.abelianFamily c s z) :
    z = y ∨ z = (y.1, -y.2) := by
  by_cases h0 : y.2 = 0
  · have h1 : ∀ {z}, Tip.IsRegularCoord c s z → ∀ {k}, ‖k‖ = 1 →
        Tip.conjQuad k (Tip.abelianFamily c s y) = Tip.abelianFamily c s z → ∀ x,
          (Tip.abelianFamily c s z x).re = (Tip.abelianFamily c s y x).re ∧
            (Tip.abelianFamily c s z x).imI = Tip.invSide (Tip.abelianFamily c s y) x :=
      fun hz k hk h x => ⟨by rw [← h, Tip.conjQuad, Tip.re_conj hk],
        (Tip.invSide_eq (fun x => Tip.norm_arcPoint (hcs x) (hz.1 x).le) rfl (fun _ => rfl) hz.2 hk
          h x).symm⟩
    have h2 (y : Tip.AbelianCoord) x : (Tip.abelianFamily c s y x).imI * c x -
        (Tip.abelianFamily c s y x).re * s x = y.1 x := by
      simp only [Tip.abelianFamily, Tip.arcPoint, Tip.side, Tip.re_flat, Tip.imI_flat]
      linear_combination y.1 x * hcs x
    have h3 := (Tip.isCommuting_abelianFamily_iff hz).1
      (h ▸ (Tip.isCommuting_of_eq_zero h0).conjQuad hk)
    refine Or.inl (Prod.ext (funext fun x => ?_) (h3.trans h0.symm))
    have h4 := h1 hy norm_one (funext fun x => by simp [Tip.conjQuad]) x
    rw [← h2 z, ← h2 y, (h1 hz hk h x).1, (h1 hz hk h x).2, h4.2]
  · exact Tip.eq_or_eq_of_conjQuad hcs hy hz h0 hk h

variable {ε : Fin 2 × Fin 2 → ℝ} {hε : ∀ x, ε x * ε x = 1} {x₀ : Fin 2 × Fin 2} {r : ℝ}
  {G : Tip.AbelianCoord → Tip.Rep}
  (hG : ∀ y ∈ ball (0 : Tip.AbelianCoord) r, Tip.IsRegularCoord c s y ∧
    Tip.IsSlit (Tip.abelianFamily c s y) ∧
      Tip.quad (G y) = Tip.shift hε x₀ (Tip.toRep (Tip.abelianFamily c s y)))
include hG

/-- Members of the family of representations have one class if and only if their coordinates agree
up to the sign. -/
theorem mk_abelianRep_eq_iff {y y' : Tip.AbelianCoord} (hy : y ∈ ball 0 r) (hy' : y' ∈ ball 0 r) :
    (Quotient.mk'' (G y) : SpecialUnitaryModuli 2 2 0) = Quotient.mk'' (G y') ↔
      y' = y ∨ y' = (y.1, -y.2) := by
  obtain ⟨h1, h2, h3⟩ := hG y hy
  obtain ⟨h1', h2', h3'⟩ := hG y' hy'
  constructor
  · intro h
    obtain ⟨k, hk, hkq⟩ := Tip.mk_eq_iff.1 h
    rw [h3, h3', ← (Tip.isSymmetry_shift hε x₀).conjQuad, ← Tip.toRep_conjQuad hk] at hkq
    have h4 := congrArg Tip.toCone ((Tip.shift hε x₀).injective hkq)
    rw [Tip.toCone_toRep h2', Tip.toCone_toRep ((Tip.isSlit_conjQuad_iff hk).2 h2)] at h4
    exact eq_or_eq_of_conjQuad hcs h1 h1' hk h4
  · rintro (rfl | rfl)
    · rfl
    · exact (Tip.mk_abelianRep_neg hG hy hy').symm

omit hcs in
/-- The class depends continuously on the parameters. -/
theorem continuousAt_mk_abelianRep {y : Tip.AbelianCoord} (hy : y ∈ ball 0 r) :
    ContinuousAt (fun y => (Quotient.mk'' (G y) : SpecialUnitaryModuli 2 2 0)) y :=
  isOpenQuotientMap_mk.continuous.continuousAt.comp (isInducing_entries.continuousAt_iff.2
    (Tip.contDiffAt_entries (Tip.contDiffAt_quad_abelianRep hG hy)).continuousAt)

omit hcs in
/-- The irreducible members of the family. -/
theorem mk_abelianRep_mem_iff {y : Tip.AbelianCoord} (hy : y ∈ ball 0 r) :
    (Quotient.mk'' (G y) : SpecialUnitaryModuli 2 2 0) ∈ irreducibleModuli 2 2 0 ↔ y.2 ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := hG y hy
  rw [Tip.mk_mem_irreducibleModuli, h3, (Tip.isSymmetry_shift hε x₀).isCommuting_iff,
    Tip.isCommuting_toRep_iff h2, Tip.isCommuting_abelianFamily_iff h1]

end FurtherNotions.HitchinFormula
