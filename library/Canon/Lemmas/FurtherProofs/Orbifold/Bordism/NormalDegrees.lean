/-
Degrees for which complex linear limits over a closed three-orbifold have the degree zero.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.NormalSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FormSigns

/-!
# Degrees for which complex linear limits have the degree zero

The critical connections of a closed three-orbifold have degrees with the parities of the linearised
equations over the cylinder.  They are unique up to a common constant, and for one of the two
choices complex linear limits have the degree zero.  With these degrees there are coherent
orientations which are given by signs in normal form of all limits.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.NormalSigns.Gives`: the degrees and the signs of all limits
  give degrees and orientations of the critical connections.
* `FurtherProofs.Orbifold.FloerSlice.HasNormalSigns`: they give those of data of instanton
  homology.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.exists_normalDegree`: **these degrees**.
* `FurtherProofs.Orbifold.SliceDatum.exists_normalSigns`: **orientations** for them.
-/

open scoped Manifold
open FurtherProofs.InstantonKnot (HasParity)

noncomputable section

namespace FurtherProofs.Orbifold

/-- The degrees and the signs `D` of all limits **give** the degrees `d` of the critical connections
and the orientations `o` of the linearised equations over the cylinder. -/
structure SliceDatum.NormalSigns.Gives {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : SliceDatum J} (D : N.NormalSigns)
    (d : N.CriticalClass → ZMod 2) (o : N.Signs) : Prop where
  degree_inl (B : {B // N.term.IsCritical B}) : D.degree (.inl B) = d ⟦B⟧
  isNormal : N.IsNormal D.unitForm o D.signs

/-- The degrees and the signs `D` of all limits give those of the data `N`. -/
abbrev FloerSlice.HasNormalSigns (N : FloerSlice) (D : N.datum.NormalSigns) : Prop :=
  D.Gives N.degree N.signs

namespace SliceDatum

/-- **Degrees of all limits** for which complex linear limits have the degree zero. -/
theorem exists_normalDegree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : SliceDatum J} (hr : N.term.IsRegular)
    (u : N.UnitForm) : ∃ d : N.CriticalClass → ZMod 2,
      N.cylinder.HasParity (N.family Unit) (fun x => d (x (.inl 0)) + d (x (.inr 0))) ∧
        ∃ e : Label u → ZMod 2, (∀ C, e (.inr C) = 0) ∧ (∀ B, e (.inl B) = d ⟦B⟧) ∧
          ∀ s t : Label u, HasParity (N.lines 1 s.term t.term) (e s + e t) := by
  obtain ⟨d, hd⟩ := exists_hasParity_cylinder hr
  obtain ⟨e, h1, h2, h3⟩ := exists_labelDegree hr u (hasParity_limitLines hr hd)
  obtain ⟨C⟩ := (inferInstance : Nonempty (ComplexTerm u))
  have h4 (a b : ZMod 2) : a + e (.inr C) + (b + e (.inr C)) = a + b := by
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  refine ⟨fun s => d s + e (.inr C), by simpa only [h4] using hd, fun s => e s + e (.inr C),
    fun C' => ?_, fun B => congrArg (· + _) (h1 B), fun s t => by simpa only [h4] using h3 s t⟩
  exact (congrArg (· + _) (h2 C' C)).trans (CharTwo.add_self_eq_zero _)

/-- **Coherent orientations** which are given by signs in normal form of all limits, with degrees
for which complex linear limits have the degree zero. -/
theorem exists_normalSigns {N : SliceDatum (𝓡 3)} (hr : N.term.IsRegular) (v : N.UnitForm) :
    ∃ (D : N.NormalSigns) (d : N.CriticalClass → ZMod 2) (o : N.Signs), D.unitForm = v ∧
      D.Gives d o ∧ N.IsCoherent d o ∧
      N.cylinder.HasParity (N.family Unit) fun x => d (x (.inl 0)) + d (x (.inr 0)) := by
  obtain ⟨d, hd, e, h0, h1, h2⟩ := exists_normalDegree hr v
  have h : (-1 : ℝ) * -1 = 1 := by norm_num
  obtain ⟨_, hσ⟩ := exists_isNormalLine hr v h
  obtain ⟨σ, o, -, h3, h4, h5⟩ :=
    exists_isCoherent hσ hr h2 (fun C C' => (h0 C).trans (h0 C').symm) h1
  exact ⟨⟨v, e, h0, σ, h3⟩, d, o, rfl, ⟨h1, h3.isNormal h4⟩, h5, hd⟩

end SliceDatum

end FurtherProofs.Orbifold
