/-
Ampleness of the prequantum line bundle where all flat connections are irreducible.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Quantum
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Separation
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology

/-!
# Ampleness of the prequantum line bundle

Where every representation is irreducible, as for coprime rank and degree, the moduli space is a
closed complex manifold for every point of Teichmüller space, and the sections over it are those of
the positive line bundle. So the line bundle is ample, and has sections with peaks, when the large
powers of that bundle have peak sections and sections with all one-jets.

## Main results

* `FurtherTheory.Faithful.IsPrequantumLine.mem_globalSections_iff`
* `FurtherTheory.Faithful.isAmple_of_hasPeakSections`
* `FurtherTheory.Faithful.IsPrequantumLine.exists_peak`
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}

section Line

variable {L : letI := Q.charted
    PositiveLine (moduliDim g n) m (irreducibleModuli g n d) (IrrTotal Q)}
  (hL : IsPrequantumLine Q h hh L) (hirr : irreducibleModuli g n d = Set.univ)

include hL hirr

/-- The sections over the whole moduli space. -/
theorem IsPrequantumLine.mem_globalSections_iff {k : ℕ+} {F : Q.Total → ℂ} :
    F ∈ Q.globalSections k h hh ↔
      (letI := Q.charted; (fun p : IrrTotal Q => F p.1) ∈ L.holomorphicSections k) := by
  rw [← hL.mem_verlindeFibre_iff hirr]
  exact ⟨fun hF => hF.2, fun hF => ⟨(hF.1.1.continuous.comp
    (continuous_id.subtype_mk fun p => hirr ▸ trivial) :), hF⟩⟩

/-- A section of the positive line bundle is one over the whole moduli space. -/
theorem IsPrequantumLine.exists_mem_globalSections {k : ℕ+} {s : IrrTotal Q → ℂ}
    (hs : letI := Q.charted; s ∈ L.holomorphicSections k) :
    ∃ F ∈ Q.globalSections k h hh, ∀ p : IrrTotal Q, F p.1 = s p :=
  ⟨fun x => s ⟨x, hirr ▸ trivial⟩, (hL.mem_globalSections_iff hirr).2 hs, fun _ => rfl⟩

/-- **Peaks** of the sections over the moduli space. -/
theorem IsPrequantumLine.exists_peak (hp : letI := Q.charted; L.HasPeakSections)
    (U : Set (SpecialUnitaryModuli g n d)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ k, ∃ F ∈ Q.globalSections k h hh, ∃ (x : Q.Total) (r : ℝ), 0 ≤ r ∧ r < ‖F x‖ ∧
      ∀ y, Q.proj y ∉ U → ‖F y‖ ≤ r := by
  let := Q.charted
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨x, rfl⟩ := Q.isQuotientMap_proj.surjective x₀
  have hx : Q.proj x ∈ irreducibleModuli g n d := hirr ▸ trivial
  obtain ⟨k, ⟨s, hs, hsp⟩, hk⟩ := ((hp ⟨_, hx⟩ (Subtype.val ⁻¹' U)
    ((hU.preimage continuous_subtype_val).mem_nhds hx₀) (1 / 2) (by norm_num)).and
      (Filter.eventually_gt_atTop 0)).exists
  have hproj : L.proj = Q.projIrr := PositiveLine.IsLineOf.proj_eq hL
  obtain ⟨F, hF, hFs⟩ := hL.exists_mem_globalSections hirr (k := ⟨k, hk⟩) hs
  refine ⟨⟨k, hk⟩, F, hF, x, 1 / 2, by norm_num, ?_, fun y hy => ?_⟩
  · rw [hFs ⟨x, hx⟩, (hsp ⟨x, hx⟩).1 (by rw [hproj]; rfl)]
    norm_num
  · rw [hFs ⟨y, hirr ▸ trivial⟩]
    exact (hsp _).2 (by rw [hproj]; exact hy)

end Line

/-- **Ampleness** where all flat connections are irreducible. -/
theorem isAmple_of_hasPeakSections (hirr : irreducibleModuli g n d = Set.univ)
    (H : ∀ h hh, letI := Q.charted
      ∃ L : PositiveLine (moduliDim g n) m (irreducibleModuli g n d) (IrrTotal Q),
        IsPrequantumLine Q h hh L ∧ L.HasPeakSections ∧ L.HasOneJets) :
    Q.IsAmple := fun h hh => by
  let := Q.charted
  obtain ⟨L, hL, hp, hj⟩ := H h hh
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  have := t2Space_moduli (g := g) (n := n) (d := d)
  have hall : {p : Q.Total | Q.proj p ∈ irreducibleModuli g n d} = Set.univ :=
    Set.eq_univ_of_forall fun p => hirr ▸ trivial
  have : CompactSpace (IrrTotal Q) :=
    isCompact_iff_compactSpace.1 (hall ▸ isCompact_univ : IsCompact {p : Q.Total | _})
  have hproj : L.proj = Q.projIrr := PositiveLine.IsLineOf.proj_eq hL
  filter_upwards [PositiveLine.eventuallyEmbeds (hproj ▸
    (Q.isQuotientMap_proj.continuous.comp continuous_subtype_val).subtype_mk _)
      (fun k s hs => (hL.mem_smoothSections_iff.1 hs.1).1.continuous) hp hj] with k hk
  refine ⟨fun x => ?_, fun x y hxy => ?_⟩
  · obtain ⟨s, hs, hsx⟩ := hk.1 ⟨x, hirr ▸ trivial⟩
    obtain ⟨F, hF, hFs⟩ := hL.exists_mem_globalSections hirr hs
    exact ⟨F, hF, (hFs ⟨x, _⟩).symm ▸ hsx⟩
  · obtain ⟨s, hs, hsx, hsy⟩ := hk.2 ⟨x, hirr ▸ trivial⟩ ⟨y, hirr ▸ trivial⟩ (by
      rw [hproj]
      exact fun e => hxy (congrArg Subtype.val e))
    obtain ⟨F, hF, hFs⟩ := hL.exists_mem_globalSections hirr hs
    exact ⟨F, hF, (hFs ⟨x, _⟩).trans hsx, (hFs ⟨y, _⟩).symm ▸ hsy⟩

end FurtherTheory.Faithful
