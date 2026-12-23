/-
The related families of a triangle step and its sets of generators.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Systems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Proofs.StepAdmissible
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.Proofs.SpinTriangles
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.SideSetting
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.HeegaardFloer.Invariance.SpinGeneratorsClosed

/-!
# The triple diagrams of triangle steps

The two families of a triangle step that are related by isotopies and handleslides, and the
generators of one `Spin^c` structure of their pairs with the third family, satisfy all conditions
under which triangles with a top generator in a corner give homotopy equivalences.

## Main definitions

* `FurtherProofs.FloerNaturality.upperSets`, `FurtherProofs.FloerNaturality.lowerSets`: the sets
  of generators.

## Main results

* `FurtherProofs.FloerNaturality.isHalfSetting_upper`,
  `FurtherProofs.FloerNaturality.isHalfSetting_lower`: the conditions.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality FloerTheory.TriangleEdges
open FloerAnalysis.MOV (isSmoothCircleIsotopy_symm isSmoothHandleslide_symm)
open scoped Manifold

noncomputable section

namespace FurtherProofs.FloerNaturality

section Symmetric

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {z : S}
  {γ γ' : Fin d → Circle → S}

/-- Families related to circles that may stand still are related to them backwards. -/
theorem areEquivalentFamilies_symm (hγ : IsSmoothCircleIsotopy {z} γ γ)
    (h : AreEquivalentFamilies z γ γ') : AreEquivalentFamilies z γ' γ := by
  have hself : ∀ {b c : Fin d → Circle → S}, IsSmoothCircleIsotopy {z} b c →
      IsSmoothCircleIsotopy {z} c c := fun ⟨F, hF, _, h1, ht⟩ =>
    ⟨fun i p => F i (1, p.2), fun i => (hF i).comp (contMDiff_const.prodMk contMDiff_snd), h1, h1,
      fun _ _ => ht 1 (right_mem_Icc.2 zero_le_one)⟩
  suffices IsSmoothCircleIsotopy {z} γ' γ' ∧ AreEquivalentFamilies z γ' γ from this.2
  induction h with
  | refl => exact ⟨hγ, .refl⟩
  | tail _ hbc ih =>
    rcases hbc with h | ⟨δ, hs, h⟩
    · exact ⟨hself h, .head (.inl (isSmoothCircleIsotopy_symm h)) ih.2⟩
    · exact ⟨hself h, .head (.inl (isSmoothCircleIsotopy_symm h))
        (.head (.inr ⟨_, isSmoothHandleslide_symm hs, ih.1⟩) ih.2)⟩

end Symmetric

section Pair

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {a b : Fin N}
  (h : AreEquivalentFamilies (D.w m) (D.curve a) (D.curve b))
include h

/-- For the families of a multi-diagram the relation is symmetric. -/
theorem areEquivalentFamilies_curve_symm : AreEquivalentFamilies (D.w m) (D.curve b) (D.curve a) :=
  areEquivalentFamilies_symm ⟨fun i p => D.curve a i p.2,
    fun i => (D.curve_isSmoothEmbedding a i).contMDiff.comp contMDiff_snd, rfl, rfl,
    fun _ _ => ⟨fun i => ⟨D.curve_isSmoothEmbedding a i,
      disjoint_singleton_right.2 (D.w_notMem_circle' m a i)⟩, D.curve_disjoint a⟩⟩ h

/-- Two related families that form an admissible diagram. -/
theorem isSide_pair (hab : a ≠ b) (hadm : (D.pair a b hab).IsAdmissible) : IsSide D m {a, b} where
  joined := by
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [.refl, h, areEquivalentFamilies_curve_symm h, .refl]
  eq_zero P hP hpos := by
    have hP := isPeriodicDomain_of_blockDomains hP
    intro p hp
    refine hadm P hP (fun q hq => ?_) p ⟨mem_univ _, fun h' => hp ?_⟩
    · exact forall_of_isPeriodicDomain hP (R := (0 ≤ ·)) hpos hq.2
    · exact h'.elim (fun e => mem_iUnion.2 ⟨a, e⟩) fun e => mem_iUnion.2 ⟨b, e⟩

end Pair

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}
  (hd : 0 < D.genus + 1 - 1)

/-- The generators of the structure on the pairs of the lower circles with the two other families of
a change of the upper circles. -/
def upperSets (σ : UpperTriangleStep f s D J D' J') :
    ∀ b : Fin 3, Set ((triple σ.toTripleData hd).Generator 0 b)
  | 0 => ∅
  | 1 => D.spinGenerators s
  | 2 => (upperOutput hd σ).spinGenerators s

/-- The generators of the structure on the pairs of the upper circles with the two other families of
a change of the lower circles. -/
def lowerSets (σ : LowerTriangleStep f s D J D' J') :
    ∀ b : Fin 3, Set ((triple σ.toTripleData hd).Generator 1 b)
  | 0 => swapSet (D := triple σ.toTripleData hd) (a := 0) (b := 1) (D.spinGenerators s)
  | 1 => ∅
  | 2 => swapSet (D := triple σ.toTripleData hd) (a := 2) (b := 1)
      ((lowerOutput hd σ).spinGenerators s)

/-- **The conditions for a change of the upper circles.** -/
theorem isHalfSetting_upper (σ : UpperTriangleStep f s D J D' J') :
    IsHalfSetting (triple σ.toTripleData hd) 0 f 0 {1, 2} (upperSets hd σ) where
  one := rfl
  ne := by decide
  side := isSide_pair σ.isEquivalent (by decide) (isAdmissible_upper hd σ)
  closed := by
    rintro _ (rfl | rfl) _
    exacts [isClassClosed_spinGenerators' hd s,
      isClassClosed_spinGenerators' (D := upperOutput hd σ) hd s]
  guard := by
    rintro _ (rfl | rfl)
    exacts [hasBlockGuard_upper σ (.inl ⟨0, rfl⟩), hasBlockGuard_upperOutput σ (.inl ⟨0, rfl⟩)]
  strong hf := by
    rintro _ (rfl | rfl)
    exacts [hasBlockGuard_upper σ (.inr hf), hasBlockGuard_upperOutput σ (.inr hf)]

/-- **The conditions for a change of the lower circles.** -/
theorem isHalfSetting_lower (σ : LowerTriangleStep f s D J D' J') :
    IsHalfSetting (triple σ.toTripleData hd) 0 f 1 {2, 0} (lowerSets hd σ) where
  one := rfl
  ne := by decide
  side := isSide_pair (areEquivalentFamilies_curve_symm (D := triple σ.toTripleData hd) (m := 0)
    (a := 0) (b := 2) σ.isEquivalent) (by decide) (isAdmissible_lower hd σ)
  closed := by
    rintro _ (rfl | rfl) _
    exacts [isClassClosed_swap (by decide)
        (isClassClosed_spinGenerators' (D := lowerOutput hd σ) hd s),
      isClassClosed_swap (by decide) (isClassClosed_spinGenerators' hd s)]
  guard := by
    rintro _ (rfl | rfl)
    exacts [hasDomainGuard_swap (by decide) (hasBlockGuard_lowerOutput σ (.inl ⟨0, rfl⟩)),
      hasDomainGuard_swap (by decide) (hasBlockGuard_lower σ (.inl ⟨0, rfl⟩))]
  strong hf := by
    rintro _ (rfl | rfl)
    exacts [hasDomainGuard_swap (by decide) (hasBlockGuard_lowerOutput σ (.inr hf)),
      hasDomainGuard_swap (by decide) (hasBlockGuard_lower σ (.inr hf))]

end FurtherProofs.FloerNaturality
