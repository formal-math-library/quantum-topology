import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.PlusBound

/-!
# The low member, independently of the paths

At paths with any generic properties let some member `(t', γ)` with `d' ≤ d + r γ + 2 n` have a
property, as being onto on `HF^∞`, only finitely many `γ` having `r γ` above any number.  Then
finitely many members qualify, and one of them has the property at paths with any generic
properties.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_fixedMember`: one member for all
  paths. -/

open scoped Manifold ContDiff

open Set HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerAnalysis.FlavourLevels

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

variable {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'}

/-- **One member for all paths.** -/
theorem exists_fixedMember (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hY' : Manifold3.IsRationalHomologySphere (𝓡 3) Y') {D : AnalyticDiagram o}
    (hg : 0 < D.genus) {D' : AnalyticDiagram o'} (hg' : 0 < D'.genus)
    {d : ℚ} {d' : Manifold.VectorFieldClass (𝓡 3) Y' → ℚ} {n : ℕ} {Γ : Type*} {r : Γ → ℚ}
    (hr : ∀ c : ℚ, {γ | c ≤ r γ}.Finite)
    {Q : Manifold.VectorFieldClass (𝓡 3) Y' → Γ → D.StructurePath → D'.StructurePath → Prop}
    (h : ∀ (P : D.StructurePath → Prop) (P' : D'.StructurePath → Prop),
      D.HoldsForGenericPath P → D'.HoldsForGenericPath P' →
        ∃ J J' t' γ, P J ∧ P' J' ∧ d' t' ≤ d + r γ + 2 * n ∧ Q t' γ J J') :
    ∃ t' γ, d' t' ≤ d + r γ + 2 * n ∧
      ∀ (P : D.StructurePath → Prop) (P' : D'.StructurePath → Prop),
        D.HoldsForGenericPath P → D'.HoldsForGenericPath P' →
          ∃ J J', P J ∧ P' J' ∧ Q t' γ J J' := by
  classical
  have := finite_vectorFieldClass hY' D' hg'
  let S : Set (Manifold.VectorFieldClass (𝓡 3) Y' × Γ) := {p | d' p.1 ≤ d + r p.2 + 2 * n}
  have hS : S.Finite := by
    refine (Set.finite_univ.prod (Set.finite_iUnion fun t' : Manifold.VectorFieldClass (𝓡 3) Y' =>
      hr (d' t' - d - 2 * n))).subset fun p hp => ⟨mem_univ _, mem_iUnion.2 ⟨p.1, ?_⟩⟩
    show d' p.1 - d - 2 * n ≤ r p.2
    linarith [show d' p.1 ≤ d + r p.2 + 2 * n from hp]
  by_contra hcon
  push Not at hcon
  have hbad : ∀ p : hS.toFinset, ∃ (P : D.StructurePath → Prop) (P' : D'.StructurePath → Prop),
      D.HoldsForGenericPath P ∧ D'.HoldsForGenericPath P' ∧
        ∀ J J', P J → P' J' → ¬ Q p.1.1 p.1.2 J J' := fun ⟨p, hp⟩ =>
    hcon p.1 p.2 (hS.mem_toFinset.1 hp)
  choose P P' hP hP' hbad using hbad
  obtain ⟨J, J', t', γ, hJ, hJ', hle, hQ⟩ := h _ _
    (holdsForGenericPath_finset D
      (SpinClass.holdsForGenericPath_levelDifferential_sq_spinGenerators D hg (isAdmissible hY D))
      hP Finset.univ)
    (holdsForGenericPath_finset D'
      (SpinClass.holdsForGenericPath_levelDifferential_sq_spinGenerators D' hg'
        (isAdmissible hY' D')) hP' Finset.univ)
  exact hbad ⟨(t', γ), hS.mem_toFinset.2 hle⟩ J J' (hJ.2 _ (Finset.mem_univ _))
    (hJ'.2 _ (Finset.mem_univ _)) hQ

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
