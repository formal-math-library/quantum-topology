import Canon.Lemmas.FloerTheory.AbsoluteGrading.Proofs.OfDegree.Transport
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FlatTranslates
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.PlusNontrivial
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.Realisation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.RealisedPlus

/-!
# The plus homology of the manifold of a frame

When all circles of a frame are wound many times its diagrams present the manifold of the frame.
If they are admissible, have generators of every torsion structure and two twisted classes on each
torsion part, the plus homology of every torsion structure is not zero on any admitted diagram.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.holdsForGenericPath_ne_zero_of_realised`:
  on a realised winding.
*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.holdsForGenericPath_ne_zero_of_twistedLines`:
  on every diagram. -/

open scoped Manifold ContDiff Topology Real

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis

open FloerTheory.AbsoluteGrading FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
  FloerTheory.GradingAgreement FurtherProofs.DInvariant.FloerTheory.GradingAgreement

open FloerAnalysis.AnalyticBridge (pointed)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}

omit [ConnectedSpace Y] in
/-- **A realised pointed diagram with two twisted classes on its torsion parts** gives non-zero
plus homology to each torsion structure with generators. -/
theorem holdsForGenericPath_ne_zero_of_realised {P : PointedDiagram} (hk : P.k = 1)
    (hP : P.IsAdmissible) {E : AnalyticDiagram o} (hE : IsRealisedBy P.lower P.upper (P.w ⟨0, by
      omega⟩) 1 E) (hd : 0 < E.genus + 1 - 1) (hs : HasTorsionChernClass o s)
    (hgen : (E.spinGenerators s).Nonempty) {m : ℕ} {q : Fin (m + m) → P.Surface}
    (hq : ∀ i, q i ∈ offCurves (range ∘ P.lower) (range ∘ P.upper))
    (A : AnalyticData P)
    (h : HoldsNearComplexStructure A fun J => ∀ x, IsTorsionAt P x → ∀ [Fintype (part P x)],
      HasTwoClasses (twistedMatrix (S := P.Surface) P.lower P.upper q J (turnUnits m) (part P x))) :
    E.IsAdmissibleFor .plus s ∧ E.HoldsForGenericPath fun J : E.StructurePath =>
      ∃ g : E.homology J .plus (E.spinGenerators s), g ≠ 0 := by
  obtain ⟨hg, e₀, he, hl, hu, hz⟩ := hE
  let e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (pointed E hd).Surface := e₀
  have hwP : range P.w = {P.w ⟨0, by omega⟩} := by
    have : Subsingleton (Fin P.k) := by rw [hk]; infer_instance
    exact Set.eq_singleton_iff_unique_mem.2
      ⟨⟨_, rfl⟩, fun p ⟨i, hi⟩ => hi ▸ congrArg P.w (Subsingleton.elim _ _)⟩
  have he' : P.IsPointedDiffeomorphism (pointed E hd) e := by
    refine ⟨fun p _ => by simpa using he p, hl.trans ?_, hu.trans ?_, ?_⟩
    · rfl
    · rfl
    · rw [hwP, image_singleton, hz]
      exact range_const.symm
  obtain ⟨y, hy⟩ := hgen
  obtain ⟨g, hg'⟩ := exists_equiv_of_isImageSet (S := (univ : Set P.Generator))
    (S' := (univ : Set (pointed E hd).Generator)) he' fun _ _ _ _ _ _ => iff_of_true trivial trivial
  obtain ⟨hdd, p, hp, hgp⟩ := hg' (g.symm ⟨y, trivial⟩)
  rw [g.apply_symm_apply] at hgp
  set x := (g.symm ⟨y, trivial⟩).1
  have hx : IsTorsionAt P x := isTorsionAt_of_isPointedDiffeomorphism he' hdd hp hgp
    (isTorsionAt_of_mem_spinGenerators hs E hd hy)
  have hPE : (pointed E hd).IsAdmissible := by
    obtain ⟨σ, -, hl', hu', hw'⟩ := Beltrami.Deformation.exists_biholomorph_diagramAt_one e he'
      (show (Beltrami.Deformation.ofDiffeomorph e he'.1).weight 1 = 1 from
        Real.smoothTransition.one)
    exact Transport.isAdmissible_map hl' hu' hw'
      ((Beltrami.Deformation.ofDiffeomorph e he'.1).isAdmissible_diagramAt hP 1)
  refine ⟨isAdmissibleFor_plus hPE s, holdsForGenericPath_ne_zero_of_part hk hP e he' hp hgp hy A
    ⟨0, by omega⟩ fun Q hQ => exists_nontrivial_plus A hk hP hx ⟨0, by omega⟩ hq
        (fun R hR O hO => ?_)
      hQ⟩
  obtain ⟨J, hJO, hJ, hJR, hJ2⟩ := h R hR O hO
  exact ⟨J, hJO, hJ, hJR, fun {_} => hJ2 x hx⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ}

/-- **Two twisted classes with all circles wound** make the plus homology of every torsion
structure of the manifold of the frame non-zero on every admitted diagram. -/
theorem holdsForGenericPath_ne_zero_of_twistedLines {δ : PointedDegree} (hδ : IsMoveDegree δ)
    (F : WindFrame X d k) (hd : 0 < d) (hlines : F.HasTwistedLines hd le_rfl)
    {b : Fin d → Circle → X} {q : X} {E₀ : AnalyticDiagram o}
    (hb : ∀ j, range (F.core j) = range (b j)) (hE₀ : IsRealisedBy F.lower b q 1 E₀)
    (hadm : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ ε : ℝ, 0 < ε ∧ ∀ h, IsFlatTranslate ε h →
      ∀ hw : F.IsWinding (-(N : ℤ)) h, (hw.isSmallTranslate.diagram hd (firstIndices k k)
        (hw.isPreconnected _) F.z (hw.z_notMem _)).IsAdmissible)
    (hgen : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ ε : ℝ, 0 < ε ∧ ∀ h, IsFlatTranslate ε h →
      F.IsWinding (-(N : ℤ)) h → ∀ E : AnalyticDiagram o,
        IsRealisedBy F.lower (F.family (firstIndices k k) (-(N : ℤ)) h) F.z 1 E →
          (E.spinGenerators s).Nonempty)
    (hs : HasTorsionChernClass o s) (D : AnalyticDiagram o) (hD0 : 0 < D.genus)
    (hD : D.IsAdmissibleFor .plus s) :
    D.HoldsForGenericPath fun J : D.StructurePath =>
      ∃ g : D.homology J .plus (D.spinGenerators s), g ≠ 0 := by
  obtain ⟨N₁, h₁⟩ := hlines
  obtain ⟨N₂, h₂⟩ := hadm
  obtain ⟨N₃, h₃⟩ := hgen
  obtain ⟨N, hN⟩ : ∃ N, N = N₁ + N₂ + N₃ + 1 := ⟨_, rfl⟩
  obtain ⟨δ₀, hδ₀, hwind⟩ := F.exists_isWinding (-(N : ℤ))
  obtain ⟨δ₁, hδ₁, h₁⟩ := h₁ N (by omega)
  obtain ⟨δ₂, hδ₂, h₂⟩ := h₂ N (by omega)
  obtain ⟨δ₃, hδ₃, h₃⟩ := h₃ N (by omega)
  have hflat : ∀ {r : ℝ}, 0 < r → IsFlatTranslate r (0 : Fin d → ℝ → ℝ) := fun hr j =>
    ⟨contDiff_const, fun _ => rfl, fun t => ⟨by simpa using hr.le, by simp [hr.le]⟩⟩
  have hw := hwind 0 (hflat hδ₀)
  have hh := hw.isSmallTranslate
  obtain ⟨E, hE⟩ : ∃ E : AnalyticDiagram o,
      IsRealisedBy F.lower (F.family (firstIndices k k) (-(N : ℤ)) 0) F.z 1 E := by
    rw [firstIndices_self]
    exact F.exists_isRealisedBy_family_univ hd hb hE₀ hh.contDiff hh.periodic hh.abs_lt
      (hh.crosses_lower_family _) (hw.z_notMem _)
  obtain ⟨A⟩ := Diag.nonempty_analyticData
    (hh.diagram hd (firstIndices k k) (hw.isPreconnected _) F.z (hw.z_notMem _))
  have hEg : 0 < E.genus + 1 - 1 := by
    have := hE.1
    omega
  obtain ⟨hadmE, hne⟩ := holdsForGenericPath_ne_zero_of_realised
    (P := hh.diagram hd (firstIndices k k) (hw.isPreconnected _) F.z (hw.z_notMem _))
    rfl (h₂ 0 (hflat hδ₂) hw) hE hEg hs (h₃ 0 (hflat hδ₃) hw E hE)
    (q := F.twistPoints le_rfl) (hw.twistPoints_notMem F (by omega) _ le_rfl) A
    (h₁ 0 (hflat hδ₁) hh (hw.isPreconnected _) (hw.z_notMem _) A)
  exact holdsForGenericPath_exists_ne_zero hδ hs D E (by omega) hEg hD hadmE hne

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
