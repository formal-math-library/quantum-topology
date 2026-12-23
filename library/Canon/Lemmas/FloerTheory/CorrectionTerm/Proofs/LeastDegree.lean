/-
The correction term as the least degree of an element of infinite order.
-/
import Canon.HeegaardFloer.CorrectionTerm.Proofs
import Canon.Lemmas.FloerTheory.CorrectionTermTests.Choice
import Canon.Lemmas.FloerAnalysis.Flavours.GenericPair
import Canon.Lemmas.HeegaardFloer.Proofs.RationalGrading

/-!
# The correction term is the least degree of an element of infinite order

Every `Spin^c` structure of a rational homology sphere has exactly one correction term.  One
absolute grading, one diagram of positive genus and one system of orientations are enough to find
it: it is the least degree of an element of infinite order of `HF⁺` that comes from `HF^∞`.

## Main results

* `FloerTheory.CorrectionTerm.existsUnique_isCorrectionTerm`: exactly one correction term.
* `FloerTheory.CorrectionTerm.isCorrectionTerm_iff_isLeast`: the least degree.
-/

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis FloerTheory.CorrectionTermTests

noncomputable section

namespace FloerTheory.CorrectionTerm

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **The correction term is well defined**: every `Spin^c` structure of a rational homology sphere
has exactly one. -/
theorem existsUnique_isCorrectionTerm (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) : ∃! d, IsCorrectionTerm o t d := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  obtain ⟨-, d, hd, -⟩ := (correctionTerm_wellDefined_proved Y o hY).2.2.2.1 t
  exact ⟨d, (hd d).2 rfl, fun d' h => (hd d').1 h⟩

theorem isOfFinAddOrder_iff_C {N : Type*} [AddCommGroup N] [Module (Polynomial ℤ) N] (g : N) :
    ¬IsOfFinAddOrder g ↔ ∀ r : ℤ, r ≠ 0 → Polynomial.C r • g ≠ 0 := by
  rw [isOfFinAddOrder_iff_zsmul_eq_zero]
  push Not
  refine forall_congr' fun r => imp_congr_right fun _ => ?_
  rw [← Int.cast_smul_eq_zsmul (Polynomial ℤ)]
  simp

/-- The bottom of the tower of `HF⁺` is the least degree of an element of infinite order in the
image of `HF^∞`, in all lifts of the rational degrees at once. -/
theorem isLeast_of_isTowerBottomIn {deg : DegreeFamily} {D : AnalyticDiagram o}
    {or : D.Orientations} {J : D.StructurePath} {t : Manifold.VectorFieldClass (𝓡 3) Y} {d : ℚ}
    (h : IsTowerBottomIn deg or J t d) :
    IsLeast {q : ℚ | ∃ g ∈ infinityImage or J (D.spinGenerators t), ¬ IsOfFinAddOrder g ∧
      ∃ M a k, IsLiftedGrading deg D t M.1 a ∧ g ∈ plusPiece or J (D.spinGenerators t) M k ∧
        q = k + a} d := by
  obtain ⟨M, a, hM, hd⟩ := h
  have : Nonempty (D.spinGenerators t) := nonempty_of_levelTowerBottom hd
  constructor
  · obtain ⟨k, g, hg, hi, hr, hk⟩ := hd.1
    exact ⟨g, hi, (isOfFinAddOrder_iff_C g).2 hr, M, a, k, hM, hg, hk⟩
  · rintro q ⟨g, hi, hr, M', a', k, hM', hg, hk⟩
    exact ((levelTowerBottom_iff_of_lifts (c := integralCoefficients or J (D.spinGenerators t))
      (M := fun x => M.1 x) (M' := fun x => M'.1 x) (a := a) (a' := a')
      (fun x => by rw [← hM.2 x x.2, ← hM'.2 x x.2]) d).1 hd).2
        ⟨k, g, hg, hi, (isOfFinAddOrder_iff_C g).1 hr, hk⟩

/-- **The correction term is the least degree of an element of infinite order** of `HF⁺` over the
integers that comes from `HF^∞`.  One absolute grading, diagram of positive genus and system of
orientations are enough to find it, at generic paths. -/
theorem isCorrectionTerm_iff_isLeast (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
    (D : AnalyticDiagram o) (hg : 0 < D.genus) (or : D.Orientations) {d : ℚ} :
    IsCorrectionTerm o t d ↔ D.HoldsForGenericPath fun J =>
      IsLeast {q : ℚ | ∃ g ∈ infinityImage or J (D.spinGenerators t), ¬ IsOfFinAddOrder g ∧
        ∃ M a k, IsLiftedGrading deg D t M.1 a ∧ g ∈ plusPiece or J (D.spinGenerators t) M k ∧
          q = k + a} d := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  obtain ⟨-, d₀, hd₀, h⟩ := (correctionTerm_wellDefined_proved Y o hY).2.2.2.1 t
  have key := AnalyticDiagram.holdsForGenericPath_mono
    ((h deg hdeg D hg fun f => RationalGrading.isAdmissibleFor hY D f t).2 or)
    fun J ⟨_, M, hM, a, _, _, _, _, _, hb⟩ => isLeast_of_isTowerBottomIn (hb.2.2 deg hdeg)
  rw [hd₀]
  refine ⟨fun e => e ▸ key, fun h' => ?_⟩
  obtain ⟨J, hJ, hJ'⟩ := FlavourLevels.exists_path_and D h' key
  exact hJ.unique hJ'

end FloerTheory.CorrectionTerm
