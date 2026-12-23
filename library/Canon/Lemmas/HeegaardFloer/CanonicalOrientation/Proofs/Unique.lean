/-
Lemmas only: the integral plus homology is unique.
-/
import Canon.HeegaardFloer.Invariance.Proofs
import Canon.Lemmas.FloerTheory.CorrectionTermTests.Transfer
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.Proofs.GenusZero
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.Proofs.Recognition

/-!
# The integral plus homology does not depend on the diagram

The theorem of invariance matches the systems of orientations of two diagrams with isomorphic
homologies, one flavour at a time.  The homology tells the canonical systems from the others, so
they match each other, and any two modules that are `HF⁺` of a `Spin^c` structure are isomorphic.

## Main results

* `HeegaardFloer.nonempty_linearEquiv_of_isPlusHomology`: this uniqueness.
-/

open scoped Manifold ContDiff Polynomial
open FloerAnalysis

noncomputable section

namespace HeegaardFloer

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- Isomorphic modules have isomorphic submodules of torsion for the powers of the variable. -/
theorem nonempty_torsion_equiv {V W : Type*} [AddCommGroup V] [Module ℤ[X] V] [AddCommGroup W]
    [Module ℤ[X] W] (e : V ≃ₗ[ℤ[X]] W) :
    Nonempty (Submodule.torsion' ℤ[X] V (Submonoid.powers (Polynomial.X : ℤ[X])) ≃ₗ[ℤ[X]]
      Submodule.torsion' ℤ[X] W (Submonoid.powers (Polynomial.X : ℤ[X]))) := by
  refine ⟨e.submoduleMap _ ≪≫ₗ LinearEquiv.ofEq _ _ ?_⟩
  ext w
  simp only [Submodule.mem_map, Submodule.mem_torsion'_iff]
  constructor
  · rintro ⟨v, ⟨a, ha⟩, rfl⟩
    exact ⟨a, by rw [LinearEquiv.coe_coe, Submonoid.smul_def, ← map_smul,
      ← Submonoid.smul_def, ha, map_zero]⟩
  · rintro ⟨a, ha⟩
    refine ⟨e.symm w, ⟨a, ?_⟩, e.apply_symm_apply w⟩
    rw [Submonoid.smul_def, ← map_smul, ← Submonoid.smul_def, ha, map_zero]

variable [ConnectedSpace M]

/-- The systems of orientations of two diagrams match in each flavour. -/
theorem exists_match {D D' : AnalyticDiagram o} (hg : 0 < D.genus) (hg' : 0 < D'.genus)
    {s : Manifold.VectorFieldClass (𝓡 3) M} {f : Flavour} (hf : D.IsAdmissibleFor f s)
    (hf' : D'.IsAdmissibleFor f s) :
    ∃ (m : D.Orientations → D'.Orientations) (P : D.StructurePath → Prop)
      (P' : D'.StructurePath → Prop), D.HoldsForGenericPath P ∧ D'.HoldsForGenericPath P' ∧
        ∀ J J', P J → P' J' → ∀ or,
          Nonempty (D.integralHomology or J f (D.spinGenerators s) ≃ₗ[ℤ[X]]
            D'.integralHomology (m or) J' f (D'.spinGenerators s)) := by
  have hstep (A B : AnalyticDiagram o)
      (h : IsStageStep { carrier := M, orientation := o.toOther } f s A B) :
      HaveMatchedHomologies A B f s := FloerTheory.haveMatchedHomologies_of_step h
  obtain ⟨-, -, ⟨m, -, P, P', hP, hP', h⟩, -⟩ := exists_linearEquiv_homology_independentPaths
    hstep (Diffeomorph.refl (𝓡 3) M ∞)
    (Manifold.Orientation.preserves_diffeomorph_refl o)
    (FloerTheory.CorrectionTermTests.isCarriedBy_self s) hg hg' hf hf'
  exact ⟨m, P, P', hP, hP', fun J J' hJ hJ' => (h J J' hJ hJ').2⟩

/-- The canonical systems of two diagrams of positive genus give isomorphic modules. -/
theorem nonempty_linearEquiv_of_isCanonicalOrientation {D D' : AnalyticDiagram o}
    {or : D.Orientations} {or' : D'.Orientations} (hg : 0 < D.genus) (hg' : 0 < D'.genus)
    {s : Manifold.VectorFieldClass (𝓡 3) M} (hc : D.IsCanonicalOrientation or s)
    (hc' : D'.IsCanonicalOrientation or' s) {V V' : ModuleCat.{0} ℤ[X]}
    (h : D.HoldsForGenericPath fun J =>
      Nonempty (D.integralHomology or J .plus (D.spinGenerators s) ≃ₗ[ℤ[X]] V))
    (h' : D'.HoldsForGenericPath fun J =>
      Nonempty (D'.integralHomology or' J .plus (D'.spinGenerators s) ≃ₗ[ℤ[X]] V'))
    (h0 : HasNoTowers V → HasNoTowers V') : Nonempty (V ≃ₗ[ℤ[X]] V') := by
  have hminus {E : AnalyticDiagram o} (hE : E.IsAdmissibleFor .infinity s) :
      E.IsAdmissibleFor .minus s :=
    ⟨fun _ => hE.1 trivial, fun hm => absurd (show (-1 : ℤ) < 0 by norm_num) hm⟩
  obtain ⟨m, P, P', hP, hP', hm⟩ := exists_match hg hg'
    (FloerTheory.CorrectionTermTests.isAdmissibleFor_plus_of_infinity hc.1)
    (FloerTheory.CorrectionTermTests.isAdmissibleFor_plus_of_infinity hc'.1)
  obtain ⟨m₁, P₁, P₁', hP₁, hP₁', hm₁⟩ := exists_match hg hg' (hminus hc.1) (hminus hc'.1)
  obtain ⟨J, ⟨⟨hJ, hJ₁⟩, hr⟩, ⟨a⟩⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and (AnalyticDiagram.holdsForGenericPath_and
      (AnalyticDiagram.holdsForGenericPath_and hP hP₁) (hc.recognises hg)) h)
  obtain ⟨J', ⟨⟨hJ', hJ₁'⟩, hr'⟩, ⟨a'⟩⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and (AnalyticDiagram.holdsForGenericPath_and
      (AnalyticDiagram.holdsForGenericPath_and hP' hP₁') (hc'.recognises hg')) h')
  by_cases hV : HasNoTowers V
  · -- no towers: `HF⁻` tells the canonical system, and `HF⁺` is its torsion
    have hV' := h0 hV
    obtain ⟨b⟩ := hm₁ J J' hJ₁ hJ₁' or
    have h2 : D'.AreEquivalent or' (m₁ or) (D'.spinGenerators s) := by
      by_contra hne
      exact hr.minus ((hr'.minus_of_ne _ hne).congr b.symm)
    obtain ⟨c⟩ := Orientation.nonempty_integralHomology_equiv D' hg' h2 J' .minus
    obtain ⟨t⟩ := ((hr.plus.resolve_left fun h => h.1 (hV.congr a.symm)) or).2
    obtain ⟨t'⟩ := ((hr'.plus.resolve_left fun h => h.1 (hV'.congr a'.symm)) or').2
    obtain ⟨u⟩ := nonempty_torsion_equiv (b.trans c.symm)
    exact ⟨a.symm.trans (t.trans (u.trans (t'.symm.trans a')))⟩
  · -- towers: the matched system has them too, so it is the canonical one
    obtain ⟨b⟩ := hm J J' hJ hJ' or
    have h1 : ¬ HasNoTowers (D'.integralHomology (m or) J' .plus (D'.spinGenerators s)) :=
      fun h => hV (h.congr (b.symm.trans a))
    have h2 : D'.AreEquivalent or' (m or) (D'.spinGenerators s) := by
      by_contra hne
      exact h1 (hr'.plus.elim (fun h => h.2 _ hne) fun h => (h _).1)
    obtain ⟨c⟩ := Orientation.nonempty_integralHomology_equiv D' hg' h2 J' .plus
    exact ⟨a.symm.trans (b.trans (c.symm.trans a'))⟩

/-- The integral plus homology of a `Spin^c` structure is unique. -/
theorem nonempty_linearEquiv_of_isPlusHomology
    {s : Manifold.VectorFieldClass (𝓡 3) M} {V V' : ModuleCat.{0} ℤ[X]} (hV : IsPlusHomology o s V)
    (hV' : IsPlusHomology o s V') : Nonempty (V ≃ₗ[ℤ[X]] V') := by
  obtain ⟨D, or, hg, hc, h⟩ := hV.exists_genus_pos
  obtain ⟨D', or', hg', hc', h'⟩ := hV'.exists_genus_pos
  by_cases h0 : HasNoTowers V → HasNoTowers V'
  · exact nonempty_linearEquiv_of_isCanonicalOrientation hg hg' hc hc' h h' h0
  · exact (nonempty_linearEquiv_of_isCanonicalOrientation hg' hg hc' hc h' h
      fun h1 => absurd (fun _ => h1) h0).map LinearEquiv.symm

end HeegaardFloer

end
