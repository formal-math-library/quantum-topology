import Canon.Lemmas.FloerTheory.TorsionNonvanishing.TwistedLines
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PathIndependence
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityLarge.Proofs.MiddleClass
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.Transfer
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.TwistedDiagram

/-!
# From two twisted classes to plus homology

A complex over iterated power series with two classes is not exact at units one, where it is the
folded complex of the part.  So the plus homology of the part, on which the index of `U` is the
dimension of the folded homology, is not zero.  It does not depend on the regular path.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.nontrivial_plus_of_hasTwoClasses`: at
  one regular path.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_nontrivial_plus`: in every
  generic set. -/

open scoped Manifold ContDiff Polynomial ENNReal

open Set Function Module HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration

open FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels HeegaardFloer.CurveFamily

open FloerTheory.AbsoluteGrading FloerTheory.InfinityTriangle

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

/-- On a graded set a function passes the degrees. -/
theorem exists_grading_of_isGradedSet {D : PointedDiagram} (hk : D.k = 1) {x : D.Generator}
    (hgr : IsGradedSet D (part D x)) (m : Fin D.k) :
    ∃ M : part D x → ℤ, ∀ (a b : part D x) (φ : Cls D.lower D.upper a.1 b.1) (μ n : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n →
          μ - 2 * n = M a - M b := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have hx : x ∈ part D x := (mem_part_iff hk).2
    ⟨(WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _)⟩
  choose M hM using fun a : part D x => (hgr a.1 a.2 x hx).exists
  refine ⟨M, fun a b φ μ n hμ hn => ?_⟩
  have hab : D.HasDegreeDifference a.1 b.1 (μ - 2 * n) :=
    ⟨φ, μ, fun _ => n, hμ, fun i => Subsingleton.elim m i ▸ hn, by
      simp [maslovDifference, hk]⟩
  have h := (hgr a.1 a.2 x hx).unique (hab.trans (hM b)) (hM a)
  omega

/-- **Two twisted classes at a regular path make the plus homology of the part non-zero.** -/
theorem nontrivial_plus_of_hasTwoClasses {D : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))]
    (A : AnalyticData D) (hk : D.k = 1) (hadm : D.IsAdmissible) {J : D.target.Path D.d}
    (hJ : A.IsPath J) (hreg : D.IsMinusRegular 3 J) {x : D.Generator} (hx : IsTorsionAt D x)
    (m : Fin D.k) {s : ℕ} {q : Fin (s + s) → D.Surface}
    (hq : ∀ i, q i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) [Fintype (part D x)]
    (h : HasTwoClasses (twistedMatrix (S := D.Surface) D.lower D.upper q J (turnUnits s)
      (part D x))) :
    Nontrivial (floerHomology (range ∘ D.lower) (range ∘ D.upper) (D.w m) J Flavour.plus
      (part D x)) := by
  classical
  have hin := twistedInputs_part A hk hadm hJ hreg hx hq
  have hz := D.w_notMem m
  have hpos : ∀ (a b : D.Generator) (φ : Cls D.lower D.upper a b),
      (Orbits D.lower D.upper J φ).Nonempty → ∀ n,
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n → 0 ≤ n := by
    intro a b φ hφ n hn
    obtain ⟨-, u, hu, rfl⟩ := hφ
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu hz hn
  let c : part D x → part D x → ℤ → ZMod 2 := fun a b =>
    DiscLevels.count D.lower D.upper (D.w m) J a.1 b.1
  have hmat : (twistedMatrix (S := D.Surface) D.lower D.upper q J (turnUnits s) (part D x)).map
      (atOne s) = foldedMatrix c := by
    rw [hin.twistedMatrix_map, atOne_turnUnits,
      hin.twistedMatrix_one D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hz hpos]
    exact Matrix.ext fun i j =>
      RingHom.congr_fun (RingHom.ext_zmod (ZMod.castHom (dvd_refl 2) _) (RingHom.id _)) _
  have hne := h.not_isExact_map (atOne s) (hin.twistedMatrix_mul_self D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses _)
  rw [hmat] at hne
  have hsqM : foldedMatrix c * foldedMatrix c = 0 := by
    rw [← hmat, ← Matrix.map_mul, hin.twistedMatrix_mul_self D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses, Matrix.map_zero _ (map_zero _)]
  have hsq : ∀ v, foldedDifferential c (foldedDifferential c v) = 0 := fun v => by
    rw [← toLin_foldedMatrix (c := c), ← LinearMap.comp_apply, ← Matrix.toLin_mul, hsqM, map_zero,
      LinearMap.zero_apply]
  obtain ⟨M, hM⟩ := exists_grading_of_isGradedSet hk (isGradedSet_part hx) m
  have H : IsGradedBy c M := InfinityLarge.isGradedBy_levelCount_of_forall hM
  by_contra hno
  rw [not_nontrivial_iff_subsingleton] at hno
  have : Subsingleton (levelHomology c Flavour.plus.levels) := hno
  have he := eq_finrank_of_subsingleton_plus H hsq
  refine hne (isExact_of_rank hsqM ?_)
  rw [rank_foldedMatrix]
  have hk' := (foldedDifferential c).finrank_range_add_finrank_ker
  rw [finrank_finsupp_self] at hk'
  omega

/-- **Two twisted classes near the complex structure** give, in every generic set, a path with
non-zero plus homology of the torsion part: it is the same at all regular paths of the data. -/
theorem exists_nontrivial_plus {D : PointedDiagram} (A : AnalyticData D) (hk : D.k = 1)
    (hadm : D.IsAdmissible) {x : D.Generator} (hx : IsTorsionAt D x) (m : Fin D.k)
    {s : ℕ} {q : Fin (s + s) → D.Surface}
    (hq : ∀ i, q i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (h : HoldsNearComplexStructure A fun J => ∀ [Fintype (part D x)], HasTwoClasses
      (twistedMatrix (S := D.Surface) D.lower D.upper q J (turnUnits s) (part D x)))
    {Q : (ℝ → ∀ y : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) y) → Prop}
    (hQ : A.HoldsForGenericPath Q) :
    ∃ J, Q J ∧ Nontrivial (floerHomology (range ∘ D.lower) (range ∘ D.upper) (D.w m) J Flavour.plus
      (part D x)) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have := D.finite_generator
  have : Fintype (part D x) := Fintype.ofFinite _
  have hreg' : ∀ A' : AnalyticData D, A'.HoldsForGenericPath fun J => D.IsMinusRegular 3 J :=
    fun A' =>
      let ⟨G, hG, hd, hG'⟩ :=
        A'.holdsForGenericPath_isMinusRegular (p := 3) (by norm_num) ENNReal.ofNat_ne_top
      ⟨G, hG, hd, fun J hJ => (hG' J hJ).2⟩
  obtain ⟨J, -, hJ, hreg, h2⟩ := h _ hreg' univ Filter.univ_mem
  obtain ⟨J', -, hJ', hJQ, hregJ'⟩ := A.toNearlySymmetricData.exists_generic_near_complexStructure
    (holdsForGenericPath_both hQ (hreg' A)) Filter.univ_mem
  have := nontrivial_plus_of_hasTwoClasses A hk hadm hJ hreg hx m hq h2
  obtain ⟨e⟩ := A.nonempty_levelHomology_equiv_of_antichain (p := 3) (by norm_num)
    ENNReal.ofNat_ne_top hk m hJ hreg hJ' hregJ'
    (hasDomainAntichain_of_isAdmissible hadm (part D x))
    (fun a b c => ⟨fun ha => part_closed hk x a b ha c, fun hb => by
      obtain ⟨ψ, -⟩ := exists_inverse_class D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
        a.2 b.2 c.some
      exact part_closed hk x b a hb ⟨ψ⟩⟩)
    (f := Flavour.plus) ⟨0, fun _ h => h⟩
  have : Nontrivial (levelHomology (setCount D m J (part D x)) Flavour.plus.levels) := this
  exact ⟨J', hJQ, (e.symm.toEquiv.nontrivial :)⟩

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
