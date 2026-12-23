import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.SystemInputs
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.HeegaardFloer.PlusDegree
import Canon.Lemmas.FurtherNotions.CarriedTorsionClass
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Invariant.Proofs.Chain
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.DiagramTransport

/-!
# The plus homology with a degree that the moves keep

A family of degrees that on generators with torsion is a degree that the moves keep lifts the
relative grading of every torsion structure, and `HF⁺` with it is an invariant of the manifold with
the structure: an orientation preserving diffeomorphism carrying the structure gives, at generic
paths of any two admitted diagrams, an isomorphism that keeps the degree of every non-zero
homogeneous class.  This is the invariance of the absolute grading in Theorem 7.1 of Ozsváth and
Szabó, *Holomorphic triangles and invariants for smooth four-manifolds*, reduced to the laws of
the moves.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_isLiftedGrading_of_isGradedSet`: the
  lift.
*
  `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.holdsForGenericPath_exists_equiv_hasPlusDegree_iff`:
  the invariance. -/

open scoped Manifold ContDiff Polynomial

open Set Function HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.FlavourLevels

open HeegaardFloer.AnalyticDiagram (holdsForGenericPath_and holdsForGenericPath_mono)

open KnotFloer.SurgeryFormula

open FloerAnalysis.AnalyticBridge (pointed data IsRegular)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

omit [CompactSpace Y] in
/-- **No indeterminacy** on a graded set. -/
theorem gradingIndeterminacy_eq_zero_of_isGradedSet {D : AnalyticDiagram o}
    {hd : 0 < D.genus + 1 - 1} {S : Set D.Generator} (hgr : IsGradedSet (pointed D hd) S) :
    D.gradingIndeterminacy S = 0 := by
  unfold AnalyticDiagram.gradingIndeterminacy gradingIndeterminacyModel
  rw [Int.natAbs_eq_zero, ← Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero, eq_bot_iff,
    Ideal.span_le]
  rintro k ⟨x, hx, ψ, μ, n, hμ, hn, rfl⟩
  have hm : (pointed D hd).HasDegreeDifference x x (maslovDifference μ fun _ : Fin 1 => n) :=
    ⟨ψ, μ, _, hμ, fun _ => hn, rfl⟩
  have h := hgr.isTorsionAt hx _ hm
  simpa [maslovDifference] using h

omit [CompactSpace Y] in
/-- A non-zero class of the homology of `+` has a generator. -/
theorem nonempty_of_ne_zero {D : AnalyticDiagram o} {J : D.StructurePath} {S : Set D.Generator}
    {h : D.homology J .plus S} (hne : h ≠ 0) : S.Nonempty := by
  by_contra hS
  have : IsEmpty S := isEmpty_coe_sort.2 (not_nonempty_iff_eq_empty.1 hS)
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  obtain ⟨w, rfl⟩ := (Module.AEval'.of (lowerLevel (ZMod 2) S Flavour.plus.levels)).surjective v
  obtain rfl : w = 0 := Subsingleton.elim w 0
  refine hne ((Submodule.Quotient.mk_eq_zero _).2 ?_)
  simp only [Submodule.submoduleOf, Submodule.mem_comap, map_zero]
  exact zero_mem _

variable {δ : PointedDegree} (hδ : IsMoveDegree δ) {deg : DegreeFamily}

include hδ in
/-- **A degree that the moves keep lifts the relative grading** on the generators of a structure
that are a graded set. -/
theorem exists_isLiftedGrading_of_isGradedSet {D : AnalyticDiagram o} {hd : 0 < D.genus + 1 - 1}
    {s : Manifold.VectorFieldClass (𝓡 3) Y} (hs : HasTorsionChernClass o s)
    (hdeg : ∀ x, IsTorsionAt (pointed D hd) x → deg D x = δ (pointed D hd) x)
    (hgr : IsGradedSet (pointed D hd) (D.spinGenerators s)) :
    ∃ M a, IsLiftedGrading deg D s M a := by
  rcases (D.spinGenerators s).eq_empty_or_nonempty with hS | ⟨x₀, hx₀⟩
  · refine ⟨fun _ => 0, 0, fun x hx => ?_, fun x hx => ?_, hs⟩ <;>
      exact absurd hx (hS ▸ notMem_empty x)
  obtain ⟨M, hM⟩ : ∃ M : D.Generator → ℤ, ∀ x ∈ D.spinGenerators s,
      δ (pointed D hd) x = M x + δ (pointed D hd) x₀ := by
    classical
    refine ⟨fun x => if hx : x ∈ D.spinGenerators s then (hgr x hx x₀ hx₀).exists.choose else 0,
      fun x hx => ?_⟩
    simp only [dif_pos hx]
    exact sub_eq_iff_eq_add.1 (hδ.classes _ rfl x x₀ _ (hgr.isTorsionAt hx)
      (hgr x hx x₀ hx₀).exists.choose_spec)
  refine ⟨M, δ (pointed D hd) x₀, fun x hx y hy φ μ n hμ hn => ?_, fun x hx => ?_, hs⟩
  · have hm : (pointed D hd).HasDegreeDifference x y (maslovDifference μ fun _ : Fin 1 => n) :=
      ⟨φ, μ, _, hμ, fun _ => hn, rfl⟩
    have h := hδ.classes _ rfl x y _ (hgr.isTorsionAt hx) hm
    rw [hM x hx, hM y hy] at h
    simp only [maslovDifference, Fin.sum_univ_one, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat] at h
    refine congrArg (· % _) ?_
    exact_mod_cast (by linarith : (M x : ℚ) - M y = μ - 2 * n)
  · rw [hdeg x (hgr.isTorsionAt hx), hM x hx]

include hδ in
/-- **`HF⁺` with a degree that the moves keep is an invariant.**  For an orientation preserving
diffeomorphism that carries a torsion structure, at generic paths of two admitted diagrams some
isomorphism of the plus homologies keeps the degree of every non-zero homogeneous class. -/
theorem holdsForGenericPath_exists_equiv_hasPlusDegree_iff [ConnectedSpace Y]
    {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o' : Manifold.Orientation (𝓡 3) Y'}
    {Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'} (hΦ : o.Preserves o' Φ)
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {s' : Manifold.VectorFieldClass (𝓡 3) Y'}
    (hcar : IsCarriedBy Φ s s') (hs : HasTorsionChernClass o s)
    (D : AnalyticDiagram o) (D' : AnalyticDiagram o')
    (hd : 0 < D.genus + 1 - 1) (hd' : 0 < D'.genus + 1 - 1)
    (hdeg : ∀ x, IsTorsionAt (pointed D hd) x → deg D x = δ (pointed D hd) x)
    (hdeg' : ∀ x, IsTorsionAt (pointed D' hd') x → deg D' x = δ (pointed D' hd') x)
    (hD : D.IsAdmissibleFor .plus s) (hD' : D'.IsAdmissibleFor .plus s') :
    D.HoldsForGenericPath fun J : D.StructurePath =>
      D'.HoldsForGenericPath fun J' : D'.StructurePath =>
        ∃ φ : D.homology J .plus (D.spinGenerators s) ≃ₗ[(ZMod 2)[X]]
            D'.homology J' .plus (D'.spinGenerators s'),
          ∀ q h, h ≠ 0 →
            (HasPlusDegree deg D s J q h ↔ HasPlusDegree deg D' s' J' q (φ h)) := by
  -- the second diagram, read on the first manifold
  let E : AnalyticDiagram o := pushforwardDiagram D' Φ.symm hΦ.diffeomorph_symm
  have hEs : E.spinGenerators s = D'.spinGenerators s' :=
    spinGenerators_pushforwardDiagram D' Φ.symm hΦ.diffeomorph_symm (hcar.symm Φ)
  have hEadm : E.IsAdmissibleFor .plus s :=
    isAdmissibleFor_pushforwardDiagram hD' Φ.symm hΦ.diffeomorph_symm (hcar.symm Φ)
  have hchain : AreDegreeKeptEquivalentOn δ (pointed D hd) (D.spinGenerators s) (pointed D' hd')
      (D'.spinGenerators s') :=
    hEs ▸ areDegreeKeptEquivalentOn_spinGenerators hδ hs D E hd hd' hD hEadm
  have hgr := isGradedSet_spinGenerators hs D hd
  have hgr' : IsGradedSet (pointed D' hd') (D'.spinGenerators s') :=
    hEs ▸ isGradedSet_spinGenerators hs E hd'
  obtain ⟨M, a, hM⟩ := exists_isLiftedGrading_of_isGradedSet hδ hs hdeg hgr
  obtain ⟨M', a', hM'⟩ := exists_isLiftedGrading_of_isGradedSet hδ
    (FurtherNotions.hasTorsionChernClass_of_isCarriedBy Φ.symm hΦ.diffeomorph_symm (hcar.symm Φ) hs)
    hdeg' hgr'
  refine holdsForGenericPath_mono (holdsForGenericPath_and
    (AnalyticBridge.holdsForGenericPath_isRegular D hd)
    (AnalyticBridge.holdsForGenericPath_of_data D hd
      (hasSquareZeroOn_of_isAdmissible MinusParity.systemInputs rfl
        (isAdmissible_pointed hs D hd hD) (isClassClosed_spinGenerators hd s) (data D hd)
        (0 : Fin 1)))) fun J hJ => ?_
  refine holdsForGenericPath_mono (holdsForGenericPath_and
    (AnalyticBridge.holdsForGenericPath_isRegular D' hd')
    (AnalyticBridge.holdsForGenericPath_of_data D' hd'
      (hasSquareZeroOn_of_isAdmissible MinusParity.systemInputs rfl
        (isAdmissible_pointed hs E hd' hEadm : (pointed D' hd').IsAdmissible)
        (isClassClosed_spinGenerators hd' s') (data D' hd') (0 : Fin 1)))) fun J' hJ' => ?_
  have := AnalyticBridge.finite_generator D
  have := AnalyticBridge.finite_generator D'
  have h0 := gradingIndeterminacy_eq_zero_of_isGradedSet hgr
  have h0' := gradingIndeterminacy_eq_zero_of_isGradedSet hgr'
  obtain ⟨φ, hφ⟩ := exists_equiv_plus_of_shift (GradedTower.isGradedBy_levelCount J hM.1 h0)
    (GradedTower.isGradedBy_levelCount J' hM'.1 h0') hJ.2 hJ'.2
    (δ := setPotential δ (pointed D hd) (D.spinGenerators s))
    (δ' := setPotential δ (pointed D' hd') (D'.spinGenerators s')) (a := a) (a' := a')
    (fun x => (hdeg x.1 (hgr.isTorsionAt x.2)).symm.trans (hM.2 x.1 x.2))
    (fun x => (hdeg' x.1 (hgr'.isTorsionAt x.2)).symm.trans (hM'.2 x.1 x.2))
    fun N => (hchain (data D hd) (data D' hd') J J' hJ.1 hJ'.1 (0 : Fin 1) (0 : Fin 1) N).1
  refine ⟨φ, fun q h hne => ?_⟩
  -- a non-zero class has a generator on either side
  have hne' : φ h ≠ 0 := fun h₁ => hne (φ.injective (h₁.trans φ.map_zero.symm))
  obtain ⟨x₀, hx₀⟩ := nonempty_of_ne_zero hne
  obtain ⟨y₀, hy₀⟩ := nonempty_of_ne_zero hne'
  refine (hasPlusDegree_iff h0 hx₀ hM q h).trans
    (Iff.trans ?_ (hasPlusDegree_iff h0' hy₀ hM' q (φ h)).symm)
  constructor
  · rintro ⟨k, hk, hq⟩
    obtain ⟨j, hj, hjh⟩ := (hφ h hne q).1 ⟨k, hq, hk⟩
    exact ⟨j, hjh, hj⟩
  · rintro ⟨k, hk, hq⟩
    obtain ⟨j, hj, hjh⟩ := (hφ h hne q).2 ⟨k, hq, hk⟩
    exact ⟨j, hjh, hj⟩

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
