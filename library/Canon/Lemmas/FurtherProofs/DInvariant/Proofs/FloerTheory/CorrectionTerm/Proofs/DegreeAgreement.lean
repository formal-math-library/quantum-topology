import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.TowerBottoms
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.SphereRationalHomology

/-!
# Agreement of degrees

Two lifts of the relative grading of one structure differ by a constant, and this constant moves
the bottom of the tower.  As the invariance of an absolute grading keeps bottoms, agreement of
gradings spreads along diffeomorphisms, it holds for the three-sphere by the normalisation, and
the diagram carried along a diffeomorphism has the same degrees.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.CorrectionTerm.agree_of_agree`: agreement spreads.
* `FurtherProofs.DInvariant.FloerTheory.CorrectionTerm.agree_of_diffeomorph_sphere`: agreement on
  three-spheres.
* `FurtherProofs.DInvariant.FloerTheory.CorrectionTerm.deg_pushforwardDiagram`: the carried diagram
  has the same degrees. -/

open scoped Manifold ContDiff Polynomial

open Set HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerAnalysis.FlavourLevels

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.CorrectionTerm

open FurtherProofs.DInvariant

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'}
  {t : Manifold.VectorFieldClass (𝓡 3) Y} {t' : Manifold.VectorFieldClass (𝓡 3) Y'}
  {deg deg' : DegreeFamily}

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Y'] [T2Space Y] [CompactSpace Y] in
/-- Being a rational homology sphere passes along homeomorphisms. -/
theorem isRationalHomologySphere_of_homeomorph (h : Y ≃ₜ Y')
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) :
    Manifold3.IsRationalHomologySphere (𝓡 3) Y' :=
  have ⟨h3, _, _, _, _hc, _hfin⟩ := hY
  ⟨h3, inferInstance, inferInstance, inferInstance, h.surjective.connectedSpace h.continuous,
    Finite.of_equiv _ ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso
        (TopCat.isoOfHomeo (X := TopCat.of Y) (Y := TopCat.of Y') h)).toLinearEquiv.toEquiv)⟩

/-- Two relative gradings of one structure differ by a constant. -/
theorem exists_eq_add (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (D : AnalyticDiagram o)
    (hg : 0 < D.genus) {M M' : D.Generator → ℤ}
    (hM : D.IsRelativeGrading (D.spinGenerators t) M)
    (hM' : D.IsRelativeGrading (D.spinGenerators t) M') :
    ∃ c : ℤ, ∀ x ∈ D.spinGenerators t, M' x = M x + c := by
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families D
  obtain ⟨hwa, hwb⟩ := notMem_of_mem_offCurves (RationalGrading.basepoint_mem_offCurves D)
  obtain ⟨y, hy⟩ := SpinClass.spinGenerators_nonempty D hY hg t
  refine ⟨M' y - M y, fun x hx => ?_⟩
  obtain ⟨φ⟩ := (SpinClass.mem_spinGenerators_iff_joined D hy).1 hx
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hwa hwb φ
  have h₀ : gradingIndeterminacyModel SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint (D.spinGenerators t) = 0 :=
    RationalGrading.gradingIndeterminacy_eq_zero hY D hg _
  have e := hM y hy x hx φ μ n hμ hn
  have e' := hM' y hy x hx φ μ n hμ hn
  rw [h₀, Nat.cast_zero, Int.modEq_zero_iff] at e e'
  omega

/-- On one structure two gradings differ by one number. -/
theorem exists_shift (hdeg : IsAbsoluteGrading deg) (hdeg' : IsAbsoluteGrading deg')
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (D : AnalyticDiagram o) (hg : 0 < D.genus) :
    ∃ δ : ℚ, ∀ x ∈ D.spinGenerators t, deg' D x = deg D x + δ := by
  have htt := hasTorsionChernClass_of_isRationalHomologySphere o hY t
  obtain ⟨M, a, hM, ha⟩ := hdeg.lifts D t hg htt
  obtain ⟨M', a', hM', ha'⟩ := hdeg'.lifts D t hg htt
  obtain ⟨c, hc⟩ := exists_eq_add hY D hg hM hM'
  refine ⟨c + a' - a, fun x hx => ?_⟩
  rw [ha x hx, ha' x hx, hc x hx]
  push_cast
  ring

/-- Shifted degrees have the shifted bottom. -/
theorem HasTowerBottom.shift {δ : ℚ} {D : AnalyticDiagram o} {J : D.StructurePath} {d : ℚ}
    (hδ : ∀ x ∈ D.spinGenerators t, deg' D x = deg D x + δ) (h : HasTowerBottom deg D t J d) :
    HasTowerBottom deg' D t J (d + δ) := by
  obtain ⟨M, a, hM, ⟨k, g, hg, hr, hne, rfl⟩, hlow⟩ := h
  refine ⟨M, a + δ, ⟨hM.1, fun x hx => by rw [hδ x hx, hM.2 x hx, add_assoc], hM.3⟩,
    ⟨k, g, hg, hr, hne, by ring⟩, ?_⟩
  rintro q ⟨k', g', hg', hr', hne', rfl⟩
  linarith [hlow ⟨k', g', hg', hr', hne', rfl⟩]

/-- Shifted degrees shift the degree of every class. -/
theorem hasPlusDegree_shift {δ : ℚ} {D : AnalyticDiagram o} {J : D.StructurePath}
    (hδ : ∀ x ∈ D.spinGenerators t, deg' D x = deg D x + δ) {q : ℚ}
    {g : D.homology J .plus (D.spinGenerators t)} (h : HasPlusDegree deg D t J q g) :
    HasPlusDegree deg' D t J (q + δ) g :=
  have ⟨M, a, k, hM, hk, hq⟩ := h
  ⟨M, a + δ, k, ⟨hM.1, fun x hx => by rw [hδ x hx, hM.2 x hx, add_assoc], hM.3⟩, hk,
    by rw [hq]; ring⟩

/-- **Agreement spreads** to every diagram of a diffeomorphic manifold at the carried structure. -/
theorem agree_of_agree (hdeg : IsAbsoluteGrading deg) (hdeg' : IsAbsoluteGrading deg')
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hY' : Manifold3.IsRationalHomologySphere (𝓡 3) Y') (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y')
    (hΦ : o.Preserves o' Φ) (ht : IsCarriedBy Φ t t') {D : AnalyticDiagram o} (hg : 0 < D.genus)
    {D' : AnalyticDiagram o'} (hg' : 0 < D'.genus)
    (h : ∀ x ∈ D.spinGenerators t, deg D x = deg' D x) :
    ∀ x ∈ D'.spinGenerators t', deg D' x = deg' D' x := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  have : ConnectedSpace Y' := hY'.2.2.2.2.1
  have htt := hasTorsionChernClass_of_isRationalHomologySphere o hY t
  obtain ⟨d, hd⟩ := exists_holdsForGenericPath_bottom hY hdeg D hg t
  obtain ⟨d', hd'⟩ := exists_holdsForGenericPath_bottom hY' hdeg D' hg' t'
  obtain ⟨δ, hδ⟩ := exists_shift (t := t') hdeg hdeg' hY' D' hg'
  have ha := RationalGrading.isAdmissibleFor hY D .plus t
  have ha' := RationalGrading.isAdmissibleFor hY' D' .plus t'
  obtain ⟨J, ⟨hJ, h₁⟩, h₂⟩ := exists_path D (holdsForGenericPath_and D (holdsForGenericPath_and D hd
    (hdeg.invariant Φ t t' D D' hΦ ht htt hg hg' ha ha'))
    (hdeg'.invariant Φ t t' D D' hΦ ht htt hg hg' ha ha'))
  obtain ⟨J', ⟨hJ', e₁⟩, φ, hφ⟩ :=
    exists_path D' (holdsForGenericPath_and D' (holdsForGenericPath_and D' hd' h₁) h₂)
  have h₃ : d = d' := HasTowerBottom.congr hY hY' hg hg' e₁ hJ hJ'
  have h₄ : d = d' + δ := HasTowerBottom.congr hY hY' hg hg'
    ⟨φ, fun q g => (hasPlusDegree_congr h J q g).trans (hφ q g)⟩ hJ (hJ'.shift hδ)
  intro x hx
  rw [hδ x hx, show δ = 0 by linarith, add_zero]

/-- **Agreement on the three-sphere**, by the normalisation. -/
theorem agree_of_sphere (hdeg : IsAbsoluteGrading deg) (hdeg' : IsAbsoluteGrading deg')
    {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (D : AnalyticDiagram o) (hg : 0 < D.genus) (t) :
    ∀ x ∈ D.spinGenerators t, deg D x = deg' D x := by
  have hS := isRationalHomologySphere_of_homeomorph_sphere
    (Homeomorph.refl (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  obtain ⟨δ, hδ⟩ := exists_shift (t := t) hdeg hdeg' hS D hg
  have ha := RationalGrading.isAdmissibleFor hS D .plus t
  obtain ⟨J, ⟨⟨h, hne, hq⟩, hl⟩, ⟨h', hne', hq'⟩, hl'⟩ :=
    exists_path D (holdsForGenericPath_and D (hdeg.sphere D t hg ha) (hdeg'.sphere D t hg ha))
  have e₁ : 0 ≤ 0 + δ := hl' ⟨h, hne, hasPlusDegree_shift hδ hq⟩
  have e₂ : 0 ≤ 0 + -δ := hl ⟨h', hne',
    hasPlusDegree_shift (deg := deg') (deg' := deg) (fun x hx => by rw [hδ x hx]; ring) hq'⟩
  intro x hx
  rw [hδ x hx, show δ = 0 by linarith, add_zero]

/-- **Agreement on a manifold diffeomorphic to the three-sphere.** -/
theorem agree_of_diffeomorph_sphere (hdeg : IsAbsoluteGrading deg)
    (hdeg' : IsAbsoluteGrading deg')
    (Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y)
    (D : AnalyticDiagram o) (hg : 0 < D.genus) :
    ∀ x ∈ D.spinGenerators t, deg D x = deg' D x := by
  have hS := isRationalHomologySphere_of_homeomorph_sphere
    (Homeomorph.refl (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := hS.2.2.2.2.1
  have hc : ContMDiff (𝓡 3) (𝓡 3) 1 Φ := Φ.contMDiff.of_le (by exact_mod_cast le_top)
  have hb : ∀ x, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) Φ x) := fun x =>
    (Φ.mfderivToContinuousLinearEquiv (by simp) x).bijective
  obtain ⟨D₀, hg₀, -⟩ := RationalGrading.exists_diagram (o.comap Φ hc hb) hS
  obtain ⟨t₀, ht₀⟩ := exists_isCarriedBy Φ.symm t
  exact agree_of_agree hdeg hdeg' hS
    (isRationalHomologySphere_of_homeomorph_sphere Φ.symm.toHomeomorph) Φ
    (Manifold.Orientation.preserves_comap o Φ hc hb) (IsCarriedBy.symm Φ.symm ht₀) hg₀ hg
    (agree_of_sphere hdeg hdeg' D₀ hg₀ t₀)

/-- **The carried diagram has the same degrees.** -/
theorem deg_pushforwardDiagram (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hdeg : IsAbsoluteGrading deg) (D : AnalyticDiagram o) (hg : 0 < D.genus)
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ) (hs : IsCarriedBy Φ t t')
    (x : D.Generator) (hx : x ∈ D.spinGenerators t) :
    deg (pushforwardDiagram D Φ hΦ) x = deg D x := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  have hY' := isRationalHomologySphere_of_homeomorph Φ.toHomeomorph hY
  have : ConnectedSpace Y' := hY'.2.2.2.2.1
  set D' := pushforwardDiagram D Φ hΦ
  have hG : D'.spinGenerators t' = D.spinGenerators t :=
    spinGenerators_pushforwardDiagram D Φ hΦ hs
  have htt := hasTorsionChernClass_of_isRationalHomologySphere o hY t
  obtain ⟨M, a, hM⟩ := hdeg.lifts D t hg htt
  obtain ⟨M', a', hM'⟩ := hdeg.lifts D' t' hg
    (hasTorsionChernClass_of_isRationalHomologySphere o' hY' t')
  obtain ⟨c, hc⟩ := exists_eq_add hY D hg hM.1
    ((isRelativeGrading_pushforwardDiagram_iff D Φ hΦ _ M').1 (hG ▸ hM'.1))
  have hMD' : IsLiftedGrading deg D' t' M (a' + c) := by
    refine ⟨hG ▸ (isRelativeGrading_pushforwardDiagram_iff D Φ hΦ _ M).2 hM.1, fun y hy => ?_,
      hasTorsionChernClass_of_isRationalHomologySphere o' hY' t'⟩
    rw [hM'.2 y hy, hc y (hG ▸ hy)]
    push_cast
    ring
  have h₀ := RationalGrading.gradingIndeterminacy_eq_zero hY D hg (D.spinGenerators t)
  obtain ⟨y, hy⟩ := SpinClass.spinGenerators_nonempty D hY hg t
  obtain ⟨d, hd⟩ := exists_holdsForGenericPath_bottom hY hdeg D hg t
  obtain ⟨J, hJ, hc'⟩ := exists_path D (holdsForGenericPath_and D hd
    (hdeg.invariant Φ t t' D D' hΦ hs htt hg hg (RationalGrading.isAdmissibleFor hY D .plus t)
      (RationalGrading.isAdmissibleFor hY' D' .plus t')))
  obtain ⟨J', hJ', ψ, hψ⟩ := exists_path D (holdsForGenericPath_and D hd
    ((holdsForGenericPath_pushforwardDiagram_iff D Φ hΦ _).1 hc'))
  -- the degrees of the carried diagram, read on the diagram itself, are shifted by one number
  set δ : ℚ := a' + c - a with hδ
  have hshift : HasTowerBottom (fun ⦃_⦄ _ _ _ _ _ ⦃_⦄ E z => deg E z + δ) D t J' (d + δ) :=
    hJ'.shift fun _ _ => rfl
  obtain ⟨e, he⟩ : ∃ e : D.homology J' .plus (D.spinGenerators t) ≃ₗ[(ZMod 2)[X]]
      D'.homology J' .plus (D'.spinGenerators t'), ∀ q g, HasPlusDegree deg D' t' J' q (e g) ↔
        HasPlusDegree (fun ⦃_⦄ _ _ _ _ _ ⦃_⦄ E z => deg E z + δ) D t J' q g := by
    have hlift : IsLiftedGrading (fun ⦃_⦄ _ _ _ _ _ ⦃_⦄ E z => deg E z + δ) D t M (a' + c) :=
      ⟨hM.1, fun z hz => by simp only [hM.2 z hz, hδ]; ring, hM.3⟩
    have h₀' : D'.gradingIndeterminacy (D'.spinGenerators t') = 0 :=
      RationalGrading.gradingIndeterminacy_eq_zero hY' D' hg _
    have key := fun q g => hasPlusDegree_iff h₀' (hG ▸ hy) hMD' (J := J') q g
    revert key
    generalize HasPlusDegree deg D' t' J' = P
    revert P
    rw [hG]
    exact fun P key => ⟨LinearEquiv.refl _ _, fun q g =>
      (key q g).trans (hasPlusDegree_iff h₀ hy hlift q g).symm⟩
  have : d = d + δ := HasTowerBottom.congr hY hY hg hg ⟨ψ.trans e.symm, fun q g => (hψ q g).trans
    (by simpa using he q (e.symm (ψ g)))⟩ hJ hshift
  rw [hMD'.2 x (hG ▸ hx), hM.2 x hx]
  linarith

end FurtherProofs.DInvariant.FloerTheory.CorrectionTerm
