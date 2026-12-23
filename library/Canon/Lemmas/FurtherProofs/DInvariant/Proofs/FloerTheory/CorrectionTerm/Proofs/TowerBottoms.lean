import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.HeegaardFloer.OddInfinity
import Canon.Lemmas.HeegaardFloer.PlusDegree
import Canon.Lemmas.HeegaardFloer.Proofs.DiagramExists
import Canon.Lemmas.HeegaardFloer.TowerImage
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.LargeSurgery.Proofs.RankBridge
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.DiagramTransport
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.TorsionChernClass

/-!
# Bottoms of towers over the field with two elements

The square on `CF^∞` follows from that on `CF⁺` by the grading, and the generators of a structure
of a rational homology sphere are odd in number and joined by classes of disks.  So the tower of
every structure has one bottom, the same number for generic paths, and, absolute gradings
agreeing, this is the one correction term over the field with two elements.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.CorrectionTerm.holdsForGenericPath_existsUnique_bottom`: one
  bottom at a path.
* `FurtherProofs.DInvariant.FloerTheory.CorrectionTerm.exists_holdsForGenericPath_bottom`: one
  bottom in each diagram.
* `FurtherProofs.DInvariant.FloerTheory.CorrectionTerm.isCorrectionTermModTwo_of_bottom`: the
  bottom in one diagram is the correction term.
* `FurtherProofs.DInvariant.FloerTheory.CorrectionTerm.existsUnique_modTwo`: exactly one correction
  term. -/

open scoped Manifold ContDiff Polynomial

open Set HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerAnalysis.FlavourLevels

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.CorrectionTerm

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {t : Manifold.VectorFieldClass (𝓡 3) Y}

/-- `d` is the bottom of the tower of `t` at the path, in a lift of the degrees. -/
@[reducible] def HasTowerBottom (deg : DegreeFamily) (D : AnalyticDiagram o)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) (J : D.StructurePath) (d : ℚ) : Prop :=
  ∃ (M : D.Generator → ℤ) (a : ℚ), IsLiftedGrading deg D t M a ∧
    IsTowerBottomModTwo
      (fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct))
      (fun x => M x) a d

omit [T2Space Y] [CompactSpace Y] in
/-- Every structure is carried to itself by the identity. -/
theorem isCarriedBy_refl (t : Manifold.VectorFieldClass (𝓡 3) Y) :
    IsCarriedBy (Diffeomorph.refl (𝓡 3) Y ∞) t t :=
  Quotient.inductionOn t fun u =>
    isCarriedBy_mk _ u.2 u.2 (fun q => by simp [mfderiv_id]; rfl) rfl rfl

/-- **One bottom at a generic path**, of the tower of every structure. -/
theorem holdsForGenericPath_existsUnique_bottom
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (D : AnalyticDiagram o) (hg : 0 < D.genus)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) :
    D.HoldsForGenericPath fun J => ∀ M : D.Generator → ℤ,
      D.IsRelativeGrading (D.spinGenerators t) M → ∀ a : ℚ,
      ∃! d, IsTowerBottomModTwo (fun x y : D.spinGenerators t => levelCount SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
        (y.1 : D.SymProduct)) (fun x => M x) a d := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  obtain ⟨x₀, hx₀⟩ := SpinClass.spinGenerators_nonempty D hY hg t
  refine AnalyticDiagram.holdsForGenericPath_mono
    (LargeSurgery.holdsForGenericPath_infinity_sq hY D hg (D.spinGenerators t) fun x y hxy =>
      ⟨fun hx => (SpinClass.mem_spinGenerators_iff_joined D hx).2 hxy, fun hy => ?_⟩)
    fun J hJ M hM a => GradedTower.existsUnique_isTowerBottom_of_odd
      (GradedTower.isGradedBy_levelCount _ hM
        (RationalGrading.gradingIndeterminacy_eq_zero hY D hg _)) hJ univ (fun _ _ _ _ => Iff.rfl)
      ?_ a
  · obtain ⟨s, hs, -⟩ := SpinClass.existsUnique_mem_spinGenerators D x
    exact SpinClass.eq_of_mem_spinGenerators_of_whitneyClass D hs hy hxy.some ▸ hs
  · rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    convert CrossingRing.odd_ncard_joined hY D hg x₀ using 2
    ext y
    exact ⟨fun ⟨z, _, e⟩ => e ▸ (SpinClass.mem_spinGenerators_iff_joined D hx₀).1 z.2,
      fun h => ⟨⟨y, (SpinClass.mem_spinGenerators_iff_joined D hx₀).2 h⟩, trivial, rfl⟩⟩

/-- An isomorphism of `HF⁺` that keeps the degrees keeps the bottom. -/
theorem HasTowerBottom.congr {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o' : Manifold.Orientation (𝓡 3) Y'} {t' : Manifold.VectorFieldClass (𝓡 3) Y'}
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hY' : Manifold3.IsRationalHomologySphere (𝓡 3) Y')
    {deg deg' : DegreeFamily} {D : AnalyticDiagram o} {D' : AnalyticDiagram o'}
    (hg : 0 < D.genus) (hg' : 0 < D'.genus) {J : D.StructurePath} {J' : D'.StructurePath}
    (hφ : HasDegreeEquiv deg D t J deg' D' t' J') {d d' : ℚ}
    (hd : HasTowerBottom deg D t J d) (hd' : HasTowerBottom deg' D' t' J' d') : d = d' := by
  obtain ⟨φ, hφ⟩ := hφ
  obtain ⟨M, a, hM, hd⟩ := hd
  obtain ⟨M', a', hM', hd'⟩ := hd'
  obtain ⟨x, hx⟩ := SpinClass.spinGenerators_nonempty D hY hg t
  obtain ⟨y, hy⟩ := SpinClass.spinGenerators_nonempty D' hY' hg' t'
  have h₀ := RationalGrading.gradingIndeterminacy_eq_zero hY D hg (D.spinGenerators t)
  have h₀' := RationalGrading.gradingIndeterminacy_eq_zero hY' D' hg' (D'.spinGenerators t')
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Finite D'.Generator := AnalyticBridge.finite_generator D'
  exact ((GradedTower.isLevelTowerBottom_iff_of_equiv
    (GradedTower.isGradedBy_levelCount J hM.1 h₀) (GradedTower.isGradedBy_levelCount J' hM'.1 h₀')
    φ (fun g q => ((hasPlusDegree_iff h₀ hx hM q g).symm.trans (hφ q g)).trans
      (hasPlusDegree_iff h₀' hy hM' q (φ g))) d).1 hd).unique hd'

/-- Gradings agreeing on the generators of `t` give classes the same degrees. -/
theorem hasPlusDegree_congr {deg deg' : DegreeFamily} {D : AnalyticDiagram o}
    (h : ∀ x ∈ D.spinGenerators t, deg D x = deg' D x) (J : D.StructurePath) (q : ℚ)
    (g : D.homology J .plus (D.spinGenerators t)) :
    HasPlusDegree deg D t J q g ↔ HasPlusDegree deg' D t J q g :=
  exists₃_congr fun _ _ _ => ⟨
    fun ⟨hM, hk, hq⟩ => ⟨⟨hM.1, fun x hx => (h x hx).symm.trans (hM.2 x hx), hM.3⟩, hk, hq⟩,
    fun ⟨hM, hk, hq⟩ => ⟨⟨hM.1, fun x hx => (h x hx).trans (hM.2 x hx), hM.3⟩, hk, hq⟩⟩

/-- **One bottom in each diagram**, for generic paths. -/
theorem exists_holdsForGenericPath_bottom (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg) (D : AnalyticDiagram o) (hg : 0 < D.genus)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) :
    ∃ d : ℚ, D.HoldsForGenericPath fun J => HasTowerBottom deg D t J d := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  have htt := hasTorsionChernClass_of_isRationalHomologySphere o hY t
  obtain ⟨M, a, hM⟩ := hdeg.lifts D t hg htt
  have hadm := RationalGrading.isAdmissibleFor hY D .plus t
  have hgood := holdsForGenericPath_and D (holdsForGenericPath_existsUnique_bottom hY D hg t)
    (hdeg.invariant (Diffeomorph.refl (𝓡 3) Y ∞) t t D D o.preserves_diffeomorph_refl
      (isCarriedBy_refl t) htt hg hg hadm hadm)
  obtain ⟨J₀, h₀, hiso₀⟩ := exists_path D hgood
  obtain ⟨d, hd, -⟩ := h₀ M hM.1 a
  refine ⟨d, AnalyticDiagram.holdsForGenericPath_mono hgood fun J hJ => ?_⟩
  obtain ⟨d₁, hd₁, -⟩ := hJ.1 M hM.1 a
  obtain ⟨J', ⟨h', hiso₀'⟩, hiso⟩ := exists_path D (holdsForGenericPath_and D
    (holdsForGenericPath_and D (holdsForGenericPath_existsUnique_bottom hY D hg t) hiso₀) hJ.2)
  obtain ⟨d₂, hd₂, -⟩ := h' M hM.1 a
  obtain rfl : d = d₂ :=
    HasTowerBottom.congr hY hY hg hg hiso₀' ⟨M, a, hM, hd⟩ ⟨M, a, hM, hd₂⟩
  obtain rfl : d₁ = d := HasTowerBottom.congr hY hY hg hg hiso ⟨M, a, hM, hd₁⟩ ⟨M, a, hM, hd₂⟩
  exact ⟨M, a, hM, hd₁⟩

/-- **The bottoms of two diagrams are equal**, at structures carried to one another by a
diffeomorphism and in gradings that agree on the second diagram. -/
theorem bottom_eq_of_diffeomorph {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o' : Manifold.Orientation (𝓡 3) Y'} {t' : Manifold.VectorFieldClass (𝓡 3) Y'}
    {deg deg' : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hY' : Manifold3.IsRationalHomologySphere (𝓡 3) Y') (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y')
    (hΦ : o.Preserves o' Φ) (ht : IsCarriedBy Φ t t') {D : AnalyticDiagram o} (hg : 0 < D.genus)
    {D' : AnalyticDiagram o'} (hg' : 0 < D'.genus)
    (hagree : ∀ x ∈ D'.spinGenerators t', deg D' x = deg' D' x) {d d' : ℚ}
    (hd : D.HoldsForGenericPath fun J => HasTowerBottom deg D t J d)
    (hd' : D'.HoldsForGenericPath fun J => HasTowerBottom deg' D' t' J d') : d = d' := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  have : ConnectedSpace Y' := hY'.2.2.2.2.1
  obtain ⟨J, hJ, hiso⟩ := exists_path D (holdsForGenericPath_and D hd
    (hdeg.invariant Φ t t' D D' hΦ ht (hasTorsionChernClass_of_isRationalHomologySphere o hY t)
      hg hg' (RationalGrading.isAdmissibleFor hY D .plus t)
      (RationalGrading.isAdmissibleFor hY' D' .plus t')))
  obtain ⟨J', hJ', φ, hφ⟩ := exists_path D' (holdsForGenericPath_and D' hd' hiso)
  exact HasTowerBottom.congr hY hY' hg hg'
    ⟨φ, fun q g => (hφ q g).trans (hasPlusDegree_congr hagree J' q (φ g))⟩ hJ hJ'

/-- The correction term modulo two is the bottom in every absolute grading and every diagram of
positive genus, for generic paths. -/
theorem holdsForGenericPath_bottom (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg) (D : AnalyticDiagram o) (hg : 0 < D.genus)
    {d : ℚ} (hd : IsCorrectionTermModTwo o t d) :
    D.HoldsForGenericPath fun J => HasTowerBottom deg D t J d :=
  ((hd.2.2 deg hdeg).2 D ⟨hg, RationalGrading.isAdmissibleFor hY D .infinity t⟩).2

/-- **One bottom is enough**: when gradings agree, the bottom in one grading and one diagram is the
correction term modulo two. -/
theorem isCorrectionTermModTwo_of_bottom (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (huniq : ∀ deg deg' : DegreeFamily, IsAbsoluteGrading deg → IsAbsoluteGrading deg' →
      ∀ D : AnalyticDiagram o, 0 < D.genus → ∀ x ∈ D.spinGenerators t, deg D x = deg' D x)
    {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg) {D : AnalyticDiagram o} (hg : 0 < D.genus)
    {d : ℚ} (hd : D.HoldsForGenericPath fun J => HasTowerBottom deg D t J d) :
    IsCorrectionTermModTwo o t d := by
  refine ⟨hY, ⟨deg, hdeg⟩, fun deg' hdeg' =>
    ⟨⟨D, hg, RationalGrading.isAdmissibleFor hY D .infinity t⟩, fun D' ⟨hg', _⟩ =>
      ⟨RationalGrading.gradingIndeterminacy_eq_zero hY D' hg' _, ?_⟩⟩⟩
  obtain ⟨d', hd'⟩ := exists_holdsForGenericPath_bottom hY hdeg' D' hg' t
  rwa [bottom_eq_of_diffeomorph hdeg hY hY (Diffeomorph.refl (𝓡 3) Y ∞)
    o.preserves_diffeomorph_refl (isCarriedBy_refl t) hg hg' (huniq deg deg' hdeg hdeg' D' hg')
    hd hd']

/-- **Exactly one correction term modulo two**, given a grading and that any two agree. -/
theorem existsUnique_modTwo (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg) (t : Manifold.VectorFieldClass (𝓡 3) Y)
    (huniq : ∀ deg deg' : DegreeFamily, IsAbsoluteGrading deg → IsAbsoluteGrading deg' →
      ∀ D : AnalyticDiagram o, 0 < D.genus → ∀ x ∈ D.spinGenerators t, deg D x = deg' D x) :
    ∃! d, IsCorrectionTermModTwo o t d := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  obtain ⟨D, hg, -⟩ := RationalGrading.exists_diagram o hY
  obtain ⟨d, hd⟩ := exists_holdsForGenericPath_bottom hY hdeg D hg t
  exact ⟨d, isCorrectionTermModTwo_of_bottom hY huniq hdeg hg hd, fun d' h' =>
    bottom_eq_of_diffeomorph hdeg hY hY (Diffeomorph.refl (𝓡 3) Y ∞) o.preserves_diffeomorph_refl
      (isCarriedBy_refl t) hg hg (fun _ _ => rfl) (holdsForGenericPath_bottom hY hdeg D hg h') hd⟩

end FurtherProofs.DInvariant.FloerTheory.CorrectionTerm
