import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.DegreeAgreement
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Proofs.MirroredCorrectionTerm
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Proofs.SphereValue

/-!
# The mirror defect of an absolute grading

On a rational homology sphere `Y` the degree of a generator and that of its mirror, a generator of
`-Y`, have a constant sum, the defect.  Given that the infinity complexes have one tower, the
defect is the sum of the bottoms of the two towers.  So it depends on the manifold and the
structure alone, and it is zero for manifolds diffeomorphic to the three-sphere.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.MirrorDegree.exists_hasDefect`: the sum is constant;
* `FurtherProofs.DInvariant.FloerTheory.MirrorDegree.HasDefect.eq_bottom_add`: it is the sum of the
  two bottoms;
* `FurtherProofs.DInvariant.FloerTheory.MirrorDegree.HasDefect.eq_of_diffeomorph`: it is an
  invariant;
* `FurtherProofs.DInvariant.FloerTheory.MirrorDegree.HasDefect.zero_of_diffeomorph`: its vanishing
  spreads;
* `FurtherProofs.DInvariant.FloerTheory.MirrorDegree.HasDefect.eq_zero_of_diffeomorph_sphere`: it
  vanishes on spheres. -/

open scoped Manifold ContDiff Polynomial LaurentPolynomial

open Set HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer HeegaardFloer.Reversal
  FurtherProofs.DInvariant.HeegaardFloer.Reversal FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.FlavourLevels

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.MirrorDegree

open FurtherProofs.DInvariant

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {t : Manifold.VectorFieldClass (𝓡 3) Y}
  {deg : DegreeFamily}

/-- The degrees of the generators of `t` and of their mirrors add up to `δ`. -/
def HasDefect (deg : DegreeFamily) (D : AnalyticDiagram o)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) (δ : ℚ) : Prop :=
  ∀ x ∈ D.spinGenerators t, deg (mirroredDiagram D) (mirroredGenerator D x) + deg D x = δ

/-- The infinity complex of `t` at the path is a complex with homology one copy of the Laurent
polynomials. -/
def HasInfinityTower (D : AnalyticDiagram o) (t : Manifold.VectorFieldClass (𝓡 3) Y)
    (J : D.StructurePath) : Prop :=
  (∀ v, levelDifferential (fun x y : D.spinGenerators t => levelCount
      SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
      (x.1 : D.SymProduct) (y.1 : D.SymProduct)) Flavour.infinity.levels
    (levelDifferential (fun x y : D.spinGenerators t => levelCount
      SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
      (x.1 : D.SymProduct) (y.1 : D.SymProduct)) Flavour.infinity.levels v) = 0) ∧
  Nonempty (levelHomology (fun x y : D.spinGenerators t => levelCount
      SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
      (x.1 : D.SymProduct) (y.1 : D.SymProduct)) Flavour.infinity.levels ≃ₗ[(ZMod 2)[X]]
    (ZMod 2)[T;T⁻¹])

/-- The opposite of a relative grading is one of the mirror diagram. -/
theorem isRelativeGrading_mirrored [TopologicalSpace.MetrizableSpace Y] (D : AnalyticDiagram o)
    {N : D.Generator → ℤ} (hN : D.IsRelativeGrading (D.spinGenerators t) N) :
    (mirroredDiagram D).IsRelativeGrading ((mirroredDiagram D).spinGenerators t)
      fun y => -N ((mirroredGenerator D).symm y) := by
  have h : (mirroredDiagram D).spinGenerators t =
      Conjugation.conjugateGenerator (reversedDiagram D) ''
        (reversedGenerator D ⁻¹' D.spinGenerators t) := Set.ext fun y => by
    obtain ⟨x, rfl⟩ := (mirroredGenerator D).surjective y
    rw [mem_spinGenerators_mirrored_iff, mirroredGenerator, Equiv.trans_apply,
      (Conjugation.conjugateGenerator _).injective.mem_set_image, mem_preimage,
      Equiv.apply_symm_apply]
  rw [h]
  exact Conjugation.isRelativeGrading_conjugate (reversedDiagram D)
    (isRelativeGrading_reversed D hN)

variable [TopologicalSpace.MetrizableSpace Y]

/-- **The sum is constant** on the generators of one structure in one diagram. -/
theorem exists_hasDefect (hdeg : IsAbsoluteGrading deg)
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (D : AnalyticDiagram o) (hg : 0 < D.genus) :
    ∃ δ, HasDefect deg D t δ := by
  obtain ⟨M, a, hM, ha⟩ := hdeg.lifts D t hg
    (hasTorsionChernClass_of_isRationalHomologySphere o hY t)
  obtain ⟨M', a', hM', ha'⟩ := hdeg.lifts (mirroredDiagram D) t hg
    (hasTorsionChernClass_of_isRationalHomologySphere (-o) hY t)
  rcases (D.spinGenerators t).eq_empty_or_nonempty with hG | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => absurd hx (by simp [hG])⟩
  refine ⟨deg (mirroredDiagram D) (mirroredGenerator D x₀) + deg D x₀, fun x hx => ?_⟩
  have hx' := (mem_spinGenerators_mirrored_iff D t x).2 hx
  have hx₀' := (mem_spinGenerators_mirrored_iff D t x₀).2 hx₀
  obtain ⟨φ⟩ := SpinClass.joined_of_mem_spinGenerators (mirroredDiagram D) hx' hx₀'
  obtain ⟨hA, hB, hAB⟩ := DiagramClasses.isCurveFamily_and_crosses (mirroredDiagram D).isDiagram
    (a := (mirroredDiagram D).lower) (b := (mirroredDiagram D).upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hA hB hAB φ
  have hw := fun j => DiagramClasses.basepoint_notMem (mirroredDiagram D).isDiagram
    (a := (mirroredDiagram D).lower) (b := (mirroredDiagram D).upper) (fun _ _ => ⟨rfl, rfl⟩)
    (w' := fun _ => (mirroredDiagram D).basepoint) (fun _ => rfl) 0 j
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (fun j => (hw j).1) (fun j => (hw j).2) φ
  have e := hM' _ hx' _ hx₀' φ μ n hμ hn
  have e' := isRelativeGrading_mirrored D hM _ hx' _ hx₀' φ μ n hμ hn
  have h₀ := RationalGrading.gradingIndeterminacy_eq_zero hY (mirroredDiagram D) hg
    ((mirroredDiagram D).spinGenerators t)
  rw [show gradingIndeterminacyModel SymmetricProductSpace.mk (range ∘ (mirroredDiagram D).lower)
    (range ∘ (mirroredDiagram D).upper) (mirroredDiagram D).basepoint
      ((mirroredDiagram D).spinGenerators t) = 0 from h₀, Nat.cast_zero,
    Int.modEq_zero_iff] at e e'
  simp only [Equiv.symm_apply_apply] at e'
  rw [ha' _ hx', ha x hx, ha' _ hx₀', ha x₀ hx₀]
  have : ((M' (mirroredGenerator D x) - M' (mirroredGenerator D x₀) : ℤ) : ℚ) =
      ((-M x - -M x₀ : ℤ) : ℚ) := by rw [e, e']
  push_cast at this
  linarith

omit [TopologicalSpace.MetrizableSpace Y] in
/-- A bottom at a path is one number. -/
theorem hasBottom_unique (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) {D : AnalyticDiagram o}
    (hg : 0 < D.genus) {J : D.StructurePath} {d d' : ℚ}
        (h : CorrectionTerm.HasTowerBottom deg D t J d)
    (h' : CorrectionTerm.HasTowerBottom deg D t J d') : d = d' :=
  CorrectionTerm.HasTowerBottom.congr hY hY hg hg ⟨LinearEquiv.refl _ _, fun _ _ => Iff.rfl⟩ h h'

/-- **The defect is the sum of the bottoms**, where the infinity complex has one tower. -/
theorem HasDefect.eq_bottom_add (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {D : AnalyticDiagram o} (hg : 0 < D.genus) {δ d d' : ℚ} (h : HasDefect deg D t δ)
    (hinf : D.HoldsForGenericPath (HasInfinityTower D t))
    (hd : D.HoldsForGenericPath fun J => CorrectionTerm.HasTowerBottom deg D t J d)
    (hd' : (mirroredDiagram D).HoldsForGenericPath fun J =>
      CorrectionTerm.HasTowerBottom deg (mirroredDiagram D) t J d') : δ = d + d' := by
  have hmir : (mirroredDiagram D).HoldsForGenericPath fun J =>
      CorrectionTerm.HasTowerBottom deg (mirroredDiagram D) t J (δ - d) := by
    refine holdsForGenericPath_mirrored D (fun J hJ hgood => ?_) (holdsForGenericPath_and D hd hinf)
    obtain ⟨⟨M, a, hM, hb⟩, hsq, he⟩ := hgood
    refine ⟨fun y => -M ((mirroredGenerator D).symm y), δ - a,
      ⟨isRelativeGrading_mirrored D hM.1, fun y hy => ?_,
        hasTorsionChernClass_of_isRationalHomologySphere _ hY t⟩, ?_⟩
    · obtain ⟨x, rfl⟩ := (mirroredGenerator D).surjective y
      have hx := (mem_spinGenerators_mirrored_iff D t x).1 hy
      have := h x hx
      rw [hM.2 x hx] at this
      simp only [Equiv.symm_apply_apply]
      push_cast
      linarith
    · obtain ⟨⟨k, g, hk, hr, hne, e⟩, hlow⟩ := isLevelTowerBottom_mirrored hY D hg hJ hM.1 hsq he hb
      refine ⟨⟨k, g, hk, hr, hne, by linarith⟩, ?_⟩
      rintro q ⟨k', g', hk', hr', hne', rfl⟩
      have := hlow ⟨k', g', hk', hr', hne', rfl⟩
      linarith
  obtain ⟨J, h₁, h₂⟩ := exists_path _ (holdsForGenericPath_and _ hmir hd')
  have := hasBottom_unique (o := -o) hY (D := mirroredDiagram D) hg h₁ h₂
  linarith

/-- **The defect is an invariant**, where the infinity complexes have one tower. -/
theorem HasDefect.eq_of_diffeomorph {Y' : Type} [TopologicalSpace Y'] [T2Space Y']
    [CompactSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    [TopologicalSpace.MetrizableSpace Y']
    {o' : Manifold.Orientation (𝓡 3) Y'} {t' : Manifold.VectorFieldClass (𝓡 3) Y'}
    (hdeg : IsAbsoluteGrading deg)
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hY' : Manifold3.IsRationalHomologySphere (𝓡 3) Y') (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y')
    (hΦ : o.Preserves o' Φ) (ht : IsCarriedBy Φ t t') {D : AnalyticDiagram o} (hg : 0 < D.genus)
    {D' : AnalyticDiagram o'} (hg' : 0 < D'.genus)
    (hinf : D.HoldsForGenericPath (HasInfinityTower D t))
    (hinf' : D'.HoldsForGenericPath (HasInfinityTower D' t')) {δ δ' : ℚ}
    (h : HasDefect deg D t δ) (h' : HasDefect deg D' t' δ') : δ = δ' := by
  obtain ⟨d, hd⟩ := CorrectionTerm.exists_holdsForGenericPath_bottom hY hdeg D hg t
  obtain ⟨e, he⟩ := CorrectionTerm.exists_holdsForGenericPath_bottom
      hY hdeg (mirroredDiagram D) hg t
  obtain ⟨d', hd'⟩ := CorrectionTerm.exists_holdsForGenericPath_bottom hY' hdeg D' hg' t'
  obtain ⟨e', he'⟩ :=
    CorrectionTerm.exists_holdsForGenericPath_bottom hY' hdeg (mirroredDiagram D') hg' t'
  rw [h.eq_bottom_add hY hg hinf hd he, h'.eq_bottom_add hY' hg' hinf' hd' he',
    CorrectionTerm.bottom_eq_of_diffeomorph hdeg hY hY' Φ hΦ ht hg hg' (fun _ _ => rfl) hd hd',
    CorrectionTerm.bottom_eq_of_diffeomorph (o := -o) (o' := -o') (D := mirroredDiagram D)
      (D' := mirroredDiagram D') hdeg hY hY' Φ (Manifold.Orientation.preserves_neg_neg_iff.2 hΦ) ht
      hg hg' (fun _ _ => rfl) he he']

/-- **Vanishing spreads** to every diagram of a diffeomorphic manifold at the carried structure. -/
theorem HasDefect.zero_of_diffeomorph {Y' : Type} [TopologicalSpace Y'] [T2Space Y']
    [CompactSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    [TopologicalSpace.MetrizableSpace Y']
    {o' : Manifold.Orientation (𝓡 3) Y'} {t' : Manifold.VectorFieldClass (𝓡 3) Y'}
    (hdeg : IsAbsoluteGrading deg)
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hY' : Manifold3.IsRationalHomologySphere (𝓡 3) Y') (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y')
    (hΦ : o.Preserves o' Φ) (ht : IsCarriedBy Φ t t') {D : AnalyticDiagram o} (hg : 0 < D.genus)
    {D' : AnalyticDiagram o'} (hg' : 0 < D'.genus)
    (hinf : D.HoldsForGenericPath (HasInfinityTower D t))
    (hinf' : D'.HoldsForGenericPath (HasInfinityTower D' t'))
    (h : HasDefect deg D t 0) : HasDefect deg D' t' 0 := by
  obtain ⟨δ, hδ⟩ := exists_hasDefect (t := t') hdeg hY' D' hg'
  exact (h.eq_of_diffeomorph hdeg hY hY' Φ hΦ ht hg hg' hinf hinf' hδ) ▸ hδ

omit [TopologicalSpace.MetrizableSpace Y] in
/-- The bottom of every diagram of a manifold diffeomorphic to the three-sphere is zero. -/
theorem bottom_eq_zero_of_diffeomorph_sphere (hdeg : IsAbsoluteGrading deg)
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {D : AnalyticDiagram o} (hg : 0 < D.genus) {d : ℚ}
    (hd : D.HoldsForGenericPath fun J => CorrectionTerm.HasTowerBottom deg D t J d) : d = 0 := by
  obtain ⟨D', hg', hd'⟩ := exists_bottom_zero_of_diffeomorph_sphere hdeg o Φ t
  have hY := isRationalHomologySphere_of_homeomorph_sphere Φ.toHomeomorph
  exact CorrectionTerm.bottom_eq_of_diffeomorph hdeg hY hY (Diffeomorph.refl (𝓡 3) Y ∞)
    o.preserves_diffeomorph_refl (CorrectionTerm.isCarriedBy_refl t) hg hg' (fun _ _ => rfl) hd hd'

/-- **The defect vanishes** on a manifold diffeomorphic to the three-sphere. -/
theorem HasDefect.eq_zero_of_diffeomorph_sphere (hdeg : IsAbsoluteGrading deg)
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {D : AnalyticDiagram o} (hg : 0 < D.genus)
    (hinf : D.HoldsForGenericPath (HasInfinityTower D t)) {δ : ℚ} (h : HasDefect deg D t δ) :
    δ = 0 := by
  have hY := isRationalHomologySphere_of_homeomorph_sphere Φ.toHomeomorph
  obtain ⟨d, hd⟩ := CorrectionTerm.exists_holdsForGenericPath_bottom hY hdeg D hg t
  obtain ⟨e, he⟩ := CorrectionTerm.exists_holdsForGenericPath_bottom
      hY hdeg (mirroredDiagram D) hg t
  rw [h.eq_bottom_add hY hg hinf hd he, bottom_eq_zero_of_diffeomorph_sphere hdeg Φ hg hd,
    bottom_eq_zero_of_diffeomorph_sphere (o := -o) (D := mirroredDiagram D) hdeg Φ hg he,
    add_zero]

end FurtherProofs.DInvariant.FloerTheory.MirrorDegree

end
