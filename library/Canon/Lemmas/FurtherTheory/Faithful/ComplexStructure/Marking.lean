/-
The complex structures on the irreducible locus depend only on the point of Teichmüller space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Rotation

/-!
# Two markings of one point

Two markings of one point of Teichmüller space are moved to each other by a Moebius transformation.
The pullback of twisted holomorphic forms under it changes the periods by a coboundary, so the two
complex structures on the tangent spaces of the irreducible locus are equal.

## Main results

* `FurtherTheory.Faithful.exists_moebius_comm`
* `FurtherTheory.Faithful.isRotationBy_congr`
-/

open Complex Matrix Set FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- Two markings of one point of Teichmüller space are moved to each other by a Moebius
transformation. -/
theorem exists_moebius_comm (e : SameMarkedStructure h h') :
    ∃ a : SL(2, ℝ), ∀ x, ∀ z ∈ upperHalfPlaneSet,
      moebius (markedGenerator h' x) (moebius a z) =
        moebius a (moebius (markedGenerator h x) z) := by
  obtain ⟨-, -, b, hb⟩ := e
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ b
  refine ⟨a, fun x z hz => ?_⟩
  have hx : QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) (a * markedGenerator h x) =
      QuotientGroup.mk' _ (markedGenerator h' x * a) := by
    have := hb (PresentedGroup.of (some x))
    rw [eq_mul_inv_iff_mul_eq] at this
    rw [map_mul, map_mul]
    exact this.symm
  obtain ⟨c, hc, hac⟩ := (QuotientGroup.mk'_eq_mk' _).1 hx
  obtain ⟨r, hr, hrc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hc
  have h0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by rintro rfl; simp at hr)
  have hcz : moebius c z = z := by
    have h1 : ∀ i j, (c i j : ℂ) = (Matrix.scalar (Fin 2) r i j : ℝ) := fun i j => by rw [hrc]
    simp [moebius, h1, h0]
  rw [← moebius_mul _ _ hz, ← moebius_mul _ _ hz, ← hac, moebius_mul _ _ hz, hcz]

/-- The pullback of the matrix-valued form `f dz` under the transformation `a`. -/
def pullbackForm (a : SL(2, ℝ)) (f : ℂ → Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  deriv (moebius a) z • f (moebius a z)

variable {ρ : IrreducibleRep g n d} {a : SL(2, ℝ)} {f : ℂ → Matrix (Fin n) (Fin n) ℂ}

/-- The pullback of a twisted form is twisted for the other marking. -/
theorem isAdjointDifferential_pullbackForm
    (ha : ∀ x, ∀ z ∈ upperHalfPlaneSet,
      moebius (markedGenerator h' x) (moebius a z) = moebius a (moebius (markedGenerator h x) z))
    (hf : IsAdjointDifferential h' ρ f) : IsAdjointDifferential h ρ (pullbackForm a f) := by
  have hdiv : ∀ (k : SurfaceGroupExtension g →* SL(2, ℝ)) x (z : UpperHalfPlane),
      (automorphyFactor (markedGenerator k x) z ^ 2)⁻¹ = deriv (moebius (markedGenerator k x)) z :=
    fun k x z => (hasDerivAt_moebius _ z.im_pos).deriv.symm
  refine ⟨fun i j => ?_, fun z => ?_, fun x z => ?_⟩
  · exact ((differentiableOn_halfPlane_moebius a).deriv isOpen_upperHalfPlaneSet).mul
      ((hf.1 i j).comp (differentiableOn_halfPlane_moebius a) fun z hz => moebius_mem a hz)
  · have := hf.2.1 (a • z)
    rw [← moebius_coe] at this
    rw [pullbackForm, trace_smul, this, smul_zero]
  · have hchain : deriv (moebius (markedGenerator h' x)) (moebius a z) * deriv (moebius a) z =
        deriv (moebius a) (moebius (markedGenerator h x) z) *
          deriv (moebius (markedGenerator h x)) z := by
      rw [← deriv_comp _ (differentiableAt_moebius _ (moebius_mem a z.im_pos))
        (differentiableAt_moebius a z.im_pos),
        ← deriv_comp _ (differentiableAt_moebius a (moebius_mem _ z.im_pos))
        (differentiableAt_moebius _ z.im_pos)]
      exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem
        (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos) fun w hw => ha x w hw)
    have hfx := hf.2.2 x (a • z)
    rw [hdiv, coe_markedGenerator_smul, ← moebius_coe] at hfx
    rw [hdiv, coe_markedGenerator_smul, pullbackForm, pullbackForm, smul_smul, mul_comm,
      ← hchain, ← ha x z z.im_pos, mul_comm, ← smul_smul, hfx, Matrix.mul_smul, Matrix.smul_mul]

/-- The composite of a primitive with a transformation is a primitive of the pullback. -/
theorem dz_comp_moebius (a : SL(2, ℝ)) {P : ℂ → EuclideanSpace ℂ (Fin n × Fin n)}
    (hP : ContDiffOn ℝ ∞ P upperHalfPlaneSet)
    (hd : ∀ w ∈ upperHalfPlaneSet, dz P w = toVec (f w) ∧ dzbar P w = -toVec (star (f w)))
    {w : ℂ} (hw : w ∈ upperHalfPlaneSet) :
    dz (P ∘ moebius a) w = toVec (pullbackForm a f w) ∧
      dzbar (P ∘ moebius a) w = -toVec (star (pullbackForm a f w)) := by
  refine dz_eq_of_hasFDerivAt (((hP.differentiableOn (by simp)).differentiableAt
    (isOpen_upperHalfPlaneSet.mem_nhds (moebius_mem a hw))).hasFDerivAt.comp w
      ((differentiableAt_moebius a hw).restrictScalars ℝ).hasFDerivAt) fun v => ?_
  have hv : fderiv ℝ (moebius a) w v = v * deriv (moebius a) w := by
    rw [(differentiableAt_moebius a hw).fderiv_restrictScalars ℝ,
      ContinuousLinearMap.coe_restrictScalars', fderiv_eq_smul_deriv, smul_eq_mul]
  rw [ContinuousLinearMap.comp_apply, hv, fderiv_apply_eq_dz, (hd _ (moebius_mem a hw)).1,
    (hd _ (moebius_mem a hw)).2]
  simp [pullbackForm, smul_smul, star_smul]

/-- **The periods of the pullback** of a twisted form differ from those of the form by a
coboundary. -/
theorem isCoboundary_sub_of_pullbackForm
    (ha : ∀ x, ∀ z ∈ upperHalfPlaneSet,
      moebius (markedGenerator h' x) (moebius a z) = moebius a (moebius (markedGenerator h x) z))
    (hh : IsTeichmullerPoint h) (hh' : IsTeichmullerPoint h') (hf : IsAdjointDifferential h' ρ f)
    {c c' : ρ.tangentCocycles}
    (hc : ∀ x, c.1 (FreeGroup.of x) = harmonicPeriod h' hh' hf (PresentedGroup.of (some x)))
    (hc' : ∀ x, c'.1 (FreeGroup.of x) = harmonicPeriod h hh
      (isAdjointDifferential_pullbackForm ha hf) (PresentedGroup.of (some x))) :
    IsCoboundary (c - c') := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨P, hP, hP0, hPk, hPd, hPe⟩ := exists_skewPrimitive hh' hf
  refine isCoboundary_of_generators (hPk (moebius a I))
    (trace_primitive_eq_zero hP hPd hP0 hf.2.1 (moebius_mem a hI)) fun x => ?_
  have hper : harmonicPeriod h hh (isAdjointDifferential_pullbackForm ha hf)
      (PresentedGroup.of (some x)) =
      toVec.symm (P (moebius a (moebius (markedGenerator h x) I)) - P (moebius a I)) :=
    (segmentPeriod_eq_sub (hP.comp (contDiffOn_moebius a) fun z hz => moebius_mem a hz)
      (fun w hw => dz_comp_moebius a hP hPd hw) hI (UpperHalfPlane.im_pos _)).trans (by
        rw [← moebius_coe]; rfl)
  obtain ⟨X, hX⟩ := toVec.surjective (P (moebius a I))
  change c.1 _ - c'.1 _ = _
  rw [hc, hc', hper, ← ha x I hI, hPe x _ (moebius_mem a hI), ← hX, show (PresentedGroup.of x :
    RelatorGroup g) = PresentedGroup.mk _ (FreeGroup.of x) from rfl, adjointRep_mk]
  simp only [map_sub, map_add, LinearEquiv.symm_apply_apply]
  abel

/-- Period pairs of two markings of one point agree up to coboundaries. -/
theorem IsPeriodPair.exists_congr (hg : 2 ≤ g) (e : SameMarkedStructure h h')
    {c c₁ : ρ.tangentCocycles} (hc : IsPeriodPair h' e.2.1 c c₁) :
    ∃ c' c₁' : ρ.tangentCocycles, IsPeriodPair h e.1 c' c₁' ∧ IsCoboundary (c - c') ∧
      IsCoboundary (c₁ - c₁') := by
  obtain ⟨a, ha⟩ := exists_moebius_comm e
  obtain ⟨f, hf, h1, h2⟩ := hc
  have hf' := isAdjointDifferential_pullbackForm ha hf
  obtain ⟨c', hc'⟩ := exists_periodCocycle hg e.1 hf'
  obtain ⟨c₁', hc₁'⟩ := exists_periodCocycle hg e.1 hf'.negStar
  have h1' : ∀ x, c'.1 (FreeGroup.of x) = harmonicPeriod h e.1 hf' (PresentedGroup.of (some x)) :=
    fun x => by rw [hc', FreeGroup.map.of]; rfl
  have h2' : ∀ x, c₁'.1 (FreeGroup.of x) =
      harmonicPeriod h e.1 hf'.negStar (PresentedGroup.of (some x)) :=
    fun x => by rw [hc₁', FreeGroup.map.of]; rfl
  refine ⟨c', c₁', ⟨_, hf', h1', h2'⟩, isCoboundary_sub_of_pullbackForm ha e.1 e.2.1 hf h1 h1',
    isCoboundary_sub_of_pullbackForm ha e.1 e.2.1 hf.negStar h2 fun x => ?_⟩
  rw [h2']
  exact harmonicPeriod_congr e.1 _ _ (fun z _ => smul_comm I (deriv (moebius a) z) _) _

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]

/-- **The complex structure depends only on the point of Teichmüller space.** -/
theorem isRotationBy_congr (hg : 2 ≤ g)
    {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hL : IsTangentMap ρ L) (e : SameMarkedStructure h h') {J J'}
    (hJ : IsRotationBy (IsHarmonicPair h e.1 ρ.toModuli) J)
    (hJ' : IsRotationBy (IsHarmonicPair h' e.2.1 ρ.toModuli) J') : J = J' := by
  ext1 v
  obtain ⟨w, hw⟩ := hJ'.2.1 v
  rw [hJ'.2.2 v w hw]
  obtain ⟨c, c₁, hc, rfl, rfl⟩ := (isHarmonicPair_iff hL e.2.1 v w).1 hw
  obtain ⟨c', c₁', hc', h1, h2⟩ := hc.exists_congr hg e
  rw [← hL.eq_zero_iff, map_sub, sub_eq_zero] at h1 h2
  exact hJ.2.2 _ _ ((isHarmonicPair_iff hL e.1 _ _).2 ⟨c', c₁', hc', h1.symm, h2.symm⟩)

end FurtherTheory.Faithful
