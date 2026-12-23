/-
The complex structure that a point of Teichmüller space puts on the tangent spaces of the
irreducible locus.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Periods
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Tangent

/-!
# The rotation of harmonic classes

The tangent vectors of the irreducible locus at the class of `ρ` are the tangent cocycles at `ρ`
modulo coboundaries.  So every tangent vector is the class of the periods of exactly one twisted
holomorphic form, and multiplication of the forms by `√-1` is a complex structure on the tangent
space.

## Main results

* `FurtherTheory.Faithful.IsModuliAtlas.exists_isRotationBy`: the complex structure exists.
-/

open Complex Matrix Set FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- The conjugate of a twisted form is a twisted form for the conjugate representation. -/
theorem isAdjointDifferential_conjugate {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {ρ : IrreducibleRep g n d} {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : IsAdjointDifferential h ρ f) (k : specialUnitaryGroup (Fin n) ℂ) :
    IsAdjointDifferential h (conjugate k ρ) fun z => k.1 * f z * star k.1 := by
  have hk := star_mul_self_special k
  refine ⟨fun i j => ?_, fun z => ?_, fun x z => ?_⟩
  · simp only [Matrix.mul_apply]
    exact DifferentiableOn.fun_sum fun l _ => (DifferentiableOn.fun_sum fun m _ =>
      (hf.1 m l).const_mul _).mul_const _
  · beta_reduce
    rw [mul_assoc, trace_mul_comm, mul_assoc, hk, mul_one, hf.2.1 z]
  · rw [← Matrix.smul_mul, ← Matrix.mul_smul, hf.2.2 x z, holonomy_conjugate]
    simp only [star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star k.1) k.1, hk, one_mul, ← mul_assoc (star k.1) k.1, hk, one_mul]

/-- The periods of the conjugate of a twisted form are the conjugates. -/
theorem harmonicPeriod_conjugate {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {ρ : IrreducibleRep g n d} {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : IsAdjointDifferential h ρ f) (k : specialUnitaryGroup (Fin n) ℂ)
    (y : SurfaceGroupExtension g) :
    harmonicPeriod h hh (isAdjointDifferential_conjugate hf k) y =
      k.1 * harmonicPeriod h hh hf y * star k.1 :=
  segmentPeriod_conj (fun i j => (hf.1 i j).continuousOn)
    (by simp [UpperHalfPlane.upperHalfPlaneSet]) (UpperHalfPlane.im_pos _) k.1

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]

/-- Harmonic pairs of tangent vectors are the classes of the period pairs at any representation
over the point. -/
theorem isHarmonicPair_iff {ρ : IrreducibleRep g n d}
    {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hL : IsTangentMap ρ L) {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    (v w : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    IsHarmonicPair h hh ρ.toModuli v w ↔
      ∃ c c₁ : ρ.tangentCocycles, IsPeriodPair h hh c c₁ ∧ L c = v ∧ L c₁ = w := by
  constructor
  · rintro ⟨γ, γ', f, hγ, hγ', h0, hm, hf, hp, hp', rfl, rfl⟩
    obtain ⟨k, hk⟩ := toModuli_eq_iff.1 hm
    subst hk
    have e : ∀ γ : ℝ → IrreducibleRep g n d,
        (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (conjugate k (γ t)).toModuli) 0 (1 : ℝ) :
          EuclideanSpace ℝ (Fin (moduliDim g n))) =
        mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ) := fun γ =>
      congrArg (fun F : ℝ → irreducibleModuli g n d =>
        (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) F 0 (1 : ℝ) : EuclideanSpace ℝ (Fin (moduliDim g n))))
        (funext fun t => toModuli_conjugate k (γ t))
    have h1 := isSmoothRepCurve_conjugate hγ k
    have h1' := isSmoothRepCurve_conjugate hγ' k
    refine ⟨h1.velocityCocycle rfl, h1'.velocityCocycle (by rw [h0]),
      ⟨_, isAdjointDifferential_conjugate hf k, fun x => ?_, fun x => ?_⟩, ?_, ?_⟩
    · rw [harmonicPeriod_conjugate hh hf, ← hp]
      exact velocity_conjugate hγ k _
    · refine Eq.trans ?_ (harmonicPeriod_congr hh (isAdjointDifferential_conjugate hf.negStar k)
        _ (fun z _ => by simp [negStarDifferential]) _)
      rw [harmonicPeriod_conjugate hh hf.negStar, ← hp']
      exact velocity_conjugate hγ' k _
    · exact (hL.mfderiv_eq _ h1 rfl).symm.trans (e γ)
    · exact (hL.mfderiv_eq _ h1' (by rw [h0])).symm.trans (e γ')
  · rintro ⟨c, c₁, ⟨f, hf, h1, h2⟩, rfl, rfl⟩
    obtain ⟨γ, hγ, rfl, hv⟩ := exists_curve ρ c
    obtain ⟨γ', hγ', h0, hv'⟩ := exists_curve _ c₁
    refine ⟨γ, γ', f, hγ, hγ', h0.symm, rfl, hf, fun x => by rw [hv, h1], fun x => by
      rw [hv', h2], ?_, ?_⟩
    · rw [hL.mfderiv_eq γ hγ rfl]
      exact congrArg L (Subtype.ext hv.symm)
    · rw [hL.mfderiv_eq γ' hγ' h0]
      exact congrArg L (Subtype.ext hv'.symm)

/-- The complex structure at the class of a representation exists: the rotation of the harmonic
classes by `-*`. -/
theorem exists_isRotationBy (hg : 2 ≤ g) {ρ : IrreducibleRep g n d}
    {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hL : IsTangentMap ρ L) {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    ∃ J, IsRotationBy (IsHarmonicPair h hh ρ.toModuli) J := by
  have hiff := isHarmonicPair_iff hL hh
  have hadd : ∀ v w v' w', IsHarmonicPair h hh ρ.toModuli v w →
      IsHarmonicPair h hh ρ.toModuli v' w' →
      IsHarmonicPair h hh ρ.toModuli (v + v') (w + w') := by
    simp only [hiff]
    rintro _ _ _ _ ⟨c, c₁, hc, rfl, rfl⟩ ⟨c', c₁', hc', rfl, rfl⟩
    exact ⟨_, _, hc.add hc', map_add L _ _, map_add L _ _⟩
  have hsmul : ∀ (r : ℝ) v w, IsHarmonicPair h hh ρ.toModuli v w →
      IsHarmonicPair h hh ρ.toModuli (r • v) (r • w) := by
    simp only [hiff]
    rintro r _ _ ⟨c, c₁, hc, rfl, rfl⟩
    exact ⟨_, _, hc.smul r, map_smul L _ _, map_smul L _ _⟩
  have hrot : ∀ v w, IsHarmonicPair h hh ρ.toModuli v w →
      IsHarmonicPair h hh ρ.toModuli w (-v) := by
    simp only [hiff]
    rintro _ _ ⟨c, c₁, hc, rfl, rfl⟩
    exact ⟨_, _, hc.rotate, rfl, map_neg L _⟩
  have huniq : ∀ v w w', IsHarmonicPair h hh ρ.toModuli v w →
      IsHarmonicPair h hh ρ.toModuli v w' → w = w' := fun v w w' hw hw' => by
    have h0 := hadd _ _ _ _ hw (hsmul (-1) _ _ hw')
    rw [hiff] at h0
    obtain ⟨c, c₁, hc, hv, hw0⟩ := h0
    rw [hc.eq_zero hg ((hL.eq_zero_iff c).1 (by rw [hv]; simp)), map_zero] at hw0
    simpa [sub_eq_zero, ← sub_eq_add_neg] using hw0.symm
  have htot : ∀ v, ∃ w, IsHarmonicPair h hh ρ.toModuli v w := fun v => by
    obtain ⟨c, rfl⟩ := hL.surjective v
    obtain ⟨c', c₁, hc, hb⟩ := exists_isPeriodPair hg hh c
    refine ⟨L c₁, (hiff _ _).2 ⟨c', c₁, hc, ?_, rfl⟩⟩
    rw [eq_comm, ← sub_eq_zero, ← map_sub, hL.eq_zero_iff]
    exact hb
  choose J hJ using htot
  let J' : EuclideanSpace ℝ (Fin (moduliDim g n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) :=
    { toFun := J
      map_add' := fun v w => huniq _ _ _ (hJ _) (hadd _ _ _ _ (hJ v) (hJ w))
      map_smul' := fun r v => huniq _ _ _ (hJ _) (hsmul r _ _ (hJ v)) }
  exact ⟨J'.toContinuousLinearMap, fun v => huniq _ _ _ (hJ _) (hrot _ _ (hJ v)),
    fun v => ⟨_, hJ v⟩, fun v w hw => huniq _ _ _ (hJ v) hw⟩

/-- **The complex structure of a point of Teichmüller space exists**, for every moduli atlas. -/
theorem IsModuliAtlas.exists_isRotationBy
    [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] (hA : IsModuliAtlas g n d)
    (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    (m : irreducibleModuli g n d) : ∃ J, IsRotationBy (IsHarmonicPair h hh m) J := by
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap (by lia) ρ
  exact Faithful.exists_isRotationBy hg hL hh

end FurtherTheory.Faithful
