/-
Holomorphic coordinates of the moduli space of flat SU(n)-connections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.CoefficientFamily
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Trivialisation
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Atlas
import Canon.Lemmas.Disproofs.HitchinConnection.RawDeriv

/-!
# Holomorphic coordinates of the moduli space

The complex structure of a point of Teichmüller space on the irreducible locus of the moduli space
of flat `SU(n)`-connections has local holomorphic coordinates, which depend smoothly on the point of
Teichmüller space.

## Main results

* `FurtherTheory.Faithful.exists_holomorphicFamily`: holomorphic functions whose derivatives
  separate the tangent vectors.
-/

open Complex Matrix Set Filter Topology FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
  Disproofs
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

/-- The derivative of a map into continuous functions, by the derivatives of its values. -/
theorem rawDeriv_continuousMap {E M K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace K] [CompactSpace K] {n : ℕ}
    {B : M → C(K, EuclideanSpace ℂ (Fin n × Fin n))} {m : M}
    (hB : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, C(K, EuclideanSpace ℂ (Fin n × Fin n))) B m) {z : K}
    {G : M → Matrix (Fin n) (Fin n) ℂ} (hG : ∀ᶠ m' in 𝓝 m, B m' z = toVec (G m')) (v : E) :
    rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, C(K, EuclideanSpace ℂ (Fin n × Fin n))) B m v z =
      toVec (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) G m v) := by
  let L : C(K, EuclideanSpace ℂ (Fin n × Fin n)) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    ((LinearMap.toContinuousLinearMap (𝕜 := ℂ) toVec.symm.toLinearMap).restrictScalars ℝ) ∘L
      ContinuousMap.evalCLM ℝ z
  have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (fun m' => L (B m')) m _ :=
    L.hasMFDerivAt.comp m hB.hasMFDerivAt
  have h2 := h1.congr_of_eventuallyEq (f₁ := G) (hG.mono fun m' hm' => by
    simp [L, hm'])
  have h3 : rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) G m v =
      L (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, C(K, EuclideanSpace ℂ (Fin n × Fin n))) B m v) :=
    congrArg (fun T : E →L[ℝ] Matrix (Fin n) (Fin n) ℂ => T v) h2.mfderiv
  rw [h3]
  exact (toVec.apply_symm_apply _).symm

/-- A matrix function is smooth when its entries are. -/
theorem contMDiffAt_matrix {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {n : ℕ} {f : M → Matrix (Fin n) (Fin n) ℂ} {p : M}
    (h : ∀ i j, ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun q => f q i j) p) :
    ContMDiffAt J 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ f p := by
  have e : f = fun q => ∑ i, ∑ j, f q i j • Matrix.single i j (1 : ℂ) := funext fun q => by
    refine (matrix_eq_sum_single (f q)).trans ?_
    simp [Matrix.smul_single]
  rw [e]
  exact ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ =>
    ((LinearMap.toSpanSingleton ℂ _ (Matrix.single i j (1 : ℂ))).restrictScalars
      ℝ).toContinuousLinearMap.contMDiff.contMDiffAt.comp p (h i j)

/-- The derivative of a holomorphic function along a family with constant first component. -/
theorem rawDeriv_comp_snd {E M A₁ A₂ F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup A₁] [NormedSpace ℂ A₁]
    [NormedAddCommGroup A₂] [NormedSpace ℂ A₂] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {C : M → A₁ × A₂} {ζ : A₁ × A₂ → F} {m : M}
    (hC : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, A₁ × A₂) C m)
    (hconst : ∀ᶠ m' in 𝓝 m, (C m').1 = (C m).1) (hζ : DifferentiableAt ℂ ζ (C m)) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, A₂) (fun m' => (C m').2) m ∧ ∀ v,
      rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, F) (fun m' => ζ (C m')) m v =
        fderiv ℂ ζ (C m) (0, rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, A₂) (fun m' => (C m').2) m v) := by
  refine ⟨((ContinuousLinearMap.snd ℝ A₁ A₂).hasMFDerivAt.comp m
    hC.hasMFDerivAt).mdifferentiableAt, fun v => ?_⟩
  have h1 := ((hζ.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp m hC.hasMFDerivAt).mfderiv
  have h2 : rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, A₂) (fun m' => (C m').2) m v =
      (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, A₁ × A₂) C m v).2 :=
    congrArg (fun T : E →L[ℝ] A₂ => T v)
      ((ContinuousLinearMap.snd ℝ A₁ A₂).hasMFDerivAt.comp m hC.hasMFDerivAt).mfderiv
  have h3 : (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, A₁ × A₂) C m v).1 = 0 := by
    have h4 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, A₁) (fun m' => (C m').1) m (0 : E →L[ℝ] A₁) :=
      (hasMFDerivAt_const (C m).1 m).congr_of_eventuallyEq hconst
    have h5 := hasMFDerivAt_unique
      ((ContinuousLinearMap.fst ℝ A₁ A₂).hasMFDerivAt.comp m hC.hasMFDerivAt) h4
    exact congrArg (fun T : E →L[ℝ] A₁ => T v) h5
  refine (congrArg (fun T : E →L[ℝ] F => T v) h1).trans ?_
  rw [h2, ← h3]
  rfl

variable {g n : ℕ} {d : ZMod n}
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]

/-- **The derivative of a gauge invariant function of the connection forms** along a tangent vector
is its value at the pullback of the twisted holomorphic form of the vector. -/
theorem exists_formFunction (hA : IsModuliAtlas g n d) (hg : 2 ≤ g)
    {h h₀ : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {ι : RelatorGroup g →* SL(2, ℝ)}
    (hι : ∀ v, ι (PresentedGroup.mk _ v) = FreeGroup.lift (markedGenerator h₀) v) {χ : ℂ → ℝ}
    (hχ : IsCutoff ι χ) {w : ℂ → ℂ} (hw : ContDiffOn ℝ ∞ w upperHalfPlaneSet)
    (hwU : ∀ z ∈ upperHalfPlaneSet, w z ∈ upperHalfPlaneSet ∧ 0 < (fderiv ℝ w z).det)
    (hwe : ∀ v, ∀ z ∈ upperHalfPlaneSet, w (moebius (FreeGroup.lift (markedGenerator h₀) v) z) =
      moebius (FreeGroup.lift (markedGenerator h) v) (w z))
    {F : irreducibleModuli g n d → IrreducibleRep g n d} {ρ₀ : IrreducibleRep g n d}
    {m : irreducibleModuli g n d}
    (hF : ∀ᶠ m' in 𝓝 m, (F m').toModuli = m' ∧ IsSmoothFamilyAt (𝓡 (moduliDim g n)) F m')
    {u : irreducibleModuli g n d → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hu : ∀ z ∈ upperHalfPlaneSet, ContMDiffAt ((𝓡 (moduliDim g n)).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞
      (fun x : irreducibleModuli g n d × ℂ => u x.1 x.2) (m, z))
    (hu1 : ∀ z ∈ upperHalfPlaneSet, IsUnit (u m z))
    (hue : ∀ᶠ m' in 𝓝 m, ∀ v, ∀ z ∈ upperHalfPlaneSet,
      u m' (moebius (FreeGroup.lift (markedGenerator h₀) v) z) =
        (F m').holonomy v * u m' z * star (ρ₀.holonomy v))
    (hab : IsConnectionForm ι (adjointRep ρ₀) (fun z => conj (dzbar w z / dz w z))
      fun z => toVec ((u m z)⁻¹ * dzAlong w (u m) z))
    {J} (hJ : IsRotationBy (IsHarmonicPair h hh m) J)
    {B : irreducibleModuli g n d → C(tsupport χ, EuclideanSpace ℂ (Fin n × Fin n))}
    [CompactSpace (tsupport χ)]
    (hB : MDifferentiableAt (𝓡 (moduliDim g n))
      𝓘(ℝ, C(tsupport χ, EuclideanSpace ℂ (Fin n × Fin n))) B m)
    (hBv : ∀ᶠ m' in 𝓝 m, ∀ z, B m' z = toVec ((u m' z)⁻¹ * dzAlong w (u m') z)) {N : ℕ}
    {T : C(tsupport χ, EuclideanSpace ℂ (Fin n × Fin n)) → Fin N → ℂ}
    (hTs : ∀ a b, T (a - b) = T a - T b)
    (hT : ∀ Z ∈ equivariantMaps ι (adjointRep ρ₀),
      ∀ β : C(tsupport χ, EuclideanSpace ℂ (Fin n × Fin n)),
        (∀ z : tsupport χ, β z = dz Z z - conj (dzbar w z / dz w z) • dzbar Z z +
          matrixProduct n (toVec ((u m z)⁻¹ * dzAlong w (u m) z)) (Z z) -
            matrixProduct n (Z z) (toVec ((u m z)⁻¹ * dzAlong w (u m) z))) → T β = 0) :
    ∃ f : EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ → Matrix (Fin n) (Fin n) ℂ,
      (∀ v, IsAdjointDifferential h (F m) (f v)) ∧
      (∀ v, ∀ z ∈ upperHalfPlaneSet, f (J v) z = I • f v z) ∧
      (∀ v, (∀ z ∈ upperHalfPlaneSet, f v z = 0) → v = 0) ∧
      ∀ v, ∃ Φ : C(tsupport χ, EuclideanSpace ℂ (Fin n × Fin n)),
        (∀ z : tsupport χ, Φ z = toVec (dzAlong w w z • ((u m z)⁻¹ * f v (w z) * u m z))) ∧
        T (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, C(tsupport χ, EuclideanSpace ℂ (Fin n × Fin n)))
          B m v) = T Φ := by
  obtain ⟨f, hf, hfJ, hf0, hfZ⟩ := exists_harmonicVariation (h₀ := h₀) hA hg hh hw hwU
    (fun x z hz => by simpa using hwe (FreeGroup.of x) z hz) hF hu hu1
    (hue.mono fun m' hm' x z hz => by simpa using hm' (FreeGroup.of x) z hz) hJ
  refine ⟨f, hf, hfJ, hf0, fun v => ?_⟩
  obtain ⟨Z, hZ, hZe, hZd⟩ := hfZ v
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℂ] EuclideanSpace ℂ (Fin n × Fin n) :=
    LinearMap.toContinuousLinearMap toVec.toLinearMap
  have hZv : (fun z => toVec (Z z)) ∈ equivariantMaps ι (adjointRep ρ₀) := by
    refine ⟨fun γ z hz => ?_, (L.restrictScalars ℝ).contDiff.comp_contDiffOn hZ⟩
    obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective _ γ
    beta_reduce
    rw [hι, hZe x z hz, adjointRep_mk, Pi.zero_apply, zero_add]
  have hμ := isSchurProduct_matrixProduct ρ₀
  obtain ⟨β, hβ⟩ := hχ.exists_continuousMap ((hab.map_mem hμ hZv).2.sub
    (contDiffOn_product (matrixProduct n) hZv.2 hab.mem.2)).continuousOn
  refine ⟨rawDeriv (𝓡 (moduliDim g n))
    𝓘(ℝ, C(tsupport χ, EuclideanSpace ℂ (Fin n × Fin n))) B m v - β, fun z => ?_, ?_⟩
  · have hz := hχ.tsupport_subset z.2
    have h1 := rawDeriv_continuousMap hB (z := z) (hBv.mono fun m' hm' => hm' z) v
    have h2 := dz_clm L ((hZ.differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz))
    have h3 : rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)
      (fun m' => (u m' z)⁻¹ * dzAlong w (u m') z) m v = _ := hZd z hz
    have h4 : β z = toVec (dzAlong w Z z + (u m z)⁻¹ * dzAlong w (u m) z * Z z -
        Z z * ((u m z)⁻¹ * dzAlong w (u m) z)) := by
      refine (hβ z).trans ?_
      change dz (fun z => L (Z z)) z - conj (dzbar w z / dz w z) • dzbar (fun z => L (Z z)) z +
        matrixProduct n _ _ - matrixProduct n _ _ = _
      rw [h2.1, h2.2, matrixProduct_apply, matrixProduct_apply,
        show dzAlong w Z z = dz Z z - conj (dzbar w z / dz w z) • dzbar Z z from rfl]
      simp [L]
    rw [ContinuousMap.sub_apply, h1, h3, h4, ← map_sub]
    refine congrArg toVec ?_
    abel
  · rw [hTs, hT _ hZv β hβ, sub_zero]

/-- **The derivative of gauge invariant coordinates** along a tangent vector is their derivative at
the pullback of the twisted holomorphic form of the vector. -/
theorem exists_coordinateDerivative (hA : IsModuliAtlas g n d) (hg : 2 ≤ g)
    {h h₀ : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {ι : RelatorGroup g →* SL(2, ℝ)}
    (hι : ∀ v, ι (PresentedGroup.mk _ v) = FreeGroup.lift (markedGenerator h₀) v) {χ : ℂ → ℝ}
    (hχ : IsCutoff ι χ) {w : ℂ → ℂ} (hw : ContDiffOn ℝ ∞ w upperHalfPlaneSet)
    (hwU : ∀ z ∈ upperHalfPlaneSet, w z ∈ upperHalfPlaneSet ∧ 0 < (fderiv ℝ w z).det)
    (hwe : ∀ v, ∀ z ∈ upperHalfPlaneSet, w (moebius (FreeGroup.lift (markedGenerator h₀) v) z) =
      moebius (FreeGroup.lift (markedGenerator h) v) (w z))
    {F : irreducibleModuli g n d → IrreducibleRep g n d} {ρ₀ : IrreducibleRep g n d}
    {m : irreducibleModuli g n d}
    (hF : ∀ᶠ m' in 𝓝 m, (F m').toModuli = m' ∧ IsSmoothFamilyAt (𝓡 (moduliDim g n)) F m')
    {u : irreducibleModuli g n d → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hu : ∀ z ∈ upperHalfPlaneSet, ContMDiffAt ((𝓡 (moduliDim g n)).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞
      (fun x : irreducibleModuli g n d × ℂ => u x.1 x.2) (m, z))
    (hu1 : ∀ z ∈ upperHalfPlaneSet, IsUnit (u m z))
    (hue : ∀ᶠ m' in 𝓝 m, ∀ v, ∀ z ∈ upperHalfPlaneSet,
      u m' (moebius (FreeGroup.lift (markedGenerator h₀) v) z) =
        (F m').holonomy v * u m' z * star (ρ₀.holonomy v))
    {J} (hJ : IsRotationBy (IsHarmonicPair h hh m) J) [CompactSpace (tsupport χ)]
    {C : irreducibleModuli g n d →
      C(tsupport χ, ℂ) × C(tsupport χ, EuclideanSpace ℂ (Fin n × Fin n))}
    (hC : MDifferentiableAt (𝓡 (moduliDim g n))
      𝓘(ℝ, C(tsupport χ, ℂ) × C(tsupport χ, EuclideanSpace ℂ (Fin n × Fin n))) C m)
    (hCv : ∀ᶠ m' in 𝓝 m, ∀ z : tsupport χ, (C m').1 z = conj (dzbar w z / dz w z) ∧
      (C m').2 z = toVec ((u m' z)⁻¹ * dzAlong w (u m') z)) {N : ℕ}
    {ζ : C(tsupport χ, ℂ) × C(tsupport χ, EuclideanSpace ℂ (Fin n × Fin n)) → Fin N → ℂ}
    (hζ : DifferentiableAt ℂ ζ (C m))
    (hζ0 : ∀ ν b, IsConnectionForm ι (adjointRep ρ₀) ν b →
      (∀ z, (C m).1 z = ν z ∧ (C m).2 z = b z) → ∀ Z ∈ equivariantMaps ι (adjointRep ρ₀),
        ∀ β : C(tsupport χ, EuclideanSpace ℂ (Fin n × Fin n)),
          (∀ z, β z = dz Z z - ν z • dzbar Z z + matrixProduct n (b z) (Z z) -
            matrixProduct n (Z z) (b z)) → fderiv ℂ ζ (C m) (0, β) = 0) :
    ∃ f : EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ → Matrix (Fin n) (Fin n) ℂ,
      (∀ v, IsAdjointDifferential h (F m) (f v)) ∧
      (∀ v, ∀ z ∈ upperHalfPlaneSet, f (J v) z = I • f v z) ∧
      (∀ v, (∀ z ∈ upperHalfPlaneSet, f v z = 0) → v = 0) ∧
      ∀ v, ∃ Φ : C(tsupport χ, EuclideanSpace ℂ (Fin n × Fin n)),
        (∀ z : tsupport χ, Φ z = toVec (dzAlong w w z • ((u m z)⁻¹ * f v (w z) * u m z))) ∧
        rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) (fun m => ζ (C m)) m v =
          fderiv ℂ ζ (C m) (0, Φ) := by
  have hum : ContDiffOn ℝ ∞ (u m) upperHalfPlaneSet := fun z hz =>
    (ContMDiffAt.comp (f := fun z => (m, z)) z (hu z hz)
      (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt.contDiffWithinAt
  have hab := isConnectionForm_of_equivariant hι hw hwU hwe hum hu1 hue.self_of_nhds
  have hconst : ∀ᶠ m' in 𝓝 m, (C m').1 = (C m).1 := hCv.mono fun m' hm' =>
    ContinuousMap.ext fun z => (hm' z).1.trans (hCv.self_of_nhds z).1.symm
  obtain ⟨hB, hd⟩ := @rawDeriv_comp_snd (EuclideanSpace ℝ (Fin (moduliDim g n)))
    (irreducibleModuli g n d) C(tsupport χ, ℂ) C(tsupport χ, EuclideanSpace ℂ (Fin n × Fin n))
    (Fin N → ℂ) _ _ _ _ _ _ _ _ _ _ C ζ m hC hconst hζ
  obtain ⟨T, hT⟩ : ∃ T : C(tsupport χ, EuclideanSpace ℂ (Fin n × Fin n)) → Fin N → ℂ,
      ∀ β, T β = fderiv ℂ ζ (C m) (0, β) := ⟨_, fun _ => rfl⟩
  have hTs : ∀ a b, T (a - b) = T a - T b := fun a b => by
    rw [hT, hT, hT, ← map_sub, Prod.mk_sub_mk, sub_zero]
  obtain ⟨f, hf, hfJ, hf0, hfT⟩ := exists_formFunction hA hg hh hι hχ hw hwU hwe hF hu hu1 hue hab
    hJ hB (hCv.mono fun m' hm' z => (hm' z).2) hTs fun Z hZ β hβ =>
      (hT β).trans (hζ0 _ _ hab hCv.self_of_nhds Z hZ β hβ)
  refine ⟨f, hf, hfJ, hf0, fun v => ?_⟩
  obtain ⟨Φ, h1, h2⟩ := hfT v
  exact ⟨Φ, h1, (hd v).trans ((hT _).symm.trans (h2.trans (hT Φ)))⟩

/-- **Holomorphic functions on the moduli space**, for a smooth family of points of Teichmüller
space: near every point there are functions, smooth in all variables and holomorphic for the complex
structures, whose derivatives at the point separate the tangent vectors. -/
theorem exists_holomorphicFamily (hA : IsModuliAtlas g n d) (hg : 2 ≤ g) {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {c : P → SurfaceGroupExtension g →* SL(2, ℝ)} {q₀ : P}
    (hc : ∀ᶠ q in 𝓝 q₀, IsTeichmullerPoint (c q))
    (hcs : ∀ᶠ q in 𝓝 q₀, ∀ x i j, ContDiffAt ℝ ∞ (fun p => (markedGenerator (c p) x).1 i j) q)
    (m₀ : irreducibleModuli g n d) :
    ∃ (N : ℕ) (ζ : P × irreducibleModuli g n d → Fin N → ℂ), (∀ᶠ x in 𝓝 (q₀, m₀),
      ContMDiffAt (𝓘(ℝ, P).prod (𝓡 (moduliDim g n))) 𝓘(ℝ, Fin N → ℂ) ∞ ζ x ∧
      ∀ (hh : IsTeichmullerPoint (c x.1)) (J),
        IsRotationBy (IsHarmonicPair (c x.1) hh x.2) J → ∀ v,
          rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) (fun m => ζ (x.1, m)) x.2 (J v) =
            I • rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) (fun m => ζ (x.1, m)) x.2 v) ∧
      ∀ v, rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) (fun m => ζ (q₀, m)) m₀ v = 0 → v = 0 := by
  obtain ⟨ρ₀, rfl⟩ := isOpenQuotientMap_toModuli.surjective m₀
  obtain ⟨U, σ, hUo, hm₀, hσ₀, hσ⟩ := hA.exists_section (two_pos.trans_le hg) ρ₀
  obtain ⟨ι, hι, hp⟩ := exists_surfaceHom hg hc.self_of_nhds
  have hι' : ∀ v, ι (PresentedGroup.mk _ v) = FreeGroup.lift (markedGenerator (c q₀)) v := fun v =>
    congrArg (fun φ : FreeGroup _ →* _ => φ v) (FreeGroup.ext_hom
      (ι.comp (PresentedGroup.mk _)) (FreeGroup.lift (markedGenerator (c q₀))) fun x => by
        simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
        exact hι x)
  have hFG : Group.FG (RelatorGroup g) :=
    Group.fg_of_surjective (f := PresentedGroup.mk _) (PresentedGroup.mk_surjective _)
  obtain ⟨χ, hχ⟩ := exists_isCutoff hp
  have hχc : CompactSpace (tsupport χ) := isCompact_iff_compactSpace.1 hχ.hasCompactSupport
  obtain ⟨N, ζ, hζ, hζ0⟩ := hχ.exists_gaugeCoordinates hp hFG (isSchurProduct_matrixProduct ρ₀)
  -- the map and the frame
  obtain ⟨U₁, w, _, hU₁, hq₀, hw, -, hwU, hwe, hw₀⟩ := exists_trivialisation (J := 𝓘(ℝ, P))
    (F := fun _ => ρ₀) hg hc (hcs.mono fun q hq x i j => (hq x i j).contMDiffAt)
    (Eventually.of_forall fun q => isSmoothFamilyAt_const ρ₀ q)
  obtain ⟨U₂, _, u, hU₂, hm₀', -, hu, huU, hue, hu₀⟩ := exists_trivialisation
    (J := 𝓡 (moduliDim g n)) (c := fun _ => c q₀) (F := σ) (q₀ := ρ₀.toModuli) hg
    (Eventually.of_forall fun _ => hc.self_of_nhds)
    (Eventually.of_forall fun _ _ _ _ => contMDiffAt_const)
    (eventually_of_mem (hUo.mem_nhds hm₀) fun m hm => (hσ m hm).2)
  have hws : ∀ q ∈ U₁, ∀ z ∈ upperHalfPlaneSet,
      ContDiffAt ℝ ∞ (fun x : P × ℂ => w x.1 x.2) (q, z) := fun q hq z hz =>
    (ContMDiffAt.comp (f := fun x : P × ℂ => (x.1, x.2)) (q, z)
      (hw.contMDiffAt ((hU₁.prod isOpen_upperHalfPlaneSet).mem_nhds ⟨hq, hz⟩))
      (contDiff_fst.contMDiff.contMDiffAt.prodMk contDiff_snd.contMDiff.contMDiffAt)).contDiffAt
  have hus : ∀ m ∈ U₂, ∀ z ∈ upperHalfPlaneSet,
      ContMDiffAt ((𝓡 (moduliDim g n)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞
        (fun x : irreducibleModuli g n d × ℂ => u x.1 x.2) (m, z) := fun m hm z hz =>
    contMDiffAt_matrix fun i j =>
      (hu i j).contMDiffAt ((hU₂.prod isOpen_upperHalfPlaneSet).mem_nhds ⟨hm, hz⟩)
  obtain ⟨C, hC⟩ := exists_coefficientFamily (K := tsupport χ) hχ.tsupport_subset
    (eventually_of_mem (hU₁.mem_nhds hq₀) fun q hq z hz =>
      ⟨hws q hq z hz, dz_ne_zero_of_det_pos (hwU q hq z hz).2.1⟩)
    (eventually_of_mem (hU₂.mem_nhds hm₀') fun m hm z hz => ⟨hus m hm z hz, (huU m hm z hz).2.2⟩)
  have hdw : ∀ z ∈ upperHalfPlaneSet, dz (w q₀) z = 1 ∧ dzbar (w q₀) z = 0 := fun z hz => by
    have h1 := dz_congr (f := w q₀) (g := fun z => z) (z := z)
      (eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun z hz => (hw₀ z hz).1)
    rw [h1.1, h1.2]
    simp [dz, dzbar, ← two_mul]
  have hdu : ∀ z ∈ upperHalfPlaneSet, dzAlong (w q₀) (u ρ₀.toModuli) z = 0 := fun z hz => by
    have h1 := dz_congr (f := u ρ₀.toModuli) (g := fun _ => 1) (z := z)
      (eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun z hz => (hu₀ z hz).2)
    rw [dzAlong, h1.1, h1.2]
    simp [dz, dzbar]
  have hC₀ : C (q₀, ρ₀.toModuli) = 0 := by
    have h1 := hC.self_of_nhds.2
    refine Prod.ext (ContinuousMap.ext fun z => ?_) (ContinuousMap.ext fun z => ?_)
    · rw [(h1 z).1, (hdw z (hχ.tsupport_subset z.2)).2, zero_div, map_zero]
      rfl
    · rw [(h1 z).2, hdu z (hχ.tsupport_subset z.2), mul_zero, map_zero]
      rfl
  have hue' : ∀ m ∈ U₂, ∀ v, ∀ z ∈ upperHalfPlaneSet,
      u m (moebius (FreeGroup.lift (markedGenerator (c q₀)) v) z) =
        (σ m).holonomy v * u m z * star (ρ₀.holonomy v) := fun m hm v z hz => by
    rw [(hue m hm v z hz).2, hσ₀]
  have hwq : ∀ q ∈ U₁, ContDiffOn ℝ ∞ (w q) upperHalfPlaneSet := fun q hq z hz =>
    ((hws q hq z hz).comp (f := fun z => (q, z)) z
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  have hin : ∀ x : P × irreducibleModuli g n d,
      ContMDiffAt (𝓡 (moduliDim g n)) (𝓘(ℝ, P).prod (𝓡 (moduliDim g n))) ∞
        (fun m' : irreducibleModuli g n d => (x.1, m')) x.2 := fun x =>
    contMDiffAt_const.prodMk contMDiffAt_id
  have hCc := hC.self_of_nhds.1.continuousAt.tendsto
  rw [hC₀] at hCc
  -- the derivatives of the coordinates in terms of twisted forms
  have key : ∀ᶠ x in 𝓝 (q₀, ρ₀.toModuli), ∀ (hh : IsTeichmullerPoint (c x.1)) (J),
      IsRotationBy (IsHarmonicPair (c x.1) hh x.2) J →
        ∃ f : EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ → Matrix (Fin n) (Fin n) ℂ,
          (∀ v, IsAdjointDifferential (c x.1) (σ x.2) (f v)) ∧
          (∀ v, ∀ z ∈ upperHalfPlaneSet, f (J v) z = I • f v z) ∧
          (∀ v, (∀ z ∈ upperHalfPlaneSet, f v z = 0) → v = 0) ∧
          ∀ v, ∃ Φ : C(tsupport χ, EuclideanSpace ℂ (Fin n × Fin n)),
            (∀ z : tsupport χ, Φ z = toVec (dzAlong (w x.1) (w x.1) z •
              ((u x.2 z)⁻¹ * f v (w x.1 z) * u x.2 z))) ∧
            rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin N → ℂ) (fun m => ζ (C (x.1, m))) x.2 v =
              fderiv ℂ ζ (C x) (0, Φ) := by
    filter_upwards [hC.eventually_nhds, hCc.eventually hζ, prod_mem_nhds (hU₁.mem_nhds hq₀)
      (inter_mem (hU₂.mem_nhds hm₀') (hUo.mem_nhds hm₀))] with x hCx hζx hx hh J hJ
    have hq := hx.1
    have hm := hx.2.1
    have hmU := hx.2.2
    exact exists_coordinateDerivative hA hg hh hι' hχ (hwq _ hq)
      (fun z hz => ⟨(hwU _ hq z hz).1, (hwU _ hq z hz).2.1⟩)
      (fun v z hz => (hwe _ hq v z hz).1) (eventually_of_mem (hUo.mem_nhds hmU) hσ) (hus _ hm)
      (fun z hz => (huU _ hm z hz).2.2) (eventually_of_mem (hU₂.mem_nhds hm) hue') hJ
      (C := fun m => C (x.1, m)) ((ContMDiffAt.comp (f := fun m => (x.1, m)) x.2 hCx.self_of_nhds.1
        (hin x)).mdifferentiableAt (by simp))
      (((hin x).continuousAt.eventually hCx).mono fun m' hm' => hm'.2) (ζ := ζ)
      (hζx.1.differentiableAt (by simp)) hζx.2
  refine ⟨N, fun x => ζ (C x), ?_, fun v hv => ?_⟩
  · filter_upwards [hC, hCc.eventually hζ, key, continuousAt_fst.eventually (hU₁.mem_nhds hq₀)]
      with x hCx hζx hkx hq
    refine ⟨(hζx.1.restrict_scalars ℝ).contMDiffAt.comp x hCx.1, fun hh J hJ v => ?_⟩
    obtain ⟨f, -, hfJ, -, hfΦ⟩ := hkx hh J hJ
    obtain ⟨Φ, h1, h2⟩ := hfΦ v
    obtain ⟨Φ', h1', h2'⟩ := hfΦ (J v)
    have h3 : Φ' = I • Φ := ContinuousMap.ext fun z => by
      rw [ContinuousMap.smul_apply, h1, h1', hfJ v _ (hwU _ hq _ (hχ.tsupport_subset z.2)).1,
        ← map_smul, mul_smul_comm, smul_mul_assoc, smul_comm]
    rw [h2, h2', h3, ← map_smul, Prod.smul_mk, smul_zero]
  · obtain ⟨J, hJ⟩ := hA.exists_isRotationBy hg hc.self_of_nhds ρ₀.toModuli
    obtain ⟨f, hf, -, hf0, hfΦ⟩ := key.self_of_nhds hc.self_of_nhds J hJ
    obtain ⟨Φ, h1, h2⟩ := hfΦ v
    have hfv := hf v
    dsimp only at hfv h1 h2
    rw [hσ₀] at hfv
    have h3 : (fun z => toVec (f v z)) ∈ holomorphicForms ι (adjointRep ρ₀) :=
      ⟨fun γ z hz => toVec_smul_moebius hι hfv γ z hz,
        differentiableOn_euclidean.2 fun p => hfv.1 p.1 p.2⟩
    refine hf0 v fun z hz => toVec.map_eq_zero_iff.1 (hζ0 _ h3 Φ (fun z => ?_) ?_ z hz)
    · have hz := hχ.tsupport_subset z.2
      rw [h1 z, dzAlong, (hdw z hz).1, (hdw z hz).2, (hw₀ z hz).1, (hu₀ z hz).2]
      simp
    · rw [← hC₀, ← h2, hv]

end FurtherTheory.Faithful
