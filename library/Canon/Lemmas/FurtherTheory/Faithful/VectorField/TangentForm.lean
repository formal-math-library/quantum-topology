/-
One-forms of type `(1, 0)` that represent tangent vectors of the irreducible locus.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HarmonicVariation
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HodgeDecomposition
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Twist
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.TwistedForm
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Diagonal

/-!
# Forms of tangent vectors

Over a marked surface, a tangent vector of the irreducible locus at the class of a representation is
a class of one-forms of type `(1, 0)` with values in the adjoint bundle, modulo derivatives of
sections.  Every class has exactly one holomorphic member.  The complex structure of the surface
makes the tangent space a complex vector space, in which the class depends linearly on the form.

## Main definitions

* `FurtherTheory.Faithful.IsAffineSection`: smooth matrix functions that the marked generators
  change by affine maps; those with translation part zero are sections of the adjoint bundle.
* `FurtherTheory.Faithful.IsTangentForm`: the forms of a tangent vector.

## Main results

* `FurtherTheory.Faithful.IsTangentForm.exists_holomorphic`: the holomorphic forms.
* `FurtherTheory.Faithful.IsTangentForm.of_family`: the forms of a family of representations.
* `FurtherTheory.Faithful.exists_isTangentForm`: every equivariant form has a tangent vector.
-/

open Complex Matrix Set Filter Topology FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- Twisted holomorphic forms are holomorphic matrix functions. -/
theorem differentiableOn_of_isAdjointDifferential {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {ρ : IrreducibleRep g n d} {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : IsAdjointDifferential h ρ f) : DifferentiableOn ℂ f upperHalfPlaneSet :=
  let T := LinearMap.toContinuousLinearMap (toVec (n := n)).symm.toLinearMap
  T.differentiable.comp_differentiableOn (f := fun z => toVec (f z))
    (differentiableOn_euclidean.2 fun p => hf.1 p.1 p.2)

/-- The matrix function `P` on the half-plane is smooth, and the marked generators change it by the
affine maps with translations `c` and the adjoint representation of `ρ` as linear part. -/
structure IsAffineSection (h : SurfaceGroupExtension g →* SL(2, ℝ)) (ρ : IrreducibleRep g n d)
    (c : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ) (P : ℂ → Matrix (Fin n) (Fin n) ℂ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ P upperHalfPlaneSet
  apply_moebius : ∀ x, ∀ z ∈ upperHalfPlaneSet, P (moebius (markedGenerator h x) z) =
    c x + ρ.holonomy (FreeGroup.of x) * P z * star (ρ.holonomy (FreeGroup.of x))

/-- The logarithmic derivative of the family `F` of representations along the complexified vector
`ξ`, at the marked generators. -/
def logVariation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → IrreducibleRep g n d)
    (ξ : E × E) (p : E) (x : Fin g × Fin 2) : Matrix (Fin n) (Fin n) ℂ :=
  cderiv ξ (fun q => (F q).holonomy (FreeGroup.of x)) p * star ((F p).holonomy (FreeGroup.of x))

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : IrreducibleRep g n d}
  {c c' : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ} {P P' e b b' : ℂ → Matrix (Fin n) (Fin n) ℂ}

namespace IsAffineSection

theorem contDiffAt (hP : IsAffineSection h ρ c P) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ P z :=
  hP.contDiffOn.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hz)

theorem differentiableAt (hP : IsAffineSection h ρ c P) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    DifferentiableAt ℝ P z :=
  (hP.contDiffAt hz).differentiableAt (by simp)

theorem add (hP : IsAffineSection h ρ c P) (hP' : IsAffineSection h ρ c' P') :
    IsAffineSection h ρ (c + c') fun z => P z + P' z :=
  ⟨hP.contDiffOn.add hP'.contDiffOn, fun x z hz => by
    rw [hP.apply_moebius x z hz, hP'.apply_moebius x z hz, Pi.add_apply, mul_add, add_mul]
    abel⟩

theorem sub (hP : IsAffineSection h ρ c P) (hP' : IsAffineSection h ρ c' P') :
    IsAffineSection h ρ (c - c') fun z => P z - P' z :=
  ⟨hP.contDiffOn.sub hP'.contDiffOn, fun x z hz => by
    rw [hP.apply_moebius x z hz, hP'.apply_moebius x z hz, Pi.sub_apply, mul_sub, sub_mul]
    abel⟩

theorem const_smul (hP : IsAffineSection h ρ c P) (a : ℂ) :
    IsAffineSection h ρ (a • c) fun z => a • P z :=
  ⟨(contDiffOn_const (c := a)).smul hP.contDiffOn, fun x z hz => by
    rw [hP.apply_moebius x z hz, Pi.smul_apply, smul_add, Matrix.mul_smul, Matrix.smul_mul]⟩

/-- **Sections with a holomorphic derivative have derivative zero and scalar values.** -/
theorem dz_eq_zero_of_differentiableOn (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (he : IsAffineSection h ρ 0 e) (hd : DifferentiableOn ℂ (dz e) upperHalfPlaneSet) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : dz e z = 0 ∧ ∃ μ : ℂ, e z = μ • 1 := by
  obtain ⟨ι, hι, hpc⟩ := exists_surfaceHom hg hh
  let T : Matrix (Fin n) (Fin n) ℂ →L[ℂ] EuclideanSpace ℂ (Fin n × Fin n) :=
    LinearMap.toContinuousLinearMap toVec.toLinearMap
  have hT : ∀ A, T A = toVec A := fun A => rfl
  have hTe : ContDiffOn ℝ ∞ (fun w => T (e w)) upperHalfPlaneSet :=
    (T.restrictScalars ℝ).contDiff.comp_contDiffOn he.contDiffOn
  have hdT : EqOn (dz fun w => T (e w)) (fun w => T (dz e w)) upperHalfPlaneSet := fun w hw =>
    (dz_clm T (he.differentiableAt hw)).1
  have hTd : DifferentiableOn ℂ (dz fun w => T (e w)) upperHalfPlaneSet :=
    (T.differentiable.comp_differentiableOn hd).congr hdT
  have hγ : ∀ γ, ∀ w ∈ upperHalfPlaneSet, T (e (moebius (ι γ) w)) = adjointRep ρ γ (T (e w)) :=
    fun γ w hw => by
    obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ γ
    have e1 : ι.comp (PresentedGroup.mk _) = FreeGroup.lift (markedGenerator h) :=
      FreeGroup.ext_hom _ _ fun x => by simpa [PresentedGroup.of] using hι x
    rw [hT, hT, adjointRep_mk, ← equivariant_of_generators (Z := e) (h := h) (fun x w hw => by
      simpa using he.apply_moebius x w hw) v hw, ← e1]
    rfl
  refine ⟨toVec.injective ?_, exists_eq_smul_one (isIrreducible_tuple ρ) fun x => ?_⟩
  · rw [map_zero]
    exact (hdT hz).symm.trans (Faithful.dz_eq_zero_of_differentiableOn hpc hγ hTe hTd hz)
  · have h1 := apply_eq_of_dz_dzbar_eq_zero hpc hγ hTe (fun w hw => by
      rw [dz_dzbar_comm ((hTe.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hw)).of_le
        ENat.LEInfty.out), (dzbar_eq_zero_of_differentiableOn hTd).2 w hw])
      (PresentedGroup.mk _ (FreeGroup.of x)) hz
    have h2 := toVec.injective ((adjointRep_mk ρ _ _).symm.trans h1)
    have h3 := congrArg (· * ρ.holonomy (FreeGroup.of x)) h2
    simp only [mul_assoc, mul_eq_one_comm.1 (ρ.holonomy_mul_star _), mul_one] at h3
    rwa [IrreducibleRep.holonomy, FreeGroup.lift_apply_of] at h3

end IsAffineSection

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  {L L' : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
  {v v' : EuclideanSpace ℝ (Fin (moduliDim g n))}

/-- The tangent map is unique. -/
theorem IsTangentMap.unique (hL : IsTangentMap ρ L) (hL' : IsTangentMap ρ L') : L = L' :=
  LinearMap.ext fun c => by
    obtain ⟨γ, hγ, h0, hv⟩ := exists_curve ρ c
    rw [← show hγ.velocityCocycle h0 = c from Subtype.ext hv, ← hL.mfderiv_eq, ← hL'.mfderiv_eq]

/-- The one-form `b dz` represents the tangent vector `v` of the irreducible locus at the class of
`ρ`: it is the derivative `∂P` of a matrix function that the marked generators change by affine
maps, whose translations are the velocity of a curve of representations with tangent vector `v`. -/
def IsTangentForm (h : SurfaceGroupExtension g →* SL(2, ℝ)) (ρ : IrreducibleRep g n d)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n))) (b : ℂ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ (L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))) (c : ρ.tangentCocycles)
    (P : ℂ → Matrix (Fin n) (Fin n) ℂ), IsTangentMap ρ L ∧ L c = v ∧
      IsAffineSection h ρ (fun x => c.1 (FreeGroup.of x)) P ∧ ∀ z ∈ upperHalfPlaneSet, dz P z = b z

namespace IsTangentForm

/-- Only the values on the half-plane count. -/
theorem congr (hb : IsTangentForm h ρ v b) (e : EqOn b b' upperHalfPlaneSet) :
    IsTangentForm h ρ v b' := by
  obtain ⟨L, c, P, hL, hc, hP, hd⟩ := hb
  exact ⟨L, c, P, hL, hc, hP, fun z hz => (hd z hz).trans (e hz)⟩

/-- The derivative of a section does not change the tangent vector. -/
theorem add_dz (hb : IsTangentForm h ρ v b) (he : IsAffineSection h ρ 0 e) :
    IsTangentForm h ρ v fun z => b z + dz e z := by
  obtain ⟨L, c, P, hL, hc, hP, hd⟩ := hb
  refine ⟨L, c, _, hL, hc, by simpa using hP.add he, fun z hz => ?_⟩
  exact (dz_add (hP.differentiableAt hz) (he.differentiableAt hz)).1.trans (by rw [hd z hz])

/-- The difference of two forms represents the difference of the tangent vectors. -/
theorem sub (hb : IsTangentForm h ρ v b) (hb' : IsTangentForm h ρ v' b') :
    IsTangentForm h ρ (v - v') fun z => b z - b' z := by
  obtain ⟨L, c, P, hL, rfl, hP, hd⟩ := hb
  obtain ⟨L', c', P', hL', rfl, hP', hd'⟩ := hb'
  obtain rfl := hL.unique hL'
  refine ⟨L, c - c', _, hL, map_sub L c c', hP.sub hP', fun z hz => ?_⟩
  have h1 := (dz_add (hP.differentiableAt hz) ((hP'.const_smul (-1)).differentiableAt hz)).1
  rw [(dz_const_smul (-1) (hP'.differentiableAt hz)).1, hd z hz, hd' z hz] at h1
  simpa [sub_eq_add_neg, Pi.add_def] using h1

/-- A form of the zero vector is the derivative of a section. -/
theorem exists_eq_dz (hb : IsTangentForm h ρ 0 b) :
    ∃ e, IsAffineSection h ρ 0 e ∧ ∀ z ∈ upperHalfPlaneSet, b z = dz e z := by
  obtain ⟨L, c, P, hL, hc, hP, hd⟩ := hb
  obtain ⟨X, -, -, hX⟩ := (hL.eq_zero_iff c).1 hc
  refine ⟨fun z => P z - X, ⟨hP.contDiffOn.sub contDiffOn_const, fun x z hz => ?_⟩, fun z hz => ?_⟩
  · rw [hP.apply_moebius x z hz, hX, mul_sub, sub_mul, Pi.zero_apply]
    abel
  · rw [← hd z hz, dz, dz, fderiv_sub_const]

/-- **The holomorphic forms of the tangent vectors**: every tangent vector has one, and the complex
structure multiplies it by `√-1`. -/
theorem exists_holomorphic (hL : IsTangentMap ρ L) (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {J}
    (hJ : IsRotationBy (IsHarmonicPair h hh ρ.toModuli) J) :
    ∃ f : EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ → Matrix (Fin n) (Fin n) ℂ,
      (∀ v, IsAdjointDifferential h ρ (f v)) ∧ (∀ v, IsTangentForm h ρ v (f v)) ∧
      (∀ v, ∀ z ∈ upperHalfPlaneSet, f (J v) z = I • f v z) ∧
      ∀ v, (∀ z ∈ upperHalfPlaneSet, f v z = 0) → v = 0 := by
  obtain ⟨f, hf, hfJ, hf0, hfL⟩ := exists_twistedForm hg hL hh hJ
  refine ⟨f, hf, fun v => ?_, hfJ, hf0⟩
  obtain ⟨c, rfl⟩ := hL.surjective v
  obtain ⟨X, hX⟩ := hfL c
  obtain ⟨P, hP, hPd, hPe⟩ := exists_cocyclePrimitive hh (hf (L c)) hX
  exact ⟨L, c, P, hL, rfl, ⟨hP, hPe⟩, hPd⟩

variable (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)

include hg hh

/-- The tangent vector is determined by the form. -/
theorem eq (hb : IsTangentForm h ρ v b) (hb' : IsTangentForm h ρ v' b')
    (e : EqOn b b' upperHalfPlaneSet) : v = v' := by
  obtain ⟨L, -, -, hL, -⟩ := id hb
  obtain ⟨J, hJ⟩ := exists_isRotationBy hg hL hh
  obtain ⟨f, hf, hfv, -, hf0⟩ := exists_holomorphic hL hg hh hJ
  refine sub_eq_zero.1 (hf0 _ fun z hz => ?_)
  have h1 := (hfv (v - v')).sub (hb.sub hb')
  rw [sub_self] at h1
  obtain ⟨x, hx, hxd⟩ := h1.exists_eq_dz
  have h2 : EqOn (f (v - v')) (dz x) upperHalfPlaneSet := fun w hw => by
    rw [← hxd w hw, e hw, sub_self, sub_zero]
  rw [h2 hz]
  exact (hx.dz_eq_zero_of_differentiableOn hg hh
    ((differentiableOn_of_isAdjointDifferential (hf _)).congr fun w hw => (h2 hw).symm) hz).1

/-- The holomorphic form of a tangent vector is unique. -/
theorem eqOn (hb : IsTangentForm h ρ v b) (hb' : IsTangentForm h ρ v b')
    (hd : DifferentiableOn ℂ b upperHalfPlaneSet) (hd' : DifferentiableOn ℂ b' upperHalfPlaneSet) :
    EqOn b b' upperHalfPlaneSet := by
  have h1 := hb.sub hb'
  rw [sub_self] at h1
  obtain ⟨e, he, h2⟩ := h1.exists_eq_dz
  exact fun z hz => sub_eq_zero.1 ((h2 z hz).trans (he.dz_eq_zero_of_differentiableOn hg hh
    ((hd.sub hd').congr fun w hw => (h2 w hw).symm) hz).1)

/-- The complex structure multiplies the forms by `√-1`. -/
theorem I_smul {J} (hJ : IsRotationBy (IsHarmonicPair h hh ρ.toModuli) J)
    (hb : IsTangentForm h ρ v b) : IsTangentForm h ρ (J v) fun z => I • b z := by
  obtain ⟨L, -, -, hL, -⟩ := id hb
  obtain ⟨f, hf, hfv, hfJ, -⟩ := exists_holomorphic hL hg hh hJ
  have h1 := hb.sub (hfv v)
  rw [sub_self] at h1
  obtain ⟨x, hx, hxd⟩ := h1.exists_eq_dz
  have h2 := (hx.const_smul I)
  rw [smul_zero] at h2
  refine ((hfv (J v)).add_dz h2).congr fun z hz => ?_
  beta_reduce
  rw [hfJ v z hz, (dz_const_smul I (hx.differentiableAt hz)).1, ← hxd z hz, smul_sub,
    add_sub_cancel]

omit hg hh

/-- **The forms of the tangent vectors of a family** of representations: the derivatives of the
functions that the marked generators change by the logarithmic derivative of the family. -/
theorem of_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → IrreducibleRep g n d} {p : E}
    {L : (F p).tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hL : IsTangentMap (F p) L) (hF : ∀ᶠ q in 𝓝 p, IsSmoothFamilyAt 𝓘(ℝ, E) F q)
    (hd : MDifferentiableAt 𝓘(ℝ, E) (𝓡 (moduliDim g n)) (fun q => (F q).toModuli) p) {v : E}
    (hP : IsAffineSection h (F p) (logVariation F (v, 0) p) P) :
    IsTangentForm h (F p)
      (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g n)) (fun q => (F q).toModuli) p v) (dz P) := by
  obtain ⟨c, rfl, hv, hc⟩ := exists_curve_of_isSmoothFamilyAt hF v
  have h1 := congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) => A 1)
    (mfderiv_comp (I := 𝓘(ℝ)) (0 : ℝ) hd hv.differentiableAt.mdifferentiableAt)
  have h2 : (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) c 0 (1 : ℝ) : E) = v :=
    (congrArg (fun A : ℝ →L[ℝ] E => A 1) mfderiv_eq_fderiv).trans
      (fderiv_apply_one_eq_deriv.trans hv.deriv)
  refine ⟨L, hc.velocityCocycle rfl, P, hL, ?_, ?_, fun _ _ => rfl⟩
  · refine (hL.mfderiv_eq _ hc rfl).symm.trans (h1.trans ?_)
    exact congrArg (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g n)) (fun q => (F q).toModuli) (c 0)) h2
  · convert hP using 2 with x
    have h3 := (contMDiffAt_pi_space.1 hF.self_of_nhds.contMDiffAt_values x).contDiffAt
    simp only [values_tuple] at h3
    have h4 := (h3.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hv
    have h5 : ∀ i j, deriv (fun t => (F (c t)).holonomy (FreeGroup.of x) i j) 0 =
        fderiv ℝ (fun q => (F q).holonomy (FreeGroup.of x)) (c 0) v i j := fun i j =>
      ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h4).deriv
    change velocity (fun t => F (c t)) (FreeGroup.of x) = _
    rw [velocity, logVariation, cderiv, map_zero, smul_zero, add_zero]
    simp only [h5]
    rfl

/-- The forms of a tangent vector at a conjugate representation are the conjugates. -/
theorem conjugate (hb : IsTangentForm h ρ v b) (k : specialUnitaryGroup (Fin n) ℂ)
    {L' : (Faithful.conjugate k ρ).tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hL' : IsTangentMap (Faithful.conjugate k ρ) L') :
    IsTangentForm h (Faithful.conjugate k ρ) v fun z => k.1 * b z * star k.1 := by
  obtain ⟨L, c, P, hL, rfl, hP, hd⟩ := hb
  obtain ⟨γ, hγ, rfl, hv⟩ := exists_curve ρ c
  have hk := star_mul_self_special k
  let C : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    ContinuousLinearMap.mulLeftRight ℂ _ k.1 (star k.1)
  refine ⟨L', (isSmoothRepCurve_conjugate hγ k).velocityCocycle rfl, fun z => C (P z), hL', ?_,
    ⟨(C.restrictScalars ℝ).contDiff.comp_contDiffOn hP.contDiffOn, fun x z hz => ?_⟩,
    fun z hz => ?_⟩
  · rw [← hL'.mfderiv_eq, ← show hγ.velocityCocycle rfl = c from Subtype.ext hv, ← hL.mfderiv_eq]
    exact congrArg (fun F : ℝ → irreducibleModuli g n d =>
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) F 0 (1 : ℝ) : EuclideanSpace ℝ (Fin (moduliDim g n))))
      (funext fun t => toModuli_conjugate k (γ t))
  · change k.1 * P _ * star k.1 = velocity (fun t => Faithful.conjugate k (γ t)) _ +
      _ * (k.1 * P z * star k.1) * _
    rw [velocity_conjugate hγ, hP.apply_moebius x z hz, holonomy_conjugate, hv]
    simp only [star_mul, star_star, mul_assoc, mul_add, add_mul]
    rw [← mul_assoc (star k.1) k.1, hk, one_mul, ← mul_assoc (star k.1) k.1, hk, one_mul]
  · exact (dz_clm C (hP.differentiableAt hz)).1.trans (congrArg C (hd z hz))

/-- The forms of a tangent vector are those of its image under the twist by a character. -/
theorem twist [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]
    (hA : IsModuliAtlas g n d) (hg : 0 < g) (hb : IsTangentForm h ρ v b)
    (χ : Fin g × Fin 2 → ZMod n) :
    IsTangentForm h (twistRep χ ρ) (mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n))
      (twistModuli χ : irreducibleModuli g n d → irreducibleModuli g n d) ρ.toModuli v) b := by
  obtain ⟨L, c, P, hL, rfl, hP, hd⟩ := hb
  obtain ⟨γ, hγ, rfl, hv⟩ := exists_curve ρ c
  obtain ⟨L', hL'⟩ := hA.exists_isTangentMap hg (twistRep χ (γ 0))
  refine ⟨L', (isSmoothRepCurve_twistRep χ hγ).velocityCocycle rfl, P, hL', ?_,
    ⟨hP.contDiffOn, fun x z hz => ?_⟩, hd⟩
  · rw [← hL'.mfderiv_eq, ← show hγ.velocityCocycle rfl = c from Subtype.ext hv, ← hL.mfderiv_eq]
    exact (mfderiv_twistModuli χ rfl ((hA.contMDiff_twistModuli χ hg).mdifferentiable (by simp) _)
      ((hA.contMDiffAt_toModuli hg (isSmoothRepCurve_iff.1 hγ 0)).mdifferentiableAt (by simp))).symm
  · obtain ⟨e, he, h1⟩ := exists_holonomy_twistRep (d := d) χ x
    change _ = velocity (fun t => twistRep χ (γ t)) _ + _
    rw [velocity_twistRep, hv, hP.apply_moebius x z hz, h1, star_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, he, one_smul]

end IsTangentForm

/-- **Every trace-free equivariant form represents a tangent vector.** -/
theorem exists_isTangentForm (hL : IsTangentMap ρ L) (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    {ι : RelatorGroup g →* SL(2, ℝ)} (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    (hpc : IsProperCocompact ι) (hb : ContDiffOn ℝ ∞ b upperHalfPlaneSet)
    (hb0 : ∀ z ∈ upperHalfPlaneSet, Matrix.trace (b z) = 0)
    (hbγ : IsEquivariantForm ι (adjointRep ρ) fun z => toVec (b z)) :
    ∃ v, IsTangentForm h ρ v b := by
  let T : Matrix (Fin n) (Fin n) ℂ →L[ℂ] EuclideanSpace ℂ (Fin n × Fin n) :=
    LinearMap.toContinuousLinearMap toVec.toLinearMap
  let T' : EuclideanSpace ℂ (Fin n × Fin n) →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toContinuousLinearMap toVec.symm.toLinearMap
  have hT : ∀ A, T' (toVec A) = A := toVec.symm_apply_apply
  obtain ⟨x, a, hx, ha, hxa⟩ := exists_eq_dz_add (b := fun z => toVec (b z)) hpc
    ((T.restrictScalars ℝ).contDiff.comp_contDiffOn hb) hbγ
  have hxd : ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℝ x z := fun z hz =>
    (hx.2.differentiableOn (by simp)).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have he : IsAffineSection h ρ 0 fun z => T' (x z) :=
    ⟨(T'.restrictScalars ℝ).contDiff.comp_contDiffOn hx.2, fun y z hz => by
      have h1 := hx.1 (PresentedGroup.mk _ (FreeGroup.of y)) z hz
      obtain ⟨A, hA⟩ := toVec.surjective (x z)
      rw [← hA, adjointRep_mk, Pi.zero_apply, zero_add] at h1
      rw [← hι, ← hA, hT, Pi.zero_apply, zero_add]
      exact (congrArg T' h1).trans (hT _)⟩
  have hab : ∀ z ∈ upperHalfPlaneSet, b z = T' (a z) + dz (fun z => T' (x z)) z := fun z hz => by
    rw [(dz_clm T' (hxd z hz)).1, ← map_add, add_comm, ← hxa z hz]
    exact (hT _).symm
  have hTa : DifferentiableOn ℂ (fun z => T' (a z)) upperHalfPlaneSet :=
    T'.differentiable.comp_differentiableOn ha
  have hadj : IsAdjointDifferential h ρ fun z => T' (a z) := by
    refine isAdjointDifferential_of_moebius hTa (fun z hz => ?_) fun y z hz => ?_
    · -- the trace is an exact holomorphic form
      let t : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
        -LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin n) ℂ ℂ)
      have ht : ∀ A, t A = -Matrix.trace A := fun A => rfl
      have hta : EqOn (fun z => Matrix.trace (T' (a z))) (dz fun z => t (T' (x z)))
          upperHalfPlaneSet := fun w hw => by
        have h1 := hb0 w hw
        rw [hab w hw, trace_add] at h1
        rw [(dz_clm t (he.differentiableAt hw)).1, ht]
        exact eq_neg_of_add_eq_zero_left h1
      refine (hta hz).trans (Faithful.dz_eq_zero_of_differentiableOn (R := 1)
        (e := fun z => t (T' (x z))) hpc (fun γ w hw => ?_)
        ((t.restrictScalars ℝ).contDiff.comp_contDiffOn he.contDiffOn)
        (((t.differentiable.comp_differentiableOn hTa).neg).congr fun w hw => ?_) hz)
      · obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ γ
        obtain ⟨A, hA⟩ := toVec.surjective (x w)
        rw [hx.1 _ w hw, ← hA, adjointRep_mk, Pi.zero_apply, zero_add, hT, hT, ht, ht,
          trace_mul_cycle, mul_eq_one_comm.1 (ρ.holonomy_mul_star v), one_mul]
        rfl
      · rw [← hta hw, Pi.neg_apply, Function.comp_apply, ht, neg_neg]
    · have h1 := hbγ (PresentedGroup.mk _ (FreeGroup.of y)) z hz
      have h2 := (hx.1.dz_moebius (hx.2.of_le (by norm_num)) (PresentedGroup.mk _ (FreeGroup.of y))
        hz).1
      obtain ⟨A, hA⟩ := toVec.surjective (a z)
      beta_reduce at h1
      rw [hxa z hz, hxa _ (moebius_mem _ hz), smul_add, map_add, h2, add_right_inj, ← hA,
        adjointRep_mk] at h1
      rw [← hι, ← hA, hT, ← map_smul]
      exact (congrArg T' h1).trans (hT _)
  obtain ⟨c, hc⟩ := exists_periodCocycle hg hh hadj
  obtain ⟨P, hP, hPd, hPe⟩ := exists_cocyclePrimitive hh hadj (X := 0)
    (c := fun x => c.1 (FreeGroup.of x)) fun x => by
      rw [hc, FreeGroup.map.of]
      simp
      rfl
  exact ⟨L c, (IsTangentForm.add_dz ⟨L, c, P, hL, rfl, ⟨hP, hPe⟩, hPd⟩ he).congr
    fun z hz => (hab z hz).symm⟩

end FurtherTheory.Faithful
