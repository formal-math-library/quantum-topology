/-
The holomorphic parts of families of twisted one-forms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HodgeParameter
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.HarmonicFamily
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.TraceFree
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.GaugeFamily
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.PointFamily
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TangentPairing

/-!
# Holomorphic parts of families of forms

Let smooth one-forms represent tangent vectors of the irreducible locus along a smooth family of
representations.  Their holomorphic parts are again a smooth family.  If the antiholomorphic
derivatives of the forms are exact, up to the commutator with an antiholomorphic connection, so are
those of the holomorphic parts.

## Main results

* `FurtherTheory.Faithful.IsTangentForm.isEquivariantForm`: forms of tangent vectors are
  equivariant.
* `FurtherTheory.Faithful.exists_holomorphicPart`: the holomorphic parts of a family.
-/

open Complex Matrix Set Filter Function Topology FlatConnection QuantumRep.SUn
open LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- **The Hodge decomposition of a smooth family of forms with trace-free values** at irreducible
representations. -/
theorem exists_hodgeFamily_matrix {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → IrreducibleRep g n d} (hF : ∀ a, IsSmoothFamilyAt 𝓘(ℝ, V) F a)
    {ι : RelatorGroup g →* SL(2, ℝ)} (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    (hpc : IsProperCocompact ι) {b : V → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hb : ContDiffOn ℝ ∞ (uncurry b) (univ ×ˢ upperHalfPlaneSet))
    (hb0 : ∀ a, ∀ z ∈ upperHalfPlaneSet, Matrix.trace (b a z) = 0)
    (hbγ : ∀ a, IsEquivariantForm ι (adjointRep (F a)) fun z => toVec (b a z)) :
    ∃ x : V → ℂ → Matrix (Fin n) (Fin n) ℂ,
      ContDiffOn ℝ ∞ (uncurry x) (univ ×ˢ upperHalfPlaneSet) ∧
      (∀ a, IsAffineSection h (F a) 0 (x a)) ∧
      ∀ a, DifferentiableOn ℂ (fun z => b a z - dz (x a) z) upperHalfPlaneSet := by
  have hbv : ContDiffOn ℝ ∞ (uncurry fun a z => starVec n (toVec (b a z)))
      (univ ×ˢ upperHalfPlaneSet) :=
    (starVec n ∘L (toVecCLM n).restrictScalars ℝ).contDiff.comp_contDiffOn hb
  obtain ⟨x, hx, hxa⟩ := exists_hodgeFamily_bar (ι := fun _ : V => ι)
    (R := fun a => adjointRep (F a)) isOpen_univ (fun _ _ => hpc)
    (fun _ _ _ _ _ => contDiffAt_const) (fun a _ γ => (hF a).contDiffAt_repMap γ)
    (traceFreeSpace n) (fun a γ v hv => adjointRep_mem_traceFreeSpace (F a) γ hv)
    (fun a _ v hv h0 => eq_zero_of_adjointRep (F a) hv h0) (starVec n) starVec_smul starVec_starVec
    (fun v hv => by
      obtain ⟨A, rfl⟩ := toVec.surjective v
      rw [mem_traceFreeSpace, LinearEquiv.symm_apply_apply] at hv
      rw [starVec_toVec, mem_traceFreeSpace, LinearEquiv.symm_apply_apply, star_eq_conjTranspose,
        trace_conjTranspose, hv, star_zero]) (fun a _ γ v => starVec_adjointRep (F a) γ v) hbv
    (fun a _ z hz => by
      rw [starVec_toVec, mem_traceFreeSpace, LinearEquiv.symm_apply_apply, star_eq_conjTranspose,
        trace_conjTranspose, hb0 a z hz, star_zero])
    (fun a _ γ z hz => by rw [← starVec_adjointRep, ← hbγ a γ z hz, starVec_smul])
  let T : EuclideanSpace ℂ (Fin n × Fin n) →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toContinuousLinearMap toVec.symm.toLinearMap
  have hT : ∀ A, T (toVec A) = A := toVec.symm_apply_apply
  have hU := isOpen_upperHalfPlaneSet
  have hxz : ∀ a, ∀ z ∈ upperHalfPlaneSet, ContDiffAt ℝ ∞ (x a) z := fun a z hz =>
    (hxa a trivial).1.2.contDiffAt (hU.mem_nhds hz)
  have hTs := (T.restrictScalars ℝ ∘L starVec n).contDiff (n := ∞)
  refine ⟨fun a z => T (starVec n (x a z)), hTs.comp_contDiffOn hx, fun a =>
    ⟨hTs.comp_contDiffOn (hxa a trivial).1.2, fun y z hz => ?_⟩, fun a z hz => ?_⟩
  · have h1 := (hxa a trivial).1.1 (PresentedGroup.mk _ (FreeGroup.of y)) z hz
    obtain ⟨A, hA⟩ := toVec.surjective (x a z)
    rw [Pi.zero_apply, zero_add, ← hA] at h1
    beta_reduce
    rw [← hι, Pi.zero_apply, zero_add, ← hA]
    refine (congrArg (fun v => T (starVec n v)) h1).trans ?_
    beta_reduce
    rw [starVec_adjointRep, starVec_toVec, adjointRep_mk, hT, hT]
  · have hH : DifferentiableAt ℝ (fun y => starVec n (toVec (b a y)) - dzbar (x a) y) z :=
      DifferentiableAt.sub (((starVec n ∘L (toVecCLM n).restrictScalars ℝ).differentiableAt).comp z
        (DifferentiableAt.comp (g := uncurry b) (f := fun w => (a, w)) z
          ((hb.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ a, hz⟩)).differentiableAt
            (by simp)) (by fun_prop)))
        ((contDiffAt_dz (hxz a z hz)).2.differentiableAt (by simp))
    have e : (fun y => b a y - dz (fun w => T (starVec n (x a w))) y) =ᶠ[𝓝 z]
        fun y => T (starVec n (starVec n (toVec (b a y)) - dzbar (x a) y)) := by
      filter_upwards [hU.mem_nhds hz] with y hy
      have hd := (hxz a y hy).differentiableAt (by simp)
      have h1 : DifferentiableAt ℝ (fun w => starVec n (x a w)) y :=
        (starVec n).differentiableAt.comp y hd
      rw [(dz_clm T h1).1, map_sub, starVec_starVec, map_sub, hT]
      exact congrArg (fun v => b a y - T v) (dz_antilinear starVec_smul hd).1
    refine (DifferentiableAt.congr_of_eventuallyEq (T.differentiableAt.comp z
      (differentiableAt_of_dzbar_eq_zero ((starVec n).differentiableAt.comp z hH) ?_))
        e).differentiableWithinAt
    exact (dz_antilinear starVec_smul hH).2.trans
      ((congrArg (starVec n) ((hxa a trivial).2 z hz).2).trans (map_zero _))

/-- The forms of tangent vectors are equivariant. -/
theorem IsTangentForm.isEquivariantForm
    [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
    {ρ : IrreducibleRep g n d} {v : EuclideanSpace ℝ (Fin (moduliDim g n))}
    {b : ℂ → Matrix (Fin n) (Fin n) ℂ} (hb : IsTangentForm h ρ v b) (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) {ι : RelatorGroup g →* SL(2, ℝ)}
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) :
    IsEquivariantForm ι (adjointRep ρ) fun z => toVec (b z) := by
  obtain ⟨L, -, -, hL, -⟩ := id hb
  obtain ⟨J, hJ⟩ := exists_isRotationBy hg hL hh
  obtain ⟨f, hf, hfv, -⟩ := exists_holomorphic hL hg hh hJ
  have h1 := hb.sub (hfv v)
  rw [sub_self] at h1
  obtain ⟨e, he, hbe⟩ := h1.exists_eq_dz
  have h2 := he.mem_equivariantMaps hι
  have h3 : ∀ z ∈ upperHalfPlaneSet,
      toVec (b z) = toVec (f v z) + dz (fun w => toVec (e w)) z := fun z hz => by
    have h4 := (dz_clm (toVecCLM n) (he.differentiableAt hz)).1
    simp only [toVecCLM_apply] at h4
    rw [h4, ← map_add, ← hbe z hz, add_sub_cancel]
  intro γ z hz
  beta_reduce
  rw [h3 z hz, h3 _ (moebius_mem _ hz), smul_add, map_add,
    (h2.1.dz_moebius (h2.2.of_le (by norm_num)) γ hz).1]
  exact congrArg (· + _) (toVec_smul_moebius hι (hf v) γ z hz)

/-- The derivatives of a family of sections, up to the commutator with a connection, are
sections. -/
theorem isAffineSection_cderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → IrreducibleRep g n d} {a : V} (hF : IsSmoothFamilyAt 𝓘(ℝ, V) F a) {ξ : V × V}
    {x : V → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hx : ContDiffOn ℝ ∞ (uncurry x) (univ ×ˢ upperHalfPlaneSet))
    (hxa : ∀ b, IsAffineSection h (F b) 0 (x b)) {E : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hE : IsAffineSection h (F a) (logVariation F ξ a) E) :
    IsAffineSection h (F a) 0 fun z =>
      cderiv ξ (fun b => x b z) a - (E z * x a z - x a z * E z) := by
  have hs : ∀ z ∈ upperHalfPlaneSet, ContDiffAt ℝ ∞ (uncurry x) (a, z) := fun z hz =>
    hx.contDiffAt ((isOpen_univ.prod isOpen_upperHalfPlaneSet).mem_nhds ⟨mem_univ a, hz⟩)
  have h1 : ContDiffOn ℝ ∞ (fun z => cderiv ξ (fun b => x b z) a) upperHalfPlaneSet := by
    have h2 : ContDiffOn ℝ ∞ (fun z => cderiv (paramVector ξ) (uncurry x) (a, z))
        upperHalfPlaneSet := fun z hz =>
      ((contDiffAt_cderiv (hs z hz)).comp z (f := fun w => (a, w)) (by fun_prop)).contDiffWithinAt
    exact h2.congr fun z hz => (cderiv_paramVector ((hs z hz).differentiableAt (by simp))).symm
  refine ⟨h1.sub ((hE.contDiffOn.mul (hxa a).contDiffOn).sub ((hxa a).contDiffOn.mul
    hE.contDiffOn)), fun y z hz => ?_⟩
  have hd : DifferentiableAt ℝ (fun b => x b z) a := DifferentiableAt.comp (g := uncurry x)
    (f := fun b => (b, z)) a ((hs z hz).differentiableAt (by simp)) (by fun_prop)
  have h0 : star ((F a).holonomy (FreeGroup.of y)) * (F a).holonomy (FreeGroup.of y) = 1 :=
    mul_eq_one_comm.1 ((F a).holonomy_mul_star _)
  simp only [(hxa _).apply_moebius y z hz, hE.apply_moebius y z hz, Pi.zero_apply, zero_add]
  rw [cderiv_conj_unitary ((hF.contDiffAt_matrix _).differentiableAt (by simp)) hd
    fun b => (F b).holonomy_mul_star _, logVariation]
  have h3 : ∀ A B : Matrix (Fin n) (Fin n) ℂ, (F a).holonomy (FreeGroup.of y) * A *
      star ((F a).holonomy (FreeGroup.of y)) * ((F a).holonomy (FreeGroup.of y) * B *
        star ((F a).holonomy (FreeGroup.of y))) = (F a).holonomy (FreeGroup.of y) * (A * B) *
          star ((F a).holonomy (FreeGroup.of y)) := fun A B => by
    simp only [mul_assoc]
    rw [← mul_assoc (star _) ((F a).holonomy _), h0, one_mul]
  simp only [mul_sub, sub_mul, add_mul, mul_add]
  rw [h3, h3]
  abel

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]

/-- **The holomorphic parts of a smooth family of forms** of tangent vectors. -/
theorem exists_holomorphicPart (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {F : V → IrreducibleRep g n d}
    (hF : ∀ a, IsSmoothFamilyAt 𝓘(ℝ, V) F a) {σ : V → EuclideanSpace ℝ (Fin (moduliDim g n))}
    {b : V → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hb : ContDiffOn ℝ ∞ (uncurry b) (univ ×ˢ upperHalfPlaneSet))
    (hb0 : ∀ a, ∀ z ∈ upperHalfPlaneSet, Matrix.trace (b a z) = 0)
    (hbσ : ∀ a, IsTangentForm h (F a) (σ a) (b a)) {E : V → V → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hE : ∀ a v, IsAffineSection h (F a) (logVariation F (v, I • v) a) (E a v))
    (hE0 : ∀ a v, ∀ z ∈ upperHalfPlaneSet, dz (E a v) z = 0)
    (hex : ∀ a v, ∃ e, IsAffineSection h (F a) 0 e ∧ ∀ z ∈ upperHalfPlaneSet,
      cderiv (v, I • v) (fun c => b c z) a - (E a v z * b a z - b a z * E a v z) = dz e z) :
    ∃ φ : V → ℂ → Matrix (Fin n) (Fin n) ℂ,
      ContDiffOn ℝ ∞ (uncurry φ) (univ ×ˢ upperHalfPlaneSet) ∧
      (∀ a, IsAdjointDifferential h (F a) (φ a)) ∧ (∀ a, IsTangentForm h (F a) (σ a) (φ a)) ∧
      ∀ a v, ∃ e, IsAffineSection h (F a) 0 e ∧ ∀ z ∈ upperHalfPlaneSet,
        cderiv (v, I • v) (fun c => φ c z) a - (E a v z * φ a z - φ a z * E a v z) = dz e z := by
  obtain ⟨ι, hι, hpc⟩ := exists_surfaceHom hg hh
  obtain ⟨x, hx, hxa, hxd⟩ := exists_hodgeFamily_matrix hF hι hpc hb hb0 fun a =>
    (hbσ a).isEquivariantForm hg hh hι
  have hat : ∀ a, ∀ z ∈ upperHalfPlaneSet, ContDiffAt ℝ ∞ (uncurry x) (a, z) := fun a z hz =>
    hx.contDiffAt ((isOpen_univ.prod isOpen_upperHalfPlaneSet).mem_nhds ⟨mem_univ a, hz⟩)
  have hbat : ∀ a, ∀ z ∈ upperHalfPlaneSet, ContDiffAt ℝ ∞ (uncurry b) (a, z) := fun a z hz =>
    hb.contDiffAt ((isOpen_univ.prod isOpen_upperHalfPlaneSet).mem_nhds ⟨mem_univ a, hz⟩)
  have hdz : ∀ a, ∀ z ∈ upperHalfPlaneSet,
      ContDiffAt ℝ ∞ (fun p : V × ℂ => dz (x p.1) p.2) (a, z) :=
    fun a z hz => (contDiffAt_dz_param (f := x) (hat a z hz)).1
  have hφσ : ∀ a, IsTangentForm h (F a) (σ a) fun z => b a z - dz (x a) z := fun a =>
    ((hbσ a).add_dz (by simpa using (hxa a).const_smul (-1))).congr fun z hz => by
      have h1 := (dz_const_smul (-1) ((hxa a).differentiableAt hz)).1
      simp only [neg_one_smul] at h1
      beta_reduce
      rw [h1, sub_eq_add_neg]
  refine ⟨fun a z => b a z - dz (x a) z, fun p hp =>
    ((hbat p.1 p.2 hp.2).sub (hdz p.1 p.2 hp.2)).contDiffWithinAt, fun a => ?_, hφσ, fun a v => ?_⟩
  · obtain ⟨L, -, -, hL, -⟩ := id (hφσ a)
    obtain ⟨J, hJ⟩ := exists_isRotationBy hg hL hh
    obtain ⟨f, hf, hfv, -⟩ := IsTangentForm.exists_holomorphic hL hg hh hJ
    have h1 := (hφσ a).eqOn hg hh (hfv _) (hxd a) (differentiableOn_of_isAdjointDifferential (hf _))
    refine isAdjointDifferential_of_moebius (hxd a) (fun z hz => ?_) fun y z hz => ?_
    · exact (congrArg Matrix.trace (h1 hz)).trans ((hf _).2.1 ⟨z, hz⟩)
    · have h2 := (hφσ a).isEquivariantForm hg hh hι (PresentedGroup.mk _ (FreeGroup.of y)) z hz
      rw [adjointRep_mk, ← map_smul] at h2
      rw [← hι]
      exact toVec.injective h2
  · obtain ⟨e, he, hez⟩ := hex a v
    have h1 := isAffineSection_cderiv (hF a) hx hxa (hE a v)
    refine ⟨_, by simpa using he.sub h1, fun z hz => ?_⟩
    have hEd := (hE a v).differentiableAt hz
    have hxd' := (hxa a).differentiableAt hz
    have hEx := hEd.fun_mul hxd'
    have hxE := hxd'.fun_mul hEd
    have h2 : DifferentiableAt ℝ (fun z => cderiv (v, I • v) (fun c => x c z) a) z := by
      simpa only [sub_add_cancel] using (h1.differentiableAt hz).fun_add (hEx.fun_sub hxE)
    have hd : ∀ {f : V × ℂ → Matrix (Fin n) (Fin n) ℂ}, ContDiffAt ℝ ∞ f (a, z) →
        DifferentiableAt ℝ (fun c => f (c, z)) a := fun hf =>
      DifferentiableAt.comp (f := fun c => (c, z)) a (hf.differentiableAt (by simp)) (by fun_prop)
    have h3 : cderiv (v, I • v) (fun c => b c z - dz (x c) z) a =
        cderiv (v, I • v) (fun c => b c z) a - cderiv (v, I • v) (fun c => dz (x c) z) a :=
      cderiv_sub (hd (hbat a z hz)) (hd (hdz a z hz))
    have h4 : dz (fun w => cderiv (v, I • v) (fun c => x c w) a) z =
      cderiv (v, I • v) (fun c => dz (x c) z) a := dz_cderiv (hat a z hz) _
    rw [dz_sub (he.differentiableAt hz) (h1.differentiableAt hz), dz_sub h2 (hEx.fun_sub hxE),
      dz_sub hEx hxE, (dz_mul hEd hxd').1, (dz_mul hxd' hEd).1, hE0 a v z hz, h4, ← hez z hz, h3]
    simp only [mul_sub, sub_mul, zero_mul, mul_zero, zero_add, add_zero]
    abel

end FurtherTheory.Faithful
