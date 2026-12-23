/-
Harmonic primitives of twisted holomorphic forms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.HarmonicFamily
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Singular
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Stokes
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.TraceFree
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Uniqueness

/-!
# Harmonic primitives

At a point of Teichmüller space every tangent cocycle of an irreducible representation has one
harmonic primitive: a map of the half-plane to the skew-Hermitian trace-free matrices that is
equivariant for the affine action of the cocycle and has a holomorphic derivative `∂`, which is a
twisted holomorphic form.

## Main definitions

* `FurtherTheory.Faithful.markingHom`: a point of Teichmüller space on the surface group.
* `FurtherTheory.Faithful.surfaceCocycle`: a tangent cocycle on the surface group.
* `FurtherTheory.Faithful.IsHarmonicPrimitive`: harmonic primitives.

## Main results

* `FurtherTheory.Faithful.isHarmonicPrimitive_of_affine`: the skew part of a harmonic map.
* `FurtherTheory.Faithful.IsHarmonicPrimitive.isAdjointDifferential`: the twisted form.
* `FurtherTheory.Faithful.IsHarmonicPrimitive.eqOn`: uniqueness.
-/

open Complex Matrix Set Filter Topology FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

section Marking

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)}

open scoped Classical in
/-- The homomorphism of the surface group underneath a point of Teichmüller space. -/
def markingHom (h : SurfaceGroupExtension g →* SL(2, ℝ)) : RelatorGroup g →* SL(2, ℝ) :=
  if H : ∃ ι : RelatorGroup g →* SL(2, ℝ), ∀ x, ι (PresentedGroup.of x) = markedGenerator h x then
    H.choose
  else 1

/-- The values at the generators. -/
theorem markingHom_of (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (x : Fin g × Fin 2) :
    markingHom h (PresentedGroup.of x) = markedGenerator h x := by
  have H : ∃ ι : RelatorGroup g →* SL(2, ℝ), ∀ x, ι (PresentedGroup.of x) = markedGenerator h x :=
    (exists_surfaceHom hg hh).imp fun _ h => h.1
  rw [markingHom, dif_pos H]
  exact H.choose_spec x

/-- The values at the words. -/
theorem markingHom_mk (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (w : FreeGroup (Fin g × Fin 2)) :
    markingHom h (PresentedGroup.mk _ w) = FreeGroup.lift (markedGenerator h) w :=
  congrArg (fun φ : FreeGroup _ →* _ => φ w) (FreeGroup.ext_hom
    ((markingHom h).comp (PresentedGroup.mk _)) (FreeGroup.lift (markedGenerator h)) fun x => by
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      exact markingHom_of hg hh x)

/-- The surface group acts properly and cocompactly. -/
theorem isProperCocompact_markingHom (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) :
    IsProperCocompact (markingHom h) := by
  obtain ⟨ι, hι, hp⟩ := exists_surfaceHom hg hh
  rwa [show markingHom h = ι from PresentedGroup.ext fun x => by rw [markingHom_of hg hh, hι]]

end Marking

section Cocycle

variable {ρ : IrreducibleRep g n d}

/-- A tangent cocycle vanishes at the identity. -/
theorem tangentCocycle_one (c : ρ.tangentCocycles) : c.1 1 = 0 := by
  have h := c.2.2.1 1 1
  simpa [IrreducibleRep.holonomy] using h

/-- A tangent cocycle vanishes on the relations of the surface group. -/
theorem tangentCocycle_eq_zero (c : ρ.tangentCocycles) {w : FreeGroup (Fin g × Fin 2)}
    (hw : PresentedGroup.mk {FreeGroup.mk (surfaceWord g)} w = 1) : c.1 w = 0 := by
  let K : Subgroup (FreeGroup (Fin g × Fin 2)) :=
    { carrier := {w | adjointRep ρ (PresentedGroup.mk _ w) = 1 ∧ c.1 w = 0}
      one_mem' := ⟨by simp, tangentCocycle_one c⟩
      mul_mem' := fun {v w} hv hw => ⟨by rw [map_mul, map_mul, hv.1, hw.1, one_mul], by
        rw [c.2.2.1, hv.2, hw.2]; simp⟩
      inv_mem' := fun {w} hw => ⟨by rw [map_inv, map_inv, hw.1, inv_one], by
        have h := c.2.2.1 w⁻¹ w
        rw [inv_mul_cancel, tangentCocycle_one, hw.2] at h
        simpa using h.symm⟩ }
  have hK : K.Normal := ⟨fun w hw v => ⟨by simp [hw.1], by
    have h1 := c.2.2.1 v v⁻¹
    have h2 : ρ.holonomy w * c.1 v⁻¹ * star (ρ.holonomy w) = c.1 v⁻¹ :=
      toVec.injective ((adjointRep_mk ρ w _).symm.trans (by rw [hw.1]; rfl))
    rw [mul_inv_cancel, tangentCocycle_one] at h1
    rw [mul_assoc, c.2.2.1, c.2.2.1, hw.2, zero_add, h2, ← h1]⟩⟩
  refine (Subgroup.normalClosure_le_normal (N := K) ?_ ((QuotientGroup.eq_one_iff w).1 hw)).2
  rintro _ rfl
  exact ⟨by rw [PresentedGroup.one_of_mem (mem_singleton _), map_one], c.2.2.2⟩

/-- A tangent cocycle is a function on the surface group. -/
theorem tangentCocycle_congr (c : ρ.tangentCocycles) {v w : FreeGroup (Fin g × Fin 2)}
    (h : PresentedGroup.mk {FreeGroup.mk (surfaceWord g)} v = PresentedGroup.mk _ w) :
    c.1 v = c.1 w := by
  have h1 := c.2.2.1 v (v⁻¹ * w)
  rw [mul_inv_cancel_left, tangentCocycle_eq_zero c (w := v⁻¹ * w) (by
    rw [map_mul, map_inv, h, inv_mul_cancel])] at h1
  simpa using h1.symm

/-- A function on the words, read on the surface group. -/
def surfaceCocycle (c : FreeGroup (Fin g × Fin 2) → Matrix (Fin n) (Fin n) ℂ) (γ : RelatorGroup g) :
    EuclideanSpace ℂ (Fin n × Fin n) :=
  toVec (c (Function.surjInv (PresentedGroup.mk_surjective _) γ))

/-- The values of a tangent cocycle on the surface group. -/
theorem surfaceCocycle_mk (c : ρ.tangentCocycles) (w : FreeGroup (Fin g × Fin 2)) :
    surfaceCocycle c.1 (PresentedGroup.mk _ w) = toVec (c.1 w) :=
  congrArg toVec (tangentCocycle_congr c (Function.surjInv_eq (PresentedGroup.mk_surjective _) _))

/-- A tangent cocycle is a cocycle of the surface group. -/
theorem surfaceCocycle_mul (c : ρ.tangentCocycles) (γ δ : RelatorGroup g) :
    surfaceCocycle c.1 (γ * δ) =
      surfaceCocycle c.1 γ + adjointRep ρ γ (surfaceCocycle c.1 δ) := by
  obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ γ
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ δ
  rw [← map_mul, surfaceCocycle_mk, surfaceCocycle_mk, surfaceCocycle_mk, c.2.2.1, map_add,
    adjointRep_mk]

end Cocycle


section Primitive

variable (h : SurfaceGroupExtension g →* SL(2, ℝ)) (ρ : IrreducibleRep g n d)
  (c : FreeGroup (Fin g × Fin 2) → Matrix (Fin n) (Fin n) ℂ)

/-- A map of the half-plane to the skew-Hermitian trace-free matrices is the harmonic primitive of a
cocycle when it is equivariant for the affine action of the cocycle and its derivative `∂` is
holomorphic. -/
structure IsHarmonicPrimitive (Ψ : ℂ → EuclideanSpace ℂ (Fin n × Fin n)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ Ψ upperHalfPlaneSet
  starVec_eq : ∀ z ∈ upperHalfPlaneSet, starVec n (Ψ z) = -Ψ z
  mem : ∀ z ∈ upperHalfPlaneSet, Ψ z ∈ traceFreeSpace n
  affine : IsAffineEquivariant (FreeGroup.lift (markedGenerator h))
    ((adjointRep ρ).comp (PresentedGroup.mk _)) (fun w => toVec (c w)) Ψ
  differentiableOn : DifferentiableOn ℂ (dz Ψ) upperHalfPlaneSet

variable {h ρ c} {Ψ Ψ' : ℂ → EuclideanSpace ℂ (Fin n × Fin n)}

/-- A smooth map is differentiable in the half-plane. -/
theorem differentiableAt_of_contDiffOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℂ → V} (hf : ContDiffOn ℝ ∞ f upperHalfPlaneSet) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    DifferentiableAt ℝ f z :=
  (hf.differentiableOn (by simp)).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)

/-- The skew part of a harmonic map is a harmonic primitive. -/
theorem isHarmonicPrimitive_of_affine (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hc : c ∈ ρ.tangentCocycles) (hΨ : ContDiffOn ℝ ∞ Ψ upperHalfPlaneSet)
    (hΨ' : IsAffineEquivariant (markingHom h) (adjointRep ρ) (surfaceCocycle c) Ψ)
    (hW : ∀ z, Ψ z ∈ traceFreeSpace n) (hd : DifferentiableOn ℂ (dz Ψ) upperHalfPlaneSet) :
    IsHarmonicPrimitive h ρ c fun z => (2⁻¹ : ℂ) • (Ψ z - starVec n (Ψ z)) := by
  have hU := isOpen_upperHalfPlaneSet
  refine ⟨(hΨ.sub ((starVec n).contDiff.comp_contDiffOn hΨ)).const_smul _, fun z _ => ?_,
    fun z _ => Submodule.smul_mem _ _ (Submodule.sub_mem _ (hW z) ?_), fun w z hz => ?_, ?_⟩
  · rw [starVec_smul, map_sub, starVec_starVec, map_inv₀, map_ofNat, ← smul_neg, neg_sub]
  · obtain ⟨A, hA⟩ := toVec.surjective (Ψ z)
    have h1 := hW z
    rw [← hA, mem_traceFreeSpace, LinearEquiv.symm_apply_apply] at h1
    rw [← hA, starVec_toVec, mem_traceFreeSpace, LinearEquiv.symm_apply_apply,
      Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, h1, star_zero]
  · have e := hΨ' (PresentedGroup.mk _ w) z hz
    rw [markingHom_mk hg hh, surfaceCocycle_mk ⟨c, hc⟩] at e
    simp only [e, map_add, starVec_toVec, (hc.1 w).1, starVec_adjointRep, map_smul, map_sub,
      map_neg, MonoidHom.comp_apply]
    module
  · have hd3 : DifferentiableOn ℂ (fun z => starVec n (dzbar Ψ z)) upperHalfPlaneSet :=
      fun z hz => by
        have hz' := hΨ.contDiffAt (hU.mem_nhds hz)
        have h1 := (contDiffAt_dz hz').2.differentiableAt (by simp)
        refine (differentiableAt_of_dzbar_eq_zero ((starVec n).differentiableAt.comp z h1)
          ?_).differentiableWithinAt
        exact (dz_antilinear starVec_smul h1).2.trans (by
          rw [dz_dzbar_comm (hz'.of_le (by norm_cast)),
            dzbar_eq_zero_of_differentiableAt (hd.differentiableAt (hU.mem_nhds hz)), map_zero])
    refine ((hd.sub hd3).const_smul (2⁻¹ : ℂ)).congr fun z hz => ?_
    have hz' := differentiableAt_of_contDiffOn hΨ hz
    have h1 := (starVec n).differentiableAt.comp z hz'
    refine (dz_const_smul (2⁻¹ : ℂ) (hz'.fun_sub h1)).1.trans
      (congrArg ((2⁻¹ : ℂ) • ·) ((dz_sub hz' h1).trans ?_))
    exact congrArg (dz Ψ z - ·) (dz_antilinear starVec_smul hz').1

/-- The derivative `∂̄` of a harmonic primitive. -/
theorem IsHarmonicPrimitive.dzbar_eq (hΨ : IsHarmonicPrimitive h ρ c Ψ) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : dzbar Ψ z = -starVec n (dz Ψ z) := by
  have hd := differentiableAt_of_contDiffOn hΨ.contDiffOn hz
  have e : (fun y => starVec n (Ψ y)) =ᶠ[𝓝 z] fun y => (-1 : ℂ) • Ψ y :=
    eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun y hy =>
      (hΨ.starVec_eq y hy).trans (neg_one_smul ℂ _).symm
  rw [← (dz_antilinear starVec_smul hd).2, (dz_congr e).2, (dz_const_smul _ hd).2, neg_one_smul,
    neg_neg]

/-- The derivative `∂` of a harmonic primitive is a twisted holomorphic form. -/
theorem IsHarmonicPrimitive.isAdjointDifferential (hΨ : IsHarmonicPrimitive h ρ c Ψ) :
    IsAdjointDifferential h ρ fun z => toVec.symm (dz Ψ z) := by
  refine ⟨fun i j => differentiableOn_euclidean.1 hΨ.differentiableOn (i, j), fun z => ?_,
    fun x z => ?_⟩
  · let L : EuclideanSpace ℂ (Fin n × Fin n) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin n) ℂ ℂ ∘ₗ toVec.symm.toLinearMap)
    have e : (fun y => L (Ψ y)) =ᶠ[𝓝 (z : ℂ)] fun _ => 0 :=
      eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos) hΨ.mem
    refine (dz_clm L (differentiableAt_of_contDiffOn hΨ.contDiffOn z.im_pos)).1.symm.trans
      ((dz_congr e).1.trans ?_)
    simp [dz]
  · have h1 := (hΨ.affine.dz_moebius (hΨ.contDiffOn.of_le (by simp)) (FreeGroup.of x) z.im_pos).1
    rw [FreeGroup.lift_apply_of, (hasDerivAt_moebius _ z.im_pos).deriv] at h1
    obtain ⟨A, hA⟩ := toVec.surjective (dz Ψ z)
    rw [coe_markedGenerator_smul]
    refine toVec.injective ?_
    beta_reduce
    rw [map_smul, LinearEquiv.apply_symm_apply, ← hA, LinearEquiv.symm_apply_apply]
    refine h1.trans ?_
    rw [← hA, MonoidHom.comp_apply, adjointRep_mk]

/-- **Harmonic primitives are unique.** -/
theorem IsHarmonicPrimitive.eqOn (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hΨ : IsHarmonicPrimitive h ρ c Ψ) (hΨ' : IsHarmonicPrimitive h ρ c Ψ') :
    EqOn Ψ Ψ' upperHalfPlaneSet := by
  have hs : ContDiffOn ℝ ∞ (Ψ - Ψ') upperHalfPlaneSet := hΨ.contDiffOn.sub hΨ'.contDiffOn
  have h1 : ∀ γ, ∀ z ∈ upperHalfPlaneSet, (Ψ - Ψ') (moebius (markingHom h γ) z) =
      adjointRep ρ γ ((Ψ - Ψ') z) := fun γ z hz => by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
    rw [markingHom_mk hg hh, Pi.sub_apply, Pi.sub_apply, hΨ.affine w z hz, hΨ'.affine w z hz,
      map_sub]
    exact add_sub_add_left_eq_sub _ _ _
  intro z hz
  have h2 := fun γ => apply_eq_of_dz_dzbar_eq_zero (isProperCocompact_markingHom hg hh) h1 hs
    (fun z hz => ?_) γ hz
  · exact sub_eq_zero.1
      (eq_zero_of_adjointRep ρ (Submodule.sub_mem _ (hΨ.mem z hz) (hΨ'.mem z hz)) h2)
  · have hU := isOpen_upperHalfPlaneSet.mem_nhds hz
    rw [dz_dzbar_comm ((hs.contDiffAt hU).of_le (by norm_cast))]
    refine dzbar_eq_zero_of_differentiableAt (((hΨ.differentiableOn.sub
      hΨ'.differentiableOn).congr fun y hy => ?_).differentiableAt hU)
    exact dz_sub (differentiableAt_of_contDiffOn hΨ.contDiffOn hy)
      (differentiableAt_of_contDiffOn hΨ'.contDiffOn hy)

end Primitive

end FurtherTheory.Faithful
