import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Basic
import Canon.Published.DifferentialGeometry.SurfacePatch
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Patches of a surface on a part of the plane and on the whole plane

A regular surface patch `Published.DifferentialGeometry.IsRegularSurfacePatch S U x` of a set `S`
has an open set `U` of a plane as its domain. The patches `Canon.SurfacePatch S` are those whose
domain is the whole plane of complex numbers. Every regular surface patch is covered by patches of
this kind, because a disc in its domain can be stretched to the plane.

## Main results

* `Published.Links.SurfacePatch.surfacePatch`: the patches `Canon.SurfacePatch S` are the regular
  surface patches with domain the complex plane.
* `Published.Links.SurfacePatch.exists_surfacePatch`: every point of a regular surface patch lies in
  a patch that is a part of it.
-/

open Set Function Topology
open scoped ContDiff

namespace Published.Links.SurfacePatch

open Published.DifferentialGeometry (IsRegularSurfacePatch)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set V}

/-- A patch of the whole plane is a homeomorphism onto its image. -/
theorem isEmbedding (φ : Canon.SurfacePatch S) : IsEmbedding φ.toFun := by
  refine ⟨⟨le_antisymm φ.continuous.le_induced fun U hU => ?_⟩, φ.injective⟩
  obtain ⟨W, hW, h⟩ := φ.exists_open_image U hU
  refine ⟨W, hW, Set.ext fun z => ⟨fun hz => ?_, fun hz => (h.subset ⟨z, hz, rfl⟩).2⟩⟩
  obtain ⟨w, hw, hwz⟩ := h.superset ⟨φ.mem z, hz⟩
  rwa [← φ.injective hwz]

/-- A patch of the whole plane is a regular surface patch. -/
theorem isRegularSurfacePatch (φ : Canon.SurfacePatch S) :
    IsRegularSurfacePatch S univ φ.toFun where
  finrank_eq := Complex.finrank_real_complex
  isOpen := isOpen_univ
  exists_image_eq := φ.exists_open_image univ isOpen_univ
  isEmbedding := (isEmbedding φ).comp IsEmbedding.subtypeVal
  contDiffOn := φ.contDiff.contDiffOn
  injective_fderiv z _ := φ.injective_fderiv z

/-- A regular surface patch on the complex plane, as a patch. -/
def ofRegular {x : ℂ → V} (h : IsRegularSurfacePatch S univ x) : Canon.SurfacePatch S where
  toFun := x
  contDiff := contDiffOn_univ.1 h.contDiffOn
  injective z w hzw := congrArg Subtype.val
    (h.isEmbedding.injective (a₁ := ⟨z, mem_univ z⟩) (a₂ := ⟨w, mem_univ w⟩) hzw)
  injective_fderiv z := h.injective_fderiv z (mem_univ z)
  mem z := by
    obtain ⟨W, -, hW⟩ := h.exists_image_eq
    exact (hW.subset ⟨z, mem_univ z, rfl⟩).1
  exists_open_image U hU := by
    obtain ⟨W, hW, h1⟩ := h.exists_image_eq
    obtain ⟨W', hW', h2⟩ := h.isEmbedding.isInducing.isOpen_iff.1
      (hU.preimage continuous_subtype_val)
    refine ⟨W ∩ W', hW.inter hW', ?_⟩
    have h3 (z : ℂ) : x z ∈ W' ↔ z ∈ U := Set.ext_iff.1 h2 ⟨z, mem_univ z⟩
    rw [← inter_assoc, ← h1]
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, mem_univ z, rfl⟩, (h3 z).2 hz⟩
    · rintro ⟨⟨z, -, rfl⟩, hz⟩
      exact ⟨z, (h3 z).1 hz, rfl⟩

variable (S) in
/-- **The patches `Canon.SurfacePatch` are the regular surface patches on the complex plane.** A
patch of a set `S` in a normed space, as an injective immersion of the complex plane in `S` that
takes open sets to open sets of `S`, is the same as a regular surface patch
`Published.DifferentialGeometry.IsRegularSurfacePatch` of `S` whose domain is the complex plane. -/
def surfacePatch : Canon.SurfacePatch S ≃ {x : ℂ → V // IsRegularSurfacePatch S univ x} where
  toFun φ := ⟨φ.toFun, isRegularSurfacePatch φ⟩
  invFun x := ofRegular x.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every point of a regular surface patch `x` on an open set `U` of any plane lies in a patch
`Canon.SurfacePatch` of the same set that is a part of `x`: it is `x` after a smooth embedding `χ`
of the complex plane onto an open part of `U`. -/
theorem exists_surfacePatch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    {x : E → V} (h : IsRegularSurfacePatch S U x) {q : E} (hq : q ∈ U) :
    ∃ (φ : Canon.SurfacePatch S) (χ : ℂ → E), ContDiff ℝ ∞ χ ∧ IsOpenEmbedding χ ∧
      (∀ z, Injective (fderiv ℝ χ z)) ∧ χ 0 = q ∧ range χ ⊆ U ∧ φ.toFun = x ∘ χ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by rw [h.finrank_eq]; omega)
  let L : ℂ ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq
    (Complex.finrank_real_complex.trans h.finrank_eq.symm)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (h.isOpen.preimage L.continuous) (L.symm q)
    (by simpa using hq)
  have hχ := Canon.IsPlaneEmbedding.univBall (L.symm q) r
  set χ : ℂ → E := L ∘ OpenPartialHomeomorph.univBall (L.symm q) r with hdef
  have hsmooth : ContDiff ℝ ∞ χ := L.contDiff.comp hχ.contDiff
  have hopen : IsOpenEmbedding χ := .of_continuous_injective_isOpenMap hsmooth.continuous
    (L.injective.comp hχ.injective) (L.toHomeomorph.isOpenMap.comp hχ.isOpenMap)
  have hinj (z : ℂ) : Injective (fderiv ℝ χ z) := by
    rw [hdef, L.comp_fderiv]
    exact L.injective.comp (hχ.injective_fderiv z)
  have hU (z : ℂ) : χ z ∈ U := hball (by
    rw [← OpenPartialHomeomorph.univBall_target _ hr]
    exact (OpenPartialHomeomorph.univBall _ r).map_source (by simp))
  have hx (z : ℂ) : ContDiffAt ℝ ∞ x (χ z) :=
    h.contDiffOn.contDiffAt (h.isOpen.mem_nhds (hU z))
  have hreg : IsRegularSurfacePatch S univ (x ∘ χ) := by
    refine ⟨Complex.finrank_real_complex, isOpen_univ, ?_, ?_, ?_, fun z _ => ?_⟩
    · obtain ⟨W, hW, h1⟩ := h.exists_image_eq
      obtain ⟨W', hW', h2⟩ := h.isEmbedding.isInducing.isOpen_iff.1
        (hopen.isOpen_range.preimage continuous_subtype_val)
      refine ⟨W ∩ W', hW.inter hW', ?_⟩
      rw [← inter_assoc, ← h1]
      ext v
      constructor
      · rintro ⟨z, -, rfl⟩
        exact ⟨⟨χ z, hU z, rfl⟩, (Set.ext_iff.1 h2 ⟨χ z, hU z⟩).2 ⟨z, rfl⟩⟩
      · rintro ⟨⟨w, hw, rfl⟩, hw'⟩
        obtain ⟨z, hz⟩ := (Set.ext_iff.1 h2 ⟨w, hw⟩).1 hw'
        exact ⟨z, mem_univ z, congrArg x hz⟩
    · exact (h.isEmbedding.comp (hopen.isEmbedding.codRestrict U hU)).comp IsEmbedding.subtypeVal
    · exact (contDiff_iff_contDiffAt.2 fun z => (hx z).comp z hsmooth.contDiffAt).contDiffOn
    · rw [fderiv_comp z ((hx z).differentiableAt (by simp)) (hsmooth.differentiable (by simp) z)]
      exact (h.injective_fderiv _ (hU z)).comp (hinj z)
  exact ⟨ofRegular hreg, χ, hsmooth, hopen, hinj, by simp [hdef], range_subset_iff.2 hU, rfl⟩

end Published.Links.SurfacePatch
