/-
The complex structures on the irreducible locus are natural under the mapping class group.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Rotation
import Canon.Lemmas.QuantumRep.SUnCentraliser

/-!
# Naturality of the complex structures

An automorphism `α` of the extended surface group that fixes its centre moves a representation `ρ`
to `ρ ∘ α` and a marking `h` to `h ∘ α`.  A twisted holomorphic form for `h` and `ρ` is one for
`h ∘ α` and `ρ ∘ α`, and its periods are composed with `α`.  Hence the differential of the action
on the irreducible locus carries the complex structure of `h` to that of `h ∘ α`.

## Main definitions

* `FurtherTheory.Faithful.precompRep`, `FurtherTheory.Faithful.precompModuli`: the action.

## Main results

* `FurtherTheory.Faithful.isHarmonicPair_precomp`
-/

open Complex Matrix Set FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

variable (g) in
/-- The relator of the surface group is the central generator of the extended one. -/
theorem mk_map_some_relator : PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.map some
    (FreeGroup.mk (surfaceWord g))) = SurfaceGroupExtension.centre g := by
  have h := PresentedGroup.one_of_mem (rels := surfaceExtensionRels g)
    (mem_insert (FreeGroup.map some (FreeGroup.mk (surfaceWord g)) * (FreeGroup.of none)⁻¹) _)
  rwa [map_mul, map_inv, mul_inv_eq_one] at h

/-- Every element of the extended surface group is a word in the generators of the surface
group. -/
theorem exists_mk_map_some_eq (y : SurfaceGroupExtension g) :
    ∃ w : FreeGroup (Fin g × Fin 2),
      PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.map some w) = y := by
  refine PresentedGroup.generated_by _
    ((PresentedGroup.mk (surfaceExtensionRels g)).comp (FreeGroup.map some)).range (fun o => ?_) y
  cases o with
  | some x => exact ⟨FreeGroup.of x, by simp [PresentedGroup.of]⟩
  | none => exact ⟨FreeGroup.mk (surfaceWord g), mk_map_some_relator g⟩

/-- A representation as a homomorphism of the extended surface group. -/
def extensionHom (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) :
    SurfaceGroupExtension g →* specialUnitaryGroup (Fin n) ℂ :=
  PresentedGroup.toGroup ρ.2.1

/-- The values of a representation at words. -/
theorem coe_extensionHom_mk (ρ : IrreducibleRep g n d) (w : FreeGroup (Fin g × Fin 2)) :
    (extensionHom ρ.1 (PresentedGroup.mk _ (FreeGroup.map some w))).1 = ρ.holonomy w := by
  have h : ((extensionHom ρ.1).comp (PresentedGroup.mk _)).comp (FreeGroup.map some) =
      FreeGroup.lift fun x => ρ.1.1 (some x) :=
    FreeGroup.ext_hom _ _ fun x => by
      simp only [MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of]
      exact PresentedGroup.toGroup.of ρ.1.2.1
  exact congrArg (fun F : FreeGroup (Fin g × Fin 2) →* _ => (F w).1) h

/-- The action of an automorphism composes the homomorphism with it. -/
theorem extensionHom_inv_smul (α : SurfaceGroupExtension.centreAut g)
    (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) (y : SurfaceGroupExtension g) :
    extensionHom (α⁻¹ • ρ) y = extensionHom ρ (α.1 y) :=
  (PresentedGroup.toGroup.unique (α⁻¹ • ρ).2.1 ((extensionHom ρ).comp α.1.toMonoidHom) fun o => by
    change _ = PresentedGroup.toGroup ρ.2.1 ((α⁻¹)⁻¹.1 _)
    rw [inv_inv]
    rfl).symm

/-- The representation `ρ ∘ α`. -/
def precompRep (α : SurfaceGroupExtension.centreAut g) (ρ : IrreducibleRep g n d) :
    IrreducibleRep g n d :=
  ⟨α⁻¹ • ρ.1, ρ.2.1, fun W hW => ρ.2.2 W fun o v hv => by
    have hz : ∀ y, extensionHom (α⁻¹ • ρ.1) y ∈ invariantSubgroup W :=
      PresentedGroup.generated_by _ ((invariantSubgroup W).comap (extensionHom (α⁻¹ • ρ.1)))
        fun o => Subgroup.mem_comap.2 (mem_invariantSubgroup (by
          rw [extensionHom, PresentedGroup.toGroup.of]
          exact hW o))
    have h := hz (α.1.symm (PresentedGroup.of o))
    rw [extensionHom_inv_smul, MulEquiv.apply_symm_apply, extensionHom,
      PresentedGroup.toGroup.of] at h
    exact mulVec_mem_of_mem_invariantSubgroup h hv⟩

/-- The values of `ρ ∘ α` at words. -/
theorem holonomy_precompRep {α : SurfaceGroupExtension.centreAut g}
    {w w' : FreeGroup (Fin g × Fin 2)}
    (h : PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.map some w') =
      α.1 (PresentedGroup.mk _ (FreeGroup.map some w))) (ρ : IrreducibleRep g n d) :
    (precompRep α ρ).holonomy w = ρ.holonomy w' := by
  rw [← coe_extensionHom_mk, ← coe_extensionHom_mk, h]
  exact congrArg Subtype.val (extensionHom_inv_smul α ρ.1 _)

/-- A smooth curve of representations composed with an automorphism is smooth. -/
theorem isSmoothRepCurve_precompRep {γ : ℝ → IrreducibleRep g n d} (hγ : IsSmoothRepCurve γ)
    (α : SurfaceGroupExtension.centreAut g) : IsSmoothRepCurve fun t => precompRep α (γ t) :=
  fun x i j => by
  obtain ⟨w', hw'⟩ := exists_mk_map_some_eq (α.1 (PresentedGroup.mk _ (FreeGroup.map some
    (FreeGroup.of x))))
  simp only [holonomy_precompRep hw']
  exact hγ.contDiff_holonomy w' i j

/-- The velocity of a curve composed with an automorphism. -/
theorem velocity_precompRep {α : SurfaceGroupExtension.centreAut g}
    {w w' : FreeGroup (Fin g × Fin 2)}
    (h : PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.map some w') =
      α.1 (PresentedGroup.mk _ (FreeGroup.map some w))) (γ : ℝ → IrreducibleRep g n d) :
    velocity (fun t => precompRep α (γ t)) w = velocity γ w' := by
  simp only [velocity, holonomy_precompRep h]

/-- A twisted form for `h` and `ρ` is one for `h ∘ α` and `ρ ∘ α`. -/
theorem isAdjointDifferential_precompRep (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {ρ : IrreducibleRep g n d} {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : IsAdjointDifferential h ρ f) (α : SurfaceGroupExtension.centreAut g) :
    IsAdjointDifferential (h.comp α.1.toMonoidHom) (precompRep α ρ) f := by
  refine ⟨hf.1, hf.2.1, fun x z => ?_⟩
  obtain ⟨w', hw'⟩ := exists_mk_map_some_eq (α.1 (PresentedGroup.mk _ (FreeGroup.map some
    (FreeGroup.of x))))
  obtain ⟨ι, hι, -⟩ := exists_surfaceHom hg hh
  have e : ι (PresentedGroup.mk _ w') = markedGenerator (h.comp α.1.toMonoidHom) x :=
    (surfaceHom_mk hι w').trans (congrArg h hw')
  have hx := toVec_smul_moebius hι hf (PresentedGroup.mk _ w') z z.im_pos
  rw [adjointRep_mk, ← map_smul, e, (hasDerivAt_moebius _ z.im_pos).deriv] at hx
  rw [holonomy_precompRep hw', coe_markedGenerator_smul]
  exact toVec.injective hx

/-- The map of the irreducible locus that composes representations with `α`. -/
def precompModuli (α : SurfaceGroupExtension.centreAut g) (m : irreducibleModuli g n d) :
    irreducibleModuli g n d :=
  ⟨α⁻¹ • m.1, by
    obtain ⟨m, ρ, hρ, rfl⟩ := m
    exact (precompRep α ⟨ρ, hρ⟩).toModuli.2⟩

/-- The class of `ρ ∘ α`. -/
theorem toModuli_precompRep (α : SurfaceGroupExtension.centreAut g) (ρ : IrreducibleRep g n d) :
    (precompRep α ρ).toModuli = precompModuli α ρ.toModuli := rfl

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]

/-- The tangent vector of a curve of representations composed with an automorphism. -/
theorem mfderiv_precompModuli {α : SurfaceGroupExtension.centreAut g}
    {γ : ℝ → IrreducibleRep g n d} {ρ : IrreducibleRep g n d} (h0 : γ 0 = ρ)
    (hα : MDifferentiableAt (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (precompModuli α) ρ.toModuli)
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0) :
    (mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (precompModuli α) ρ.toModuli
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ)) :
        EuclideanSpace ℝ (Fin (moduliDim g n))) =
      mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (precompRep α (γ t)).toModuli) 0 (1 : ℝ) := by
  subst h0
  exact (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) => L 1)
    (mfderiv_comp (0 : ℝ) hα hγ)).symm

/-- **Naturality of harmonic pairs**: composition with an automorphism carries the harmonic pairs
of `h` to those of `h ∘ α`. -/
theorem isHarmonicPair_precomp (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {α : SurfaceGroupExtension.centreAut g}
    (hh' : IsTeichmullerPoint (h.comp α.1.toMonoidHom)) {m : irreducibleModuli g n d}
    (hα : MDifferentiableAt (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (precompModuli α) m)
    (hcurve : ∀ γ : ℝ → IrreducibleRep g n d, IsSmoothRepCurve γ →
      MDifferentiableAt 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0)
    {v w : EuclideanSpace ℝ (Fin (moduliDim g n))} (H : IsHarmonicPair h hh m v w) :
    IsHarmonicPair (h.comp α.1.toMonoidHom) hh' (precompModuli α m)
      (mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (precompModuli α) m v)
      (mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (precompModuli α) m w) := by
  obtain ⟨γ, γ', f, hγ, hγ', h0, rfl, hf, hp, hp', rfl, rfl⟩ := H
  have hper : ∀ {γ₁ : ℝ → IrreducibleRep g n d} {f₁ : ℂ → Matrix (Fin n) (Fin n) ℂ}
      (h1 : IsSmoothRepCurve γ₁) (h2 : γ₁ 0 = γ 0) (hf₁ : IsAdjointDifferential h (γ 0) f₁),
      (∀ x, velocity γ₁ (FreeGroup.of x) =
        harmonicPeriod h hh hf₁ (PresentedGroup.of (some x))) → ∀ x,
      velocity (fun t => precompRep α (γ₁ t)) (FreeGroup.of x) =
        harmonicPeriod (h.comp α.1.toMonoidHom) hh' (isAdjointDifferential_precompRep hg hh hf₁ α)
          (PresentedGroup.of (some x)) := fun {γ₁ f₁} h1 h2 hf₁ hv x => by
    obtain ⟨w', hw'⟩ := exists_mk_map_some_eq (α.1 (PresentedGroup.mk _ (FreeGroup.map some
      (FreeGroup.of x))))
    rw [velocity_precompRep hw']
    refine (periodCocycle_apply hg hh hf₁ (c := h1.velocityCocycle h2) hv w').trans ?_
    rw [hw']
    rfl
  exact ⟨fun t => precompRep α (γ t), fun t => precompRep α (γ' t), f,
    isSmoothRepCurve_precompRep hγ α, isSmoothRepCurve_precompRep hγ' α,
    congrArg (precompRep α) h0, rfl, isAdjointDifferential_precompRep hg hh hf α,
    hper hγ rfl hf hp, hper hγ' h0.symm hf.negStar hp',
    mfderiv_precompModuli rfl hα (hcurve γ hγ), mfderiv_precompModuli h0.symm hα (hcurve γ' hγ')⟩

/-- **Naturality of the complex structures**: the differential of the composition with an
automorphism carries the complex structure of `h` to that of `h ∘ α`. -/
theorem isRotationBy_precomp (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {α : SurfaceGroupExtension.centreAut g}
    (hh' : IsTeichmullerPoint (h.comp α.1.toMonoidHom)) {m : irreducibleModuli g n d}
    (hα : MDifferentiableAt (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (precompModuli α) m)
    (hcurve : ∀ γ : ℝ → IrreducibleRep g n d, IsSmoothRepCurve γ →
      MDifferentiableAt 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0)
    {J J' : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hJ : IsRotationBy (IsHarmonicPair h hh m) J)
    (hJ' : IsRotationBy (IsHarmonicPair (h.comp α.1.toMonoidHom) hh' (precompModuli α m)) J')
    (v : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (precompModuli α) m (J v) =
      J' (mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (precompModuli α) m v) := by
  obtain ⟨w, hw⟩ := hJ.2.1 v
  rw [hJ.2.2 v w hw]
  exact (hJ'.2.2 _ _ (isHarmonicPair_precomp hg hh hh' hα hcurve hw)).symm

end FurtherTheory.Faithful
