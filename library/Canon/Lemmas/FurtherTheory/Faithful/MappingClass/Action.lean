/-
The mapping class group acts on the moduli space by symplectomorphisms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Compatible
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Atlas
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Curves
import Canon.Lemmas.FurtherTheory.Faithful.Locus.SymplecticForm
import Canon.Lemmas.FurtherTheory.Faithful.MappingClass.Pairing
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The action of the mapping classes on the moduli space

The automorphisms of the extended surface group that fix its centre act on the moduli space of flat
connections by homeomorphisms, on its irreducible locus by diffeomorphisms, and these preserve the
form of Atiyah and Bott.

## Main results

* `FurtherTheory.Faithful.isHomeomorph_smul`: the action on the moduli space is continuous.
* `FurtherTheory.Faithful.IsModuliAtlas.exists_diffeomorph`: it is smooth on the irreducible locus.
* `FurtherTheory.Faithful.IsAtiyahBottForm.exists_symplecticForm`: the form of Atiyah and Bott is
  symplectic.
* `FurtherTheory.Faithful.IsAtiyahBottForm.apply_mfderiv_precompModuli`: the action preserves it.
-/

open FlatConnection QuantumRep.SUn Matrix
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- An automorphism of the extended surface group acts continuously on the representations. -/
theorem continuous_smul_variety (α : SurfaceGroupExtension.centreAut g) :
    Continuous fun ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d) => α • ρ := by
  have := isTopologicalGroup_su (n := n)
  have hc : ∀ w : FreeGroup (Option (Fin g × Fin 2)),
      Continuous fun ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d) =>
        FreeGroup.lift ρ.1 w := fun w => by
    induction w using FreeGroup.induction_on with
    | C1 => simpa using continuous_const
    | of x =>
      simp only [FreeGroup.lift_apply_of]
      exact (continuous_apply x).comp continuous_subtype_val
    | inv_of x h =>
      simp only [map_inv]
      exact h.inv
    | mul v w hv hw =>
      simp only [map_mul]
      exact hv.mul hw
  refine continuous_induced_rng.2 (continuous_pi fun o => ?_)
  obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ ((α⁻¹).1 (PresentedGroup.of o))
  refine (hc w).congr fun ρ => ?_
  show _ = PresentedGroup.toGroup ρ.2.1 ((α⁻¹).1 (PresentedGroup.of o))
  rw [← hw]
  rfl

/-- **The mapping classes act on the moduli space by homeomorphisms.** -/
theorem isHomeomorph_smul (α : SurfaceGroupExtension.centreAut g) :
    IsHomeomorph fun x : SpecialUnitaryModuli g n d => α • x := by
  have hc : ∀ α : SurfaceGroupExtension.centreAut g,
      Continuous fun x : SpecialUnitaryModuli g n d => α • x := fun α =>
    continuous_quot_lift _ (continuous_quotient_mk'.comp (continuous_smul_variety α))
  exact isHomeomorph_iff_exists_inverse.2 ⟨hc α, fun x => α⁻¹ • x, inv_smul_smul α,
    smul_inv_smul α, hc α⁻¹⟩

section Family

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth family of representations composed with an automorphism is smooth. -/
theorem IsSmoothFamilyAt.precompRep {F : M → IrreducibleRep g n d} {p : M}
    (hF : IsSmoothFamilyAt I F p) (α : SurfaceGroupExtension.centreAut g) :
    IsSmoothFamilyAt I (fun q => Faithful.precompRep α (F q)) p := fun x i j => by
  obtain ⟨w', hw'⟩ := exists_mk_map_some_eq (α.1 (PresentedGroup.mk _ (FreeGroup.map some
    (FreeGroup.of x))))
  simp only [holonomy_precompRep hw']
  exact hF.contMDiffAt_holonomy w' i j

end Family

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)]

/-- **The mapping classes act smoothly** on the irreducible locus. -/
theorem IsModuliAtlas.contMDiff_precompModuli (hA : IsModuliAtlas g n d) (hg : 0 < g)
    (α : SurfaceGroupExtension.centreAut g) :
    ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) ∞
      (precompModuli α : irreducibleModuli g n d → irreducibleModuli g n d) := fun m => by
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  obtain ⟨U, σ, hU, hρ, -, hσ⟩ := hA.exists_section hg ρ
  refine (hA.contMDiffAt_toModuli hg ((hσ _ hρ).2.precompRep α)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hρ] with m hm
  rw [toModuli_precompRep, (hσ m hm).1]

/-- The action of a mapping class on the irreducible locus is a diffeomorphism. -/
theorem IsModuliAtlas.exists_diffeomorph (hA : IsModuliAtlas g n d) (hg : 0 < g)
    (α : SurfaceGroupExtension.centreAut g) :
    ∃ F : irreducibleModuli g n d ≃ₘ^∞⟮𝓡 (moduliDim g n), 𝓡 (moduliDim g n)⟯
      irreducibleModuli g n d, ⇑F = precompModuli α :=
  ⟨{ toFun := precompModuli α
     invFun := precompModuli α⁻¹
     left_inv := fun m => Subtype.ext (by
       show (α⁻¹)⁻¹ • α⁻¹ • m.1 = m.1
       rw [inv_smul_smul])
     right_inv := fun m => Subtype.ext (by
       show α⁻¹ • (α⁻¹)⁻¹ • m.1 = m.1
       rw [smul_inv_smul])
     contMDiff_toFun := hA.contMDiff_precompModuli hg α
     contMDiff_invFun := hA.contMDiff_precompModuli hg α⁻¹ }, rfl⟩

section Form

variable {C : ℝ} {Ω : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
  EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ}

/-- **The form of Atiyah and Bott is symplectic.** -/
theorem IsAtiyahBottForm.exists_symplecticForm (hΩ : IsAtiyahBottForm C Ω)
    (hA : IsModuliAtlas g n d) (hg : 0 < g) (hC : C ≠ 0) :
    ∃ σ : SymplecticForm (𝓡 (moduliDim g n)) (irreducibleModuli g n d),
      ∀ m v w, σ.toFun m ![v, w] = Ω m v w := by
  obtain ⟨σ, hσ, -⟩ := hA.exists_symplecticForm hg hC
  refine ⟨σ, fun m v w => ?_⟩
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap hg ρ
  obtain ⟨c, rfl⟩ := hL.surjective v
  obtain ⟨c', rfl⟩ := hL.surjective w
  exact (hσ ρ L hL c c').trans (hΩ.apply_tangentMap hL c c').symm

omit [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] in
/-- The form of Atiyah and Bott on the velocities of two curves composed with an automorphism. -/
theorem IsAtiyahBottForm.apply_precompRep (hΩ : IsAtiyahBottForm C Ω)
    (α : SurfaceGroupExtension.centreAut g) {γ γ' : ℝ → IrreducibleRep g n d}
    (hγ : IsSmoothRepCurve γ) (hγ' : IsSmoothRepCurve γ') (h0 : γ 0 = γ' 0) :
    Ω (precompModuli α (γ 0).toModuli)
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (precompRep α (γ t)).toModuli) 0 (1 : ℝ))
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (precompRep α (γ' t)).toModuli) 0 (1 : ℝ)) =
    Ω (γ 0).toModuli
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ))
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ' t).toModuli) 0 (1 : ℝ)) := by
  have h1 := hΩ _ _ (isSmoothRepCurve_precompRep hγ α) (isSmoothRepCurve_precompRep hγ' α)
    (congrArg (precompRep α) h0)
  have h2 := hΩ γ γ' hγ hγ' h0
  refine h1.trans (Eq.trans ?_ h2.symm)
  exact congrArg (C * ·) (atiyahBottPairing_precomp (fun x w' hw => velocity_precompRep hw γ)
    fun x w' hw => velocity_precompRep hw γ')

/-- **The mapping classes preserve the form of Atiyah and Bott.** -/
theorem IsAtiyahBottForm.apply_mfderiv_precompModuli (hΩ : IsAtiyahBottForm C Ω)
    (hA : IsModuliAtlas g n d) (hg : 0 < g) (α : SurfaceGroupExtension.centreAut g)
    (m : irreducibleModuli g n d) (v w : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    Ω (precompModuli α m)
      (mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (precompModuli α) m v)
      (mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (precompModuli α) m w) = Ω m v w := by
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap hg ρ
  obtain ⟨c, rfl⟩ := hL.surjective v
  obtain ⟨c', rfl⟩ := hL.surjective w
  obtain ⟨γ, hγ, rfl, hv⟩ := exists_curve ρ c
  obtain ⟨γ', hγ', h0', hv'⟩ := exists_curve _ c'
  have hα := (hA.contMDiff_precompModuli hg α (γ 0).toModuli).mdifferentiableAt (by simp)
  have hd : ∀ γ : ℝ → IrreducibleRep g n d, IsSmoothRepCurve γ →
      MDifferentiableAt 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 := fun γ hγ =>
    (hA.contMDiffAt_toModuli hg (isSmoothRepCurve_iff.1 hγ 0)).mdifferentiableAt (by simp)
  have e : (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin (moduliDim g n))) = L c :=
    (hL.mfderiv_eq γ hγ rfl).trans (congrArg L (Subtype.ext hv))
  have e' : (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ' t).toModuli) 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin (moduliDim g n))) = L c' :=
    (hL.mfderiv_eq γ' hγ' h0').trans (congrArg L (Subtype.ext hv'))
  have h := hΩ.apply_precompRep α hγ hγ' h0'.symm
  exact (form_apply_eq (E := EuclideanSpace ℝ (Fin (moduliDim g n)))
    (F := mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) (precompModuli α) (γ 0).toModuli)
    (mfderiv_precompModuli rfl hα (hd γ hγ))
    (mfderiv_precompModuli h0' hα (hd γ' hγ')) e e').trans
      (h.trans (congrArg₂ (fun a b => Ω (γ 0).toModuli a b) e e'))

end Form

end FurtherTheory.Faithful
