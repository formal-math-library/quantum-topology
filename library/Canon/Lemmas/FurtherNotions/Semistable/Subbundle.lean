/-
Exact sequences of vector bundles on a curve and their generic fibres.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Basic
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Subsheaves

/-!
# The degree of a subbundle

The stalks of a subbundle of a vector bundle on a curve, with a vector bundle as the quotient, are
those of the bundle in the subspace of its generic fibre. So its degree is that of the subspace. The
stalks of the quotient are the images of those of the bundle.

## Main results

* `FurtherNotions.Semistable.fibreMap_mem_stalkSubgroup_iff`
* `FurtherNotions.Semistable.chi_restrict_range_fibreMap`
* `FurtherNotions.Semistable.range_fibreMap`, `FurtherNotions.Semistable.exists_fibreMap_eq`
* `FurtherNotions.Semistable.quotKerEquiv_mem_lattice_iff`
* `FurtherNotions.Semistable.chi_add_chi_of_shortExact`
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet ClassicalLanglands.CurveBridge

namespace FurtherNotions.Semistable

variable {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]

/-- The dimension of the generic fibre of a vector bundle. -/
theorem finrank_genericFibre {M : X.Modules} {r : ℕ}
    (hM : Scheme.Modules.IsLocallyFreeOfRank r M) :
    Module.finrank X.functionField (GenericFibre M) = r := by
  obtain ⟨U, hx, e, he⟩ := exists_frame_fin hM (genericPoint X)
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  rw [finrank_eq_card he, Fintype.card_fin]

/-- The zero map is zero on generic fibres. -/
theorem fibreMap_zero (M N : X.Modules) : fibreMap (0 : M ⟶ N) = 0 :=
  LinearMap.ext fun v ↦ fibreMap_eq 0 (g := 0) (fun U _ _ ↦ (map_zero (toFibre N U)).symm) v

/-- The stalks of a quotient are the images of those of the bundle. -/
theorem exists_fibreMap_eq {M N : X.Modules} (g : M ⟶ N) [Epi g] {x : X} {v : GenericFibre N}
    (hv : v ∈ stalkSubgroup N x) : ∃ w ∈ stalkSubgroup M x, fibreMap g w = v := by
  obtain ⟨U, hx, s, rfl⟩ := mem_stalkSubgroup.1 hv
  obtain ⟨V, hVU, hxV, t, ht⟩ := Scheme.Modules.exists_app_eq_res_of_epi g s x hx
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  refine ⟨toFibre M V t, toFibre_mem_stalkSubgroup t hxV, ?_⟩
  rw [fibreMap_toFibre, ht]
  exact toFibre_res hVU s

/-- The map to a quotient is surjective on generic fibres. -/
theorem fibreMap_surjective {M N : X.Modules} (g : M ⟶ N) [Epi g] :
    Function.Surjective (fibreMap g) := fun v ↦ by
  obtain ⟨U, hU, s, rfl⟩ := exists_toFibre_eq_of_fibre v
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  obtain ⟨w, -, hw⟩ := exists_fibreMap_eq g (toFibre_mem_stalkSubgroup s hU)
  exact ⟨w, hw⟩

variable {S : ShortComplex X.Modules}

/-- The generic fibres of vector bundles in an exact sequence form an exact sequence. -/
theorem range_fibreMap (hS : S.ShortExact) (h₃ : HasFrames S.X₃) :
    LinearMap.range (fibreMap S.f) = LinearMap.ker (fibreMap S.g) := by
  have := hS.mono_f
  refine le_antisymm (LinearMap.range_le_ker_iff.2 ?_) fun v hv ↦ ?_
  · rw [← fibreMap_comp, S.zero, fibreMap_zero]
  · obtain ⟨U, hU, s, rfl⟩ := exists_toFibre_eq_of_fibre v
    have : Nonempty U := ⟨⟨_, hU⟩⟩
    rw [LinearMap.mem_ker, fibreMap_toFibre] at hv
    obtain ⟨t, ht⟩ := Scheme.Modules.exists_app_eq_of_exact hS.exact U s
      (toFibre_injective h₃ U (hv.trans (map_zero _).symm))
    exact ⟨toFibre _ U t, by rw [fibreMap_toFibre, ht]⟩

section

variable (hS : S.ShortExact) (h₂ : HasFrames S.X₂) (h₃ : HasFrames S.X₃)

include hS h₂ h₃

/-- **The stalks of a subbundle** are those of the bundle in its generic fibre. -/
theorem fibreMap_mem_stalkSubgroup_iff {x : X} {v : GenericFibre S.X₁} :
    fibreMap S.f v ∈ stalkSubgroup S.X₂ x ↔ v ∈ stalkSubgroup S.X₁ x := by
  have := hS.mono_f
  refine ⟨fun h ↦ ?_, fibreMap_mem_stalkSubgroup S.f⟩
  obtain ⟨U, hx, s, hs⟩ := mem_stalkSubgroup.1 h
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have h0 : fibreMap S.g (fibreMap S.f v) = 0 :=
    LinearMap.mem_ker.1 (range_fibreMap hS h₃ ▸ LinearMap.mem_range_self _ v)
  obtain ⟨t, ht⟩ := Scheme.Modules.exists_app_eq_of_exact hS.exact U s
    (toFibre_injective h₃ U (by rw [← fibreMap_toFibre, hs, h0, map_zero]))
  exact mem_stalkSubgroup.2 ⟨U, hx, t, fibreMap_injective_of_hasFrames h₂ S.f (by
    rw [fibreMap_toFibre, ht, hs])⟩

variable {k : Type u} [Field k] [IsAlgClosed k] (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f]

/-- **The Euler characteristic of a subbundle** is that of its generic fibre. -/
theorem chi_restrict_range_fibreMap (h₁ : HasFrames S.X₁) :
    letI := functionFieldAlgebra f
    letI := fibreModule f S.X₁
    letI := fibreModule f S.X₂
    haveI := fibreModule_isScalarTower f S.X₂
    CurveField.chi (CurveField.restrict (lattice f S.X₂) (LinearMap.range (fibreMap S.f))) =
      CurveField.chi (lattice f S.X₁) :=
  have := hS.mono_f
  chi_restrict_range f h₁ (fibreMap_injective_of_hasFrames h₂ S.f) fun _ _ ↦
    fibreMap_mem_stalkSubgroup_iff hS h₂ h₃

end

/-- **The lattices of a quotient bundle** are the quotients of those of the bundle. -/
theorem quotKerEquiv_mem_lattice_iff {k : Type u} [Field k] [IsAlgClosed k] (f : X ⟶ Spec (.of k))
    [IsSmoothProjectiveCurve f] {M N : X.Modules} (g : M ⟶ N) [Epi g] :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    letI := fibreModule f N
    haveI := fibreModule_isScalarTower f M
    ∀ P v, (fibreMap g).quotKerEquivOfSurjective (fibreMap_surjective g) v ∈ lattice f N P ↔
      v ∈ CurveField.quotient (lattice f M) (LinearMap.ker (fibreMap g)) P := by
  intro P v
  obtain ⟨x, rfl⟩ := (placeEquiv f).surjective P
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
  refine (mem_lattice_toPlace f).trans ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨w, hw, hwv⟩ := exists_fibreMap_eq g h
    exact ⟨w, (mem_lattice_toPlace f).2 hw, (Submodule.Quotient.eq _).2 (by
      rw [LinearMap.mem_ker, map_sub, hwv]; exact sub_self _)⟩
  · rintro ⟨w, hw, hwv⟩
    have h1 : fibreMap g w = fibreMap g v := sub_eq_zero.1 ((map_sub _ _ _).symm.trans
      ((Submodule.Quotient.eq _).1 hwv))
    exact h1 ▸ fibreMap_mem_stalkSubgroup g ((mem_lattice_toPlace f).1 hw)

/-- **The Euler characteristics of vector bundles in an exact sequence add up.** -/
theorem chi_add_chi_of_shortExact {k : Type u} [Field k] [IsAlgClosed k] (f : X ⟶ Spec (.of k))
    [IsSmoothProjectiveCurve f] (hS : S.ShortExact) (h₁ : HasFrames S.X₁) (h₂ : HasFrames S.X₂)
    (h₃ : HasFrames S.X₃) :
    letI := functionFieldAlgebra f
    letI := fibreModule f S.X₁
    letI := fibreModule f S.X₂
    letI := fibreModule f S.X₃
    CurveField.chi (lattice f S.X₁) + CurveField.chi (lattice f S.X₃) =
      CurveField.chi (lattice f S.X₂) := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f S.X₂
  let _ := fibreModule f S.X₃
  have := fibreModule_isScalarTower f S.X₂
  have := fibreModule_isScalarTower f S.X₃
  have := isCurveField f
  have := finiteDimensional_genericFibre h₂
  have := hS.epi_g
  have hL := isLatticeFamily_lattice f h₂
  rw [← CurveField.chi_restrict_add_chi_quotient hL (LinearMap.ker (fibreMap S.g)),
    ← range_fibreMap hS h₃, chi_restrict_range_fibreMap hS h₂ h₃ f h₁, range_fibreMap hS h₃]
  exact congrArg _ (CurveField.chi_congr (hL.quotient _).isFiniteFamily
    (((fibreMap S.g).quotKerEquivOfSurjective (fibreMap_surjective S.g)).restrictScalars k)
      (quotKerEquiv_mem_lattice_iff f S.g))

end FurtherNotions.Semistable
