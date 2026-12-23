/-
Homology commutes with a flat change of the ring of coefficients.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Flat.Basic

/-!
# Homology and flat change of rings

Let `S` be a flat algebra over `R`, `K` a complex of `R`-modules and `L` a complex of
`S`-modules with isomorphisms `θᵢ : S ⊗ Kᵢ ≅ Lᵢ` that commute with the differentials.  Then
`S ⊗ Hᵢ(K) ≅ Hᵢ(L)`, naturally in the pair of complexes.

## Main definitions and results

* `HomologicalComplex.cyclesBaseChange`: the map `S ⊗ Zᵢ(K) → Zᵢ(L)` given by `θ`.
* `HomologicalComplex.homologyBaseChange`: the isomorphism on homology.
* `HomologicalComplex.homologyBaseChange_π`: its value on classes.
* `HomologicalComplex.homologyBaseChange_naturality`: its naturality.
* `HomologicalComplex.map_homologyBaseChange_part`: submodules of the chains that correspond
  give classes of cycles that correspond.
-/

universe u

open CategoryTheory TensorProduct

namespace HomologicalComplex

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{u} R) c) (L : HomologicalComplex (ModuleCat.{u} S) c)
  (θ : ∀ i, S ⊗[R] K.X i ≃ₗ[S] L.X i)
  (hθ : ∀ i j x, θ j ((K.d i j).hom.baseChange S x) = (L.d i j).hom (θ i x))

/-- The cycles of a complex of modules are the elements that the differential annihilates. -/
theorem exact_iCycles_d (i : ι) :
    Function.Exact (K.iCycles i).hom (K.d i (c.next i)).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk (K.iCycles i) (K.d i (c.next i)) (K.iCycles_d i _))
      (K.cyclesIsKernel i (c.next i) rfl))

/-- The boundaries of a complex of modules are the cycles of class zero. -/
theorem exact_toCycles_homologyπ (i : ι) :
    Function.Exact (K.toCycles (c.prev i) i).hom (K.homologyπ i).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk (K.toCycles (c.prev i) i) (K.homologyπ i)
        (K.toCycles_comp_homologyπ _ i))
      (K.homologyIsCokernel (c.prev i) i rfl))

/-- A cycle of the first complex, with coefficients in `S`, as a cycle of the second one. -/
noncomputable def cyclesBaseChange (i : ι) : S ⊗[R] K.cycles i →ₗ[S] L.cycles i :=
  (L.liftCycles (A := ModuleCat.of S (S ⊗[R] K.cycles i))
    (ModuleCat.ofHom ((θ i).toLinearMap ∘ₗ (K.iCycles i).hom.baseChange S)) (c.next i) rfl
    (ModuleCat.hom_ext (LinearMap.ext fun x => by
      refine (hθ i (c.next i) ((K.iCycles i).hom.baseChange S x)).symm.trans ?_
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
        (exact_iCycles_d K i).linearMap_comp_eq_zero, LinearMap.baseChange_zero,
        LinearMap.zero_apply, map_zero]
      rfl))).hom

/-- The chain of the cycle given by `θ`. -/
theorem iCycles_cyclesBaseChange (i : ι) (x : S ⊗[R] K.cycles i) :
    (L.iCycles i).hom (cyclesBaseChange K L θ hθ i x) =
      θ i ((K.iCycles i).hom.baseChange S x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (L.liftCycles_i
    (A := ModuleCat.of S (S ⊗[R] K.cycles i)) _ _ _ _)) x

/-- Every class with coefficients in `S` comes from cycles with coefficients in `S`. -/
theorem baseChange_homologyπ_surjective (i : ι) :
    Function.Surjective ((K.homologyπ i).hom.baseChange S) :=
  LinearMap.lTensor_surjective S
    ((ModuleCat.epi_iff_surjective (K.homologyπ i)).1 inferInstance)

variable [Module.Flat R S]

/-- Every cycle of the second complex comes from cycles of the first one. -/
theorem cyclesBaseChange_surjective (i : ι) :
    Function.Surjective (cyclesBaseChange K L θ hθ i) := fun w => by
  have hw : (K.d i (c.next i)).hom.baseChange S ((θ i).symm ((L.iCycles i).hom w)) = 0 := by
    refine (θ (c.next i)).injective ?_
    rw [hθ, LinearEquiv.apply_symm_apply, map_zero]
    exact (exact_iCycles_d L i).apply_apply_eq_zero w
  obtain ⟨s, hs⟩ := (Module.Flat.lTensor_exact S (exact_iCycles_d K i) _).1 hw
  refine ⟨s, (ModuleCat.mono_iff_injective (L.iCycles i)).1 inferInstance ?_⟩
  rw [iCycles_cyclesBaseChange]
  exact ((θ i).eq_symm_apply).1 hs

/-- The classes of the cycles given by `θ` vanish exactly for the boundaries with coefficients
in `S`. -/
theorem ker_homologyπ_comp_cyclesBaseChange (i : ι) :
    LinearMap.ker ((K.homologyπ i).hom.baseChange S) =
      LinearMap.ker ((L.homologyπ i).hom ∘ₗ cyclesBaseChange K L θ hθ i) := by
  have hinj : Function.Injective (L.iCycles i).hom :=
    (ModuleCat.mono_iff_injective (L.iCycles i)).1 inferInstance
  have hK : Function.Injective ((K.iCycles i).hom.baseChange S) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := S) (K.iCycles i).hom
      ((ModuleCat.mono_iff_injective (K.iCycles i)).1 inferInstance)
  have hto : ∀ u : S ⊗[R] K.X (c.prev i),
      (K.iCycles i).hom.baseChange S ((K.toCycles (c.prev i) i).hom.baseChange S u) =
        (K.d (c.prev i) i).hom.baseChange S u := fun u => by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← ModuleCat.hom_comp,
      K.toCycles_i]
  have hL : ∀ v, (L.iCycles i).hom ((L.toCycles (c.prev i) i).hom v) =
      (L.d (c.prev i) i).hom v := fun v =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (L.toCycles_i (c.prev i) i)) v
  have hex : Function.Exact ((K.toCycles (c.prev i) i).hom.baseChange S)
      ((K.homologyπ i).hom.baseChange S) :=
    Module.Flat.lTensor_exact S (exact_toCycles_homologyπ K i)
  ext x
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  constructor
  · intro hx
    obtain ⟨u, rfl⟩ := (hex x).1 hx
    refine (exact_toCycles_homologyπ L i _).2 ⟨θ _ u, hinj ?_⟩
    rw [iCycles_cyclesBaseChange, hto, hL, hθ]
  · intro hx
    obtain ⟨v, hv⟩ := (exact_toCycles_homologyπ L i _).1 hx
    refine (hex x).2 ⟨(θ _).symm v, hK ((θ i).injective ?_)⟩
    rw [← iCycles_cyclesBaseChange K L θ hθ i x, ← hv, hL, hto, hθ,
      LinearEquiv.apply_symm_apply]

/-- **Homology commutes with flat change of rings**: the class of a cycle with coefficients in
`S` corresponds to the class of its image under `θ`. -/
noncomputable def homologyBaseChange (i : ι) : S ⊗[R] K.homology i ≃ₗ[S] L.homology i :=
  (LinearMap.quotKerEquivOfSurjective ((K.homologyπ i).hom.baseChange S)
      (baseChange_homologyπ_surjective K i)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (ker_homologyπ_comp_cyclesBaseChange K L θ hθ i) ≪≫ₗ
      LinearMap.quotKerEquivOfSurjective ((L.homologyπ i).hom ∘ₗ cyclesBaseChange K L θ hθ i)
        (((ModuleCat.epi_iff_surjective (L.homologyπ i)).1 inferInstance).comp
          (cyclesBaseChange_surjective K L θ hθ i))

/-- The isomorphism on classes. -/
theorem homologyBaseChange_π (i : ι) (x : S ⊗[R] K.cycles i) :
    homologyBaseChange K L θ hθ i ((K.homologyπ i).hom.baseChange S x) =
      (L.homologyπ i).hom (cyclesBaseChange K L θ hθ i x) := by
  rw [homologyBaseChange, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

/-- If a submodule of the chains, with coefficients extended, corresponds to a submodule of the
chains of the second complex, so do the classes of the cycles in them. -/
theorem map_homologyBaseChange_part (i : ι) (A : Submodule R (K.X i))
    (B : Submodule S (L.X i)) (hAB : (A.baseChange S).map (θ i).toLinearMap = B) :
    (((A.comap (K.iCycles i).hom).map (K.homologyπ i).hom).baseChange S).map
        (homologyBaseChange K L θ hθ i).toLinearMap =
      (B.comap (L.iCycles i).hom).map (L.homologyπ i).hom := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    induction u using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero]
      exact Submodule.zero_mem _
    | add a b ha hb =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ ha hb
    | tmul r m =>
      obtain ⟨_, z, hz, rfl⟩ := m
      refine ⟨cyclesBaseChange K L θ hθ i (r ⊗ₜ[R] z), ?_,
        (homologyBaseChange_π K L θ hθ i (r ⊗ₜ[R] z)).symm⟩
      change (L.iCycles i).hom _ ∈ B
      rw [iCycles_cyclesBaseChange, ← hAB]
      exact ⟨_, Submodule.tmul_mem_baseChange_of_mem r hz, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    change (L.iCycles i).hom w ∈ B at hw
    rw [← hAB] at hw
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hw
    let g := (K.d i (c.next i)).hom ∘ₗ A.subtype
    have hg : g.baseChange S u = 0 := by
      refine (θ (c.next i)).injective ?_
      rw [LinearMap.baseChange_comp, LinearMap.comp_apply, hθ, map_zero]
      exact (congrArg (L.d i (c.next i)).hom hu).trans
        ((exact_iCycles_d L i).apply_apply_eq_zero w)
    obtain ⟨s, rfl⟩ :=
      (Module.Flat.lTensor_exact S (LinearMap.exact_subtype_ker_map g) u).1 hg
    let j : LinearMap.ker g →ₗ[R] K.cycles i :=
      (K.liftCycles (A := ModuleCat.of R (LinearMap.ker g))
        (ModuleCat.ofHom (A.subtype ∘ₗ (LinearMap.ker g).subtype)) (c.next i) rfl
        (ModuleCat.hom_ext (LinearMap.ext fun v => v.2))).hom
    have hj : (K.iCycles i).hom ∘ₗ j = A.subtype ∘ₗ (LinearMap.ker g).subtype :=
      congrArg ModuleCat.Hom.hom (K.liftCycles_i (A := ModuleCat.of R (LinearMap.ker g)) _ _ _ _)
    have hw' : cyclesBaseChange K L θ hθ i (j.baseChange S s) = w := by
      refine (ModuleCat.mono_iff_injective (L.iCycles i)).1 inferInstance ?_
      rw [iCycles_cyclesBaseChange, ← LinearMap.comp_apply ((K.iCycles i).hom.baseChange S),
        ← LinearMap.baseChange_comp, hj, LinearMap.baseChange_comp, LinearMap.comp_apply]
      exact hu
    refine ⟨(K.homologyπ i).hom.baseChange S (j.baseChange S s), ?_,
      (homologyBaseChange_π K L θ hθ i _).trans (congrArg _ hw')⟩
    clear hw' hu hg
    induction s using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero]
      exact Submodule.zero_mem _
    | add a b ha hb =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ ha hb
    | tmul r v =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
      refine Submodule.tmul_mem_baseChange_of_mem r ⟨j v, ?_, rfl⟩
      change (K.iCycles i).hom (j v) ∈ A
      rw [← LinearMap.comp_apply (K.iCycles i).hom j, hj]
      exact v.1.2

variable {K' : HomologicalComplex (ModuleCat.{u} R) c}
  {L' : HomologicalComplex (ModuleCat.{u} S) c} (θ' : ∀ i, S ⊗[R] K'.X i ≃ₗ[S] L'.X i)
  (hθ' : ∀ i j x, θ' j ((K'.d i j).hom.baseChange S x) = (L'.d i j).hom (θ' i x))

/-- Chain maps that correspond under the isomorphisms of the chains induce maps that correspond
on homology. -/
theorem homologyBaseChange_naturality (φ : K ⟶ K') (ψ : L ⟶ L')
    (h : ∀ i x, θ' i ((φ.f i).hom.baseChange S x) = (ψ.f i).hom (θ i x)) (i : ι)
    (y : S ⊗[R] K.homology i) :
    homologyBaseChange K' L' θ' hθ' i ((homologyMap φ i).hom.baseChange S y) =
      (homologyMap ψ i).hom (homologyBaseChange K L θ hθ i y) := by
  obtain ⟨x, rfl⟩ := baseChange_homologyπ_surjective K i y
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← ModuleCat.hom_comp,
    homologyπ_naturality, ModuleCat.hom_comp, LinearMap.baseChange_comp, LinearMap.comp_apply,
    homologyBaseChange_π, homologyBaseChange_π, ← LinearMap.comp_apply (homologyMap ψ i).hom,
    ← ModuleCat.hom_comp, homologyπ_naturality, ModuleCat.hom_comp, LinearMap.comp_apply]
  refine congrArg (L'.homologyπ i).hom
    ((ModuleCat.mono_iff_injective (L'.iCycles i)).1 inferInstance ?_)
  rw [iCycles_cyclesBaseChange, ← LinearMap.comp_apply (L'.iCycles i).hom (cyclesMap ψ i).hom,
    ← ModuleCat.hom_comp, cyclesMap_i, ModuleCat.hom_comp, LinearMap.comp_apply,
    iCycles_cyclesBaseChange, ← LinearMap.comp_apply ((K'.iCycles i).hom.baseChange S),
    ← LinearMap.baseChange_comp, ← ModuleCat.hom_comp, cyclesMap_i, ModuleCat.hom_comp,
    LinearMap.baseChange_comp, LinearMap.comp_apply, h]

end HomologicalComplex
