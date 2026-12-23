import Canon.Lemmas.CategoryTheory.StableSystem.Abelian
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.Translation
import Canon.Lemmas.LanglandsStatement.Satake.InclusionExact
import Canon.Lemmas.LanglandsStatement.Satake.ProjectionSubobjects
import Canon.Lemmas.LanglandsStatement.Satake.SystemBiproducts
import Canon.LanglandsStatement.Satake.SatakeCategory
import Mathlib.CategoryTheory.Abelian.Subcategory

/-!
# The Satake category is abelian

At a level a quasi-coherent submodule or quotient of an object of the Satake category is one:
holonomy, vanishing off the Schubert varieties and invariance along the jets all pass. Kernels
and cokernels of maps of systems are formed levelwise, the direct images along the inclusions
of the levels being exact, so the Satake category is closed under them in the abelian category of
all systems.

## Main results

* `MatrixRealisation.IsSatakeModule.of_mono`, `MatrixRealisation.IsSatakeModule.of_epi`.
* `MatrixRealisation.isClosedUnderKernels_isSatakeSystem`,
  `MatrixRealisation.isClosedUnderCokernels_isSatakeSystem`.
* `MatrixRealisation.abelianSatakeCategory`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry Opposite

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)} {W : X.left.Opens}

omit [CharZero k] [Smooth X.hom] in
/-- A submodule of a module vanishing on an open vanishes there. -/
theorem IsZeroOn.of_mono (f : M' ⟶ M) [Mono f] (h : IsZeroOn M W) : IsZeroOn M' W :=
  fun V hV => ⟨fun _ _ => app_injective_of_mono f V ((h V hV).elim _ _)⟩

omit [CharZero k] [Smooth X.hom] in
/-- A quasi-coherent quotient of a quasi-coherent module vanishing on an open vanishes there. -/
theorem IsZeroOn.of_epi (f : M ⟶ M') [Epi f] (hM : isQuasicoherentDModule X M)
    (hM' : isQuasicoherentDModule X M') (h : IsZeroOn M W) : IsZeroOn M' W := fun V hV => by
  refine ⟨fun s t => dSections_ext_nhds fun x hx => ?_⟩
  obtain ⟨T, hT, hxT, hTV⟩ := exists_isAffineOpen_mem_and_subset hx
  refine ⟨T, hTV, hxT, ?_⟩
  obtain ⟨a, ha⟩ := app_surjective_of_epi hT f hM hM' (restrictDSection M' hTV s)
  obtain ⟨b, hb⟩ := app_surjective_of_epi hT f hM hM' (restrictDSection M' hTV t)
  have := h T (hTV.trans hV)
  exact ha.symm.trans ((congrArg _ (Subsingleton.elim a b)).trans hb)

end ClassicalLanglands

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] smooth_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [IsDomain H] [Algebra.Smooth k H] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X} {N : ℕ}
  {M M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

/-- A quasi-coherent submodule of an object at a level is one. -/
theorem IsSatakeModule.of_mono (h : ρ.IsSatakeModule P N M) (f : M' ⟶ M) [Mono f]
    (hM' : isQuasicoherentDModule (ρ.latticeAmbient N k) M') : ρ.IsSatakeModule P N M' :=
  ⟨h.1.of_mono f hM', h.2.1.imp fun _ hS V hV => (hS V hV).of_mono f,
    ρ.isInvariantAlong_of_mono N h.1.1.1 hM' f h.2.2⟩

/-- A quasi-coherent quotient of an object at a level is one. -/
theorem IsSatakeModule.of_epi (h : ρ.IsSatakeModule P N M) (f : M ⟶ M') [Epi f]
    (hM' : isQuasicoherentDModule (ρ.latticeAmbient N k) M') : ρ.IsSatakeModule P N M' :=
  ⟨h.1.of_epi f hM', h.2.1.imp fun _ hS V hV => (hS V hV).of_epi f h.1.1.1 hM',
    ρ.isInvariantAlong_of_epi N h.1.1.1 hM' f h.2.2⟩

variable (ρ P) [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))]

omit [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] in
/-- Kernels of maps of systems of objects are systems of objects. -/
theorem isClosedUnderKernels_isSatakeSystem : (ρ.IsSatakeSystem P).IsClosedUnderKernels := by
  constructor
  rintro _ ⟨f, c, hc, hA, hB⟩
  obtain ⟨f, rfl⟩ := StableSystemCat.exists_germ_eq f
  obtain ⟨m, hf⟩ := f.2
  obtain ⟨c', hc', ⟨h'⟩⟩ := StableSystemCat.exists_isLimit_kernelSystem f m hf
  refine (ρ.IsSatakeSystem P).prop_of_iso (h'.conePointUniqueUpToIso hc) ?_
  rw [hc']
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  refine ⟨max a b, fun n hn => ?_⟩
  have h := ha n ((le_max_left _ _).trans hn)
  change ρ.IsSatakeModule P n (kernel (f.1 n))
  exact h.of_mono (kernel.ι (f.1 n))
    (isQuasicoherentDModule_kernel _ h.1.1.1 (hb n ((le_max_right _ _).trans hn)).1.1.1)

omit [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))] in
/-- Cokernels of maps of systems of objects are systems of objects. -/
theorem isClosedUnderCokernels_isSatakeSystem : (ρ.IsSatakeSystem P).IsClosedUnderCokernels := by
  constructor
  rintro _ ⟨f, c, hc, hA, hB⟩
  obtain ⟨f, rfl⟩ := StableSystemCat.exists_germ_eq f
  obtain ⟨m, hf⟩ := f.2
  obtain ⟨c', hc', ⟨h'⟩⟩ := StableSystemCat.exists_isColimit_cokernelSystem f m hf
  refine (ρ.IsSatakeSystem P).prop_of_iso (h'.coconePointUniqueUpToIso hc) ?_
  rw [hc']
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  refine ⟨max a b, fun n hn => ?_⟩
  have h := hb n ((le_max_right _ _).trans hn)
  change ρ.IsSatakeModule P n (cokernel (f.1 n))
  exact h.of_epi (cokernel.π (f.1 n))
    (isQuasicoherentDModule_cokernel _ (ha n ((le_max_left _ _).trans hn)).1.1.1 h.1.1.1)

omit [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] in
/-- The Satake category is abelian. -/
@[implicit_reducible]
def abelianSatakeCategory : Abelian (ρ.SatakeCategory P) :=
  haveI := fun n => ρ.preservesFiniteLimits_pushforward_ambientInclusion n
  haveI := fun n => ρ.preservesFiniteColimits_pushforward_ambientInclusion n
  letI := StableSystemCat.abelian k fun n => pushforwardDModule (ρ.ambientInclusion n k)
  haveI := ρ.isClosedUnderKernels_isSatakeSystem P
  haveI := ρ.isClosedUnderCokernels_isSatakeSystem P
  haveI : (ρ.IsSatakeSystem P).ContainsZero :=
    ⟨⟨_, StableSystemCat.isZero_zeroSystem, 0, fun _ _ => isSatakeModule_of_zero (isZero_zero _)⟩⟩
  haveI := ρ.hasFiniteBiproducts_satakeCategory P
  Abelian.mk

end LanglandsStatement.MatrixRealisation

end
