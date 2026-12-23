/-
The group ring of a free abelian group as a ring of Laurent polynomials.
-/
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Data.Real.Basic

/-!
# The group ring of a free abelian group as a ring of Laurent polynomials

## Main definitions

* `Published2.AbelianCovering.laurentEquiv b`: the isomorphism from the ring of Laurent polynomials
  to the group ring of a free abelian group with a basis.
* `Published2.AbelianCovering.restrictBasis φ b`: a basis of a module over a ring is a basis over an
  isomorphic ring.
-/

universe v w

namespace Published2.AbelianCovering

/-- A basis of a module over a ring is a basis over an isomorphic ring. -/
noncomputable def restrictBasis {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) {M : ModuleCat S}
    {κ : Type*} (b : Module.Basis κ S M) :
    Module.Basis κ R ((ModuleCat.restrictScalars φ.toRingHom).obj M) :=
  letI : Module R M := Module.compHom M φ.toRingHom
  b.mapCoeffs φ.symm fun c x => congrArg (· • x) (φ.apply_symm_apply c)

theorem restrictBasis_apply {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) {M : ModuleCat S}
    {κ : Type*} (b : Module.Basis κ S M) (i : κ) : restrictBasis φ b i = b i :=
  letI : Module R M := Module.compHom M φ.toRingHom
  b.mapCoeffs_apply φ.symm (fun c x => congrArg (· • x) (φ.apply_symm_apply c)) i

theorem restrictBasis_repr {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) {M : ModuleCat S}
    {κ : Type*} (b : Module.Basis κ S M) (x : M) (i : κ) :
    φ ((restrictBasis φ b).repr x i) = b.repr x i := by
  let : Module R M := Module.compHom M φ.toRingHom
  have h := congrArg (fun g => φ (g i)) (LinearEquiv.congr_fun (b.mapCoeffs_repr φ.symm
    fun c x => congrArg (· • x) (φ.apply_symm_apply c)) x)
  refine h.trans ?_
  simp only [RingEquiv.symm_symm, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply]
  exact (Module.compHom.toLinearEquiv φ).apply_symm_apply _

variable {G : Type w} [AddCommGroup G] {ι : Type v}

/-- The isomorphism from the ring of Laurent polynomials `ℤ[t_i, t_i⁻¹]` to the group ring of the
free abelian group `G` with basis `b`: it sends the variable `t_i` to the basis element `b i`. -/
noncomputable def laurentEquiv (b : Module.Basis ι ℤ G) :
    AddMonoidAlgebra ℤ (ι →₀ ℤ) ≃+* MonoidAlgebra ℤ (Multiplicative G) :=
  (AddMonoidAlgebra.mapDomainRingEquiv ℤ b.repr.symm.toAddEquiv).trans
    (AddMonoidAlgebra.toMultiplicative ℤ G)

theorem laurentEquiv_single (b : Module.Basis ι ℤ G) (m : ι →₀ ℤ) (r : ℤ) :
    laurentEquiv b (AddMonoidAlgebra.single m r) =
      MonoidAlgebra.single (Multiplicative.ofAdd (b.repr.symm m)) r := by
  simp [laurentEquiv]

theorem laurentEquiv_variable (b : Module.Basis ι ℤ G) (i : ι) :
    laurentEquiv b (AddMonoidAlgebra.single (Finsupp.single i 1) 1) =
      MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (b i)) := by
  rw [laurentEquiv_single, Module.Basis.repr_symm_single_one]
  rfl

/-- The group of the translations of the line by integers has a basis with one element, the
translation by `1`. -/
theorem exists_basis_zmultiples_one :
    ∃ b : Module.Basis Unit ℤ (AddSubgroup.zmultiples (1 : ℝ)), ∀ x : ℝ, b () +ᵥ x = x + 1 := by
  let f : ℤ →+ AddSubgroup.zmultiples (1 : ℝ) :=
    zmultiplesHom _ ⟨1, AddSubgroup.mem_zmultiples 1⟩
  have hf : ∀ k, (f k : ℝ) = k := fun k => by simp [f]
  have hf' : Function.Bijective f := by
    refine ⟨fun k l h => ?_, fun x => ?_⟩
    · exact_mod_cast (hf k).symm.trans ((congrArg Subtype.val h).trans (hf l))
    · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 x.2
      exact ⟨k, Subtype.ext ((hf k).trans (by rw [← hk, zsmul_one]))⟩
  refine ⟨(Module.Basis.singleton Unit ℤ).map (AddEquiv.ofBijective f hf').toIntLinearEquiv,
    fun x => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.singleton_apply]
  show (f 1 : ℝ) + x = x + 1
  rw [hf, Int.cast_one, add_comm]

end Published2.AbelianCovering
