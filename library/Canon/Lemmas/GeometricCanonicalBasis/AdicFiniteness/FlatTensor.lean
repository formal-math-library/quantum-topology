import Canon.Lemmas.GeometricCanonicalBasis.Comparison.Amitsur
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Tensor products with flat modules and Čech complexes

Tensor products with a flat module over a ring `k` keep the Amitsur complexes of functors to
`k`-modules exact. Over a principal ideal domain the elements of a tensor product with a
torsion-free module are combinations with linearly independent coefficients, and a combination of
this kind vanishes only if the elements are torsion.

## Main definitions and results

* `tensorGroup`: the tensor product with a module, as a functor to abelian groups.
* `IsAmitsurExact.tensorGroup`: tensor products of exact Amitsur complexes with flat modules.
* `exists_linearIndependent_sum_tmul`, `exists_smul_eq_zero_of_sum_tmul_eq_zero`: combinations with
  linearly independent coefficients.
-/

universe w

open CategoryTheory StatementNotions.EtaleCohomology.FunctorComplex TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {k : Type} [CommRing k] (B : Type) [AddCommGroup B] [Module k B]

/-- The tensor product with a module, as a functor to abelian groups. -/
noncomputable def tensorGroup : ModuleCat.{w} k ⥤ AddCommGrpCat.{w} where
  obj N := .of (B ⊗[k] N)
  map f := AddCommGrpCat.ofHom (f.hom.lTensor B).toAddMonoidHom
  map_id N := by
    ext x
    exact LinearMap.lTensor_id_apply B N x
  map_comp f g := by
    ext x
    exact LinearMap.lTensor_comp_apply B g.hom f.hom x

instance : (tensorGroup.{w} (k := k) B).Additive where
  map_add {_ _ f g} := by
    ext x
    exact LinearMap.congr_fun (LinearMap.lTensor_add B f.hom g.hom) x

section Amitsur

variable {D : Type*} [Category* D] {T : D ⥤ D} {η : 𝟭 D ⟶ T} {E : D}

/-- The differentials of the Amitsur complex of a functor to a preadditive category. -/
theorem exists_amitsur_comp {A : Type*} [Category* A] [Preadditive A] (P : D ⥤ A) (q : ℕ) :
    ∃ a : P.obj (power T E q) ⟶ P.obj (power T E (q + 1)), ∀ (R : A ⥤ AddCommGrpCat.{w})
      [R.Additive], amitsur η q (P ⋙ R) E = (R.map a).hom := by
  induction q generalizing P with
  | zero => exact ⟨P.map (toObj η E), fun _ _ ↦ rfl⟩
  | succ q ih =>
    obtain ⟨a, ha⟩ := ih (T ⋙ P)
    let b : P.obj (power T E (q + 1)) ⟶ P.obj (power T E (q + 2)) :=
      P.map (toObj η (power T E (q + 1)))
    let a' : P.obj (power T E (q + 1)) ⟶ P.obj (power T E (q + 2)) := a
    refine ⟨b - a', fun R _ ↦ ?_⟩
    rw [R.map_sub]
    exact congrArg ((R.map b).hom - ·) (ha R)

variable {B} in
/-- The Amitsur complex of the tensor product with a flat module is exact. -/
theorem IsAmitsurExact.tensorGroup [Module.Flat k B] {P : D ⥤ ModuleCat.{w} k}
    (h : IsAmitsurExact η (P ⋙ forget₂ (ModuleCat k) AddCommGrpCat) E) :
    IsAmitsurExact η (P ⋙ tensorGroup B) E where
  injective := Module.Flat.lTensor_preserves_injective_linearMap (P.map (toObj η E)).hom h.injective
  exists_eq q y hy := by
    obtain ⟨a, ha⟩ := exists_amitsur_comp.{w} (η := η) (E := E) P q
    obtain ⟨b, hb⟩ := exists_amitsur_comp.{w} (η := η) (E := E) P (q + 1)
    have hab : Function.Exact a.hom b.hom := by
      have ha' := DFunLike.congr_fun (ha (forget₂ (ModuleCat k) AddCommGrpCat))
      have hb' := DFunLike.congr_fun (hb (forget₂ (ModuleCat k) AddCommGrpCat))
      refine fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
      · obtain ⟨z, hz⟩ := h.exists_eq q x ((hb' x).trans hx)
        exact ⟨z, (ha' z).symm.trans hz⟩
      · rintro ⟨z, rfl⟩
        exact (hb' _).symm.trans ((congrArg _ (ha' z).symm).trans (amitsur_amitsur (η := η)
          (G := P ⋙ forget₂ (ModuleCat k) AddCommGrpCat) q E z))
    rw [hb] at hy
    rw [ha]
    exact (Module.Flat.lTensor_exact B hab y).1 hy

end Amitsur

section Module

variable {N : Type*} [AddCommGroup N] [Module k N]

/-- Tensor products commute with finite products. -/
theorem bijective_lTensor_pi {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module k (M i)] {f : ∀ i, N →ₗ[k] M i} (h : Function.Bijective fun x i ↦ f i x) :
    Function.Bijective fun (x : B ⊗[k] N) i ↦ (f i).lTensor B x := by
  classical
  have := Fintype.ofFinite ι
  let e := (LinearEquiv.ofBijective (LinearMap.pi f) h).lTensor B ≪≫ₗ TensorProduct.piRight k k B M
  convert e.bijective with x i
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b y =>
    simp only [e, LinearMap.lTensor_tmul, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
      TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, Pi.add_apply]

variable {B}

/-- The elements of a tensor product with a torsion-free module over a principal ideal domain are
combinations with linearly independent coefficients. -/
theorem exists_linearIndependent_sum_tmul [IsDomain k] [IsPrincipalIdealRing k]
    [Module.IsTorsionFree k B] (x : B ⊗[k] N) : ∃ (n : ℕ) (b : Fin n → B) (t : Fin n → N),
      LinearIndependent k b ∧ x = ∑ i, b i ⊗ₜ t i := by
  obtain ⟨M, hM, h⟩ :=
    TensorProduct.exists_finite_submodule_left_of_setFinite {x} (Set.finite_singleton x)
  obtain ⟨y, rfl⟩ := h rfl
  obtain ⟨n, c⟩ := Module.basisOfFiniteTypeTorsionFree' (R := k) (M := M)
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := N) c
  refine ⟨n, fun i ↦ c i, fun i ↦ e y i, c.linearIndependent.map' _ M.ker_subtype, ?_⟩
  have hy : y = ∑ i, c i ⊗ₜ e y i := by
    refine (e.symm_apply_apply y).symm.trans ?_
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
    exact Finsupp.sum_fintype _ _ fun i ↦ TensorProduct.tmul_zero _ _
  conv_lhs => rw [hy]
  simp

/-- If a combination with linearly independent coefficients vanishes, then the elements are
torsion. -/
theorem exists_smul_eq_zero_of_sum_tmul_eq_zero (S : Submonoid k) (K : Type*) [Field K]
    [Algebra k K] [IsLocalization S K] [Module K B] [IsScalarTower k K B] {n : ℕ} {b : Fin n → B}
    (hb : LinearIndependent k b) {t : Fin n → N} (h : ∑ i, b i ⊗ₜ[k] t i = 0) (i : Fin n) :
    ∃ s ∈ S, s • t i = 0 := by
  have hb' := hb.localization K S
  let c := Module.Basis.span hb'
  obtain ⟨g, hg⟩ := (c.coord i).exists_extend
  have hg' (j : Fin n) : g (b j) = if j = i then 1 else 0 := by
    have h₁ : g (c j) = c.coord i (c j) := LinearMap.congr_fun hg (c j)
    rwa [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      Module.Basis.span_apply hb' j] at h₁
  have h₁ := congrArg ((g.restrictScalars k).rTensor N) h
  have h₂ : TensorProduct.mk k K N 1 (t i) = 0 := by
    rw [map_zero, map_sum, Finset.sum_eq_single i] at h₁
    · simpa [hg'] using h₁
    · intro j _ hj
      simp [hg', hj]
    · simp
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff S (TensorProduct.mk k K N 1)).1 h₂
  exact ⟨s, s.2, hs⟩

end Module

end ComparisonTheorems.GeometricCanonicalBasis
