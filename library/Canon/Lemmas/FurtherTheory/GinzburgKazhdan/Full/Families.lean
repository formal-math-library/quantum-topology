/-
Maps of lattices from equivariant families of maps between representations.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Eigenforms.Extremal
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Forms.Tensor
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Full.DualBasis
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Full.Equivariant

/-!
# Extremal forms and equivariant families

Let `ψ` be a linear form on a representation `M` and `p` the form on the lattice of `M` over a
Kostant slice that it gives.  Equivariant families of maps `A j` from `V` to `M` give maps `Φ j` of
the lattices.  If the linear forms `ψ ∘ A j e` are linearly independent then the forms `p ∘ Φ j`
have dual vectors, polynomial in the vector of the torus; and if the families act on `ψ` at `e + x`
as the value at `x` of a function then the function times `p` is `p` after a map of the lattice of
`M`.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_pullForm_extremalForm_eq`: the dual vectors.
* `FurtherTheory.GinzburgKazhdan.exists_extremalForm_eq_mul`: the multiples.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module SatakeCategory WithConv

namespace FurtherTheory.GinzburgKazhdan

open KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A polynomial map to a representation, moved by a polynomial family of points, is polynomial. -/
theorem isPolynomialMap_pointAct {k H E : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    [AddCommGroup E] [Module k E] {V : FDComod k H} {n : E → WithConv (H →ₐ[k] k)}
    (hn : IsPolynomialFamily n) {u : E → V} (hu : IsPolynomialMap k u) :
    IsPolynomialMap k fun x ↦ pointAct V (n x) (u x) := fun l ↦ by
  let b := finBasis k V
  have h := sum_mem (S := polynomialFunctions k E) (t := Finset.univ)
    fun i _ ↦ mul_mem (hu (b.coord i)) (hn (FDComod.coeffMap V l (b i)))
  convert h using 1
  ext x
  beta_reduce
  conv_lhs => rw [← b.sum_repr (u x)]
  rw [map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, smul_eq_mul]
  exact congrArg _ (FDComod.apply_act V l _ (b i))

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg]
  [ConnectedSpace (PrimeSpectrum G.functions)] {X : Type} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {φ : G.functions →ₐc[ℂ] AddMonoidAlgebra ℂ X} {ι Y : Type*} [AddCommGroup Y]
  [Finite ι] {R : RootDatum ι X Y} [R.IsReduced] {F : RootDecomposition φ R} {b : R.Base}
  {y : PointDerivation ℂ (AddMonoidAlgebra ℂ X)} {e f : G.LieAlg} (hF : IsPrincipalFrame F b y e)
  (hehf : IsPrincipalSl2Triple e (PointDerivation.map φ y) f)
  (hS : HasAbelianCentralisers (kostantSlice hehf)) {V M : FDComod ℂ G.functions} {ψ : M →ₗ[ℂ] ℂ}
  {r : ℕ} {N : Fin r → ℕ}

/-- **Dual vectors of composites of an extremal form.** -/
theorem exists_pullForm_extremalForm_eq {μ : ℂ}
    (hψ : ∀ u, ψ (M.lieAction (PointDerivation.map φ y) u) = μ * ψ u)
    {A : ∀ j, MultilinearMap ℂ (fun _ : Fin (N j) ↦ G.LieAlg) (V →ₗ[ℂ] M)}
    (hA : ∀ j, IsEquivariantFamily (A j))
    (hlin : LinearIndependent ℂ fun j ↦ ψ ∘ₗ A j fun _ ↦ e) :
    ∃ (Φ : Fin r → Lattice hS V →ₗ[CentraliserAlgebra (kostantSlice hehf)] Lattice hS M)
      (t : Fin r → PointDerivation ℂ (AddMonoidAlgebra ℂ X) → V), (∀ l, IsPolynomialMap ℂ (t l)) ∧
      ∀ x j l, CartanRing.eval x (pullForm (Φ j) (extremalForm hF hehf hS ψ)
        (Lattice.const hS V (t l x))) = if j = l then 1 else 0 := by
  have hy : ⁅PointDerivation.map φ y, e⁆ = (2 : ℂ) • e := by
    rw [hehf.1.lie_h_e_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat]
  have hV : ⨆ c, (V.lieAction (PointDerivation.map φ y)).eigenspace c = ⊤ :=
    top_unique ((FDComod.iSup_weightSpace φ V).ge.trans (iSup_le fun χ u hu ↦
      Submodule.mem_iSup_of_mem (characterDifferential χ y) (Module.End.mem_eigenspace_iff.2
        (lieAction_map_of_mem V hu y))))
  obtain ⟨u, hu, hAu⟩ := exists_dual_polynomialMap hy (PointDerivation.map φ).toLinearMap
    (fun x ↦ lie_map_map φ y x) hV hψ hA hlin
  choose Φ hΦ using fun j ↦ Lattice.exists_linearMap hS (A := fun x ↦ A j fun _ ↦ x)
    (fun w ↦ isPolynomialMap_id.multilinear ((LinearMap.applyₗ w).compMultilinearMap (A j)))
    fun x z hxz w ↦ (hA j).apply_lieAction hxz w
  refine ⟨Φ, _,
    fun l ↦ isPolynomialMap_pointAct (isPolynomialFamily_torusFamily hF hehf).inv (hu l),
    fun x j l ↦ ?_⟩
  have h : pointAct V (torusFamily hF hehf x) (pointAct V (torusFamily hF hehf x)⁻¹ (u l x)) =
      u l x := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [pullForm_apply, eval_extremalForm, hΦ, Lattice.value_const, (hA j).pointAct_apply,
    adjoint_torusFamily, h, ← hAu x j l]
  rfl

/-- **Multiples of an extremal form.** -/
theorem exists_extremalForm_eq_mul
    {A : ∀ j, MultilinearMap ℂ (fun _ : Fin (N j) ↦ G.LieAlg) (M →ₗ[ℂ] M)}
    (hA : ∀ j, IsEquivariantFamily (A j)) {q : CartanRing hehf φ}
    (hq : ∀ x u, ∑ j, ψ (A j (fun _ ↦ e + PointDerivation.map φ x) u) =
      CartanRing.eval x q * ψ u) :
    ∃ Ψ : Lattice hS M →ₗ[CentraliserAlgebra (kostantSlice hehf)] Lattice hS M,
      ∀ c, extremalForm hF hehf hS ψ (Ψ c) = q * extremalForm hF hehf hS ψ c := by
  have hsum (x : G.LieAlg) (w : M) : (∑ j, A j fun _ ↦ x) w = ∑ j, A j (fun _ ↦ x) w :=
    LinearMap.sum_apply _ _ _
  obtain ⟨Ψ, hΨ⟩ := Lattice.exists_linearMap hS (A := fun x ↦ ∑ j, A j fun _ ↦ x)
    (fun w ↦ by
      simp only [hsum]
      exact .sum _ fun j _ ↦
        isPolynomialMap_id.multilinear ((LinearMap.applyₗ w).compMultilinearMap (A j)))
    fun x z hxz w ↦ by
      rw [hsum, hsum, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (hA j).apply_lieAction hxz w
  refine ⟨Ψ, fun c ↦ CartanRing.ext_eval fun x ↦ ?_⟩
  rw [map_mul, eval_extremalForm, eval_extremalForm, ← hq, hΨ, hsum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [(hA j).pointAct_apply, adjoint_torusFamily]

end FurtherTheory.GinzburgKazhdan
