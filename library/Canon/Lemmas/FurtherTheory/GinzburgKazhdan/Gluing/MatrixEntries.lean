/-
Matrix entries of maps between lattices.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gluing.LegFunctions

/-!
# Matrix entries of maps of lattices

A map `f : L(U) → L(W)` of lattices that is linear over the symmetric algebra of the centraliser
sections has at every point `s` of `S` a value `U → W`, which commutes with the centraliser of `s`.
So the functions `(g, s) ↦ η (g f(s) g⁻¹ u)` on `G × S` are constant along the centralisers.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.Lattice.mapValue f s`: the value of a map of lattices.
* `FurtherTheory.GinzburgKazhdan.matrixEntry f η u`: the functions on `G × S`.

## Main results

* `FurtherTheory.GinzburgKazhdan.legDerivative_matrixEntry`: they are constant along the
  centralisers.
-/

noncomputable section

open HopfAlgebra WithConv SatakeCategory TensorProduct

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {S : Set (Module.Dual ℂ G.LieAlg)}
  {hS : HasAbelianCentralisers S} {U W : FDComod ℂ G.functions}
  (f : Lattice hS U →ₗ[CentraliserAlgebra S] Lattice hS W)

/-- The value at a point of a map of lattices. -/
def Lattice.mapValue (s : S) : U →ₗ[ℂ] W :=
  value hS W s ∘ₗ (f.restrictScalars (SliceRing S)).restrictScalars ℂ ∘ₗ const hS U

/-- Values of the image under a map of lattices. -/
theorem Lattice.value_apply (s : S) (z : Lattice hS U) :
    value hS W s (f z) = mapValue f s (value hS U s z) := by
  induction z using Lattice.induction with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | smul_const r v =>
    have h : f (r • const hS U v) = r • f (const hS U v) :=
      (f.restrictScalars (SliceRing S)).map_smul r _
    rw [h, value_smul, value_smul, value_const, map_smul]
    rfl

/-- The values of a map of lattices commute with the centralisers. -/
theorem Lattice.mapValue_lieAction (s : S) (x : centraliserSections S) (u : U) :
    mapValue f s (U.lieAction (valueAt s x.1) u) =
      W.lieAction (valueAt s x.1) (mapValue f s u) := by
  have h := value_apply f s
    (SymmetricAlgebra.ι (SliceRing S) (centraliserSections S) x • const hS U u)
  rw [map_smul, value_ι_smul, value_ι_smul, value_apply, value_const] at h
  exact h.symm

/-- The form on the lattice of `U` pulled back along a map of lattices. -/
theorem valueForm_pullForm {γ : Type} {C : CyclicFamily G γ}
    (y : Lattice hS W ⊗[CentraliserAlgebra S] C.Tensor hS →ₗ[SliceRing S] SliceRing S)
    (t : C.Tensor hS) (s : S) :
    valueForm (pullForm (f.rTensor _) y) t s = valueForm y t s ∘ₗ Lattice.mapValue f s :=
  LinearMap.ext fun u ↦ Lattice.sliceEval_apply (leftForm y t) s (f (Lattice.const hS U u))

/-- A point and its inverse. -/
theorem pointAct_inv_pointAct (g : PointGroup G) (u : U) : pointAct U g⁻¹ (pointAct U g u) = u := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

/-- The functions on `G × S` given by the conjugates of the values of a map of lattices. -/
def matrixEntry (η : W →ₗ[ℂ] ℂ) (u : U) (g : Unit → PointGroup G) (s : S) : ℂ :=
  η (pointAct W (g ()) (Lattice.mapValue f s (pointAct U (g ())⁻¹ u)))

/-- A linear form in terms of its values on a basis. -/
theorem apply_eq_sum_coord {V : Type*} [AddCommGroup V] [Module ℂ V] {κ : Type*} [Fintype κ]
    (b : Module.Basis κ ℂ V) (η : V →ₗ[ℂ] ℂ) (v : V) : η v = ∑ i, η (b i) * b.coord i v := by
  conv_lhs => rw [← b.sum_dual_apply_smul_coord η]
  exact LinearMap.sum_apply ..

/-- The functions of a map of lattices are regular. -/
theorem matrixEntry_mem_regularFunctions (η : W →ₗ[ℂ] ℂ) (u : U) :
    matrixEntry f η u ∈ regularFunctions S Unit := by
  let b := Module.finBasis ℂ U
  let c := Module.finBasis ℂ W
  have h : matrixEntry f η u = ∑ i, (fun g _ ↦ (g ()).ofConv (FDComod.coeffMap W η (c i))) *
      ∑ j, (fun _ s ↦ sliceEval s (latticeForm hS (c.coord i) (f (Lattice.const hS U (b j))))) *
        fun g _ ↦ b.coord j (pointAct U (g ())⁻¹ u) := by
    funext g s
    simp only [Finset.sum_apply, Pi.mul_apply, ← apply_pointAct, sliceEval_latticeForm]
    refine (apply_eq_sum_coord c (η ∘ₗ pointAct W (g ())) _).trans ?_
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (_ * ·)
      (apply_eq_sum_coord b (c.coord i ∘ₗ Lattice.mapValue f s) _)
  rw [h]
  exact sum_mem fun i _ ↦ mul_mem (leg_mem_regularFunctions () _) (sum_mem fun j _ ↦
    mul_mem (sliceEval_mem_regularFunctions _) (coefficient_mem_regularFunctions _ _ _ ()))

variable [Algebra.Smooth ℂ G.functions]

/-- The derivative of a matrix entry of a conjugate. -/
theorem unitDerivative_conjugate (x : G.LieAlg) (A : U →ₗ[ℂ] W) (η : W →ₗ[ℂ] ℂ) (u : U) :
    unitDerivative x (fun h ↦ η (pointAct W h (A (pointAct U h⁻¹ u)))) =
      η (W.lieAction x (A u)) - η (A (U.lieAction x u)) := by
  let c := Module.finBasis ℂ W
  have h (g : PointGroup G) : η (pointAct W g (A (pointAct U g⁻¹ u))) = g.ofConv
      (∑ i, FDComod.coeffMap W η (c i) * antipode ℂ (FDComod.coeffMap U (c.coord i ∘ₗ A) u)) := by
    simp only [map_sum, map_mul, ← apply_pointAct, ← apply_pointAct_inv]
    exact apply_eq_sum_coord c (η ∘ₗ pointAct W g) _
  have h₁ (V : FDComod ℂ G.functions) (η : V →ₗ[ℂ] ℂ) (v : V) :
      Coalgebra.counit (R := ℂ) (FDComod.coeffMap V η v) = η v := by
    rw [← FDComod.apply_act, FDComod.act_counit, LinearMap.id_apply]
  have h₂ (V : FDComod ℂ G.functions) (η : V →ₗ[ℂ] ℂ) (v : V) :
      PointDerivation.toForm ℂ G.functions x (FDComod.coeffMap V η v) = η (V.lieAction x v) := by
    rw [← FDComod.apply_act, FDComod.lieAction_apply]
  rw [unitDerivative_eq h, map_sum]
  simp only [PointDerivation.toForm_mul, PointDerivation.toForm_antipode, counit_antipode, h₁, h₂,
    Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib]
  rw [neg_add_eq_sub]
  exact congrArg₂ (· - ·) (apply_eq_sum_coord c (η ∘ₗ W.lieAction x) _).symm
    (apply_eq_sum_coord c η _).symm

/-- The functions of a map of lattices are constant along the centralisers. -/
theorem legDerivative_matrixEntry (hsec : HasCentraliserSections S) (η : W →ₗ[ℂ] ℂ) (u : U) (s : S)
    (x : G.LieAlg) (hx : ∀ y, s.1 ⁅x, y⁆ = 0) (g : Unit → PointGroup G) :
    legDerivative x () (matrixEntry f η u) g s = 0 := by
  obtain ⟨ξ, rfl⟩ := hsec s x hx
  have h : (fun h ↦ matrixEntry f η u (g * Pi.mulSingle () h) s) = fun h ↦
      (η ∘ₗ pointAct W (g ())) (pointAct W h (Lattice.mapValue f s
        (pointAct U h⁻¹ (pointAct U (g ())⁻¹ u)))) := funext fun h ↦ by
    simp [matrixEntry]
  rw [legDerivative, h, unitDerivative_conjugate, Lattice.mapValue_lieAction, sub_self]

end FurtherTheory.GinzburgKazhdan
