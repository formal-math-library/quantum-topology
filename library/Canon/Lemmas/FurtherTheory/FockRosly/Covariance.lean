/-
The covariance of the entries of holonomies in the lattice algebra.
-/
import Canon.FockRosly.GraphAlgebra
import Canon.Lemmas.FurtherTheory.HadicRepAlgebra.CrossedProduct

/-!
# The covariance of the entries of holonomies

Maps of the graph algebra and of the quantum group of the gauge group to one algebra are covariant
as soon as the elements of the quantum group at each vertex pass the entries of the holonomies
through their legs at this vertex. This is the covariance relation of the lattice algebra.

## Main results

* `FurtherTheory.FockRosly.act_atFactor`: the quantum group at a vertex acts through the matrices of
  its generators.
* `FurtherTheory.FockRosly.isCovariant_iff`: covariance is a relation of the entries.
-/

open PowerSeries CategoryTheory TensorProduct Combinatorics Combinatorics.CiliatedGraph
  QuantumGroup

noncomputable section

namespace FurtherTheory

/-- The elements of an algebra that a matrix `Q` passes through a map `ρ` to matrices form an
algebra. -/
theorem mul_scalar_of_adjoin {R A D n : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring D] [Algebra R D] [Fintype n] [DecidableEq n] {G : Set A}
    (hG : Algebra.adjoin R G = ⊤) (f : A →ₐ[R] D) (ρ : A →ₐ[R] Matrix n n A) (Q : Matrix n n D)
    (h : ∀ a ∈ G, Q * Matrix.scalar n (f a) = f.mapMatrix (ρ a) * Q) (a : A) :
    Q * Matrix.scalar n (f a) = f.mapMatrix (ρ a) * Q := by
  have ha : a ∈ Algebra.adjoin R G := hG ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    exact (Algebra.commutes r Q).symm
  | add a b _ _ ha hb => rw [map_add, map_add, map_add, map_add, mul_add, add_mul, ha, hb]
  | mul a b _ _ ha hb =>
    rw [map_mul, map_mul, map_mul, map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]

section

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

variable (Λ B α) in
/-- The elements of the quantum group of the Cartan subalgebra. -/
def cartanElement : 𝔥 →+ quantumAlgebra Λ B α :=
  .mk' (fun x => quantumEntry (.inl x) 0 1) fun x y =>
    Subtype.ext (funext fun W => map_add W.H x y)

/-- Elements of the Cartan subalgebra are covariant if they act by derivations. -/
theorem covariant_inl_iff {X : HadicRepAlgebra Λ B α} {D : Type*} [Semiring D] [Algebra ℂ⟦X⟧ D]
    {f : X →ₐ[ℂ⟦X⟧] D} {φ : quantumAlgebra Λ B α →ₐ[ℂ⟦X⟧] D} {x : 𝔥} :
    (∀ k l a, φ (quantumEntry (.inl x) k l) * f a =
      ∑ m, f (X.act (quantumEntry (.inl x) k m) a) * φ (quantumEntry (.inl x) m l)) ↔
      ∀ a, φ (cartanElement Λ B α x) * f a =
        f a * φ (cartanElement Λ B α x) + f (X.act (cartanElement Λ B α x) a) := by
  have h₀ : (quantumEntry (.inl x) 0 0 : quantumAlgebra Λ B α) = 1 := rfl
  have h₁ : (quantumEntry (.inl x) 1 1 : quantumAlgebra Λ B α) = 1 := rfl
  have h₂ : (quantumEntry (.inl x) 1 0 : quantumAlgebra Λ B α) = 0 := rfl
  have h₃ : (quantumEntry (.inl x) 0 1 : quantumAlgebra Λ B α) = cartanElement Λ B α x := rfl
  simp [Fin.forall_fin_two, Fin.sum_univ_two, h₀, h₁, h₂, h₃]

end

namespace FockRosly

open HadicRepAlgebra

variable {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H) {S : Set H}
  (hS : Γ.IsOrientation S)
  {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)]
  (hβ : ∀ M N : HadicWeightRep Λ B α, HadicWeightRep.IsRMatrixBraiding (β_ M N).hom)

open Classical in
/-- The quantum group at the vertex `u` acts through the matrices of its generators. -/
theorem act_atFactor (u : V) (g : 𝔥 ⊕ ι ⊕ ι) (k l : Fin 2) (a : Γ.GraphAlgebra hS hβ) :
    (Γ.GraphAlgebra hS hβ).act (quantumEntry (atFactor u g) k l) a = gaugeMatrix hS u g a k l := by
  obtain ⟨T, f, w, hf, rfl⟩ := IsHadicRep.exists_apply_eq (Γ.GraphAlgebra hS hβ).iSup_range a
  have hP := isPowerGenerated_gaugeMatrix (Λ := Λ) (B := B) (α := α) hS
  refine (IsHadicRep.act_apply _ _ hf w).trans (Eq.trans ?_ (isMatrixEquivariant_of_isEquivariant
    (hP.matrixSpan_eq_top u) (hP.isEquivariant_powerOp_iff.1 hf u) g k l w).symm)
  obtain x | i | i := g <;> rfl

open Classical in
/-- **Covariance**: maps of the graph algebra and of the quantum group are covariant if and only if
the quantum group at each vertex passes the entries of the holonomies through their legs there. -/
theorem isCovariant_iff {D : Type*} [Semiring D] [Algebra ℂ⟦X⟧ D]
    {f : Γ.GraphAlgebra hS hβ →ₐ[ℂ⟦X⟧] D}
    {φ : quantumAlgebra (powerLattice V Λ) (powerForm V B) (powerRoot V α) →ₐ[ℂ⟦X⟧] D} :
    IsCovariant f φ ↔ ∀ (u : V) (g : 𝔥 ⊕ ι ⊕ ι) (k l : Fin 2) (e : S) (W : HadicWeightRep Λ B α)
      (z : EntrySpace W), φ (quantumEntry (atFactor u g) k l) *
          f (RelationAlgebra.mk Γ S (freeEntry S e W z)) =
        ∑ m, f (RelationAlgebra.mk Γ S (freeEntry S e W (entryMatrix Γ u e W g k m z))) *
          φ (quantumEntry (atFactor u g) m l) := by
  have hm (u : V) (g : 𝔥 ⊕ ι ⊕ ι) (k m : Fin 2) (e : S) (W : HadicWeightRep Λ B α)
      (z : EntrySpace W) : gaugeMatrix hS u g (RelationAlgebra.mk Γ S (freeEntry S e W z)) k m =
        RelationAlgebra.mk Γ S (freeEntry S e W (entryMatrix Γ u e W g k m z)) :=
    congrFun₂ (gaugeMatrix_entry hS u g e z) k m
  refine ⟨fun h u g k l e W z => (h _ k l _).trans (Finset.sum_congr rfl fun m _ =>
    congrArg (f · * _) ((act_atFactor Γ hS hβ u g k m _).trans (hm u g k m e W z))), fun h => ?_⟩
  have hu (u : V) (g : 𝔥 ⊕ ι ⊕ ι) (k l : Fin 2) (a : Γ.GraphAlgebra hS hβ) :
      φ (quantumEntry (atFactor u g) k l) * f a =
        ∑ m, f ((Γ.GraphAlgebra hS hβ).act (quantumEntry (atFactor u g) k m) a) *
          φ (quantumEntry (atFactor u g) m l) := by
    have h := congrFun₂ (mul_scalar_of_adjoin (adjoin_entries (Γ := Γ) (S := S)) f
      (gaugeMatrix hS u g) (Matrix.of fun k l => φ (quantumEntry (atFactor u g) k l)) (by
        rintro _ ⟨e, W, z, rfl⟩
        ext k l
        rw [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.mul_apply]
        exact (h u g k l e W z).trans (Finset.sum_congr rfl fun m _ =>
          congrArg (f · * _) (hm u g k m e W z).symm)) a) k l
    rw [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.mul_apply] at h
    exact h.trans (Finset.sum_congr rfl fun m _ =>
      congrArg (f · * _) (act_atFactor Γ hS hβ u g k m a).symm)
  have := Fintype.ofFinite V
  rintro (x | ⟨u, i⟩ | ⟨u, i⟩)
  · refine covariant_inl_iff.2 ?_
    rw [← Finset.univ_sum_single x]
    refine Finset.sum_induction _ (fun x => ∀ a, φ (cartanElement _ _ _ x) * f a =
      f a * φ (cartanElement _ _ _ x) + f ((Γ.GraphAlgebra hS hβ).act (cartanElement _ _ _ x) a))
      (fun x y hx hy a => ?_) (fun a => ?_) fun u _ => covariant_inl_iff.1 (hu u (.inl (x u)))
    · simp only [map_add, add_mul, mul_add, hx, hy, LinearMap.add_apply]
      exact add_add_add_comm _ _ _ _
    · simp only [map_zero, zero_mul, mul_zero, LinearMap.zero_apply, add_zero]
  · exact hu u (.inr (.inl i))
  · exact hu u (.inr (.inr i))

end FockRosly

end FurtherTheory
