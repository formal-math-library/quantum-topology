/-
Contractions along representations from self-dual families of lattices.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Forms.Cosets
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Forms.PiTensor
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gluing.Contractions
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gluing.Semisimple

/-!
# Contractions of forms on lattices

The simple representations of a connected semisimple group are distributed over several weight
systems such that the lattices of each class form a self-dual family.  Then the forms on tensor
products of lattices are sums of contractions along representations.

## Main results

* `hasContractions_of_family`: the statement.
-/

noncomputable section

open CategoryTheory TensorProduct

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {S : Set (Module.Dual ℂ G.LieAlg)}
  {hS : HasAbelianCentralisers S} {H W C : Type*} {L : C → Type*} [CommRing H]
  [Algebra (SliceRing S) H] [Group W] [MulSemiringAction W H] [SMulCommClass W (SliceRing S) H]
  [Fintype W] [∀ c, LinearOrder (L c)] [∀ c, LocallyFiniteOrderBot (L c)] [IsDomain H]
  [FaithfulSMul (SliceRing S) H] [Algebra.IsInvariant (SliceRing S) H W]
  [ConnectedSpace (PrimeSpectrum G.functions)] [LieAlgebra.IsSemisimple ℂ G.LieAlg]

/-- **Contractions from self-dual families.** -/
theorem hasContractions_of_family
    {T : ∀ c, WeightSystem (SliceRing S) H (CentraliserAlgebra S) W (L c)}
    {V : ∀ c, L c → FDComod ℂ G.functions}
    (D : ∀ c, SelfDualFamily (T c) fun i ↦ Lattice hS (V c i))
    (hT : ∀ c c' i i' (w : W), conjChar w ((T c).char i) = (T c').char i' → c = c')
    (hV : ∀ Z : FDComod ℂ G.functions, Simple Z → ∃ c i, Nonempty (Z ≅ V c i)) :
    HasContractions hS := by
  have hfree (U : FDComod ℂ G.functions) : Module.Free (SliceRing S) (Lattice hS U) :=
    inferInstanceAs (Module.Free (SliceRing S) (SliceRing S ⊗[ℂ] U))
  have hfin (U : FDComod ℂ G.functions) : Module.Finite (SliceRing S) (Lattice hS U) :=
    inferInstanceAs (Module.Finite (SliceRing S) (SliceRing S ⊗[ℂ] U))
  -- every lattice is a sum of members of the families
  have hdec (U : FDComod ℂ G.functions) : ∃ (n : ℕ) (c : Fin n → Σ c, L c)
      (p : ∀ l, Lattice hS U →ₗ[CentraliserAlgebra S] Lattice hS (V _ (c l).2))
      (i : ∀ l, Lattice hS (V _ (c l).2) →ₗ[CentraliserAlgebra S] Lattice hS U),
      ∑ l, i l ∘ₗ p l = LinearMap.id := by
    obtain ⟨n, Z, i, p, hZ, -, h⟩ := Lattice.exists_simple_summands hS U
    choose c k e using fun l ↦ hV (Z l) (hZ l)
    refine ⟨n, fun l ↦ ⟨c l, k l⟩, fun l ↦ Lattice.map hS (e l).some.hom ∘ₗ p l,
      fun l ↦ i l ∘ₗ Lattice.map hS (e l).some.inv, ?_⟩
    rw [← h]
    refine Finset.sum_congr rfl fun l _ ↦ LinearMap.ext fun z ↦ congrArg (i l) ?_
    refine Lattice.ext_value fun s ↦ ?_
    rw [LinearMap.comp_apply, Lattice.value_map, Lattice.value_map, ← LinearMap.comp_apply,
      ← FDComod.toLinearMap_comp, Iso.hom_inv_id]
    rfl
  have hfull (c : C) (U : FDComod ℂ G.functions) : (T c).IsFull (Lattice hS U) := by
    obtain ⟨n, k, p, i, h⟩ := hdec U
    have hk (l : Fin n) : (T c).IsFull (Lattice hS (V _ (k l).2)) := by
      by_cases hc : (k l).1 = c
      · subst hc
        exact (D _).isFull _
      · refine isFull_of_notMem ((D _).mem_weightForms _) fun j hj ↦ hc ?_
        obtain ⟨j', -, w, hw⟩ := mem_orbitChars.mp hj
        exact hT _ _ _ _ w hw
    refine (WeightSystem.IsFull.pi hk).of_comp_eq_id (LinearMap.pi p)
      (∑ l, i l ∘ₗ LinearMap.proj l) (LinearMap.ext fun z ↦ ?_)
    simpa [LinearMap.sum_apply] using LinearMap.congr_fun h z
  have hO (c : C) : (T c).IsFull (CentraliserAlgebra S) := (D c).isFull_self
  have hsplit (U : FDComod ℂ G.functions) : IsSplit T (Lattice hS U) := by
    obtain ⟨n, k, p, i, h⟩ := hdec U
    exact ⟨n, k, fun l ↦ i l ∘ₗ p l, fun l z ↦ pullForm_mem_weightForms (p l)
      ((D _).mem_weightForms _ (pullForm (i l) z)), h⟩
  have hpi {γ : Type} [Finite γ] (U : γ → FDComod ℂ G.functions) (c : C) :
      (T c).IsFull (⨂[CentraliserAlgebra S] a, Lattice hS (U a)) :=
    WeightSystem.IsFull.piTensorProduct (hO c) fun a ↦ hfull c (U a)
  refine ⟨fun {γ δ} _ _ hne V W z ↦ exists_eq_sum_of_isSplit D (hpi V) (hpi W) ?_ z,
    fun {γ δ} _ _ _ V W Q _ β hβ U Y y h ↦ ?_⟩
  · obtain ⟨a | b⟩ := hne
    · exact (IsSplit.piTensor a (hsplit (V a))).tensor_left
    · exact (IsSplit.piTensor b (hsplit (W b))).tensor_right
  · obtain ⟨n, k, p, i, hU⟩ := hdec U
    exact eq_zero_of_contraction_eq_zero D (hpi V) (hpi W) hT β hβ hU Y y h

end FurtherTheory.GinzburgKazhdan
