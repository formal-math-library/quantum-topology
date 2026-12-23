/-
The Drinfeld double of a finite group over a power series ring: the data of a core subalgebra.
-/
import Canon.Lemmas.Hopf.DoubleOfGroup.Clasp
import Canon.Hadic.Convergent
import Canon.Lemmas.Hadic.FiniteBasis
import Canon.Lemmas.Hadic.Linear
import Canon.Lemmas.Hadic.Sum

/-!
# The Drinfeld double of a finite group as a core subalgebra of itself

Let `G` be a finite group and `k` a commutative ring.  The Drinfeld double `D(G)` over the
power series ring `k⟦X⟧` is free of finite rank, hence separated and complete, and it is a
quasitriangular Hopf algebra, not commutative as soon as `G` has two elements, whose antipode
has square the identity.  This file collects, for the whole algebra `⊤` seen as a subalgebra of
`D(G)`, the facts that make it a core subalgebra with the balanced element `1`, together with
its clasp form and its two twist forms:

* the two families `c'(a, b) = δ_{b⁻¹} a⁻¹` and `c''(a, b) = δ_a b` are topological bases, and
  the clasp element `(S ⊗̂ id)(R₂₁ R)` is `∑ c'(a, b) ⊗̂ c''(a, b)`
  (`Hadic.GroupDouble.hasSum_clasp`);
* the form `⟨x, y⟩ = ∑ x(a, b) y(b⁻¹, a⁻¹)` pairs the coordinates in the two families
  (`Hadic.GroupDouble.hasSum_claspForm`);
* the ribbon element `∑ S(R₁) R₂` is `∑ δ_a a⁻¹` and its inverse `∑ R₂ R₁` is `∑ δ_a a`; the
  pairings with them are the forms `T₊(y) = ∑ y(a, a⁻¹)` and `T₋(y) = ∑ y(a, a)`, which differ
  as soon as some element of `G` is not its own inverse.

The statements are spelled with the maps of completions alone; they do not depend on the
notions of core subalgebra, clasp form and twist form.
-/

open PowerSeries TensorProduct HopfAlgebra

namespace Hadic

namespace GroupDouble

variable (k : Type*) [CommRing k] (G : Type*) [Group G] [Fintype G] [DecidableEq G]

omit [Group G] [Fintype G] [DecidableEq G] in
/-- The double `D(G)` over `k⟦X⟧` is separated and complete: it is free of finite rank. -/
theorem isAdicComplete :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (HopfAlgebra.GroupDouble k⟦X⟧ G) :=
  isAdicComplete_pi X (G × G)

/-- The coproduct of `D(G)`, with values in the completed tensor square. -/
noncomputable def comul : HopfAlgebra.GroupDouble k⟦X⟧ G →ₐ[k⟦X⟧]
    completedTensor k (HopfAlgebra.GroupDouble k⟦X⟧ G) (HopfAlgebra.GroupDouble k⟦X⟧ G) :=
  (toCompletion k _).comp (Bialgebra.comulAlgHom k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))

/-- The universal R-matrix `∑ δ_g ⊗̂ g` of `D(G)` in the completed tensor square. -/
noncomputable def rMatrix :
    completedTensor k (HopfAlgebra.GroupDouble k⟦X⟧ G) (HopfAlgebra.GroupDouble k⟦X⟧ G) :=
  toCompletion k _ (HopfAlgebra.GroupDouble.rMatrix k⟦X⟧ G)

/-- The family `c'(a, b) = δ_{b⁻¹} a⁻¹`, in the subalgebra `⊤`. -/
noncomputable def claspLeft (p : G × G) :
    (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) :=
  ⟨HopfAlgebra.GroupDouble.single k⟦X⟧ p.2⁻¹ p.1⁻¹, Algebra.mem_top⟩

/-- The family `c''(a, b) = δ_a b`, in the subalgebra `⊤`. -/
noncomputable def claspRight (p : G × G) :
    (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) :=
  ⟨HopfAlgebra.GroupDouble.single k⟦X⟧ p.1 p.2, Algebra.mem_top⟩

/-- The exchange `(a, b) ↦ (b⁻¹, a⁻¹)` of the index set `G × G`, an involution. -/
def swapInv : G × G ≃ G × G where
  toFun p := (p.2⁻¹, p.1⁻¹)
  invFun p := (p.2⁻¹, p.1⁻¹)
  left_inv p := by simp
  right_inv p := by simp

/-- An element of `D(G)` is the combination of the basis `δ_a b` with its values as
coefficients. -/
theorem sum_smul_single (x : HopfAlgebra.GroupDouble k⟦X⟧ G) :
    ∑ p : G × G, (x : G × G → k⟦X⟧) p • HopfAlgebra.GroupDouble.single k⟦X⟧ p.1 p.2 = x := by
  funext q
  rw [HopfAlgebra.GroupDouble.sum_apply', Finset.sum_eq_single q]
  · rw [HopfAlgebra.GroupDouble.smul_apply, HopfAlgebra.GroupDouble.single_apply, if_pos rfl,
      mul_one]
  · intro p _ hp
    rw [HopfAlgebra.GroupDouble.smul_apply, HopfAlgebra.GroupDouble.single_apply,
      if_neg (Ne.symm hp), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ q) h

/-- The family `c''(a, b) = δ_a b` is a topological basis of `D(G)`. -/
theorem isTopologicalBasis_claspRight : IsTopologicalBasis k (claspRight k G) := by
  have h := isTopologicalBasis_of_linearEquiv_pi k
    ((HopfAlgebra.GroupDouble.basis k⟦X⟧ G).equivFun.symm.trans
      (Subalgebra.topEquiv (R := k⟦X⟧)
        (A := HopfAlgebra.GroupDouble k⟦X⟧ G)).symm.toLinearEquiv)
  have e : (fun p : G × G => ((HopfAlgebra.GroupDouble.basis k⟦X⟧ G).equivFun.symm.trans
      (Subalgebra.topEquiv (R := k⟦X⟧)
        (A := HopfAlgebra.GroupDouble k⟦X⟧ G)).symm.toLinearEquiv) (Pi.single p 1)) =
      claspRight k G := funext fun p => Subtype.ext (by
    change (HopfAlgebra.GroupDouble.basis k⟦X⟧ G).equivFun.symm (Pi.single p 1) =
      HopfAlgebra.GroupDouble.single k⟦X⟧ p.1 p.2
    rw [Module.Basis.equivFun_symm_apply, Finset.sum_eq_single p]
    · rw [Pi.single_eq_same, one_smul]
      rfl
    · intro q _ hq
      rw [Pi.single_eq_of_ne hq, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ p) h)
  rwa [e] at h

/-- The family `c'(a, b) = δ_{b⁻¹} a⁻¹` is a topological basis of `D(G)`: it is the basis
`δ_a b` in another order. -/
theorem isTopologicalBasis_claspLeft : IsTopologicalBasis k (claspLeft k G) := by
  have h := isTopologicalBasis_of_linearEquiv_pi k
    ((LinearEquiv.funCongrLeft k⟦X⟧ k⟦X⟧ (swapInv G)).trans
      ((HopfAlgebra.GroupDouble.basis k⟦X⟧ G).equivFun.symm.trans
        (Subalgebra.topEquiv (R := k⟦X⟧)
          (A := HopfAlgebra.GroupDouble k⟦X⟧ G)).symm.toLinearEquiv))
  have e : (fun p : G × G => ((LinearEquiv.funCongrLeft k⟦X⟧ k⟦X⟧ (swapInv G)).trans
      ((HopfAlgebra.GroupDouble.basis k⟦X⟧ G).equivFun.symm.trans
        (Subalgebra.topEquiv (R := k⟦X⟧)
          (A := HopfAlgebra.GroupDouble k⟦X⟧ G)).symm.toLinearEquiv)) (Pi.single p 1)) =
      claspLeft k G := funext fun p => Subtype.ext (by
    change (HopfAlgebra.GroupDouble.basis k⟦X⟧ G).equivFun.symm
        (LinearEquiv.funCongrLeft k⟦X⟧ k⟦X⟧ (swapInv G) (Pi.single p 1)) =
      HopfAlgebra.GroupDouble.single k⟦X⟧ p.2⁻¹ p.1⁻¹
    rw [Module.Basis.equivFun_symm_apply, Finset.sum_eq_single (swapInv G p)]
    · rw [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
      have hp : swapInv G (swapInv G p) = p := (swapInv G).left_inv p
      rw [hp, Pi.single_eq_same, one_smul]
      rfl
    · intro q _ hq
      rw [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Pi.single_eq_of_ne, zero_smul]
      intro hq'
      exact hq (by rw [← hq']; exact ((swapInv G).left_inv q).symm)
    · intro h
      exact absurd (Finset.mem_univ _) h)
  rwa [e] at h

/-- The double `D(G)` over `k⟦X⟧`, as the subalgebra `⊤` of itself, is topologically free. -/
theorem isTopologicallyFree_top :
    IsTopologicallyFree k (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) := by
  rcases subsingleton_or_nontrivial k with hk | hk
  · have hV : Subsingleton (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) :=
      Module.subsingleton k⟦X⟧ _
    refine ⟨∅, (isTopologicalBasis_claspRight k G).isAdicComplete, fun x =>
      ⟨fun i => i.2.elim, ⟨isZeroConvergent_of_finite k _, ?_⟩,
        fun b _ => funext fun i => i.2.elim⟩⟩
    have h := hasSum_sum k fun i : (∅ : Set (⊤ : Subalgebra k⟦X⟧
      (HopfAlgebra.GroupDouble k⟦X⟧ G))) => (i.2.elim : k⟦X⟧) • (i : (⊤ : Subalgebra k⟦X⟧
        (HopfAlgebra.GroupDouble k⟦X⟧ G)))
    rwa [Subsingleton.elim (∑ i : (∅ : Set (⊤ : Subalgebra k⟦X⟧
      (HopfAlgebra.GroupDouble k⟦X⟧ G))), (i.2.elim : k⟦X⟧) • (i : (⊤ : Subalgebra k⟦X⟧
        (HopfAlgebra.GroupDouble k⟦X⟧ G)))) x] at h
  · exact isTopologicallyFree_of_linearEquiv_pi k
      ((HopfAlgebra.GroupDouble.basis k⟦X⟧ G).equivFun.symm.trans
        (Subalgebra.topEquiv (R := k⟦X⟧)
          (A := HopfAlgebra.GroupDouble k⟦X⟧ G)).symm.toLinearEquiv)

/-- `R` lies in the span of the tensors `x ⊗̂ y`. -/
theorem rMatrix_mem_closure :
    rMatrix k G ∈ closure k (Submodule.span k⟦X⟧
      {z | ∃ x ∈ (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)),
        ∃ y ∈ (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)), tmul k x y = z}) := by
  intro n
  refine ⟨rMatrix k G, ?_, 0, by rw [sub_self, smul_zero]⟩
  rw [rMatrix, HopfAlgebra.GroupDouble.rMatrix, map_sum]
  exact Submodule.sum_mem _ fun g _ => Submodule.subset_span
    ⟨_, Algebra.mem_top, _, Algebra.mem_top, rfl⟩

/-- The clasp element `(S ⊗̂ id)(R₂₁ R)` of `D(G)` is `∑ δ_{b⁻¹} a⁻¹ ⊗̂ δ_a b`. -/
theorem hasSum_clasp :
    HasSum k (fun p : G × G => tmul k (claspLeft k G p : HopfAlgebra.GroupDouble k⟦X⟧ G)
        (claspRight k G p : HopfAlgebra.GroupDouble k⟦X⟧ G))
      (completionLinearMap k (TensorProduct.map (antipode k⟦X⟧) LinearMap.id)
        (completedTensorComm k _ _ (rMatrix k G) * rMatrix k G)) := by
  have e : completionLinearMap k (TensorProduct.map (antipode k⟦X⟧) LinearMap.id)
      (completedTensorComm k _ _ (rMatrix k G) * rMatrix k G) =
      ∑ p : G × G, tmul k (claspLeft k G p : HopfAlgebra.GroupDouble k⟦X⟧ G)
        (claspRight k G p : HopfAlgebra.GroupDouble k⟦X⟧ G) := by
    rw [rMatrix, completedTensorComm_toCompletion, ← map_mul, completionLinearMap_toCompletion]
    have h := HopfAlgebra.GroupDouble.map_antipode_comm_rMatrix_mul_rMatrix (k := k⟦X⟧) (G := G)
    have hc : Algebra.TensorProduct.comm k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)
        (HopfAlgebra.GroupDouble k⟦X⟧ G) (HopfAlgebra.GroupDouble.rMatrix k⟦X⟧ G) =
        TensorProduct.comm k⟦X⟧ _ _ (HopfAlgebra.GroupDouble.rMatrix k⟦X⟧ G) := rfl
    rw [hc, h, Fintype.sum_prod_type, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    rfl
  rw [e]
  exact hasSum_sum k _

/-- The form `⟨x, y⟩ = ∑ x(a, b) y(b⁻¹, a⁻¹)`, read on the closure of `⊤` and on `⊤`. -/
noncomputable def claspForm :
    closure k (Subalgebra.toSubmodule (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)))
      →ₗ[k⟦X⟧] (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) →ₗ[k⟦X⟧] k⟦X⟧ :=
  (HopfAlgebra.GroupDouble.claspPairing k⟦X⟧ G).compl₁₂ (Submodule.subtype _)
    (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)).val.toLinearMap

/-- The clasp form in coordinates: `⟨x, y⟩ = ∑ x(a, b) y(b⁻¹, a⁻¹)`. -/
theorem claspForm_apply
    (x : closure k (Subalgebra.toSubmodule
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))))
    (y : (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))) :
    claspForm k G x y = ∑ p : G × G, (x : HopfAlgebra.GroupDouble k⟦X⟧ G) p *
      (y : HopfAlgebra.GroupDouble k⟦X⟧ G) (p.2⁻¹, p.1⁻¹) :=
  HopfAlgebra.GroupDouble.claspPairing_apply _ _

/-- The coordinates of an element in the family `c''(a, b) = δ_a b` are its values. -/
theorem eq_of_hasSum_claspRight {a : G × G → k⟦X⟧} {x : HopfAlgebra.GroupDouble k⟦X⟧ G}
    (hx : HasSum k (fun i => a i • (claspRight k G i : HopfAlgebra.GroupDouble k⟦X⟧ G)) x) :
    x = a := by
  have := isAdicComplete k G
  have h := hx.unique k (hasSum_sum k fun i =>
    a i • (claspRight k G i : HopfAlgebra.GroupDouble k⟦X⟧ G))
  rw [h]
  exact sum_smul_single k G a

/-- The form pairs coordinates in the two families. -/
theorem hasSum_claspForm
    (x : closure k (Subalgebra.toSubmodule
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))))
    (a : G × G → k⟦X⟧) (y : (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)))
    (b : G × G → k⟦X⟧)
    (hx : HasSum k (fun i => a i • (claspRight k G i : HopfAlgebra.GroupDouble k⟦X⟧ G))
      (x : HopfAlgebra.GroupDouble k⟦X⟧ G))
    (hy : HasSum k (fun i => b i • claspLeft k G i) y) :
    HasSum k (fun i => a i * b i) (claspForm k G x y) := by
  have := isAdicComplete k G
  have hxa := eq_of_hasSum_claspRight k G hx
  have hyb : ∀ p : G × G, (y : HopfAlgebra.GroupDouble k⟦X⟧ G) (p.2⁻¹, p.1⁻¹) = b p := by
    have h := (hy.map k (⊤ : Subalgebra k⟦X⟧
      (HopfAlgebra.GroupDouble k⟦X⟧ G)).val.toLinearMap).unique k (hasSum_sum k fun i =>
        (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)).val.toLinearMap
          (b i • claspLeft k G i))
    have h' : (y : HopfAlgebra.GroupDouble k⟦X⟧ G) = ∑ i : G × G,
        b i • HopfAlgebra.GroupDouble.single k⟦X⟧ i.2⁻¹ i.1⁻¹ := h
    intro p
    rw [h', HopfAlgebra.GroupDouble.sum_apply', Finset.sum_eq_single p]
    · rw [HopfAlgebra.GroupDouble.smul_apply, HopfAlgebra.GroupDouble.single_apply, if_pos rfl,
        mul_one]
    · intro q _ hq
      rw [HopfAlgebra.GroupDouble.smul_apply, HopfAlgebra.GroupDouble.single_apply, if_neg,
        mul_zero]
      intro hpq
      apply hq
      have h1 : p.2⁻¹ = q.2⁻¹ := congrArg Prod.fst hpq
      have h2 : p.1⁻¹ = q.1⁻¹ := congrArg Prod.snd hpq
      exact Prod.ext (inv_injective h2).symm (inv_injective h1).symm
    · intro h
      exact absurd (Finset.mem_univ p) h
  have e : claspForm k G x y = ∑ p : G × G, a p * b p := by
    rw [claspForm_apply]
    exact Finset.sum_congr rfl fun p _ => by rw [hyb p, hxa]
  rw [e]
  exact hasSum_sum k _

/-- Every element of the closure of `⊤` is a combination of the family `c''(a, b) = δ_a b`,
with its values as coefficients. -/
theorem exists_hasSum_claspRight
    (x : closure k (Subalgebra.toSubmodule
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)))) :
    ∃ a : G × G → k⟦X⟧,
      HasSum k (fun i => a i • (claspRight k G i : HopfAlgebra.GroupDouble k⟦X⟧ G))
        (x : HopfAlgebra.GroupDouble k⟦X⟧ G) := by
  refine ⟨(x : HopfAlgebra.GroupDouble k⟦X⟧ G), ?_⟩
  have h := hasSum_sum k fun i : G × G => ((x : HopfAlgebra.GroupDouble k⟦X⟧ G) : G × G → k⟦X⟧) i •
    (claspRight k G i : HopfAlgebra.GroupDouble k⟦X⟧ G)
  have e : ∑ i : G × G, ((x : HopfAlgebra.GroupDouble k⟦X⟧ G) : G × G → k⟦X⟧) i •
      (claspRight k G i : HopfAlgebra.GroupDouble k⟦X⟧ G) =
      (x : HopfAlgebra.GroupDouble k⟦X⟧ G) := sum_smul_single k G _
  rwa [e] at h

/-- Every element of the closure of `⊤` has exactly one family of coordinates in the family
`c''(a, b) = δ_a b`. -/
theorem existsUnique_hasSum_claspRight
    (x : closure k (Subalgebra.toSubmodule
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)))) :
    ∃! a : G × G → k⟦X⟧,
      HasSum k (fun i => a i • (claspRight k G i : HopfAlgebra.GroupDouble k⟦X⟧ G))
        (x : HopfAlgebra.GroupDouble k⟦X⟧ G) :=
  existsUnique_of_exists_of_unique (exists_hasSum_claspRight k G x) fun _ _ h h' =>
    (eq_of_hasSum_claspRight k G h).symm.trans (eq_of_hasSum_claspRight k G h')

/-- `∑ S(R₁) R₂ = ∑ δ_a a⁻¹`. -/
theorem lift_antipode_mul_rMatrix :
    TensorProduct.lift ((LinearMap.mul k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)).compl₁₂
        (LinearMap.mulRight k⟦X⟧ (1 : HopfAlgebra.GroupDouble k⟦X⟧ G) ∘ₗ antipode k⟦X⟧)
        LinearMap.id) (HopfAlgebra.GroupDouble.rMatrix k⟦X⟧ G) =
      HopfAlgebra.GroupDouble.ribbonElement k⟦X⟧ G :=
  HopfAlgebra.GroupDouble.lift_antipode_mul_rMatrix

/-- `∑ R₂ R₁ = ∑ δ_a a`. -/
theorem lift_flip_mul_rMatrix :
    TensorProduct.lift ((LinearMap.mul k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)).flip.compl₁₂
        LinearMap.id (LinearMap.mulRight k⟦X⟧ (1 : HopfAlgebra.GroupDouble k⟦X⟧ G)))
      (HopfAlgebra.GroupDouble.rMatrix k⟦X⟧ G) =
      HopfAlgebra.GroupDouble.ribbonElementInv k⟦X⟧ G :=
  HopfAlgebra.GroupDouble.lift_flip_mul_rMatrix

/-- The form `T₊(y) = ∑ y(a, a⁻¹)` on `⊤`. -/
noncomputable def twistPos :
    (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) →ₗ[k⟦X⟧] k⟦X⟧ :=
  (∑ a : G, LinearMap.proj (a, a⁻¹)) ∘ₗ
    (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)).val.toLinearMap

/-- The form `T₋(y) = ∑ y(a, a)` on `⊤`. -/
noncomputable def twistNeg :
    (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) →ₗ[k⟦X⟧] k⟦X⟧ :=
  (∑ a : G, LinearMap.proj (a, a)) ∘ₗ
    (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)).val.toLinearMap

/-- The form `T₊` in coordinates: `T₊(y) = ∑ y(a, a⁻¹)`. -/
theorem twistPos_apply (y : (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))) :
    twistPos k G y = ∑ a : G, (y : HopfAlgebra.GroupDouble k⟦X⟧ G) (a, a⁻¹) := by
  have h (z : G × G → k⟦X⟧) : (∑ a : G, LinearMap.proj (R := k⟦X⟧)
      (φ := fun _ : G × G => k⟦X⟧) (a, a⁻¹)) z = ∑ a : G, z (a, a⁻¹) := by
    rw [LinearMap.sum_apply]
    rfl
  exact h _

/-- The form `T₋` in coordinates: `T₋(y) = ∑ y(a, a)`. -/
theorem twistNeg_apply (y : (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))) :
    twistNeg k G y = ∑ a : G, (y : HopfAlgebra.GroupDouble k⟦X⟧ G) (a, a) := by
  have h (z : G × G → k⟦X⟧) : (∑ a : G, LinearMap.proj (R := k⟦X⟧)
      (φ := fun _ : G × G => k⟦X⟧) (a, a)) z = ∑ a : G, z (a, a) := by
    rw [LinearMap.sum_apply]
    rfl
  exact h _

/-- The clasp form paired with the ribbon element `∑ δ_a a⁻¹` is the form `T₊`. -/
theorem claspForm_ribbonElement
    (h : HopfAlgebra.GroupDouble.ribbonElement k⟦X⟧ G ∈ closure k (Subalgebra.toSubmodule
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)))) :
    claspForm k G ⟨HopfAlgebra.GroupDouble.ribbonElement k⟦X⟧ G, h⟩ = twistPos k G :=
  LinearMap.ext fun y => by
    rw [twistPos_apply]
    exact HopfAlgebra.GroupDouble.claspPairing_ribbonElement _

/-- The clasp form paired with the inverse `∑ δ_a a` of the ribbon element is the form
`T₋`. -/
theorem claspForm_ribbonElementInv
    (h : HopfAlgebra.GroupDouble.ribbonElementInv k⟦X⟧ G ∈ closure k (Subalgebra.toSubmodule
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)))) :
    claspForm k G ⟨HopfAlgebra.GroupDouble.ribbonElementInv k⟦X⟧ G, h⟩ = twistNeg k G :=
  LinearMap.ext fun y => by
    rw [twistNeg_apply]
    exact HopfAlgebra.GroupDouble.claspPairing_ribbonElementInv _

/-- The two forms differ when some element of `G` is not its own inverse. -/
theorem twistPos_ne_twistNeg [Nontrivial k] {g : G} (hg : g ≠ g⁻¹) :
    twistPos k G ≠ twistNeg k G := by
  intro h
  have h1 := LinearMap.congr_fun h
    ⟨HopfAlgebra.GroupDouble.single k⟦X⟧ g g, Algebra.mem_top⟩
  rw [twistPos_apply, twistNeg_apply] at h1
  have hpos : ∑ a : G, (HopfAlgebra.GroupDouble.single k⟦X⟧ g g :
      HopfAlgebra.GroupDouble k⟦X⟧ G) (a, a⁻¹) = 0 := by
    rw [← HopfAlgebra.GroupDouble.claspPairing_ribbonElement]
    exact (HopfAlgebra.GroupDouble.claspPairing_ribbonElement_single_self hg).1
  have hneg : ∑ a : G, (HopfAlgebra.GroupDouble.single k⟦X⟧ g g :
      HopfAlgebra.GroupDouble k⟦X⟧ G) (a, a) = 1 := by
    rw [← HopfAlgebra.GroupDouble.claspPairing_ribbonElementInv]
    exact (HopfAlgebra.GroupDouble.claspPairing_ribbonElement_single_self hg).2
  rw [hpos, hneg] at h1
  exact zero_ne_one h1

end GroupDouble

end Hadic
