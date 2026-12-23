/-
The tensor product of the chains of two diagrams side by side.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaKuenneth.Totalisation
import Canon.Lemmas.FurtherProofs.SplitProduct.SpecialProduct

/-!
# The total chains of diagrams side by side

The chains at zero of all homological degrees together form a complex, universal for maps out of
the state spaces of the resolutions.  For two diagrams side by side the product of chains makes
the complex of the whole the tensor product of the two complexes.

## Main definitions

* `KhovanovStudies.LasagnaKuenneth.TotalChain`: the chains at zero of all homological degrees.
* `KhovanovStudies.LasagnaKuenneth.totalDifferential`: their differential.
* `KhovanovStudies.LasagnaKuenneth.totalMul`: the product.

## Main results

* `KhovanovStudies.LasagnaKuenneth.totalDifferential_comp_lift_totalMul`: it is a chain map out of
  the tensor product.
* `KhovanovStudies.LasagnaKuenneth.bijective_lift_totalMul`: **it is bijective.**
-/

open GlFoam FurtherProofs.SplitProduct
open scoped TensorProduct DirectSum

noncomputable section

namespace KhovanovStudies.LasagnaKuenneth

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {D D' D'' : DrawnDiagram} (B : Beside D D' D'') (N : ℕ) (k : Type) [CommRing k]

/-- The chains at zero of one homological degree form a group. -/
abbrev chainGroup (N : ℕ) (k : Type) [CommRing k] (D : DrawnDiagram) (i : ℤ) :
    AddCommGroup (D.SpecialChain N ℤ k i) :=
  inferInstance

attribute [local instance 2000] chainGroup

/-- The chains at zero of one homological degree form a monoid. -/
abbrev chainMonoid (N : ℕ) (k : Type) [CommRing k] (D : DrawnDiagram) (i : ℤ) :
    AddCommMonoid (D.SpecialChain N ℤ k i) :=
  (chainGroup N k D i).toAddCommMonoid

attribute [local instance 2000] chainMonoid

/-- The chains at zero of one homological degree form a module. -/
abbrev chainModule (N : ℕ) (k : Type) [CommRing k] (D : DrawnDiagram) (i : ℤ) :
    Module k (D.SpecialChain N ℤ k i) :=
  inferInstance

attribute [local instance 2000] chainModule

/-- The chains at zero with coefficients, all homological degrees together. -/
abbrev TotalChain (D : DrawnDiagram) : Type :=
  ⨁ i : ℤ, D.SpecialChain N ℤ k i

/-- The chains of one homological degree among all. -/
abbrev inDegree (D : DrawnDiagram) (i : ℤ) : D.SpecialChain N ℤ k i →ₗ[k] TotalChain N k D :=
  DirectSum.lof k ℤ (fun i => D.SpecialChain N ℤ k i) i

/-- The differential of all homological degrees together. -/
abbrev totalDifferential (D : DrawnDiagram) : TotalChain N k D →ₗ[k] TotalChain N k D :=
  totalMap fun i => D.specialDifferential N ℤ k i (i + 1)

/-- The differential squares to zero. -/
theorem totalDifferential_comp (D : DrawnDiagram) :
    totalDifferential N k D ∘ₗ totalDifferential N k D = 0 :=
  totalMap_comp_totalMap fun i x =>
    LinearMap.congr_fun (D.specialDifferential_comp N ℤ k (D.isComplex N ℤ) i) x

/-- The product of chains of all homological degrees. -/
abbrev totalMul : TotalChain N k D →ₗ[k] TotalChain N k D' →ₗ[k] TotalChain N k D'' :=
  familyMul fun _ _ => B.specialMul N k rfl

variable {N k}

/-- Products of chains do not depend on how their degree is written. -/
theorem inDegree_specialMul {i i' n : ℤ} (h : i + i' = n) (x : D.SpecialChain N ℤ k i)
    (y : D'.SpecialChain N ℤ k i') :
    inDegree N k D'' n (B.specialMul N k h x y) =
      inDegree N k D'' (i + i') (B.specialMul N k rfl x y) := by
  subst h; rfl

variable (N k)

set_option maxHeartbeats 800000 in
/-- The product is a chain map out of the tensor product. -/
theorem totalDifferential_comp_lift_totalMul :
    totalDifferential N k D'' ∘ₗ TensorProduct.lift (totalMul B N k) =
      TensorProduct.lift (totalMul B N k) ∘ₗ
        (LinearMap.rTensor (TotalChain N k D') (totalDifferential N k D) +
          TensorProduct.map (indexSign k fun i => D.SpecialChain N ℤ k i)
            (totalDifferential N k D')) :=
  totalMap_comp_lift_familyMul _ fun i i' x y => by
    rw [B.specialDifferential_specialMul k rfl x y, map_add, map_zsmul,
      ← inDegree_specialMul B (show i + 1 + i' = i + i' + 1 by omega),
      ← inDegree_specialMul B (show i + (i' + 1) = i + i' + 1 by omega)]

/-- The symmetric polynomials act at zero by their constant terms. -/
def evalConstant : SymPoly N ℤ →+* k :=
  (Int.castRingHom k).comp ((MvPolynomial.constantCoeff (R := ℤ) (σ := Fin N)).comp
    (MvPolynomial.symmetricSubalgebra (Fin N) ℤ).val.toRingHom)

/-- The chain of a class of one resolution. -/
def stateChain (D : DrawnDiagram) (r : D.State) :
    StateSpace N ℤ (D.resolution r) →+ TotalChain N k D :=
  haveI := Classical.decEq {u : D.State // D.stateDegree u = D.stateDegree r}
  ((inDegree N k D (D.stateDegree r)).toAddMonoidHom.comp
    ((TensorProduct.mk ℤ k (D.ReducedChain N ℤ (D.stateDegree r)) 1).toAddMonoidHom.comp
      (Submodule.mkQ _).toAddMonoidHom)).comp
    (AddMonoidHom.single (fun u : {u : D.State // D.stateDegree u = D.stateDegree r} =>
      StateSpace N ℤ (D.resolution u.1)) ⟨r, rfl⟩)

variable {N k}

/-- The chain of a class of one resolution, in a degree given by an equation. -/
theorem inDegree_single {n : ℤ} {r : D.State} [i : DecidableEq {u : D.State // D.stateDegree u = n}]
    (h : D.stateDegree r = n) (a : StateSpace N ℤ (D.resolution r)) :
    inDegree N k D n ((1 : k) ⊗ₜ[ℤ] Submodule.Quotient.mk
        (Pi.single (⟨r, h⟩ : {u : D.State // D.stateDegree u = n}) a)) =
      stateChain N k D r a := by
  subst h
  obtain rfl : i = Classical.decEq _ := Subsingleton.elim _ _
  rfl

/-- A symmetric polynomial acts on the chain of a class by its constant term. -/
theorem stateChain_smul (r : D.State) (p : SymPoly N ℤ) (a : StateSpace N ℤ (D.resolution r)) :
    stateChain N k D r (p • a) = evalConstant N k p • stateChain N k D r a := by
  classical
  rw [← inDegree_single rfl, ← inDegree_single rfl, ← map_smul]
  refine congrArg _ ?_
  have e : (Pi.single (⟨r, rfl⟩ : {u : D.State // D.stateDegree u = D.stateDegree r}) (p • a) :
      D.Chain N ℤ (D.stateDegree r)) = p • Pi.single ⟨r, rfl⟩ a :=
    map_smul (LinearMap.single (SymPoly N ℤ)
      (fun u : {u : D.State // D.stateDegree u = D.stateDegree r} =>
        StateSpace N ℤ (D.resolution u.1)) ⟨r, rfl⟩) p a
  rw [e, FurtherProofs.SplitProduct.mk_smul, TensorProduct.tmul_smul,
    ← Int.cast_smul_eq_zsmul k]
  rfl

/-- The chains of classes of resolutions span. -/
theorem span_stateChain (D : DrawnDiagram) :
    Submodule.span k {x | ∃ r a, stateChain N k D r a = x} = ⊤ := by
  classical
  refine eq_top_iff.2 fun x hx => ?_
  clear hx
  induction x using DirectSum.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | of i z =>
    rw [← DirectSum.lof_eq_of k]
    induction z using specialChain_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul c w =>
      rw [← Finset.univ_sum_single w, ← Submodule.mkQ_apply, map_sum, TensorProduct.tmul_sum,
        map_sum]
      refine Submodule.sum_mem _ fun r _ => ?_
      rw [show c = c • (1 : k) from (mul_one c).symm, ← TensorProduct.smul_tmul', map_smul,
        Submodule.mkQ_apply]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨r.1, w r, (inDegree_single r.2 _).symm⟩)

set_option maxHeartbeats 800000 in
/-- **The chains are universal for maps out of the state spaces of the resolutions.** -/
theorem exists_lift_stateChain {W : Type*} [AddCommGroup W] [Module k W]
    (f : ∀ r, StateSpace N ℤ (D.resolution r) →+ W)
    (hf : ∀ r (c : SymPoly N ℤ) a, f r (c • a) = evalConstant N k c • f r a) :
    ∃ g : TotalChain N k D →ₗ[k] W, ∀ r a, g (stateChain N k D r a) = f r a := by
  classical
  let F : ∀ n, D.Chain N ℤ n →+ W := fun n =>
    AddMonoidHom.mk' (fun z => ∑ r : {r : D.State // D.stateDegree r = n}, f r.1 (z r))
      fun z z' => by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  have hF : ∀ n, ∀ z ∈ DrawnDiagram.augmentationIdeal N ℤ •
      (⊤ : Submodule (SymPoly N ℤ) (D.Chain N ℤ n)), F n z = 0 := fun n z hz => by
    refine Submodule.smul_induction_on (p := fun y => F n y = 0) hz (fun c hc y _ => ?_)
      fun y w hy hw => by rw [map_add, hy, hw, add_zero]
    have hc' : evalConstant N k c = 0 :=
      (congrArg (Int.cast : ℤ → k) (RingHom.mem_ker.1 hc)).trans Int.cast_zero
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Pi.smul_apply, hf, hc', zero_smul]
  choose G hG using fun n => exists_lift_quotient (k := k) _ (F n) (hF n)
  refine ⟨DirectSum.toModule k ℤ _ G, fun r a => ?_⟩
  rw [← inDegree_single rfl]
  refine ((DirectSum.toModule_lof k _ _).trans (hG _ _)).trans ?_
  refine (Finset.sum_eq_single (⟨r, rfl⟩ : {u : D.State // D.stateDegree u = D.stateDegree r})
    (fun u _ hu => ?_) (by simp)).trans ?_
  · rw [Pi.single_eq_of_ne hu, map_zero]
  · exact congrArg (f r) (Pi.single_eq_same _ _)

set_option maxHeartbeats 800000 in
/-- The product of the chains of two classes is the chain of their join. -/
theorem totalMul_stateChain (r : D.State) (r' : D'.State) (a : StateSpace N ℤ (D.resolution r))
    (b : StateSpace N ℤ (D'.resolution r')) :
    totalMul B N k (stateChain N k D r a) (stateChain N k D' r' b) =
      stateChain N k D'' (B.joint (r, r')) (B.joinAt N r r' a b) := by
  classical
  rw [← inDegree_single rfl, ← inDegree_single rfl, familyMul_lof, B.specialMul_tmul k rfl,
    one_mul, B.chainMul_single rfl]
  unfold Beside.joinSingle
  rw [LinearMap.single_apply]
  exact inDegree_single _ _

variable (N k)

/-- **The complex of diagrams side by side is the tensor product of the two complexes.** -/
theorem bijective_lift_totalMul :
    Function.Bijective (TensorProduct.lift (totalMul B N k)) :=
  bijective_lift_of_generators (evalConstant N k) B.joint (totalMul B N k)
    (stateChain N k D) (stateChain N k D') (stateChain N k D'') stateChain_smul stateChain_smul
    (span_stateChain D) (span_stateChain D') (span_stateChain D'') exists_lift_stateChain
    (fun p => B.joinAt N p.1 p.2) (fun p => bijective_joinMap (B.webUnion p.1 p.2) _ _)
    fun p a b => totalMul_stateChain B p.1 p.2 a b

end KhovanovStudies.LasagnaKuenneth
