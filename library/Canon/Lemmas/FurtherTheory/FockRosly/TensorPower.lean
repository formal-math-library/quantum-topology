/-
The graph algebra as a tensor power of the coend of entries.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.Crossing
import Canon.Lemmas.DefectTQFT.FockRosly.Freeness
import Canon.Lemmas.FockRosly.ModelEval
import Canon.Lemmas.FockRosly.ModelHom
import Canon.Lemmas.Hadic.Completion
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Dual

/-!
# The graph algebra as a module

For all Cartan data and all oriented ciliated graphs the graph algebra is, as a module, the tensor
power of the coend of matrix entries with one factor for each edge, by the products in any fixed
order of the edges.  So it is free and separated for the `h`-adic topology, and it embeds into its
completion.

The products span, by the relations.  For their independence the graph algebra maps to the coend
algebra of the vertices, which maps to the tensor power by `modelTensor`: the composite is the
identity modulo the variable.

## Main results

* `FurtherTheory.FockRosly.exists_linearEquiv_coend`: the graph algebra is the tensor power.
* `FurtherTheory.FockRosly.coendEntry_injective`: the entries of each edge embed in it.
* `FurtherTheory.FockRosly.toCompletion_injective`: it embeds into its completion.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup Function
  QuantumGroup.HadicWeightRep Combinatorics Combinatorics.CiliatedGraph DefectTQFT.FockRosly
  FockRoslyModel

noncomputable section

namespace FurtherTheory.FockRosly

section PowerSeries

variable (k M : Type*) [CommRing k] [AddCommGroup M] [Module k⟦X⟧ M] [Module.Free k⟦X⟧ M]

/-- A free module over power series is separated. -/
theorem isHausdorff_of_free : IsHausdorff (Ideal.span {(X : k⟦X⟧)}) M := by
  let b := Module.Free.chooseBasis k⟦X⟧ M
  refine (Hadic.isHausdorff_span_iff (X : k⟦X⟧)).2 fun x hx => b.repr.injective ?_
  refine Finsupp.ext fun j => PowerSeries.ext fun n => ?_
  obtain ⟨y, hy⟩ := hx (n + 1)
  rw [map_zero, Finsupp.zero_apply, map_zero, hy, map_smul, Finsupp.smul_apply, smul_eq_mul,
    coeff_X_pow_mul', if_neg (by omega)]

variable {k M}

/-- The variable has no torsion in a free module over power series. -/
theorem eq_zero_of_X_smul_eq_zero {m : M} (hm : (X : k⟦X⟧) • m = 0) : m = 0 := by
  let b := Module.Free.chooseBasis k⟦X⟧ M
  refine b.repr.injective (Finsupp.ext fun j => PowerSeries.ext fun n => ?_)
  have h := congrArg (coeff (n + 1)) (DFunLike.congr_fun (congrArg b.repr hm) j)
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, coeff_succ_X_mul] at h
  simpa using h

/-- A linear map of a free module over power series that is the identity modulo the variable is
injective. -/
theorem injective_of_eq_add_smul {T : M →ₗ[k⟦X⟧] M} (hT : ∀ m, ∃ n, T m = m + (X : k⟦X⟧) • n) :
    Injective T := by
  have h (n : ℕ) : ∀ m, T m = 0 → ∃ m', m = (X : k⟦X⟧) ^ n • m' := by
    induction n with
    | zero => exact fun m _ => ⟨m, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      intro m hm
      obtain ⟨m₁, h₁⟩ := hT m
      have h₂ : m = (X : k⟦X⟧) • -m₁ := by
        rw [smul_neg]
        exact eq_neg_of_add_eq_zero_left (h₁.symm.trans hm)
      obtain ⟨m', h'⟩ := ih (-m₁) (eq_zero_of_X_smul_eq_zero (by rw [← map_smul, ← h₂, hm]))
      exact ⟨m', by rw [h₂, h', smul_smul, ← pow_succ']⟩
  exact (injective_iff_map_eq_zero T).2 fun m hm =>
    (Hadic.isHausdorff_span_iff (X : k⟦X⟧)).1 (isHausdorff_of_free k M) m fun n => h n m hm

end PowerSeries

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

section Coend

/-- The class of the entry of the trivial representation. -/
def coendOne : EntryCoend Λ B α :=
  EntryCoend.incl (𝟙_ (HadicWeightRep Λ B α))
    ((LinearMap.id : ℂ⟦X⟧ →ₗ[ℂ⟦X⟧] ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (1 : ℂ⟦X⟧))

/-- The product with an entry in the coend of entries, for the flip. -/
def coendMul (W : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) :
    EntryCoend Λ B α →ₗ[ℂ⟦X⟧] EntryCoend Λ B α :=
  EntryCoend.desc fun W' => EntryCoend.incl (W' ⊗ W) ∘ₗ
    TensorProduct.map (dualTensorMap W' W ∘ₗ TensorProduct.mk ℂ⟦X⟧ _ _ φ)
      ((TensorProduct.mk ℂ⟦X⟧ W'.M W.M).flip v)

theorem coendMul_incl (W W' : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M)
    (ψ : Module.Dual ℂ⟦X⟧ W'.M) (w : W'.M) :
    coendMul W φ v (EntryCoend.incl W' (ψ ⊗ₜ[ℂ⟦X⟧] w)) =
      EntryCoend.incl (W' ⊗ W) (dualTensorMap W' W (φ ⊗ₜ[ℂ⟦X⟧] ψ) ⊗ₜ[ℂ⟦X⟧] (w ⊗ₜ[ℂ⟦X⟧] v)) := by
  refine EntryCoend.desc_incl (fun M N g ψ w => ?_) _
  refine Eq.trans ?_ (EntryCoend.isEntryNatural_incl (M ⊗ W) (N ⊗ W) (g ▷ W)
    (dualTensorMap N W (φ ⊗ₜ[ℂ⟦X⟧] ψ)) (w ⊗ₜ[ℂ⟦X⟧] v))
  refine congrArg (fun f => EntryCoend.incl (M ⊗ W) (f ⊗ₜ[ℂ⟦X⟧] (w ⊗ₜ[ℂ⟦X⟧] v))) ?_
  exact TensorProduct.ext' fun _ _ => rfl

theorem coendMul_one (W : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) :
    coendMul W φ v coendOne = EntryCoend.incl W (φ ⊗ₜ[ℂ⟦X⟧] v) := by
  refine (coendMul_incl W _ φ v _ _).trans ?_
  refine Eq.trans ?_ ((EntryCoend.isEntryNatural_incl (𝟙_ (HadicWeightRep Λ B α) ⊗ W) W (λ_ W).hom φ
    ((1 : ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] v)).trans (congrArg (fun w => EntryCoend.incl W (φ ⊗ₜ[ℂ⟦X⟧] w))
      (one_smul ℂ⟦X⟧ v)))
  refine congrArg (fun f => EntryCoend.incl (𝟙_ (HadicWeightRep Λ B α) ⊗ W)
    (f ⊗ₜ[ℂ⟦X⟧] ((1 : ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] v))) ?_
  exact TensorProduct.ext' fun (r : ℂ⟦X⟧) w => (φ.map_smul r w).symm

/-- A product with a unit does not change the class. -/
theorem incl_mul_unit (W : HadicWeightRep Λ B α) {U : HadicWeightRep Λ B α}
    (h : U = 𝟙_ (HadicWeightRep Λ B α)) (ψ : Module.Dual ℂ⟦X⟧ W.M) (w : W.M) :
    EntryCoend.incl (W ⊗ U) (dualTensorMap W U (unitTgt h ⊗ₜ[ℂ⟦X⟧] ψ) ⊗ₜ[ℂ⟦X⟧]
      (w ⊗ₜ[ℂ⟦X⟧] unitSrc h)) = EntryCoend.incl W (ψ ⊗ₜ[ℂ⟦X⟧] w) := by
  subst h
  refine Eq.trans ?_ ((EntryCoend.isEntryNatural_incl (W ⊗ 𝟙_ (HadicWeightRep Λ B α)) W (ρ_ W).hom ψ
    (w ⊗ₜ[ℂ⟦X⟧] (1 : ℂ⟦X⟧))).trans (congrArg (fun w => EntryCoend.incl W (ψ ⊗ₜ[ℂ⟦X⟧] w))
      (one_smul ℂ⟦X⟧ w)))
  refine congrArg (fun f => EntryCoend.incl (W ⊗ 𝟙_ (HadicWeightRep Λ B α))
    (f ⊗ₜ[ℂ⟦X⟧] (w ⊗ₜ[ℂ⟦X⟧] (1 : ℂ⟦X⟧)))) ?_
  refine TensorProduct.ext' fun u (r : ℂ⟦X⟧) => ?_
  change ψ u * (1 * r) = ψ (r • u)
  rw [map_smul, smul_eq_mul, one_mul, mul_comm]

/-- The evaluation of functionals takes the value `1` on the unit. -/
theorem exists_coendOne_eq_one :
    ∃ ε : Module.Dual ℂ⟦X⟧ (EntryCoend Λ B α), ε coendOne = 1 :=
  ⟨EntryCoend.desc fun W => contractLeft ℂ⟦X⟧ W.M,
    EntryCoend.desc_incl (fun _ _ _ _ _ => rfl) _⟩

/-- The elements of the basis of a direct sum. -/
theorem dfinsupp_basis_apply {R J : Type*} {M : J → Type*} [Semiring R] [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] [DecidableEq J] {P : J → Type*} (b : ∀ i, Module.Basis (P i) R (M i))
    (i : J) (j : P i) : DFinsupp.basis b ⟨i, j⟩ = DFinsupp.single i (b i j) := by
  refine (DFinsupp.basis b).repr.injective ?_
  rw [Module.Basis.repr_self]
  simp only [DFinsupp.basis, LinearEquiv.trans_apply, DFinsupp.mapRange.linearEquiv_apply,
    DFinsupp.mapRange_single, Module.Basis.repr_self]
  exact ((Equiv.symm_apply_eq _).2 (sigmaFinsuppEquivDFinsupp_single ⟨i, j⟩ (1 : R)).symm).symm

/-- The coend of entries has a basis of entries. -/
theorem exists_basis_incl : ∃ (J : Type) (b : Module.Basis J ℂ⟦X⟧ (EntryCoend Λ B α)),
    ∀ j, ∃ (W : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M),
      b j = EntryCoend.incl W (φ ⊗ₜ[ℂ⟦X⟧] v) := by
  classical
  let c (μ : HighestWeight Λ B α) := (Module.Free.chooseBasis ℂ⟦X⟧
    (Module.Dual ℂ⟦X⟧ (highestRep μ).M)).tensorProduct
      (Module.Free.chooseBasis ℂ⟦X⟧ (highestRep μ).M)
  refine ⟨_, DFinsupp.basis c, fun ⟨μ, i, j⟩ => ⟨highestRep μ, Module.Free.chooseBasis ℂ⟦X⟧ _ i,
    Module.Free.chooseBasis ℂ⟦X⟧ _ j, ?_⟩⟩
  rw [EntryCoend.incl_highestRep, ← Module.Basis.tensorProduct_apply]
  exact dfinsupp_basis_apply c μ (i, j)

end Coend

variable [BraidedCategory (HadicWeightRep Λ B α)]

/-- The crossings for the braiding of the R-matrix are trivial modulo the variable. -/
theorem flatCrossings_of_isRMatrixBraiding
    (hβ : ∀ M N : HadicWeightRep Λ B α, IsRMatrixBraiding (β_ M N).hom) :
    FlatCrossings Λ B α := fun Y U z => by
  obtain ⟨w, hw⟩ := (mem_varSubmodule).1 (crossingOp_sub_mem (hβ Y U) z)
  exact ⟨w, by rw [hw]; abel⟩

section Model

variable {S : Type} [DecidableEq S] {LL : List (List (S × Bool))}

/-- The tensor of the classes of the legs of each edge in the coend of entries. -/
def coendTensor (x : S → HadicWeightRep Λ B α) (a : ∀ p, Leg (dg x) p) :
    ⨂[ℂ⟦X⟧] _ : S, EntryCoend Λ B α :=
  ⨂ₜ[ℂ⟦X⟧] e, EntryCoend.incl (x e) ((a (e, true) : Module.Dual ℂ⟦X⟧ (x e).M) ⊗ₜ[ℂ⟦X⟧] a (e, false))

theorem linearAt_coendTensor (x : S → HadicWeightRep Λ B α) (p : S × Bool) :
    LinearAt (coendTensor x) p := by
  obtain ⟨e, b⟩ := p
  intro a
  let f : S → EntryCoend Λ B α := fun e => EntryCoend.incl (x e)
    ((a (e, true) : Module.Dual ℂ⟦X⟧ (x e).M) ⊗ₜ[ℂ⟦X⟧] a (e, false))
  let L := (PiTensorProduct.tprod ℂ⟦X⟧).toLinearMap f e ∘ₗ EntryCoend.incl (x e)
  cases b
  · have key : (fun u => coendTensor x (update a (e, false) u)) =
        L ∘ₗ TensorProduct.mk ℂ⟦X⟧ (Module.Dual ℂ⟦X⟧ (x e).M) (x e).M (a (e, true)) :=
      funext fun u => congrArg (PiTensorProduct.tprod ℂ⟦X⟧) <| funext fun e' => by
        by_cases h : e' = e
        · subst h
          rw [update_self, update_self, update_of_ne (by simp)]
          rfl
        · rw [update_of_ne h, update_of_ne (fun h' => h (congrArg Prod.fst h')),
            update_of_ne (fun h' => h (congrArg Prod.fst h'))]
    rw [key]
    exact LinearMap.isLinear _
  · have key : (fun u => coendTensor x (update a (e, true) u)) =
        L ∘ₗ (TensorProduct.mk ℂ⟦X⟧ (Module.Dual ℂ⟦X⟧ (x e).M) (x e).M).flip (a (e, false)) :=
      funext fun u => congrArg (PiTensorProduct.tprod ℂ⟦X⟧) <| funext fun e' => by
        by_cases h : e' = e
        · subst h
          rw [update_self, update_self, update_of_ne (by simp)]
          rfl
        · rw [update_of_ne h, update_of_ne (fun h' => h (congrArg Prod.fst h')),
            update_of_ne (fun h' => h (congrArg Prod.fst h'))]
    rw [key]
    exact LinearMap.isLinear _

/-- The map from the coend algebra of the vertices to the tensor power of the coend of entries that
sends the class of an elementary tensor to the tensor of the classes of the edges. -/
def modelTensor (hLL : Covers LL) :
    Model (Λ := Λ) (B := B) (α := α) LL →ₗ[ℂ⟦X⟧] ⨂[ℂ⟦X⟧] _ : S, EntryCoend Λ B α :=
  CoendAlgebra.desc (graphFunctor LL).toFunctor (fun x => graphLift LL (coendTensor x) fun _ => 0)
    fun x y f c => by
      have h (x : S → HadicWeightRep Λ B α) (a : ∀ p, Leg (dg x) p) :
          graphLift LL (coendTensor x) (fun _ => 0) (graphTprod LL a) = coendTensor x a := by
        rw [graphLift_tprod hLL.1 (linearAt_coendTensor x)]
        exact congrArg _ (funext fun p => if_pos (hLL.2 p))
      induction (show c ∈ Submodule.span ℂ⟦X⟧ (Set.range (graphTprod LL)) by
        rw [span_graphTprod hLL.1]; trivial) using Submodule.span_induction with
      | zero => simp
      | add a b _ _ ha hb =>
        erw [map_add, map_add, map_add, map_add, ha, hb]
      | smul r a _ ha => erw [map_smul, map_smul, map_smul, map_smul, ha]
      | mem c hc =>
        obtain ⟨c, rfl⟩ := hc
        rw [graphFunctor_map_tprod, graphFunctor_map_tprod]
        erw [h, h]
        exact congrArg (PiTensorProduct.tprod ℂ⟦X⟧) <| funext fun e =>
          EntryCoend.isEntryNatural_incl (x e) (y e) (f e) (c (e, true)) (c (e, false))

theorem modelTensor_cls (hLL : Covers LL) (x : S → HadicWeightRep Λ B α)
    (a : ∀ p, Leg (dg x) p) : modelTensor hLL (cls LL x a) = coendTensor x a := by
  rw [modelTensor, cls, CoendAlgebra.desc_incl]
  refine (graphLift_tprod hLL.1 (linearAt_coendTensor x) _ _).trans ?_
  exact congrArg _ (funext fun p => if_pos (hLL.2 p))

/-- Modulo the variable the product of two classes is the class of the products of the legs. -/
theorem cls_mul_cls (hflat : FlatCrossings Λ B α) (hLL : Covers LL) (x y : S → HadicWeightRep Λ B α)
    (a : ∀ p, Leg (dg x) p) (b : ∀ p, Leg (dg y) p) :
    ∃ m, cls LL x a * cls LL y b =
      cls LL (x ⊗ y) (fun p => legNormal (dg x) (dg y) p (a p) (b p)) + (X : ℂ⟦X⟧) • m := by
  let N := varSubmodule (Model (Λ := Λ) (B := B) (α := α) LL)
  have hN : ∀ p : Model (Λ := Λ) (B := B) (α := α) LL ⧸ N, (X : ℂ⟦X⟧) • p = 0 := fun p => by
    obtain ⟨m, rfl⟩ := N.mkQ_surjective p
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero N).2 ⟨m, rfl⟩
  let Θ := fun a b => N.mkQ (clsMul LL x y a b)
  have hΘ : Bilin Θ :=
    ⟨fun p b a => (N.mkQ ∘ₗ ((bilin_clsMul hLL x y).1 p b a).mk').isLinear,
      fun p a b => (N.mkQ ∘ₗ ((bilin_clsMul hLL x y).2 p a b).mk').isLinear⟩
  have hfix := pullList_fix (x := dg x) (y := dg y) (k := fun _ _ => ())
    (fun _ : Unit => N.mkQ) (cs := graphCrossings LL) (fun _ _ _ _ _ _ => rfl) (clsMul LL x y)
  have h : Θ a b = N.mkQ (cls LL (x ⊗ y) fun p => legNormal (dg x) (dg y) p (a p) (b p)) := by
    rw [← congrFun (congrFun (pullList_eq_self hflat hN hΘ (graphCrossings LL)) a) b]
    refine (congrFun (congrFun hfix a) b).trans ?_
    rw [pullList_clsMul hLL x y]
  obtain ⟨m, hm⟩ := (Submodule.Quotient.eq N).1 h
  exact ⟨m, by
    have hm' : (X : ℂ⟦X⟧) • m = clsMul LL x y a b - _ := hm
    rw [hm', clsMul]
    abel⟩

/-- Modulo the variable the product with an entry of an edge changes the factor of this edge. -/
theorem modelTensor_mul_entry (hflat : FlatCrossings Λ B α) (hLL : Covers LL) (e : S)
    (W : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M)
    (q : Model (Λ := Λ) (B := B) (α := α) LL) :
    ∃ m, modelTensor hLL (q * entry hLL e W (φ ⊗ₜ[ℂ⟦X⟧] v)) =
      PiTensorProduct.map (update (fun _ => LinearMap.id) e (coendMul W φ v)) (modelTensor hLL q) +
        (X : ℂ⟦X⟧) • m := by
  let N := varSubmodule (⨂[ℂ⟦X⟧] _ : S, EntryCoend Λ B α)
  suffices h : N.mkQ ∘ₗ modelTensor hLL ∘ₗ LinearMap.mulRight ℂ⟦X⟧ (entry hLL e W (φ ⊗ₜ[ℂ⟦X⟧] v)) =
      N.mkQ ∘ₗ PiTensorProduct.map (update (fun _ => LinearMap.id) e (coendMul W φ v)) ∘ₗ
        modelTensor hLL by
    obtain ⟨m, hm⟩ := (Submodule.Quotient.eq N).1 (LinearMap.congr_fun h q)
    exact ⟨m, (add_eq_of_eq_sub' hm).symm⟩
  refine model_hom_ext hLL fun x a => (Submodule.Quotient.eq N).2 ?_
  obtain ⟨y, hy, rfl⟩ : ∃ y, SingleAt y e ∧ y e = W :=
    ⟨_, singleAt_singleFam e W, singleFam_self e W⟩
  obtain ⟨m, hm⟩ := cls_mul_cls hflat hLL x y a (entryLegs y e φ v)
  refine ⟨modelTensor hLL m, eq_sub_of_add_eq' ?_⟩
  have h₁ : (modelTensor hLL ∘ₗ LinearMap.mulRight ℂ⟦X⟧ (entry hLL e (y e) (φ ⊗ₜ[ℂ⟦X⟧] v)))
      (cls LL x a) = modelTensor hLL (cls LL x a * cls LL y (entryLegs y e φ v)) := by
    rw [entry_eq_entryAt hLL hy]
    rfl
  rw [h₁, hm, map_add, map_smul, LinearMap.comp_apply, modelTensor_cls, modelTensor_cls]
  refine congrArg (· + _) ?_
  rw [coendTensor, PiTensorProduct.map_tprod]
  refine congrArg (PiTensorProduct.tprod ℂ⟦X⟧) (funext fun e' => ?_)
  by_cases h : e' = e
  · subst h
    rw [update_self]
    refine (coendMul_incl (y e') (x e') φ v (a (e', true)) (a (e', false))).trans ?_
    exact congrArg₂ (fun (ψ : Module.Dual ℂ⟦X⟧ (y e').M) (w : (y e').M) =>
      EntryCoend.incl (x e' ⊗ y e') (dualTensorMap (x e') (y e') (ψ ⊗ₜ[ℂ⟦X⟧] a (e', true)) ⊗ₜ[ℂ⟦X⟧]
        ((a (e', false) : (x e').M) ⊗ₜ[ℂ⟦X⟧] w))) (entryLegs_tgt e' φ v).symm
      (entryLegs_src e' φ v).symm
  · rw [update_of_ne h]
    refine (incl_mul_unit (x e') (hy e' h) (a (e', true)) (a (e', false))).symm.trans ?_
    exact congrArg₂ (fun (ψ : Module.Dual ℂ⟦X⟧ (y e').M) (w : (y e').M) =>
      EntryCoend.incl (x e' ⊗ y e') (dualTensorMap (x e') (y e') (ψ ⊗ₜ[ℂ⟦X⟧] a (e', true)) ⊗ₜ[ℂ⟦X⟧]
        ((a (e', false) : (x e').M) ⊗ₜ[ℂ⟦X⟧] w))) (entryLegs_unit_tgt h (hy e' h) φ v).symm
      (entryLegs_unit_src h (hy e' h) φ v).symm

theorem modelTensor_one (hLL : Covers LL) : modelTensor (Λ := Λ) (B := B) (α := α) hLL 1 =
    ⨂ₜ[ℂ⟦X⟧] _ : S, coendOne := by
  rw [← cls_one, modelTensor_cls]
  refine congrArg (PiTensorProduct.tprod ℂ⟦X⟧) (funext fun e => ?_)
  refine congrArg (fun f : ℂ⟦X⟧ →ₗ[ℂ⟦X⟧] ℂ⟦X⟧ => EntryCoend.incl (𝟙_ (HadicWeightRep Λ B α))
    (f ⊗ₜ[ℂ⟦X⟧] (1 : ℂ⟦X⟧))) (LinearMap.ext fun (r : ℂ⟦X⟧) => ?_)
  exact one_mul r

open Classical in
/-- Modulo the variable the products of entries of different edges are elementary tensors. -/
theorem modelTensor_prod (hflat : FlatCrossings Λ B α) (hLL : Covers LL)
    (W : S → HadicWeightRep Λ B α) (φ : ∀ e, Module.Dual ℂ⟦X⟧ (W e).M) (v : ∀ e, (W e).M)
    {l : List S} (hl : l.Nodup) :
    ∃ m, modelTensor hLL (l.map fun e => entry hLL e (W e) (φ e ⊗ₜ[ℂ⟦X⟧] v e)).prod =
      (⨂ₜ[ℂ⟦X⟧] e, if e ∈ l then EntryCoend.incl (W e) (φ e ⊗ₜ[ℂ⟦X⟧] v e) else coendOne) +
        (X : ℂ⟦X⟧) • m := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨0, by simp [modelTensor_one]⟩
  | append_singleton l e ih =>
    obtain ⟨hl', -, he⟩ := List.nodup_append.1 hl
    obtain ⟨m, hm⟩ := ih hl'
    rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
    obtain ⟨m', hm'⟩ := modelTensor_mul_entry hflat hLL e (W e) (φ e) (v e)
      (l.map fun e => entry hLL e (W e) (φ e ⊗ₜ[ℂ⟦X⟧] v e)).prod
    rw [hm', hm, map_add, map_smul, add_assoc, ← smul_add, PiTensorProduct.map_tprod]
    refine ⟨_, congrArg (· + _) (congrArg (PiTensorProduct.tprod ℂ⟦X⟧) (funext fun e' => ?_))⟩
    by_cases h : e' = e
    · subst h
      rw [update_self, if_neg fun h => he e' h e' (List.mem_singleton_self e') rfl, coendMul_one,
        if_pos (List.mem_append_right l (List.mem_singleton_self e'))]
    · rw [update_of_ne h, LinearMap.id_apply]
      exact if_congr (by simp [h]) rfl rfl

end Model

variable {V H : Type} [Finite V] [Finite H] (Γ : CiliatedGraph V H)

theorem coendEntry_one (S : Set H) (e : S) :
    coendEntry (Λ := Λ) (B := B) (α := α) Γ S e coendOne = 1 := by
  refine (coendEntry_incl Γ S e _).trans ((RingQuot.mkAlgHom_rel ℂ⟦X⟧
    (.inr (.inl ⟨e, LinearMap.id, (1 : ℂ⟦X⟧), rfl, rfl⟩))).trans ?_)
  rw [AlgHom.commutes]
  exact map_one _

variable {S : Set H} (hS : Γ.IsOrientation S)
  (hβ : ∀ M N : HadicWeightRep Λ B α, IsRMatrixBraiding (β_ M N).hom)
include hS hβ

/-- **The graph algebra is a tensor power of the coend of entries**, for every numbering of the
edges, by the products in this order. -/
theorem exists_linearEquiv_coend {n : ℕ} (σ : Fin n ≃ S) :
    ∃ Ψ : (⨂[ℂ⟦X⟧] _ : Fin n, EntryCoend Λ B α) ≃ₗ[ℂ⟦X⟧]
        RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S,
      ∀ c : Fin n → EntryCoend Λ B α,
        Ψ (⨂ₜ[ℂ⟦X⟧] i, c i) = (List.ofFn fun i => coendEntry Γ S (σ i) (c i)).prod := by
  classical
  obtain ⟨J, b, hb⟩ := exists_basis_incl (Λ := Λ) (B := B) (α := α)
  choose W φ v hb using hb
  obtain ⟨ε, hε⟩ := exists_coendOne_eq_one (Λ := Λ) (B := B) (α := α)
  have := nontrivial_of_ne (coendOne : EntryCoend Λ B α) 0 fun h => one_ne_zero
    (hε.symm.trans ((congrArg ε h).trans (map_zero ε)))
  have := b.index_nonempty
  let L : (⨂[ℂ⟦X⟧] _ : Fin n, EntryCoend Λ B α) →ₗ[ℂ⟦X⟧]
      RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S :=
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebraFin ℂ⟦X⟧ n _).compLinearMap
      fun i => coendEntry Γ S (σ i))
  have hL : ∀ c : Fin n → EntryCoend Λ B α,
      L (⨂ₜ[ℂ⟦X⟧] i, c i) = (List.ofFn fun i => coendEntry Γ S (σ i) (c i)).prod := fun c =>
    PiTensorProduct.lift.tprod _
  let bn := Basis.piTensorProduct fun _ : Fin n => b
  have := Module.Free.of_basis bn
  let T : (⨂[ℂ⟦X⟧] _ : Fin n, EntryCoend Λ B α) →ₗ[ℂ⟦X⟧] ⨂[ℂ⟦X⟧] _ : Fin n, EntryCoend Λ B α :=
    (PiTensorProduct.reindex ℂ⟦X⟧ (fun _ : S => EntryCoend Λ B α) σ.symm).toLinearMap ∘ₗ
      modelTensor (covers_vertexList hS) ∘ₗ (modelHom hS).toLinearMap ∘ₗ L
  have hT : ∀ p, ∃ m, T p = p + (X : ℂ⟦X⟧) • m := by
    let N := varSubmodule (⨂[ℂ⟦X⟧] _ : Fin n, EntryCoend Λ B α)
    suffices h : N.mkQ ∘ₗ T = N.mkQ from fun p => by
      obtain ⟨m, hm⟩ := (Submodule.Quotient.eq N).1 (LinearMap.congr_fun h p)
      exact ⟨m, (add_eq_of_eq_sub' hm).symm⟩
    refine bn.ext fun j => (Submodule.Quotient.eq N).2 ?_
    obtain ⟨m, hm⟩ := modelTensor_prod (flatCrossings_of_isRMatrixBraiding hβ)
      (covers_vertexList hS) (fun e => W (j (σ.symm e))) (fun e => φ (j (σ.symm e)))
      (fun e => v (j (σ.symm e))) (List.nodup_ofFn.2 σ.injective)
    have h₁ : modelHom hS (L (bn j)) = ((List.ofFn σ).map fun e => entry (covers_vertexList hS) e
        (W (j (σ.symm e))) (φ (j (σ.symm e)) ⊗ₜ[ℂ⟦X⟧] v (j (σ.symm e)))).prod := by
      rw [Basis.piTensorProduct_apply, hL, map_list_prod, List.map_ofFn, List.map_ofFn]
      refine congrArg (fun f => (List.ofFn f).prod) (funext fun i => ?_)
      rw [Function.comp_apply, hb, coendEntry_incl]
      refine (modelHom_freeEntry hS (σ i) _ _).trans ?_
      exact congrArg (fun i' => entry (Λ := Λ) (B := B) (α := α) (covers_vertexList hS) (σ i)
        (W (j i')) (φ (j i') ⊗ₜ[ℂ⟦X⟧] v (j i'))) (σ.symm_apply_apply i).symm
    refine ⟨PiTensorProduct.reindex ℂ⟦X⟧ (fun _ : S => EntryCoend Λ B α) σ.symm m,
      eq_sub_of_add_eq' (Eq.symm ?_)⟩
    refine (congrArg (fun q => PiTensorProduct.reindex ℂ⟦X⟧ (fun _ : S => EntryCoend Λ B α) σ.symm
      (modelTensor (covers_vertexList hS) q)) h₁).trans ?_
    rw [hm, map_add, map_smul, PiTensorProduct.reindex_tprod, Basis.piTensorProduct_apply]
    refine congrArg (· + _) (congrArg (PiTensorProduct.tprod ℂ⟦X⟧) (funext fun i => ?_))
    rw [hb]
    refine (if_pos (List.mem_ofFn.2 ⟨i, rfl⟩)).trans ?_
    exact congrArg (fun i' => EntryCoend.incl (W (j i')) (φ (j i') ⊗ₜ[ℂ⟦X⟧] v (j i')))
      (σ.symm_apply_apply i)
  refine ⟨LinearEquiv.ofBijective L ⟨?_, ?_⟩, hL⟩
  · exact Injective.of_comp (f := PiTensorProduct.reindex ℂ⟦X⟧ (fun _ : S => EntryCoend Λ B α)
      σ.symm ∘ modelTensor (covers_vertexList hS) ∘ modelHom hS) (injective_of_eq_add_smul hT)
  · refine LinearMap.range_eq_top.1 (top_le_iff.1 ?_)
    refine (span_orderedEntries_eq_top Γ S (l := List.ofFn σ) fun e =>
      List.mem_ofFn.2 (σ.surjective e)).ge.trans
      ((orderedEntries_le_span Γ S b (List.nodup_ofFn.2 σ.injective)).trans
        (Submodule.span_le.2 ?_))
    rintro _ ⟨J, rfl⟩
    exact ⟨⨂ₜ[ℂ⟦X⟧] i, b (J (σ i)), (hL _).trans (congrArg List.prod
      (List.map_ofFn (f := σ) (g := fun e => coendEntry Γ S e (b (J e)))).symm)⟩

/-- The entries of each edge embed in the graph algebra. -/
theorem coendEntry_injective (e : S) :
    Injective (coendEntry (Λ := Λ) (B := B) (α := α) Γ S e) := by
  classical
  let _ := Fintype.ofFinite S
  let σ := (Fintype.equivFin S).symm
  obtain ⟨Ψ, hΨ⟩ := exists_linearEquiv_coend (Λ := Λ) (B := B) (α := α) Γ hS hβ σ
  have h (c : EntryCoend Λ B α) : coendEntry Γ S e c =
      Ψ (⨂ₜ[ℂ⟦X⟧] i, update (fun _ => coendOne) (σ.symm e) c i) := by
    rw [hΨ, List.ofFn_eq_map, List.prod_map_eq_pow_single (σ.symm e), update_self,
      List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange _), pow_one,
      σ.apply_symm_apply]
    intro i hi _
    rw [update_of_ne hi, coendEntry_one]
  -- the other factors have the value `1` under the evaluation of functionals
  obtain ⟨ε, hε⟩ := exists_coendOne_eq_one (Λ := Λ) (B := B) (α := α)
  obtain ⟨J, b, -⟩ := exists_basis_incl (Λ := Λ) (B := B) (α := α)
  refine (injective_iff_map_eq_zero _).2 fun c hc => b.repr.injective (Finsupp.ext fun j => ?_)
  rw [h, ← map_zero Ψ, Ψ.injective.eq_iff] at hc
  have h' := congrArg (PiTensorProduct.dualDistrib (⨂ₜ[ℂ⟦X⟧] i, update (fun _ => ε) (σ.symm e)
    (b.coord j) i)) hc
  rw [PiTensorProduct.dualDistrib_apply, map_zero, Fintype.prod_eq_single (σ.symm e)
    fun i hi => by rw [update_of_ne hi, update_of_ne hi, hε], update_self, update_self] at h'
  rw [map_zero]
  exact h'

theorem free_relationAlgebra :
    Module.Free ℂ⟦X⟧ (RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S) := by
  let _ := Fintype.ofFinite S
  obtain ⟨Ψ, -⟩ := exists_linearEquiv_coend Γ hS hβ (Fintype.equivFin S).symm
  obtain ⟨J, b, -⟩ := exists_basis_incl (Λ := Λ) (B := B) (α := α)
  exact Module.Free.of_basis ((Basis.piTensorProduct fun _ => b).map Ψ)

/-- **The graph algebra embeds into its completion.** -/
theorem toCompletion_injective : Injective
    (Hadic.toCompletion ℂ (RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S)) := by
  have := free_relationAlgebra (Λ := Λ) (B := B) (α := α) Γ hS hβ
  have := @isHausdorff_of_free ℂ (RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S) _ _
    Algebra.toModule this
  exact Hadic.toCompletion_injective ℂ _

end FurtherTheory.FockRosly
