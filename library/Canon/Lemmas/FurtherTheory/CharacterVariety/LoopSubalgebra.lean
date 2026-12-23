/-
The moduli algebra is the tensor product of the algebras of its loops.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Vacuum.Spanning
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The algebra of a loop in the moduli algebra

The entries of the matrices of a loop `a i` or `b i` form a copy of `O_q(G)` in the moduli
algebra, the universal algebra with a loop family, and the ordered product of these copies is the
whole algebra, as a vector space: `A = O_q(G)^(⊗ 2 g)`.

A functional on the entries of a loop family gives a family of endomorphisms that commutes with
the morphisms.  Such families are the values of functionals on the moduli algebra, so every
functional on the entries of a loop family in any algebra comes from one on the entries of a loop.

* `FurtherTheory.CharacterVariety.bijective_orderedProduct`: the ordered product.
* `FurtherTheory.CharacterVariety.exists_algHom_of_isLoopFamily`: the universal property.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ModuliGenerators (positiveLoops)
open ShortProofs.CharacterVariety.Model
open ShortProofs.CharacterVariety.Vacuum

noncomputable section

namespace FurtherTheory.CharacterVariety

section OrderedProducts

/-- An ordered product with one factor that is not `1`. -/
theorem prod_ofFn_mulSingle {M : Type*} [Monoid M] {n : ℕ} (i : Fin n) (x : M) :
    (List.ofFn (Pi.mulSingle i x : Fin n → M)).prod = x := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      rw [Pi.mulSingle_eq_of_ne (Fin.succ_ne_zero i).symm, one_mul]
      refine Eq.trans ?_ (ih i)
      congr 2
      funext j
      simp [Pi.mulSingle_apply]

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- The ordered products of elements of subspaces, as a map of the tensor product. -/
def prodMap {n : ℕ} (S : Fin n → Submodule k A) : (⨂[k] i, S i) →ₗ[k] A :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebraFin k n A).compLinearMap fun i => (S i).subtype)

theorem prodMap_tprod {n : ℕ} (S : Fin n → Submodule k A) (x : ∀ i, S i) :
    prodMap S (⨂ₜ[k] i, x i) = (List.ofFn fun i => (x i : A)).prod := by
  simp [prodMap]

/-- The product of the subspaces consists of the ordered products. -/
theorem prod_ofFn_le_range_prodMap {n : ℕ} (S : Fin n → Submodule k A) :
    (List.ofFn S).prod ≤ LinearMap.range (prodMap S) := by
  suffices h : (List.ofFn S).prod ≤
      Submodule.span k {a | ∃ x : ∀ i, S i, a = (List.ofFn fun i => (x i : A)).prod} by
    refine h.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨x, rfl⟩
    exact ⟨_, prodMap_tprod S x⟩
  induction n with
  | zero => simp [Submodule.one_eq_span]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    refine (mul_le_mul' le_rfl (ih fun i => S i.succ)).trans
      (Submodule.mul_le.2 fun a ha b hb => ?_)
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨x, rfl⟩ := hb
      refine Submodule.subset_span ⟨Fin.cons ⟨a, ha⟩ x, ?_⟩
      rw [List.ofFn_succ, List.prod_cons]
      rfl
    | zero => simp
    | add b c _ _ hb hc => rw [mul_add]; exact add_mem hb hc
    | smul r b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hb

/-- The ordered product is injective when functionals on the subspaces multiply. -/
theorem injective_prodMap {n : ℕ} (S : Fin n → Submodule k A) {κ : Fin n → Type*}
    (b : ∀ i, Module.Basis (κ i) k (S i))
    (h : ∀ c : Fin n → Module.Dual k A, ∃ χ : Module.Dual k A, ∀ j : ∀ i, κ i,
      χ (List.ofFn fun i => (b i (j i) : A)).prod = ∏ i, c i (b i (j i))) :
    Function.Injective (prodMap S) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  refine (Basis.piTensorProduct b).ext_elem fun j => ?_
  choose c hc using fun i => LinearMap.exists_extend ((b i).coord (j i))
  obtain ⟨χ, hχ⟩ := h c
  have e : χ ∘ₗ prodMap S = (Basis.piTensorProduct b).coord j :=
    (Basis.piTensorProduct b).ext fun m => by
      rw [LinearMap.comp_apply, Basis.piTensorProduct_apply, prodMap_tprod, hχ,
        Module.Basis.coord_apply, Basis.piTensorProduct_repr_tprod_apply]
      exact Finset.prod_congr rfl fun i _ => LinearMap.congr_fun (hc i) _
  rw [map_zero, ← Module.Basis.coord_apply, ← e, LinearMap.comp_apply, ht, map_zero]
  rfl

end OrderedProducts

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

variable (G q) in
/-- The entry of the matrices on the unit object. -/
def unitFunctional : Module.Dual ℂ (Module.End ℂ (trivialFree G q).obj.V) :=
  LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) (1 : ℂ)

/-- A family of matrices that is `1` on the unit object has the entry `1` there. -/
theorem entriesOf_unitFunctional {B : Type*} [Ring B] [Algebra ℂ B]
    {x : Module.End ℂ (trivialFree G q).obj.V ⊗[ℂ] B} (hx : x = 1) :
    entriesOf x (unitFunctional G q) = 1 := by
  rw [hx, Algebra.TensorProduct.one_def, entriesOf_tmul]
  exact one_smul ℂ (1 : B)

/-- **A functional on the entries of a natural family of matrices** is given by endomorphisms that
commute with the morphisms. -/
theorem exists_endomorphisms_of_functional {B : Type*} [Ring B] [Algebra ℂ B]
    {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}
    (hX : ∀ {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W), EndIntertwines f.hom.1 (X V) (X W))
    (χ : Module.Dual ℂ B) :
    ∃ z : ∀ U : FreeLusztigRep G ℂ q, Module.End ℂ U.obj.V,
      (∀ ⦃U U' : FreeLusztigRep G ℂ q⦄ (f : U ⟶ U'), f.hom.1 ∘ₗ z U = z U' ∘ₗ f.hom.1) ∧
        ∀ V ξ, ξ (z V) = χ (entriesOf (X V) ξ) := by
  refine ⟨fun V => TensorProduct.rid ℂ _ (χ.lTensor _ (X V)), fun U U' f => ?_, fun V ξ => ?_⟩
  · have ha : ∀ m : Module.End ℂ U.obj.V ⊗[ℂ] B,
        f.hom.1 ∘ₗ TensorProduct.rid ℂ _ (χ.lTensor _ m) =
          TensorProduct.rid ℂ _ (χ.lTensor _ (afterMap B f.hom.1 m)) := fun m => by
      induction m using TensorProduct.induction_on with
      | zero => simp
      | tmul e b => simp [LinearMap.comp_smul]
      | add s t hs ht => simp only [map_add, LinearMap.comp_add, hs, ht]
    have hb : ∀ m : Module.End ℂ U'.obj.V ⊗[ℂ] B,
        TensorProduct.rid ℂ _ (χ.lTensor _ m) ∘ₗ f.hom.1 =
          TensorProduct.rid ℂ _ (χ.lTensor _ (beforeMap B f.hom.1 m)) := fun m => by
      induction m using TensorProduct.induction_on with
      | zero => simp
      | tmul e b => simp [LinearMap.smul_comp]
      | add s t hs ht => simp only [map_add, LinearMap.add_comp, hs, ht]
    exact (ha _).trans ((congrArg (fun m => TensorProduct.rid ℂ _ (χ.lTensor _ m)) (hX f)).trans
      (hb _).symm)
  · have h : ∀ m : Module.End ℂ V.obj.V ⊗[ℂ] B,
        ξ (TensorProduct.rid ℂ _ (χ.lTensor _ m)) = χ (entriesOf m ξ) := fun m => by
      induction m using TensorProduct.induction_on with
      | zero => simp
      | tmul e b => simp [entriesOf_tmul, mul_comm]
      | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    exact h _

/-- The entries of a loop have a basis of entries. -/
theorem exists_basis_loopEntries (l : SurfaceLoop g) :
    ∃ (κ : Type 1) (b : Module.Basis κ ℂ (loopEntries D g l)), ∀ i,
      ∃ (V : FreeLusztigRep G ℂ q) (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)),
        (b i : moduliAlgebra D g) = entriesOf (loopMatrix D g l V) ξ := by
  let s : Set (loopEntries D g l) := {x | ∃ (V : FreeLusztigRep G ℂ q) (ξ : _),
    (x : moduliAlgebra D g) = entriesOf (loopMatrix D g l V) ξ}
  have hs : ⊤ ≤ Submodule.span ℂ s := by
    rintro ⟨x, hx⟩ -
    induction hx using Submodule.iSup_induction' with
    | mem V x hx =>
      obtain ⟨ξ, rfl⟩ := hx
      exact Submodule.subset_span ⟨V, ξ, rfl⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
  exact ⟨_, Module.Basis.ofSpan hs, fun i => Module.Basis.ofSpan_subset hs ⟨i, rfl⟩⟩

variable (D g) in
/-- The ordered product of one entry of each loop. -/
abbrev orderedProduct :
    (⨂[ℂ] p : Fin (2 * g), loopEntries D g (orderedLoop p)) →ₗ[ℂ] moduliAlgebra D g :=
  prodMap fun p => loopEntries D g (orderedLoop p)

theorem orderedProduct_tprod (x : ∀ p : Fin (2 * g), loopEntries D g (orderedLoop p)) :
    orderedProduct D g (⨂ₜ[ℂ] p, x p) = (List.ofFn fun p => (x p : moduliAlgebra D g)).prod :=
  prodMap_tprod _ x

/-- **The moduli algebra is the tensor product of the copies of `O_q(G)` of its loops.** -/
theorem bijective_orderedProduct : Function.Bijective (orderedProduct D g) := by
  refine ⟨?_, LinearMap.range_eq_top.1
    (eq_top_iff.2 (prod_loopEntries_eq_top.ge.trans (prod_ofFn_le_range_prodMap _)))⟩
  choose κ b V ξ hb using fun p : Fin (2 * g) => exists_basis_loopEntries (D := D) (orderedLoop p)
  refine injective_prodMap _ b fun c => ?_
  choose z hz hξ using fun p => exists_endomorphisms_of_functional
    (fun f => intertwines_loopMatrix (D := D) (orderedLoop p) f) (c p)
  obtain ⟨χ, hχ⟩ := exists_functional_moduliAlgebra D z hz
  refine ⟨χ, fun j => ?_⟩
  simp only [hb, ← hξ]
  exact hχ _ _

/-- Every loop `a i`, `b i` is in the order of the loops. -/
theorem orderedLoop_loopPosition {l : SurfaceLoop g} (hl : l ∈ positiveLoops g) :
    orderedLoop (loopPosition l) = l := by
  obtain ⟨i, rfl | rfl⟩ := hl
  · exact (if_neg (by simp only [loopPosition]; omega)).trans
      (congrArg SurfaceLoop.a (Fin.ext (by simp only [loopPosition]; omega)))
  · exact (if_pos (by simp only [loopPosition]; omega)).trans
      (congrArg SurfaceLoop.b (Fin.ext (by simp only [loopPosition]; omega)))

/-- **Endomorphisms that commute with the morphisms are the values of a functional** on the entries
of a loop. -/
theorem exists_functional_loopMatrix {l : SurfaceLoop g} (hl : l ∈ positiveLoops g)
    (z : ∀ U : FreeLusztigRep G ℂ q, Module.End ℂ U.obj.V)
    (hz : ∀ ⦃U U' : FreeLusztigRep G ℂ q⦄ (f : U ⟶ U'), f.hom.1 ∘ₗ z U = z U' ∘ₗ f.hom.1) :
    ∃ χ : Module.Dual ℂ (moduliAlgebra D g), ∀ V ξ,
      χ (entriesOf (loopMatrix D g l V) ξ) = ξ (z V) := by
  let i := loopPosition l
  let Z : Fin (2 * g) → ∀ U : FreeLusztigRep G ℂ q, Module.End ℂ U.obj.V :=
    Function.update (fun _ _ => 1) i z
  obtain ⟨χ, hχ⟩ := exists_functional_moduliAlgebra D Z fun p U U' f => by
    rcases eq_or_ne p i with rfl | hp
    · simpa [Z] using hz f
    · simp only [Z, Function.update_of_ne hp]; rfl
  refine ⟨χ, fun V ξ => ?_⟩
  let Entry := Σ V : FreeLusztigRep G ℂ q, Module.Dual ℂ (Module.End ℂ V.obj.V)
  let y : Fin (2 * g) → Entry := Function.update (fun _ => ⟨_, unitFunctional G q⟩) i ⟨V, ξ⟩
  have hy : y i = ⟨V, ξ⟩ := Function.update_self ..
  have hy' : ∀ p ≠ i, y p = ⟨_, unitFunctional G q⟩ := fun p hp => Function.update_of_ne hp ..
  have h := hχ (fun p => (y p).1) fun p => (y p).2
  have e : (fun p => entriesOf (loopMatrix D g (orderedLoop p) (y p).1) (y p).2) =
      Pi.mulSingle i (entriesOf (loopMatrix D g l V) ξ) := funext fun p => by
    let E : Entry → moduliAlgebra D g := fun s => entriesOf (loopMatrix D g (orderedLoop p) s.1) s.2
    rcases eq_or_ne p i with rfl | hp
    · refine (congrArg E hy).trans ?_
      rw [Pi.mulSingle_eq_same]
      simp only [E, i, orderedLoop_loopPosition hl]
    · refine (congrArg E (hy' p hp)).trans ?_
      rw [Pi.mulSingle_eq_of_ne hp]
      exact entriesOf_unitFunctional (loopMatrix_trivialFree _)
  rw [e, prod_ofFn_mulSingle] at h
  rw [h, Finset.prod_eq_single i]
  · refine (congrArg (fun s : Entry => s.2 (Z i s.1)) hy).trans ?_
    simp only [Z, Function.update_self]
  · intro p _ hp
    refine (congrArg (fun s : Entry => s.2 (Z p s.1)) (hy' p hp)).trans ?_
    simp only [Z, Function.update_of_ne hp]
    rfl
  · simp

/-- The matrices of a loop `a i` or `b i` are a loop family. -/
theorem isLoopFamily_loopMatrix {l : SurfaceLoop g} (hl : l ∈ positiveLoops g) :
    IsLoopFamily (rFamily D) (loopMatrix D g l) where
  natural f := intertwines_loopMatrix l f
  unit := loopMatrix_trivialFree l
  fusion V W := by
    have h := congrArg (fun X => rMatrix D V W ⊗ₜ[ℂ] (1 : moduliAlgebra D g) * X)
      (loopMatrix_fusion (D := D) hl V W)
    simp only [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      Ring.mul_inverse_cancel _ (isUnit_rMatrix D V W), ← Algebra.TensorProduct.one_def,
      one_mul] at h
    exact h

variable (D) in
/-- The functional on the endomorphisms of `V ⊗ W` at which a loop family has the product of its
entries at `ξ` and `η`. -/
def mulFunctional (V W : FreeLusztigRep G ℂ q) (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V))
    (η : Module.Dual ℂ (Module.End ℂ W.obj.V)) :
    Module.Dual ℂ (Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V)) :=
  (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map ξ η ∘ₗ
      (endTensor ℂ V.obj.V W.obj.V).symm.toLinearMap) ∘ₗ
    twist (IsRMatrixFamily.dualElement (rFamily D) V W) ∘ₗ LinearMap.mulLeft ℂ (rMatrix D V W)

/-- **The products of the entries of a loop family are entries**, in the same way for all. -/
theorem entriesOf_mulFunctional {B : Type*} [Ring B] [Algebra ℂ B]
    {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}
    (hX : IsLoopFamily (rFamily D) X) (V W : FreeLusztigRep G ℂ q)
    (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)) (η : Module.Dual ℂ (Module.End ℂ W.obj.V)) :
    entriesOf (tensorValue X V W) (mulFunctional D V W ξ η) =
      entriesOf (X V) ξ * entriesOf (X W) η := by
  have hm : ∀ T : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] B,
      (LinearMap.mulLeft ℂ (rMatrix D V W)).rTensor B T = Slot.sc B (rMatrix D V W) * T := by
    intro T
    have h := const_mul_map (rMatrix D V W) LinearMap.id T
    rw [TensorProduct.map_id, LinearMap.id_apply, LinearMap.comp_id] at h
    exact h.symm
  have h := leftFactor_const_rightFactor (IsRMatrixFamily.element (rFamily D) V W) (X V) (X W)
  rw [endTensor_element] at h
  have ht : (twist (IsRMatrixFamily.dualElement (rFamily D) V W) ∘ₗ
      LinearMap.mulLeft ℂ (rMatrix D V W)).rTensor B (tensorValue X V W) =
        leftFactor W.obj.V (X V) * rightFactor V.obj.V (X W) := by
    rw [LinearMap.rTensor_comp_apply, hm]
    exact (congrArg _ ((hX.fusion V W).trans h)).trans
      (untwist_twist (isRMatrixFamily_rFamily D) V W _).1
  rw [mulFunctional, ← entriesOf_map_left]
  refine (congrArg (fun T => entriesOf T _) ht).trans ?_
  refine (entriesOf_leftFactor_mul_rightFactor (ι := Unit) _ _ _ (fun _ => ξ) (fun _ => η)
    fun e f => ?_).trans (Fintype.sum_unique _)
  have he : (endTensor ℂ V.obj.V W.obj.V).symm (TensorProduct.map e f) = e ⊗ₜ[ℂ] f :=
    (LinearEquiv.symm_apply_eq _).2 (by simp)
  simp [he]

/-- A natural family of matrices is a linear image of the matrices of a loop. -/
theorem exists_linearMap_of_natural {l : SurfaceLoop g} (hl : l ∈ positiveLoops g) {B : Type*}
    [Ring B] [Algebra ℂ B] {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}
    (hX : ∀ {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W), EndIntertwines f.hom.1 (X V) (X W)) :
    ∃ ψ : moduliAlgebra D g →ₗ[ℂ] B, ∀ V ξ,
      ψ (entriesOf (loopMatrix D g l V) ξ) = entriesOf (X V) ξ := by
  obtain ⟨κ, b, hb⟩ := exists_basis_loopEntries (D := D) l
  choose V ξ hb using hb
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (b.constr ℂ fun i => entriesOf (X (V i)) (ξ i))
  refine ⟨ψ, fun W η => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun c => ?_)⟩
  obtain ⟨z, hz, hc⟩ := exists_endomorphisms_of_functional hX c
  obtain ⟨χ, hχ⟩ := exists_functional_loopMatrix (D := D) hl z hz
  have h : (c ∘ₗ ψ) ∘ₗ (loopEntries D g l).subtype = χ ∘ₗ (loopEntries D g l).subtype := by
    rw [LinearMap.comp_assoc, hψ]
    refine b.ext fun i => ?_
    rw [LinearMap.comp_apply, b.constr_basis, ← hc, LinearMap.comp_apply, Submodule.subtype_apply,
      hb, hχ]
  rw [map_sub, sub_eq_zero, ← hc, ← hχ]
  exact LinearMap.congr_fun h ⟨_, entrySpan_le_loopEntries l W ⟨η, rfl⟩⟩

variable (D g) in
/-- The subalgebra that the entries of the matrices of a loop generate. -/
abbrev loopSubalgebra (l : SurfaceLoop g) : Subalgebra ℂ (moduliAlgebra D g) :=
  Algebra.adjoin ℂ {x | ∃ (V : FreeLusztigRep G ℂ q) (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)),
    entriesOf (loopMatrix D g l V) ξ = x}

/-- The entries of a loop `a i` or `b i` are a subalgebra. -/
theorem toSubmodule_loopSubalgebra {l : SurfaceLoop g} (hl : l ∈ positiveLoops g) :
    Subalgebra.toSubmodule (loopSubalgebra D g l) = loopEntries D g l := by
  refine le_antisymm ?_ (iSup_le ?_)
  · let S := (loopEntries D g l).toSubalgebra (Submodule.one_le.1 (one_le_loopEntries l))
      fun x y hx hy => loopEntries_mul_self_le hl (Submodule.mul_mem_mul hx hy)
    refine (Algebra.adjoin_le ?_ : loopSubalgebra D g l ≤ S)
    rintro _ ⟨V, ξ, rfl⟩
    exact entrySpan_le_loopEntries l V ⟨ξ, rfl⟩
  · rintro V _ ⟨ξ, rfl⟩
    exact Algebra.subset_adjoin ⟨V, ξ, rfl⟩

/-- **The entries of a loop are the universal algebra with a loop family**, `O_q(G)`. -/
theorem exists_algHom_of_isLoopFamily {l : SurfaceLoop g} (hl : l ∈ positiveLoops g) {B : Type*}
    [Ring B] [Algebra ℂ B] {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}
    (hX : IsLoopFamily (rFamily D) X) :
    ∃ φ : loopSubalgebra D g l →ₐ[ℂ] B, ∀ V ξ,
      φ ⟨entriesOf (loopMatrix D g l V) ξ, Algebra.subset_adjoin ⟨V, ξ, rfl⟩⟩ =
        entriesOf (X V) ξ := by
  obtain ⟨ψ, hψ⟩ := exists_linearMap_of_natural (D := D) hl fun f => hX.natural f
  have hmul : ∀ x ∈ loopEntries D g l, ∀ y ∈ loopEntries D g l, ψ (x * y) = ψ x * ψ y :=
    fun x hx y hy => by
      induction hx using Submodule.iSup_induction' with
      | mem V x hx =>
        obtain ⟨ξ, rfl⟩ := hx
        induction hy using Submodule.iSup_induction' with
        | mem W y hy =>
          obtain ⟨η, rfl⟩ := hy
          rw [hψ, hψ, ← entriesOf_mulFunctional hX,
            ← entriesOf_mulFunctional (isLoopFamily_loopMatrix hl)]
          exact hψ _ _
        | zero => simp
        | add y z _ _ hy hz => rw [mul_add, map_add, hy, hz, map_add, mul_add]
      | zero => simp
      | add x z _ _ hx hz => rw [add_mul, map_add, hx, hz, map_add, add_mul]
  have hone : ψ 1 = 1 := by
    rw [← entriesOf_unitFunctional (loopMatrix_trivialFree (D := D) l), hψ]
    exact entriesOf_unitFunctional hX.unit
  have hS : ∀ x : loopSubalgebra D g l, (x : moduliAlgebra D g) ∈ loopEntries D g l := fun x =>
    (toSubmodule_loopSubalgebra hl).le x.2
  exact ⟨AlgHom.ofLinearMap (ψ ∘ₗ (Subalgebra.toSubmodule (loopSubalgebra D g l)).subtype) hone
    fun x y => hmul _ (hS x) _ (hS y), hψ⟩

end FurtherTheory.CharacterVariety

end
