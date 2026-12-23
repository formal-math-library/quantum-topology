import Canon.Lemmas.FurtherTheorems.TangleCobordism.OutsideEdges
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# The chains of a marked link diagram in two parts

The tensor factors of the complex of a marked link diagram lie outside or inside a disc, and so do
its marks, some of which lie on the boundary.  The chains of the diagram are the tensor product,
over the polynomials in the marks on the boundary, of the chains outside and the chains inside.  The
factors outside are moved to the front, which gives the Koszul sign of every pair of factors that
change places.

## Main definitions

* `Supplements.shuffleSign`: the sign of a change of the order of tensor factors.
* `Supplements.DividedDiagram`: a marked link diagram in two parts.
* `Supplements.DividedDiagram.tensorEquiv`: its chains as a tensor product.

## Main results

* `Supplements.DividedDiagram.replaceGen_tensorEquiv`: an exchange of basis elements outside.
-/

noncomputable section

open KhovanovRozansky LinkMarking FurtherTheorems.TangleCobordism MvPolynomial TensorProduct
open MatrixFactorization (paritySign paritySign_mul_self)

namespace Supplements

section sign

variable {P : Type} [Fintype P] {t t' : P → P → ZMod 2}

/-- The sign of the change from one order of tensor factors to another for elements of the
bidegrees `x`: two elements that change places give their Koszul sign. -/
def shuffleSign (t t' : P → P → ZMod 2) (x : P → ZMod 2 × ZMod 2) : ℤ :=
  paritySign (∑ r, ∑ s, t r s * t' s r * koszul (x r) (x s))

theorem shuffleSign_mul_self (x : P → ZMod 2 × ZMod 2) :
    shuffleSign t t' x * shuffleSign t t' x = 1 :=
  paritySign_mul_self _

/-- The sign changes with one element by the signs of passing the elements before it. -/
theorem shuffleSign_update [DecidableEq P] (ht : IsOrder t) (ht' : IsOrder t')
    (x : P → ZMod 2 × ZMod 2) (r : P) (y : ZMod 2 × ZMod 2) :
    shuffleSign t t' (Function.update x r y) =
      shuffleSign t t' x * (paritySign (koszul (x r + y) (∑ s, t s r • x s)) *
        paritySign (koszul (x r + y) (∑ s, t' s r • x s))) := by
  have hx : ∀ s, Function.update x r y s = x s + if s = r then x r + y else 0 := fun s => by
    by_cases h : s = r
    · subst h
      rw [Function.update_self, if_pos rfl, ← add_assoc, add_self_bidegree, zero_add]
    · rw [Function.update_of_ne h, if_neg h, add_zero]
  have h₂ : ∀ s, t s r * t' r s + t r s * t' s r = t s r + t' s r := fun s => by
    by_cases h : s = r
    · rw [h, ht.self, ht'.self, zero_mul, add_zero]
    · have e := ht.add s r h
      have e' := ht'.add s r h
      revert e e'
      generalize t s r = a, t' s r = b, t r s = c, t' r s = d
      revert a b c d
      decide
  generalize x r + y = d at hx ⊢
  have h₁ : ∀ s z, koszul (if s = r then d else 0) z = if s = r then koszul d z else 0 :=
    fun s z => by
      split_ifs
      exacts [rfl, by simp [koszul]]
  have h₁' : ∀ s z, koszul z (if s = r then d else 0) = if s = r then koszul d z else 0 :=
    fun s z => by rw [koszul_comm, h₁]
  have h₃ : koszul d (∑ s, t s r • x s) + koszul d (∑ s, t' s r • x s) =
      ∑ s, t s r * t' r s * koszul d (x s) + ∑ s, t r s * t' s r * koszul d (x s) := by
    simp only [← Finset.sum_add_distrib, ← add_mul, h₂, koszul_sum_right, koszul_smul_right]
  rw [shuffleSign, shuffleSign, ← DiscMatching.paritySign_add, ← DiscMatching.paritySign_add]
  congr 1
  simp only [hx, koszul_add_right, koszul_add_left, h₁, h₁', mul_add, Finset.sum_add_distrib,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm (f := fun s u => ite (s = r) _ _), ht.self, zero_mul, zero_mul, add_zero,
    add_assoc, h₃, add_comm (∑ s, t s r * _ * _)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

end sign

section erase

open Classical in
/-- Setting one variable to zero. -/
def eraseVariable {V A : Type} [CommRing A] (x : V) : MvPolynomial V A →ₐ[A] MvPolynomial V A :=
  aeval fun y => if y = x then 0 else X y

theorem eraseVariable_eq_self_iff {V : Type} {x : V} {q : MvPolynomial V ℚ} :
    eraseVariable x q = q ↔ x ∉ q.vars := by
  refine ⟨fun h hx => ?_, fun h => ?_⟩
  · rw [← h] at hx
    obtain ⟨y, -, hy⟩ := mem_vars_bind₁ _ _ hx
    split_ifs at hy with e
    · simp at hy
    · exact e (Finset.mem_singleton.1 (vars_X (R := ℚ) (n := y) ▸ hy)).symm
  · refine hom_congr_vars (f₁ := (eraseVariable x).toRingHom) (f₂ := RingHom.id _)
      (RingHom.ext fun a => (eraseVariable x).commutes a) (fun y hy _ => ?_) rfl
    exact (aeval_X _ y).trans (if_neg fun e : y = x => h (e ▸ hy))

end erase

variable {Z : Σ P : Diagram.PD, P.Orientation}

/-- A marked link diagram in two parts: the tensor factors `P`, of the kinds `kind`, and the marks
`O` outside a disc, the tensor factors `Q` and the marks `I` inside, and the marks `B` on the
boundary. -/
structure DividedDiagram (m : LinkMarking Z) {P : Type} (kind : P → Bool ⊕ (Unit ⊕ Unit))
    (B O I Q : Type) where
  /-- The marks. -/
  mark : I ⊕ (O ⊕ B) ≃ m.MarkVar
  /-- The tensor factors. -/
  factor : Q ⊕ P ≃ m.Position
  kind_factor : ∀ z, m.kind (factor (.inr z)) = kind z

namespace DividedDiagram

variable {m : LinkMarking Z} {P B O I Q : Type} {kind : P → Bool ⊕ (Unit ⊕ Unit)}
  (D : DividedDiagram m kind B O I Q) (n : ℕ)

/-- A choice of a basis element in every tensor factor inside. -/
abbrev InsideIndex : Type := ∀ q : Q, FactorGen n (m.kind (D.factor (.inl q)))

/-- The chains of the part inside, the tensor product of its factors over the polynomials in the
marks inside and on the boundary. -/
abbrev InsideChain : Type := D.InsideIndex n →₀ MvPolynomial I (MvPolynomial B ℚ)

/-- The chains of the part outside, the tensor product of its factors over the polynomials in the
marks outside and on the boundary. -/
abbrev OutsideChain (kind : P → Bool ⊕ (Unit ⊕ Unit)) (B O : Type) (n : ℕ) : Type :=
  (∀ z, FactorGen n (kind z)) →₀ MvPolynomial O (MvPolynomial B ℚ)

/-- The basis elements of a tensor factor outside. -/
def genEquiv (z : P) : FactorGen n (m.kind (D.factor (.inr z))) ≃ FactorGen n (kind z) :=
  Equiv.cast (congrArg (FactorGen n) (D.kind_factor z))

theorem bidegree_genEquiv (z : P) (a : FactorGen n (m.kind (D.factor (.inr z)))) :
    bidegree n (kind z) (D.genEquiv n z a) = bidegree n _ a :=
  bidegree_cast n (D.kind_factor z) a

/-- The choices of basis elements by their parts outside and inside. -/
def indexEquiv : m.Index n ≃ (∀ z, FactorGen n (kind z)) × D.InsideIndex n :=
  (Equiv.piCongrLeft' _ D.factor.symm).trans <| (Equiv.sumPiEquivProdPi _).trans <|
    (Equiv.prodComm _ _).trans <| Equiv.prodCongrLeft fun _ => Equiv.piCongrRight (D.genEquiv n)

theorem indexEquiv_fst (γ : m.Index n) (z : P) :
    (D.indexEquiv n γ).1 z = D.genEquiv n z (γ (D.factor (.inr z))) := rfl

section polynomial

/-- The polynomials in the marks as a tensor product over those in the marks on the boundary. -/
def polynomialEquiv : MvPolynomial O (MvPolynomial B ℚ) ⊗[MvPolynomial B ℚ]
    MvPolynomial I (MvPolynomial B ℚ) ≃ₐ[ℚ] MvPolynomial m.MarkVar ℚ :=
  ((tensorEquivSum (MvPolynomial B ℚ) O I (MvPolynomial B ℚ)).restrictScalars ℚ).trans
    ((sumAlgEquiv ℚ (O ⊕ I) B).symm.trans (renameEquiv ℚ
      (((Equiv.sumComm O I).sumCongr (.refl B)).trans ((Equiv.sumAssoc I O B).trans D.mark))))

theorem polynomialEquiv_X_tmul_one (o : O) :
    D.polynomialEquiv (X o ⊗ₜ 1) = X (D.mark (.inr (.inl o))) := by
  simp [polynomialEquiv]

theorem polynomialEquiv_one_tmul_X (i : I) :
    D.polynomialEquiv (1 ⊗ₜ X i) = X (D.mark (.inl i)) := by
  simp [polynomialEquiv]

theorem polynomialEquiv_C_X_tmul_one (b : B) :
    D.polynomialEquiv (C (X b) ⊗ₜ 1) = X (D.mark (.inr (.inr b))) := by
  simp [polynomialEquiv]

theorem polynomialEquiv_one_tmul_C_X (b : B) :
    D.polynomialEquiv (1 ⊗ₜ C (X b)) = X (D.mark (.inr (.inr b))) := by
  simp [polynomialEquiv]

/-- A polynomial in the marks outside and on the boundary. -/
theorem polynomialEquiv_tmul_one (c : MvPolynomial O (MvPolynomial B ℚ)) :
    D.polynomialEquiv (c ⊗ₜ 1) =
      rename (fun x : O ⊕ B => D.mark (.inr x)) ((sumAlgEquiv ℚ O B).symm c) := by
  obtain ⟨q, rfl⟩ := (sumAlgEquiv ℚ O B).surjective c
  rw [AlgEquiv.symm_apply_apply]
  refine AlgHom.congr_fun (φ₁ := (D.polynomialEquiv.toAlgHom.comp
    Algebra.TensorProduct.includeLeft).comp (sumAlgEquiv ℚ O B).toAlgHom)
    (φ₂ := rename _) (algHom_ext fun x => ?_) q
  rw [rename_X]
  obtain i | b := x
  · exact (congrArg (fun p => D.polynomialEquiv (p ⊗ₜ 1)) (sumAlgEquiv_X_inl ..)).trans
      (D.polynomialEquiv_X_tmul_one i)
  · exact (congrArg (fun p => D.polynomialEquiv (p ⊗ₜ 1)) (sumAlgEquiv_X_inr ..)).trans
      (D.polynomialEquiv_C_X_tmul_one b)

/-- A polynomial in the marks inside and on the boundary. -/
theorem polynomialEquiv_one_tmul (c : MvPolynomial I (MvPolynomial B ℚ)) :
    D.polynomialEquiv (1 ⊗ₜ c) =
      rename (fun x : I ⊕ B => D.mark (x.map id .inr)) ((sumAlgEquiv ℚ I B).symm c) := by
  obtain ⟨q, rfl⟩ := (sumAlgEquiv ℚ I B).surjective c
  rw [AlgEquiv.symm_apply_apply]
  refine AlgHom.congr_fun (φ₁ := (D.polynomialEquiv.toAlgHom.comp
    (Algebra.TensorProduct.includeRight.restrictScalars ℚ)).comp (sumAlgEquiv ℚ I B).toAlgHom)
    (φ₂ := rename _) (algHom_ext fun x => ?_) q
  rw [rename_X]
  obtain i | b := x
  · exact (congrArg (fun p => D.polynomialEquiv (1 ⊗ₜ p)) (sumAlgEquiv_X_inl ..)).trans
      (D.polynomialEquiv_one_tmul_X i)
  · exact (congrArg (fun p => D.polynomialEquiv (1 ⊗ₜ p)) (sumAlgEquiv_X_inr ..)).trans
      (D.polynomialEquiv_one_tmul_C_X b)

/-- A polynomial in marks that are not outside comes from the inside. -/
theorem exists_one_tmul {p : MvPolynomial m.MarkVar ℚ}
    (hp : ∀ o, D.mark (.inr (.inl o)) ∉ p.vars) : ∃ q, D.polynomialEquiv (1 ⊗ₜ q) = p := by
  obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range p
    (fun x : I ⊕ B => D.mark (x.map id .inr)) (D.mark.injective.comp
      (Function.injective_id.sumMap Sum.inr_injective)) fun x hx => by
    obtain ⟨i | o | b, rfl⟩ := D.mark.surjective x
    exacts [⟨.inl i, rfl⟩, absurd hx (hp o), ⟨.inr b, rfl⟩]
  exact ⟨sumAlgEquiv ℚ I B q, by rw [polynomialEquiv_one_tmul, AlgEquiv.symm_apply_apply]⟩

theorem notMem_vars_one_tmul (x : O) (q : MvPolynomial I (MvPolynomial B ℚ)) :
    D.mark (.inr (.inl x)) ∉ (D.polynomialEquiv (1 ⊗ₜ q)).vars := by
  classical
  rw [polynomialEquiv_one_tmul]
  intro h
  obtain ⟨i | b, -, e⟩ := Finset.mem_image.1 (vars_rename _ _ h)
  · exact Sum.inl_ne_inr (D.mark.injective e)
  · exact Sum.inr_ne_inl (Sum.inr_injective (D.mark.injective e))

/-- Setting a mark outside to zero. -/
theorem eraseVariable_polynomialEquiv (x : O) (c : MvPolynomial O (MvPolynomial B ℚ))
    (q : MvPolynomial I (MvPolynomial B ℚ)) :
    eraseVariable (D.mark (.inr (.inl x))) (D.polynomialEquiv (c ⊗ₜ q)) =
      D.polynomialEquiv (eraseVariable x c ⊗ₜ q) := by
  have h : ∀ c, D.polynomialEquiv (c ⊗ₜ q) =
      D.polynomialEquiv (c ⊗ₜ 1) * D.polynomialEquiv (1 ⊗ₜ q) := fun c => by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [h c, h (eraseVariable x c), map_mul,
    eraseVariable_eq_self_iff.2 (D.notMem_vars_one_tmul x q)]
  congr 1
  induction c using MvPolynomial.induction_on with
  | C r =>
    have e : (C r : MvPolynomial O (MvPolynomial B ℚ)) ⊗ₜ[MvPolynomial B ℚ]
        (1 : MvPolynomial I (MvPolynomial B ℚ)) = 1 ⊗ₜ C r := by
      rw [← MvPolynomial.algebraMap_eq, ← MvPolynomial.algebraMap_eq,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_tmul]
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, e,
      eraseVariable_eq_self_iff.2 (D.notMem_vars_one_tmul x _)]
  | add c d hc hd => rw [add_tmul, map_add, map_add, hc, hd, map_add, add_tmul, map_add]
  | mul_X c o hc =>
    have e : ∀ c d : MvPolynomial O (MvPolynomial B ℚ), D.polynomialEquiv ((c * d) ⊗ₜ 1) =
        D.polynomialEquiv (c ⊗ₜ 1) * D.polynomialEquiv (d ⊗ₜ 1) := fun c d => by
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [e, map_mul, hc, map_mul, e, polynomialEquiv_X_tmul_one, eraseVariable, eraseVariable,
      aeval_X, aeval_X]
    by_cases h : o = x
    · rw [h, if_pos rfl, if_pos rfl, zero_tmul, map_zero]
    · rw [if_neg h, if_neg fun e => h (Sum.inl_injective (Sum.inr_injective (D.mark.injective e))),
        polynomialEquiv_X_tmul_one]

end polynomial

/-- The order of the tensor factors in the diagram. -/
def order (s r : Q ⊕ P) : ZMod 2 :=
  placeOrder m.positionEquiv (D.factor s) (D.factor r)

theorem isOrder_order : IsOrder D.order where
  self _ := (isOrder_placeOrder m.positionEquiv).self _
  add _ _ h := (isOrder_placeOrder m.positionEquiv).add _ _ fun e => h (D.factor.injective e)

/-- The tensor factors outside in the order `t`, then those inside in their order. -/
def newOrder (t : P → P → ZMod 2) : Q ⊕ P → Q ⊕ P → ZMod 2 :=
  jointOrder (fun s r => D.order (.inl s) (.inl r)) t

theorem isOrder_newOrder {t : P → P → ZMod 2} (ht : IsOrder t) : IsOrder (D.newOrder t) :=
  .joint ⟨fun _ => D.isOrder_order.self _, fun _ _ h => D.isOrder_order.add _ _ fun e =>
    h (Sum.inl_injective e)⟩ ht

section tensor

variable [Fintype P] [Fintype Q] (t : P → P → ZMod 2)

/-- The sign of moving the factors outside to the front. -/
def sign (γ : m.Index n) : ℤ :=
  shuffleSign D.order (D.newOrder t) fun s => bidegree n _ (γ (D.factor s))

theorem sign_smul_sign_smul (γ : m.Index n) (x : MvPolynomial m.MarkVar ℚ) :
    D.sign n t γ • D.sign n t γ • x = x := by
  rw [smul_smul, sign, shuffleSign_mul_self, one_smul]

theorem eq_of_sign_smul_eq (γ : m.Index n) {x y : MvPolynomial m.MarkVar ℚ}
    (h : D.sign n t γ • x = D.sign n t γ • y) : x = y := by
  rw [← D.sign_smul_sign_smul n t γ x, h, sign_smul_sign_smul]

/-- The change of signs that goes with moving the factors outside to the front. -/
def signMap : m.Chain n →ₗ[ℚ] m.Chain n :=
  Finsupp.lsum ℚ fun γ => D.sign n t γ • Finsupp.lsingle γ

theorem signMap_apply (v : m.Chain n) (γ : m.Index n) :
    D.signMap n t v γ = D.sign n t γ • v γ := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, Finsupp.zero_apply, smul_zero]
  | add v w hv hw => rw [map_add, Finsupp.add_apply, hv, hw, Finsupp.add_apply, smul_add]
  | single δ p =>
    rw [signMap, Finsupp.lsum_single, LinearMap.smul_apply, Finsupp.smul_apply,
      Finsupp.lsingle_apply]
    by_cases h : δ = γ
    · rw [h]
    · rw [Finsupp.single_eq_of_ne' h, smul_zero, smul_zero]

theorem signMap_involutive : Function.Involutive (D.signMap n t) := fun v =>
  Finsupp.ext fun γ => by rw [signMap_apply, signMap_apply, sign_smul_sign_smul]

/-- The chains of the diagram as the tensor product, over the polynomials in the marks on the
boundary, of those outside and those inside. -/
def tensorEquiv : OutsideChain kind B O n ⊗[MvPolynomial B ℚ] D.InsideChain n ≃ₗ[ℚ] m.Chain n :=
  ((finsuppTensorFinsupp (MvPolynomial B ℚ) (MvPolynomial B ℚ) (MvPolynomial O (MvPolynomial B ℚ))
    (MvPolynomial I (MvPolynomial B ℚ)) (∀ z, FactorGen n (kind z))
    (D.InsideIndex n)).restrictScalars ℚ).trans <|
    (Finsupp.mapRange.linearEquiv D.polynomialEquiv.toLinearEquiv).trans <|
      (Finsupp.domLCongr (D.indexEquiv n).symm).trans <|
        LinearEquiv.ofInvolutive (D.signMap n t) (D.signMap_involutive n t)

theorem tensorEquiv_tmul_apply (x : OutsideChain kind B O n) (v : D.InsideChain n)
    (γ : m.Index n) :
    D.tensorEquiv n t (x ⊗ₜ v) γ = D.sign n t γ •
      D.polynomialEquiv (x (D.indexEquiv n γ).1 ⊗ₜ v (D.indexEquiv n γ).2) := by
  rw [tensorEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  refine (D.signMap_apply n t _ γ).trans (congrArg _ ?_)
  rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    Equiv.symm_symm, Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply,
    LinearEquiv.restrictScalars_apply]
  exact congrArg D.polynomialEquiv (finsuppTensorFinsupp_apply _ _ _ _ _ _ _ _ _ _)

/-- Multiplication by a polynomial in the marks outside and on the boundary. -/
theorem tensorEquiv_smul (p : MvPolynomial O (MvPolynomial B ℚ))
    (x : OutsideChain kind B O n ⊗[MvPolynomial B ℚ] D.InsideChain n) :
    D.tensorEquiv n t (p • x) = D.polynomialEquiv (p ⊗ₜ 1) • D.tensorEquiv n t x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul x v =>
    refine Finsupp.ext fun γ => ?_
    rw [TensorProduct.smul_tmul', Finsupp.smul_apply, tensorEquiv_tmul_apply,
      tensorEquiv_tmul_apply, smul_comm, smul_eq_mul, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, Finsupp.smul_apply, smul_eq_mul]

theorem tensorEquiv_tmul_zsmul (k : ℤ) (x : OutsideChain kind B O n) (v : D.InsideChain n) :
    D.tensorEquiv n t (x ⊗ₜ (k • v)) = k • D.tensorEquiv n t (x ⊗ₜ v) :=
  map_zsmul ((D.tensorEquiv n t).toAddEquiv.toAddMonoidHom.comp
    (TensorProduct.mk (MvPolynomial B ℚ) _ _ x).toAddMonoidHom) k v

/-- The products of basis elements outside, with coefficients, and chains inside generate all
chains. -/
theorem tensorEquiv_induction {motive : m.Chain n → Prop} (h₀ : motive 0)
    (h₁ : ∀ v w, motive v → motive w → motive (v + w))
    (h₂ : ∀ o c v, motive (D.tensorEquiv n t (Finsupp.single o c ⊗ₜ v))) (v : m.Chain n) :
    motive v := by
  obtain ⟨x, rfl⟩ := (D.tensorEquiv n t).surjective v
  induction x using TensorProduct.induction_on with
  | zero => rwa [map_zero]
  | add x y hx hy => exact (map_add (D.tensorEquiv n t) x y).symm ▸ h₁ _ _ hx hy
  | tmul x v =>
    induction x using Finsupp.induction_linear with
    | zero => rwa [zero_tmul, map_zero]
    | add x y hx hy =>
      rw [add_tmul, map_add]
      exact h₁ _ _ hx hy
    | single o c => exact h₂ o c v

/-- No mark outside occurs in a chain that comes from the inside. -/
theorem notMem_vars_tensorEquiv (x : O) (o : ∀ z, FactorGen n (kind z)) (v : D.InsideChain n)
    (γ : m.Index n) :
    D.mark (.inr (.inl x)) ∉ (D.tensorEquiv n t (Finsupp.single o 1 ⊗ₜ v) γ).vars := by
  classical
  intro h
  obtain ⟨w, hw, h⟩ := (mem_vars_iff_mem_support _).1 h
  rw [tensorEquiv_tmul_apply, Finsupp.single_apply] at hw
  have hw := support_smul hw
  split_ifs at hw
  · exact D.notMem_vars_one_tmul x _ ((mem_vars_iff_mem_support _).2 ⟨w, hw, h⟩)
  · simp at hw

/-- A chain with one basis element outside and no mark outside comes from the inside. -/
theorem exists_single_tmul {o : ∀ z, FactorGen n (kind z)} {w : m.Chain n}
    (h : ∀ γ, w γ ≠ 0 → (D.indexEquiv n γ).1 = o)
    (hw : ∀ x γ, D.mark (.inr (.inl x)) ∉ (w γ).vars) :
    ∃ u, D.tensorEquiv n t (Finsupp.single o 1 ⊗ₜ u) = w := by
  have hq : ∀ i : D.InsideIndex n, ∃ q,
      D.polynomialEquiv (1 ⊗ₜ q) = w ((D.indexEquiv n).symm (o, i)) :=
    fun i => D.exists_one_tmul fun x => hw x _
  choose q hq using hq
  refine ⟨Finsupp.equivFunOnFinite.symm fun i => D.sign n t ((D.indexEquiv n).symm (o, i)) • q i,
    Finsupp.ext fun γ => ?_⟩
  rw [tensorEquiv_tmul_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
  by_cases hγ : (D.indexEquiv n γ).1 = o
  · subst hγ
    rw [Finsupp.single_eq_same, Prod.mk.eta, Equiv.symm_apply_apply, ← TensorProduct.mk_apply,
      map_zsmul, map_zsmul, sign_smul_sign_smul, TensorProduct.mk_apply, hq, Prod.mk.eta,
      Equiv.symm_apply_apply]
  · rw [Finsupp.single_eq_of_ne hγ, zero_tmul, map_zero, smul_zero]
    exact (not_not.1 (mt (h γ) hγ)).symm

/-- Setting a mark outside to zero in a chain. -/
theorem eraseVariable_tensorEquiv (x : O) (o : ∀ z, FactorGen n (kind z))
    (c : MvPolynomial O (MvPolynomial B ℚ)) (v : D.InsideChain n) :
    Finsupp.mapRange.linearMap (eraseVariable (D.mark (.inr (.inl x)))).toLinearMap
        (D.tensorEquiv n t (Finsupp.single o c ⊗ₜ v)) =
      D.tensorEquiv n t (Finsupp.single o (eraseVariable x c) ⊗ₜ v) := by
  classical
  refine Finsupp.ext fun γ => ?_
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, tensorEquiv_tmul_apply,
    tensorEquiv_tmul_apply, map_zsmul, AlgHom.toLinearMap_apply, eraseVariable_polynomialEquiv,
    Finsupp.single_apply, Finsupp.single_apply, apply_ite (eraseVariable x), map_zero]

variable {t} [DecidableEq P] [DecidableEq Q]

/-- After moving the factors outside to the front, an exchange of basis elements has the sign of
passing the factors before in the new order. -/
theorem sign_smul_replaceGen (ht : IsOrder t) (s : Q ⊕ P) (a b : FactorGen n (m.kind (D.factor s)))
    (v : m.Chain n) (γ : m.Index n) :
    D.sign n t γ • m.replaceGen n (D.factor s) a b v γ = if γ (D.factor s) = b then
      paritySign (koszul (bidegree n _ a + bidegree n _ b)
        (∑ r, D.newOrder t r s • bidegree n _ (γ (D.factor r)))) •
        D.sign n t (Function.update γ (D.factor s) a) • v (Function.update γ (D.factor s) a)
      else 0 := by
  rw [replaceGen_eq_changeOne, changeOne_unitMatrix]
  split_ifs with h
  swap
  · exact smul_zero _
  have hu : (fun r => bidegree n _ (Function.update γ (D.factor s) a (D.factor r))) =
      Function.update (fun r => bidegree n _ (γ (D.factor r))) s (bidegree n _ a) := by
    funext r
    by_cases hr : r = s
    · subst hr
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hr, Function.update_of_ne fun e => hr (D.factor.injective e)]
  rw [sign, sign, hu, shuffleSign_update D.isOrder_order (D.isOrder_newOrder ht), smul_smul,
    smul_smul]
  congr 1
  rw [h, passingSign, ← D.factor.sum_comp, add_comm (bidegree n _ b), mul_comm (paritySign _),
    mul_assoc, mul_assoc, paritySign_mul_self, mul_one]
  rfl

end tensor

theorem indexEquiv_update_inr [DecidableEq P] (γ : m.Index n) (z : P)
    (a : FactorGen n (m.kind (D.factor (.inr z)))) :
    D.indexEquiv n (Function.update γ (D.factor (.inr z)) a) =
      (Function.update (D.indexEquiv n γ).1 z (D.genEquiv n z a), (D.indexEquiv n γ).2) := by
  refine Prod.ext (funext fun y => ?_) (funext fun q => ?_)
  · rw [indexEquiv_fst]
    dsimp only
    by_cases h : y = z
    · subst h
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, indexEquiv_fst,
        Function.update_of_ne fun e => h (Sum.inr_injective (D.factor.injective e))]
  · exact Function.update_of_ne (fun e => by simpa using D.factor.injective e) _ _

/-- An exchange of basis elements outside. -/
theorem replaceGen_tensorEquiv [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    {t : P → P → ZMod 2} (ht : IsOrder t) (z : P) (a b : FactorGen n (kind z))
    (o : ∀ z, FactorGen n (kind z)) (c : MvPolynomial O (MvPolynomial B ℚ)) (v : D.InsideChain n) :
    m.replaceGen n (D.factor (.inr z)) ((D.genEquiv n z).symm a) ((D.genEquiv n z).symm b)
        (D.tensorEquiv n t (Finsupp.single o c ⊗ₜ v)) =
      if o z = a then
        paritySign (koszul (bidegree n _ a + bidegree n _ b) (∑ y, t y z • bidegree n _ (o y))) •
          D.tensorEquiv n t (Finsupp.single (Function.update o z b) c ⊗ₜ v)
      else 0 := by
  refine Finsupp.ext fun γ => D.eq_of_sign_smul_eq n t γ ?_
  have hn : ∑ r, D.newOrder t r (.inr z) • bidegree n _ (γ (D.factor r)) =
      ∑ y, t y z • bidegree n _ ((D.indexEquiv n γ).1 y) := by
    rw [Fintype.sum_sum_type]
    refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun q _ => zero_smul _ _)
      (Finset.sum_congr rfl fun y _ => ?_)).trans (zero_add _)
    rw [indexEquiv_fst, bidegree_genEquiv]
    rfl
  have hb : γ (D.factor (.inr z)) = (D.genEquiv n z).symm b ↔ (D.indexEquiv n γ).1 z = b := by
    rw [indexEquiv_fst, Equiv.eq_symm_apply]
  rw [D.sign_smul_replaceGen n ht, tensorEquiv_tmul_apply, D.sign_smul_sign_smul,
    indexEquiv_update_inr, hn, ← bidegree_genEquiv, ← bidegree_genEquiv, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  simp only [hb]
  by_cases h : (D.indexEquiv n γ).1 z = b ∧ Function.update (D.indexEquiv n γ).1 z a = o
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos rfl, if_pos (Function.update_self ..), Finsupp.single_eq_same, Function.update_idem,
      Function.update_eq_self, Finsupp.smul_apply, tensorEquiv_tmul_apply, smul_comm,
      D.sign_smul_sign_smul, Finsupp.single_eq_same]
    refine congrArg (fun x => paritySign (koszul _ x) • _) (Finset.sum_congr rfl fun y _ => ?_)
    by_cases hy : y = z
    · rw [hy, ht.self, zero_smul, zero_smul]
    · rw [Function.update_of_ne hy]
  · have h₀ : D.tensorEquiv n t (Finsupp.single (Function.update o z b) c ⊗ₜ v) γ = 0 ∨
        o z ≠ a := by
      refine or_iff_not_imp_right.2 fun e => ?_
      rw [tensorEquiv_tmul_apply, Finsupp.single_eq_of_ne fun e' => h ?_, zero_tmul, map_zero,
        smul_zero]
      rw [e', Function.update_self, Function.update_idem, ← not_not.1 e, Function.update_eq_self]
      exact ⟨rfl, rfl⟩
    rw [ite_eq_right_iff.2 fun e => by
      rw [Finsupp.single_eq_of_ne fun e' => h ⟨e, e'⟩, zero_tmul, map_zero, smul_zero]]
    split_ifs with e
    · rw [Finsupp.smul_apply, h₀.resolve_right (not_not.2 e), smul_zero, smul_zero]
    · exact (smul_zero _).symm

end DividedDiagram

end Supplements
