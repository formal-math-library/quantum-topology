/-
The quasi-R-matrix by dual bases.
-/
import Canon.Lemmas.FurtherNotions.QuasiRMatrix.Pairing
import Canon.Lemmas.QuantumAffine.Borel.QuasiRMatrix
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# The quasi-R-matrix by dual bases

The pairing of the two Borel algebras is nondegenerate on `U^-_{-β} × U^+_β`, and the component of
degree `β` of the quasi-R-matrix is the sum of the tensors of dual bases of these two spaces, with
the factor in `U^+_β` first.

## Main statements

* `FurtherNotions.QuasiRMatrix.IsPairing.exists_dualBasis`: a basis of `U^-_{-β}` has a dual basis.
* `FurtherNotions.QuasiRMatrix.IsPairing.quasiRMatrix_apply`: `Θ_β = ∑ i, b' i ⊗ b i` for dual bases.
* `FurtherNotions.QuasiRMatrix.IsPairing.isQuasiRMatrix_iff`: this determines the quasi-R-matrix.
-/

open Module TensorProduct Finsupp
open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Loop FurtherTheory

namespace FurtherNotions.QuasiRMatrix

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {e₀ : borel C q} {f₀ : QuantumLoop C q}

/-- The multiset of the letters of a degree. -/
noncomputable def letters (β : Option I → ℕ) : Multiset (Option I) :=
  Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm β)

/-- The letters of a word of a degree. -/
theorem coe_eq_letters_iff {β : Option I → ℕ} {l : List (Option I)} :
    (l : Multiset (Option I)) = letters β ↔ ∀ o, l.count o = β o := by
  rw [Multiset.ext]
  refine forall_congr' fun o => ?_
  rw [letters, count_degree, Multiset.coe_count]
  exact Eq.congr (congrArg (fun b : BEq (Option I) => @List.count _ b o l)
    (lawful_beq_subsingleton _ _)) rfl

/-- The letters of a degree with a letter taken away. -/
theorem cons_letters_sub {β : Option I → ℕ} {o : Option I} (h : β o ≠ 0) :
    o ::ₘ letters (β - Pi.single o 1) = letters β := by
  refine Multiset.ext.2 fun p => ?_
  rw [Multiset.count_cons, letters, letters, count_degree, count_degree]
  rcases eq_or_ne p o with rfl | hp
  · rw [if_pos rfl, Pi.sub_apply, Pi.single_eq_same]
    omega
  · simp [hp]

/-- The combinations of the monomials of one degree are the values of the words of its weight. -/
theorem map_evalRev_wt {A : Type*} [Ring A] [Algebra ℂ A] (a : Option I → A) (β : Option I → ℕ) :
    (Words.wt ℂ (letters β)).map (Words.evalRev a) =
      Submodule.span ℂ {x | ∃ l : List (Option I), (∀ o, l.count o = β o) ∧
        x = (l.map a).prod} := by
  rw [Words.wt, Submodule.map_span, ← Set.image_comp]
  congr 1
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w.reverse, coe_eq_letters_iff.1 ?_, by simp⟩
    rwa [Multiset.coe_reverse]
  · rintro ⟨l, hl, rfl⟩
    refine ⟨l.reverse, ?_, by simp⟩
    rw [Set.mem_ofPred_eq, Multiset.coe_reverse]
    exact coe_eq_letters_iff.2 hl

variable (e₀) in
/-- The space `U^+_β`: combinations of the monomials of degree `β` in the `e_o`. -/
noncomputable def upperPart (β : Option I → ℕ) : Submodule ℂ (borel C q) :=
  Submodule.span ℂ {x | ∃ l : List (Option I), (∀ o, l.count o = β o) ∧
    x = (l.map (nodeE C q e₀)).prod}

/-- The space `U^-_{-β}`: combinations of the monomials of degree `β` in the `f_o`. -/
noncomputable def lowerPart (hp : IsNodeZeroPair C q e₀ f₀) (β : Option I → ℕ) :
    Submodule ℂ (oppositeBorel C q) :=
  Submodule.span ℂ {y | ∃ l : List (Option I), (∀ o, l.count o = β o) ∧
    y = (l.map (fLower hp)).prod}

/-- The elements of `U^+_β` are the values of the combinations of words of weight `β`. -/
theorem mem_upperPart {β : Option I → ℕ} {x : borel C q} : x ∈ upperPart e₀ β ↔
    ∃ u ∈ Words.wt ℂ (letters β), Words.evalRev (nodeE C q e₀) u = x := by
  rw [upperPart, ← map_evalRev_wt]
  rfl

/-- The elements of `U^-_{-β}` are the values of the combinations of words of weight `β`. -/
theorem mem_lowerPart {hp : IsNodeZeroPair C q e₀ f₀} {β : Option I → ℕ} {y : oppositeBorel C q} :
    y ∈ lowerPart hp β ↔ ∃ u ∈ Words.wt ℂ (letters β), Words.evalRev (fLower hp) u = y := by
  rw [lowerPart, ← map_evalRev_wt]
  rfl

/-- The space `U^+_β` is finite-dimensional. -/
instance (β : Option I → ℕ) : FiniteDimensional ℂ (upperPart e₀ β) := by
  have := Words.finiteDimensional_wt (k := ℂ) (letters β)
  rw [upperPart, ← map_evalRev_wt]
  infer_instance

/-- The space `U^-_{-β}` is finite-dimensional. -/
instance (hp : IsNodeZeroPair C q e₀ f₀) (β : Option I → ℕ) :
    FiniteDimensional ℂ (lowerPart hp β) := by
  have := Words.finiteDimensional_wt (k := ℂ) (letters β)
  rw [lowerPart, ← map_evalRev_wt]
  infer_instance

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
  {hp : IsNodeZeroPair C q e₀ f₀} {P : oppositeBorel C q →ₗ[ℂ] borel C q →ₗ[ℂ] ℂ}
  (hP : IsPairing hp P)
include hC hind hq hP

/-- The values of the pairing on the words of one weight. -/
theorem IsPairing.apply_of_mem_wt {ν : Multiset (Option I)} {u : List (Option I) →₀ ℂ}
    (hu : u ∈ Words.wt ℂ ν) (x : List (Option I) →₀ ℂ) :
    P (Words.evalRev (fLower hp) u) (Words.evalRev (nodeE C q e₀) x) =
      (-1) ^ ν.card * Words.form q (C.affineExtension hC hind) u x := by
  obtain ⟨P', hP', h⟩ := exists_isPairing hC hind hq hp
  obtain rfl := hP.eq hC hind hq hp hP'
  simpa [CartanDatum.form, Words.scale_of_mem_wt _ hu] using h u 0 x 0

/-- The pairing of the parts of one degree is nondegenerate on the left. -/
theorem IsPairing.eq_zero_of_lowerPart {β : Option I → ℕ} {y : oppositeBorel C q}
    (hy : y ∈ lowerPart hp β) (h : ∀ x ∈ upperPart e₀ β, P y x = 0) : y = 0 := by
  obtain ⟨u, hu, rfl⟩ := mem_lowerPart.1 hy
  have hrad : u ∈ Words.radical q (C.affineExtension hC hind) :=
    Words.mem_radical_of_forall_wt q _ hu fun x hx => by
      have h' := h _ (mem_upperPart.2 ⟨x, hx, rfl⟩)
      rwa [hP.apply_of_mem_wt hC hind hq hu, mul_eq_zero,
        or_iff_right (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))] at h'
  refine Subtype.ext ?_
  rw [← Subalgebra.coe_val, Words.map_evalRev]
  exact evalRev_nodeF_eq_zero hC hind hq hp hrad

/-- The pairing of the parts of one degree is nondegenerate on the right. -/
theorem IsPairing.eq_zero_of_upperPart {β : Option I → ℕ} {x : borel C q}
    (hx : x ∈ upperPart e₀ β) (h : ∀ y ∈ lowerPart hp β, P y x = 0) : x = 0 := by
  obtain ⟨u, hu, rfl⟩ := mem_upperPart.1 hx
  have hrad : u ∈ Words.radical q (C.affineExtension hC hind) :=
    Words.mem_radical_of_forall_wt q _ hu fun y hy => by
      have h' := h _ (mem_lowerPart.2 ⟨y, hy, rfl⟩)
      rwa [hP.apply_of_mem_wt hC hind hq hy, mul_eq_zero,
        or_iff_right (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)), Words.form_symm] at h'
  rw [Words.evalRev_eq_eval_rev]
  exact eval_nodeE_eq_zero hC hind hp hq (Words.rev_mem_radical q _ hrad)

/-- The skew derivations of `U^-` of a letter `e_o`: they are adjoint to the multiplications by
`e_o` and give the commutators with `e_o`. -/
theorem IsPairing.exists_derivations {β β' : Option I → ℕ} {o : Option I}
    (h : letters β = o ::ₘ letters β') {y : oppositeBorel C q} (hy : y ∈ lowerPart hp β) :
    ∃ yl ∈ lowerPart hp β', ∃ yr ∈ lowerPart hp β',
      (∀ x ∈ upperPart e₀ β', P y (x * nodeE C q e₀ o) = P yl x) ∧
      (∀ x ∈ upperPart e₀ β', P y (nodeE C q e₀ o * x) = P yr x) ∧
      (nodeE C q e₀ o : QuantumLoop C q) * y - y * nodeE C q e₀ o =
        (yl : QuantumLoop C q) * nodeK C q (-1) o - nodeK C q 1 o * (yr : QuantumLoop C q) := by
  obtain ⟨u, hu, rfl⟩ := mem_lowerPart.1 hy
  let D := C.affineExtension hC hind
  have hf (v : List (Option I) →₀ ℂ) : (Words.evalRev (fLower hp) v : QuantumLoop C q) =
      Words.evalRev (nodeF C q f₀) v := Words.map_evalRev (oppositeBorel C q).val _ v
  have hL := Words.derL_mem_wt q D (h ▸ hu)
  have hR := Words.derR_mem_wt q D (h ▸ hu)
  refine ⟨-Words.cst q D o • Words.evalRev (fLower hp) (Words.derL q D o u),
    Submodule.smul_mem _ _ (mem_lowerPart.2 ⟨_, hL, rfl⟩),
    -Words.cst q D o • Words.evalRev (fLower hp) (Words.derR q D o u),
    Submodule.smul_mem _ _ (mem_lowerPart.2 ⟨_, hR, rfl⟩), fun x hx => ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨v, -, rfl⟩ := mem_upperPart.1 hx
    rw [← Words.evalRev_consL, map_smul, LinearMap.smul_apply,
      hP.apply_of_mem_wt hC hind hq hu, hP.apply_of_mem_wt hC hind hq hL, Words.form_apply_consL,
      h, Multiset.card_cons, smul_eq_mul]
    ring
  · obtain ⟨v, -, rfl⟩ := mem_upperPart.1 hx
    rw [← Words.evalRev_snocR, map_smul, LinearMap.smul_apply,
      hP.apply_of_mem_wt hC hind hq hu, hP.apply_of_mem_wt hC hind hq hR, Words.form_apply_snocR,
      h, Multiset.card_cons, smul_eq_mul]
    ring
  · have hk (s : ℤˣ) : (nodeK C q s o : QuantumLoop C q) = kmono C q ((s : ℤ) • nodeRoot C o) :=
      congrArg Subtype.val (nodeK_eq_kBorel s o)
    have e := Words.e_mul_evalRev_f (isPreRep_nodes hC hind hq hp) o u
    rw [hk, hk, SetLike.val_smul, SetLike.val_smul, hf, hf, hf]
    refine e.trans ?_
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, smul_sub, neg_mul, mul_neg,
      smul_mul_assoc, mul_smul_comm, neg_sub_neg]
    rfl

/-- Every basis of `U^-_{-β}` has a dual basis of `U^+_β`. -/
theorem IsPairing.exists_dualBasis {ι : Type*} [Finite ι] [DecidableEq ι] {β : Option I → ℕ}
    (b : Basis ι ℂ (lowerPart hp β)) : ∃ b' : Basis ι ℂ (upperPart e₀ β),
      ∀ i j, P (b i) (b' j) = if i = j then 1 else 0 := by
  let p : lowerPart hp β →ₗ[ℂ] upperPart e₀ β →ₗ[ℂ] ℂ :=
    P.compl₁₂ (lowerPart hp β).subtype (upperPart e₀ β).subtype
  have : p.IsPerfPair := .of_injective
    ((injective_iff_map_eq_zero p).2 fun y h => Subtype.ext <|
      hP.eq_zero_of_lowerPart hC hind hq y.2 fun x hx => LinearMap.congr_fun h ⟨x, hx⟩)
    ((injective_iff_map_eq_zero p.flip).2 fun x h => Subtype.ext <|
      hP.eq_zero_of_upperPart hC hind hq x.2 fun y hy => LinearMap.congr_fun h ⟨y, hy⟩)
  refine ⟨b.dualBasis.map p.flip.toPerfPair.symm, fun i j => ?_⟩
  rw [Basis.map_apply]
  exact (p.apply_toPerfPair_flip _ _).trans (b.dualBasis_apply_self j i)

section dual

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Option I → ℕ}
  {b : Basis ι ℂ (lowerPart hp β)} {b' : ι → upperPart e₀ β}
  (hb : ∀ i j, P (b i) (b' j) = if i = j then 1 else 0)
include hb

omit hC hind hq hP in
/-- The coordinates of the elements of `U^-_{-β}`. -/
theorem sum_apply_smul_lower {y : oppositeBorel C q} (hy : y ∈ lowerPart hp β) :
    ∑ j, P y (b' j) • (b j : oppositeBorel C q) = y := by
  have h (j : ι) : (P.flip (b' j)) ∘ₗ (lowerPart hp β).subtype = b.coord j :=
    b.ext fun i => by simp [hb, Finsupp.single_apply]
  have h' (j : ι) : P y (b' j) = b.repr ⟨y, hy⟩ j := LinearMap.congr_fun (h j) ⟨y, hy⟩
  have e := congrArg Subtype.val (b.sum_repr ⟨y, hy⟩)
  simp only [h']
  rwa [AddSubmonoidClass.coe_finsetSum] at e

/-- The coordinates of the elements of `U^+_β`. -/
theorem IsPairing.sum_apply_smul_upper {x : borel C q} (hx : x ∈ upperPart e₀ β) :
    ∑ i, P (b i) x • (b' i : borel C q) = x := by
  refine sub_eq_zero.1 (hP.eq_zero_of_upperPart hC hind hq (β := β) (Submodule.sub_mem _
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b' i).2) hx) fun y hy => ?_)
  rw [map_sub, sub_eq_zero]
  conv_rhs => rw [← sum_apply_smul_lower hb hy]
  simp [mul_comm]

/-- The sum of the tensors of dual bases, moved by a map `T` of the first factor: it is the sum for
the dual bases of the other degree, moved by the adjoint `S` of `T`. -/
theorem IsPairing.sum_map_tmul {κ : Type*} [Fintype κ] [DecidableEq κ] {β' : Option I → ℕ}
    {c : Basis κ ℂ (lowerPart hp β')} {c' : κ → upperPart e₀ β'}
    (hc : ∀ i j, P (c i) (c' j) = if i = j then 1 else 0) {T : borel C q →ₗ[ℂ] borel C q}
    (hT : ∀ x ∈ upperPart e₀ β', T x ∈ upperPart e₀ β) {S : ι → oppositeBorel C q}
    (hS : ∀ i, S i ∈ lowerPart hp β') (h : ∀ i, ∀ x ∈ upperPart e₀ β', P (b i) (T x) = P (S i) x)
    (L : oppositeBorel C q →ₗ[ℂ] QuantumLoop C q) :
    ∑ j, T (c' j) ⊗ₜ L (c j) = ∑ i, (b' i : borel C q) ⊗ₜ[ℂ] L (S i) := by
  have h1 (j : κ) : T (c' j) = ∑ i, P (S i) (c' j) • (b' i : borel C q) := by
    rw [← hP.sum_apply_smul_upper hC hind hq hb (hT _ (c' j).2)]
    exact Finset.sum_congr rfl fun i _ => by rw [h i _ (c' j).2]
  have h2 (i : ι) : L (S i) = ∑ j, P (S i) (c' j) • L (c j) := by
    conv_lhs => rw [← sum_apply_smul_lower hc (hS i)]
    simp
  simp only [h1, h2, sum_tmul, tmul_sum, smul_tmul]
  exact Finset.sum_comm

end dual

/-- The dual bases of all degrees give a family that intertwines the coproducts of the `e_o`. -/
theorem IsPairing.isRaisingIntertwiner {ι : (Option I → ℕ) → Type*} [∀ β, Fintype (ι β)]
    [∀ β, DecidableEq (ι β)] (b : ∀ β, Basis (ι β) ℂ (lowerPart hp β))
    (b' : ∀ β, ι β → upperPart e₀ β)
    (hb : ∀ β i j, P (b β i) (b' β j) = if i = j then 1 else 0) :
    IsRaisingIntertwiner C q e₀ f₀ fun β =>
      ∑ i, (b' β i : borel C q) ⊗ₜ ((b β i : oppositeBorel C q) : QuantumLoop C q) := by
  refine ⟨hp, ?_, fun β => Submodule.sum_mem _ fun i _ => ?_, fun β o => ?_⟩
  · have h1 : ∀ y ∈ lowerPart hp 0, (y : QuantumLoop C q) = P y 1 • 1 := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := mem_lowerPart.1 hy
      have h0 : letters (0 : Option I → ℕ) = 0 := (coe_eq_letters_iff (l := []).2 fun o => rfl).symm
      rw [h0] at hu
      rw [Words.eq_single_nil_of_mem_wt_zero hu]
      have h := hP.k_k 0 0
      rw [kLower_zero, kBorel_zero] at h
      simp [h, CartanDatum.form]
    have hmem : (1 : borel C q) ∈ upperPart e₀ 0 := Submodule.subset_span ⟨[], fun o => rfl, rfl⟩
    have h := hP.sum_apply_smul_upper hC hind hq (hb 0) hmem
    rw [Algebra.TensorProduct.one_def]
    conv_rhs => rw [← h, sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1 _ (b 0 i).2, tmul_smul, smul_tmul']
  · have h (x : borel C q) (hx : x ∈ upperPart e₀ β) : ∀ y ∈ lowerPart hp β,
        x ⊗ₜ (y : QuantumLoop C q) ∈ degreePart C q e₀ f₀ β := by
      intro y hy
      induction hx using Submodule.span_induction with
      | zero => simp
      | add x x' _ _ h h' => rw [add_tmul]; exact add_mem h h'
      | smul a x _ h => rw [← smul_tmul']; exact Submodule.smul_mem _ _ h
      | mem x hx =>
        obtain ⟨l, hl, rfl⟩ := hx
        induction hy using Submodule.span_induction with
        | zero => simp
        | add y y' _ _ h h' =>
          rw [AddMemClass.coe_add, tmul_add]
          exact add_mem h h'
        | smul a y _ h =>
          rw [SetLike.val_smul, tmul_smul]
          exact Submodule.smul_mem _ _ h
        | mem y hy =>
          obtain ⟨l', hl', rfl⟩ := hy
          refine Submodule.subset_span ⟨l, l', hl, hl', ?_⟩
          rw [← Subalgebra.coe_val, map_list_prod, List.map_map]
          rfl
    exact h _ (b' β i).2 _ (b β i).2
  · rw [IntertwinesCoproduct]
    by_cases hβ : β o = 0
    · have ho : o ∉ letters β := by
        rw [← Multiset.count_eq_zero, letters, count_degree, hβ]
      have h (y) (hy : y ∈ lowerPart hp β) : (y : QuantumLoop C q) * nodeE C q e₀ o =
          nodeE C q e₀ o * (y : QuantumLoop C q) := by
        obtain ⟨u, hu, rfl⟩ := mem_lowerPart.1 hy
        have e := Words.e_mul_evalRev_f (isPreRep_nodes hC hind hq hp) o u
        rw [Words.derL_eq_zero_of_notMem _ _ hu ho, Words.derR_eq_zero_of_notMem _ _ hu ho] at e
        rw [map_zero, mul_zero, zero_mul, sub_zero, smul_zero, sub_eq_zero] at e
        rw [← Subalgebra.coe_val, Words.map_evalRev]
        exact e.symm
      rw [if_pos hβ, zero_mul, mul_zero, add_zero, add_zero, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul, h _ (b β i).2]
    · have hcons := (cons_letters_sub hβ).symm
      choose yl hyl yr hyr hl hr he using fun i =>
        hP.exists_derivations hC hind hq hcons (b β i).2
      have hmul (x : borel C q) (hx : x ∈ upperPart e₀ (β - Pi.single o 1)) :
          x * nodeE C q e₀ o ∈ upperPart e₀ β ∧ nodeE C q e₀ o * x ∈ upperPart e₀ β := by
        obtain ⟨v, hv, rfl⟩ := mem_upperPart.1 hx
        rw [← Words.evalRev_consL, ← Words.evalRev_snocR, mem_upperPart, mem_upperPart, hcons]
        exact ⟨⟨_, Words.consL_mem_wt hv o, rfl⟩, ⟨_, Words.snocR_mem_wt hv o, rfl⟩⟩
      have hL := hP.sum_map_tmul hC hind hq (hb β) (hb (β - Pi.single o 1))
        (T := LinearMap.mulRight ℂ (nodeE C q e₀ o)) (fun x hx => (hmul x hx).1) hyl hl
        (LinearMap.mulRight ℂ (nodeK C q (-1) o : QuantumLoop C q) ∘ₗ
          (oppositeBorel C q).val.toLinearMap)
      have hR := hP.sum_map_tmul hC hind hq (hb β) (hb (β - Pi.single o 1))
        (T := LinearMap.mulLeft ℂ (nodeE C q e₀ o)) (fun x hx => (hmul x hx).2) hyr hr
        (LinearMap.mulLeft ℂ (nodeK C q 1 o : QuantumLoop C q) ∘ₗ
          (oppositeBorel C q).val.toLinearMap)
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
        AlgHom.toLinearMap_apply, Subalgebra.coe_val] at hL hR
      simp only [if_neg hβ, Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, hL, hR, ← Finset.sum_add_distrib, ← tmul_add]
      refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
      linear_combination (norm := abel) -he i

/-- **The components of the quasi-R-matrix by dual bases**: for a basis `b` of `U^-_{-β}` and its
dual basis `b'` of `U^+_β`, `Θ_β = ∑ i, b' i ⊗ b i`. -/
theorem IsPairing.quasiRMatrix_apply {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}
    (hΘ : IsQuasiRMatrix C q Θ) {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Option I → ℕ}
    (b : Basis ι ℂ (lowerPart hp β)) (b' : Basis ι ℂ (upperPart e₀ β))
    (hb : ∀ i j, P (b i) (b' j) = if i = j then 1 else 0) :
    Θ β = ∑ i, (b' i : borel C q) ⊗ₜ ((b i : oppositeBorel C q) : QuantumLoop C q) := by
  choose c' hc using fun β => hP.exists_dualBasis hC hind hq (finBasis ℂ (lowerPart hp β))
  rw [(existsUnique_quasiRMatrix hC hind hq).unique hΘ ((hP.isRaisingIntertwiner hC hind hq _
    (fun β => c' β) hc).isQuasiRMatrix hC hind hq)]
  exact hP.sum_map_tmul hC hind hq hb (hc β) (T := .id) (fun _ => id) (fun i => (b i).2)
    (fun _ _ _ => rfl) (oppositeBorel C q).val.toLinearMap

/-- The quasi-R-matrix is the family of the sums of the tensors of dual bases. -/
theorem IsPairing.isQuasiRMatrix_iff {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q} :
    IsQuasiRMatrix C q Θ ↔ ∀ β n (b : Basis (Fin n) ℂ (lowerPart hp β))
      (b' : Basis (Fin n) ℂ (upperPart e₀ β)), (∀ i j, P (b i) (b' j) = if i = j then 1 else 0) →
        Θ β = ∑ i, (b' i : borel C q) ⊗ₜ ((b i : oppositeBorel C q) : QuantumLoop C q) := by
  refine ⟨fun h β n b b' hb => hP.quasiRMatrix_apply hC hind hq h b b' hb, fun h => ?_⟩
  choose c' hc using fun β => hP.exists_dualBasis hC hind hq (finBasis ℂ (lowerPart hp β))
  rw [funext fun β => h β _ _ _ (hc β)]
  exact (hP.isRaisingIntertwiner hC hind hq _ (fun β => c' β) hc).isQuasiRMatrix hC hind hq

end FurtherNotions.QuasiRMatrix
