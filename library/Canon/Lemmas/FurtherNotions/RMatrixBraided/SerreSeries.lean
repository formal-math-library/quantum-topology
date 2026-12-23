/-
The braiding of the representations of the h-adic quantum group is the flip after a series in the
Serre generators.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.CoefficientIndependence
import Canon.Lemmas.FurtherTheory.FockRosly.UniversalBraiding
import Canon.Lemmas.FurtherNotions.RMatrixBraided.UniversalRMatrix
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Set.Finite.List

/-!
# The universal R-matrix as a series in the Serre generators

The universal R-matrix of `U_ħ(𝔤)`, for `𝔤` reductive, is `q ^ t` times an infinite sum of the
products `E_(i_1) ⋯ E_(i_n) ⊗ F_(j_1) ⋯ F_(j_n)`, in which the second list of indices is a
rearrangement of the first. The coefficients are the same for all representations. The braided
structure `FurtherNotions.rMatrixBraided` is the flip after this R-matrix, and no other braided
structure has this form.

The series are the elements of the `ħ`-adic completion of the algebra of the monoid of such pairs of
lists, which maps to `U_ħ(𝔤) ⊗̂ U_ħ(𝔤)`. On a representation of finite rank long products of the
`E_i` act by zero, so the series acts by a finite sum.

## Main results

* `FurtherNotions.eq_rMatrixBraided_iff_flip`: the braided structure is the one whose braidings are
  `v ⊗ w ↦ flip (R (v ⊗ w))` for a series `R` of this form.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep DefectTQFT.FockRosly FurtherTheory.FockRosly

noncomputable section

namespace FurtherNotions

attribute [local instance] AdicTwist.isAdicComplete_of_free

section Series

/-- A linear map on the completion of a monoid algebra is determined by its values on the monoid. -/
theorem monoidCompletion_ext {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℂ⟦X⟧ V]
    [IsHausdorff (Ideal.span {(X : ℂ⟦X⟧)}) V]
    {f g : Hadic.completion ℂ (MonoidAlgebra ℂ⟦X⟧ G) →ₗ[ℂ⟦X⟧] V}
    (h : ∀ x, f (Hadic.toCompletion ℂ _ (MonoidAlgebra.of ℂ⟦X⟧ G x)) =
      g (Hadic.toCompletion ℂ _ (MonoidAlgebra.of ℂ⟦X⟧ G x))) : f = g := by
  have e : f ∘ₗ (Hadic.toCompletion ℂ (MonoidAlgebra ℂ⟦X⟧ G)).toLinearMap =
      g ∘ₗ (Hadic.toCompletion ℂ (MonoidAlgebra ℂ⟦X⟧ G)).toLinearMap :=
    MonoidAlgebra.lhom_ext' fun x => LinearMap.ext_ring (h x)
  exact Hadic.completion_linearMap_ext ℂ (LinearMap.congr_fun e)

/-- The monoid of the pairs of words that are rearrangements of each other. -/
def permPairs (ι : Type*) : Submonoid (FreeMonoid ι × FreeMonoid ι) where
  carrier := {p | p.1.toList.Perm p.2.toList}
  one_mem' := .refl _
  mul_mem' h h' := h.append h'

variable {ι : Type*}

/-- The coefficient at a pair of words. -/
def wordCoeff (p : List ι × List ι) :
    Hadic.completion ℂ (MonoidAlgebra ℂ⟦X⟧ (permPairs ι)) →ₗ[ℂ⟦X⟧] ℂ⟦X⟧ :=
  Hadic.completionLinearLift ℂ (Finsupp.lapply p ∘ₗ Finsupp.lmapDomain ℂ⟦X⟧ ℂ⟦X⟧
    (fun x : permPairs ι => (x.1.1.toList, x.1.2.toList)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv ℂ⟦X⟧).toLinearMap)

variable [DecidableEq ι]

/-- The coefficients of a single pair of words. -/
theorem wordCoeff_of (p : List ι × List ι) (x : permPairs ι) :
    wordCoeff p (Hadic.toCompletion ℂ _ (MonoidAlgebra.of ℂ⟦X⟧ _ x)) =
      if (x.1.1.toList, x.1.2.toList) = p then 1 else 0 := by
  rw [wordCoeff, Hadic.completionLinearLift_toCompletion]
  refine (congrArg (fun f : List ι × List ι →₀ ℂ⟦X⟧ => f p) Finsupp.mapDomain_single).trans ?_
  exact Finsupp.single_apply

/-- Words that are no rearrangements of each other have the coefficient zero. -/
theorem perm_of_wordCoeff_ne_zero {p : List ι × List ι}
    {x : Hadic.completion ℂ (MonoidAlgebra ℂ⟦X⟧ (permPairs ι))} (h : wordCoeff p x ≠ 0) :
    p.1.Perm p.2 := by
  by_contra hp
  refine h (LinearMap.congr_fun (g := 0) (monoidCompletion_ext fun y => ?_) x)
  rw [wordCoeff_of, if_neg, LinearMap.zero_apply]
  rintro rfl
  exact hp y.2

variable (D : CartanDatum ι) (t : ℂ⟦X⟧)

/-- The tensor of a word in the `E i` and a word in the `F i`. -/
def wordTensor : permPairs ι →* Hadic.completedTensor ℂ (UhB ℂ D t) (UhB ℂ D t) where
  toFun p := Hadic.tmul ℂ (p.1.1.toList.map (UhB.E ℂ D t)).prod
    (p.1.2.toList.map (UhB.F ℂ D t)).prod
  map_one' := Hadic.tmul_one_one ℂ
  map_mul' p p' := by
    rw [Hadic.tmul_mul_tmul, ← List.prod_append, ← List.prod_append, ← List.map_append,
      ← List.map_append]
    rfl

/-- The sum of a series in the tensors of words. -/
def serreSeries : Hadic.completion ℂ (MonoidAlgebra ℂ⟦X⟧ (permPairs ι)) →ₐ[ℂ⟦X⟧]
    Hadic.completedTensor ℂ (UhB ℂ D t) (UhB ℂ D t) :=
  Hadic.completionLift ℂ (MonoidAlgebra.lift ℂ⟦X⟧ _ _ (wordTensor D t))

omit [DecidableEq ι] in
/-- The sum of a single pair of words. -/
theorem serreSeries_of (x : permPairs ι) :
    serreSeries D t (Hadic.toCompletion ℂ _ (MonoidAlgebra.of ℂ⟦X⟧ _ x)) = wordTensor D t x :=
  (Hadic.completionLift_toCompletion ℂ _ _).trans (MonoidAlgebra.lift_of _ _)

/-- The root part of Drinfeld's universal R-matrix is such a sum. -/
theorem exists_multiplicativeRMatrix_eq [Fintype ι] (hC : D.IsFiniteType)
    (ht : constantCoeff t ≠ 0) {w : List ι} (hw : D.IsReducedWord w) :
    ∃ x, UhB.multiplicativeRMatrix ℂ D t hC w =
      UhB.diagonalPart ℂ D t hC * serreSeries D t x := by
  suffices h : (List.ofFn fun r : Fin w.length =>
      Hadic.qExp ℂ (((UhB.q ℂ t ^ D.d (w.get r)) ^ (-2 : ℤ) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧)
        ((((UhB.q ℂ t ^ D.d (w.get r) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) -
            (((UhB.q ℂ t ^ D.d (w.get r))⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧)) •
          Hadic.tmul ℂ (UhB.posRootVector ℂ D t w r) (UhB.negRootVector ℂ D t w r))).prod ∈
        (serreSeries D t).range from h.imp fun x hx => congrArg (HMul.hMul _) hx.symm
  refine list_prod_mem fun y hy => ?_
  obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hy
  have hr := UhB.tmul_rootVector_mem_span ℂ D t hC ht hw r
  obtain ⟨z, hz⟩ : Hadic.tmul ℂ (UhB.posRootVector ℂ D t w r) (UhB.negRootVector ℂ D t w r) ∈
      (serreSeries D t).range := by
    refine (Submodule.span_le (p := Subalgebra.toSubmodule (serreSeries D t).range)).2 ?_ hr
    rintro _ ⟨v, u, -, h, rfl⟩
    exact ⟨_, serreSeries_of D t ⟨(FreeMonoid.ofList v, FreeMonoid.ofList u), h⟩⟩
  rw [← hz]
  refine ⟨_, (Hadic.map_qExp ℂ (serreSeries D t) _ (Hadic.isUnit_prod_sum_range_pow_of_forall
    (UhB.isUnit_sum_range_zpow_neg_two ℂ (UhB.isUnit_qFactorial_q_pow ℂ t (D.d (w.get r)))))
    (UhB.exists_q_pow_sub_inv_smul_eq ℂ t (D.d (w.get r)) z)).trans ?_⟩
  rw [map_smul]
  rfl

end Series

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- On a representation of finite rank long products of the `E i`, or of the `F i`, are zero. -/
theorem exists_prod_eq_zero (M : HadicWeightRep Λ B α) : ∃ n : ℕ, ∀ js : List ι, n ≤ js.length →
    (js.map M.E).prod = 0 ∧ (js.map M.F).prod = 0 := by
  obtain ⟨φ, hφ⟩ := exists_height (B := B) (α := α)
  obtain ⟨r, hr⟩ := ((finite_weights M).image fun l => ‖φ l‖).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt (r + r)
  have key (js : List ι) (hjs : n ≤ js.length) (T : Module.End ℂ⟦X⟧ M.M)
      (f : Module.Dual ℂ 𝔥 → Module.Dual ℂ 𝔥) (hf : ∀ l, ‖φ (f l) - φ l‖ = js.length)
      (hT : ∀ l, ∀ v ∈ weightSpace M.H l, T v ∈ weightSpace M.H (f l)) : T = 0 := by
    refine ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => by_contra fun h0 => ?_
    have h2 (h : weightSpace M.H (f l) = ⊥) : False :=
      h0 ((Submodule.mem_bot _).1 (h ▸ hT l v hv))
    have h1 (h : weightSpace M.H l = ⊥) : False := by
      have hv0 : v = 0 := (Submodule.mem_bot _).1 (h ▸ hv)
      exact h0 (by rw [hv0, map_zero, map_zero])
    have h3 := (hf l).symm.trans_le
      ((norm_sub_le _ _).trans (add_le_add (hr ⟨f l, h2, rfl⟩) (hr ⟨l, h1, rfl⟩)))
    exact absurd (Nat.cast_le.2 hjs) (not_le.2 (h3.trans_lt hn))
  refine ⟨n, fun js hjs => ⟨key js hjs _ (fun l => l + (js.map α).sum) (fun l => ?_) fun l v hv =>
    prod_E_mem_weightSpace js hv, key js hjs _ (fun l => l - (js.map α).sum) (fun l => ?_)
      fun l v hv => prod_F_mem_weightSpace M js hv⟩⟩
  · rw [map_add, add_sub_cancel_left, hφ, Complex.norm_natCast]
  · rw [map_sub, sub_sub_cancel_left, norm_neg, hφ, Complex.norm_natCast]

variable {D : CartanDatum ι} {τ : ℂ}

section Action

variable (hB : ∀ i j, B (α i) (α j) = τ * D.pairing i j) (M N : HadicWeightRep Λ B α)

/-- The tensor of two words acts by these words in the operators. -/
theorem tensorAction_wordTensor (x : permPairs ι) : tensorAction hB M N (wordTensor D (C τ) x) =
    TensorProduct.map (x.1.1.toList.map M.E).prod (x.1.2.toList.map N.F).prod := by
  refine (tensorAction_tmul hB M N _ _).trans ?_
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  simp only [Function.comp_def, quantumAction_E, quantumAction_F]

/-- A series acts by a finite sum. -/
theorem tensorAction_serreSeries [Fintype ι]
    (x : Hadic.completion ℂ (MonoidAlgebra ℂ⟦X⟧ (permPairs ι))) (z : M.M ⊗[ℂ⟦X⟧] N.M) :
    tensorAction hB M N (serreSeries D (C τ) x) z = ∑ᶠ p : List ι × List ι, wordCoeff p x •
      TensorProduct.map (p.1.map M.E).prod (p.2.map N.F).prod z := by
  obtain ⟨m, hm⟩ := exists_prod_eq_zero M
  obtain ⟨n, hn⟩ := exists_prod_eq_zero N
  let S := ((List.finite_length_lt ι m).prod (List.finite_length_lt ι n)).toFinset
  have hS (p : List ι × List ι) (hp : p ∉ S) :
      TensorProduct.map (p.1.map M.E).prod (p.2.map N.F).prod = 0 := by
    rcases lt_or_ge p.1.length m with h1 | h1
    · rcases lt_or_ge p.2.length n with h2 | h2
      · exact absurd (show p ∈ S from (Set.Finite.mem_toFinset _).2 ⟨h1, h2⟩) hp
      · rw [(hn _ h2).2, TensorProduct.map_zero_right]
    · rw [(hm _ h1).1, TensorProduct.map_zero_left]
  have e : (tensorAction hB M N).toLinearMap ∘ₗ (serreSeries D (C τ)).toLinearMap =
      ∑ p ∈ S, (wordCoeff p).smulRight
        (TensorProduct.map (p.1.map M.E).prod (p.2.map N.F).prod) := by
    refine monoidCompletion_ext fun y => ?_
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, wordCoeff_of, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq]
    refine ((congrArg (tensorAction hB M N) (serreSeries_of D (C τ) y)).trans
      (tensorAction_wordTensor hB M N y)).trans ?_
    split_ifs with h
    · rfl
    · exact hS _ h
  rw [finsum_eq_sum_of_support_subset (s := S)]
  · refine (LinearMap.congr_fun (LinearMap.congr_fun e x) z).trans ?_
    simp
  · refine fun p hp => by_contra fun h => hp ?_
    change wordCoeff p x • TensorProduct.map (p.1.map M.E).prod (p.2.map N.F).prod z = 0
    rw [hS p h, LinearMap.zero_apply, smul_zero]

end Action

/-- If the `E i` kill the first factor, only the coefficient at the empty words counts. -/
theorem finsum_word_apply {c : List ι × List ι → ℂ⟦X⟧} (hc : ∀ p, c p ≠ 0 → p.1.Perm p.2)
    {M N : HadicWeightRep Λ B α} {v : M.M} (hv : ∀ i, M.E i v = 0) (w : N.M) :
    ∑ᶠ p, c p • TensorProduct.map (p.1.map M.E).prod (p.2.map N.F).prod (v ⊗ₜ[ℂ⟦X⟧] w) =
      c ([], []) • (v ⊗ₜ[ℂ⟦X⟧] w) := by
  refine (finsum_eq_single _ ([], []) fun p hp => ?_).trans rfl
  by_cases h0 : c p = 0
  · rw [h0, zero_smul]
  obtain ⟨l, i, hl⟩ := (List.eq_nil_or_concat p.1).resolve_left fun h =>
    hp (Prod.ext h (List.nil_perm.1 (h ▸ hc p h0)))
  rw [hl, TensorProduct.map_tmul, List.concat_eq_append, List.map_append, List.prod_append,
    List.map_singleton, List.prod_singleton, Module.End.mul_apply, hv, map_zero, zero_tmul,
    smul_zero]

/-- **The braiding is the flip after the universal R-matrix** of `U_ħ(𝔤)`, for `𝔤` reductive with
the Cartan datum `D`. The R-matrix is `q ^ t ∑ c_p E_(i_1) ⋯ E_(i_n) ⊗ F_(j_1) ⋯ F_(j_n)`, a sum
over the pairs `p` of lists `i` and `j` that are rearrangements of each other, with the first term
`1`. The Cartan part `q ^ t` is `q ^ (l, m)` on vectors of weights `l` and `m`. The coefficients are
the same for all representations. No other braided structure has such an R-matrix. -/
theorem eq_rMatrixBraided_iff_flip [Fintype ι] (hC : D.IsFiniteType)
    (hB : ∀ i j, B (α i) (α j) = τ * (D.d i * D.cartan i j))
    (b : BraidedCategory (HadicWeightRep Λ B α)) :
    b = rMatrixBraided Λ B α ↔ ∃ c : List ι × List ι → ℂ⟦X⟧,
      c ([], []) = 1 ∧ (∀ p, c p ≠ 0 → p.1.Perm p.2) ∧ ∀ M N : HadicWeightRep Λ B α,
        ∃ Q : Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M),
          (∀ l m v w, (∀ x, M.H x v = C (l x) • v) → (∀ x, N.H x w = C (m x) • w) →
            Q (v ⊗ₜ w) = rescale (B l m) (exp ℂ) • (v ⊗ₜ w)) ∧
          ∀ z, (b.braiding M N).hom.hom z = TensorProduct.comm ℂ⟦X⟧ M.M N.M
            (Q (∑ᶠ p, c p • TensorProduct.map (p.1.map M.E).prod (p.2.map N.F).prod z)) := by
  have hp (l m : Module.Dual ℂ 𝔥) :
      (hadicPow (pairing B l m) : ℂ⟦X⟧) = rescale (B l m) (exp ℂ) := by
    have hs : B m l = B l m := (IsCartanForm.isSymm (B := B) (α := α)).eq _ _
    rw [pairing, hs, add_self_div_two]
    rfl
  constructor
  · rintro rfl
    obtain ⟨τ', h0, hB'⟩ : ∃ τ' : ℂ, τ' ≠ 0 ∧ ∀ i j, B (α i) (α j) = τ' * D.pairing i j := by
      rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
      · exact ⟨1, one_ne_zero, isEmptyElim⟩
      · exact ⟨τ, fun h => IsCartanForm.root_self_ne_zero (B := B) (α := α) i
          (by rw [hB, h, zero_mul]), fun i j => by rw [hB, CartanDatum.pairing]; push_cast; rfl⟩
    obtain ⟨w, hw⟩ := CartanDatum.IsFiniteType.exists_isLongestWord D hC
    obtain ⟨x, hx⟩ := exists_multiplicativeRMatrix_eq D (C τ') hC (by rwa [constantCoeff_C]) hw.1
    have hΘ := isDrinfeldRMatrix_multiplicativeRMatrix hC h0 hw
    rw [hx] at hΘ
    refine ⟨fun p => wordCoeff p x, ?_, fun _ => perm_of_wordCoeff_ne_zero, fun M N =>
      ⟨(TensorProduct.comm ℂ⟦X⟧ M.M N.M).symm.toLinearMap ∘ₗ cartanSwap M N,
        fun l m v w hv hw => ?_, fun z => ?_⟩⟩
    · let I : HadicWeightRep Λ B α := 𝟙_ _
      let e : I.M := (1 : ℂ⟦X⟧)
      have h1 : wordCoeff ([], []) x • (1 : ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (1 : ℂ⟦X⟧) = 1 ⊗ₜ[ℂ⟦X⟧] 1 :=
        (finsum_word_apply (v := e) (fun _ => perm_of_wordCoeff_ne_zero) (fun _ => rfl)
          e).symm.trans ((tensorAction_serreSeries hB' I I x _).symm.trans
            (rootPart_apply hB' hΘ (fun _ => rfl) e))
      simpa using congrArg (TensorProduct.lid ℂ⟦X⟧ ℂ⟦X⟧) h1
    · rw [LinearMap.comp_apply, cartanSwap_tmul (mem_weightSpace.2 hv) (mem_weightSpace.2 hw), hp,
        map_smul]
      rfl
    · exact (braiding_eq_cartanSwap hB' hΘ z).trans
        ((congrArg (cartanSwap M N) (tensorAction_serreSeries hB' M N x z)).trans
          ((TensorProduct.comm ℂ⟦X⟧ M.M N.M).apply_symm_apply _).symm)
  · rintro ⟨c, h1, hc, h⟩
    refine (existsUnique_braidedCategory Λ B α).unique (fun M N => ?_)
      (isRMatrixBraiding_braiding Λ B α)
    obtain ⟨Q, hQ, hb⟩ := h M N
    have e : (b.braiding M N).hom = ((rMatrixBraided Λ B α).braiding M N).hom := by
      refine hom_ext_of_singular fun l m v w hv hE hw => (hb _).trans ?_
      rw [finsum_word_apply hc hE, h1, one_smul,
        hQ l m v w (mem_weightSpace.1 hv) (mem_weightSpace.1 hw), map_smul, ← hp]
      exact ((isRMatrixBraiding_braiding Λ B α M N).1 l m v w hv hE hw).symm
    exact e ▸ isRMatrixBraiding_braiding Λ B α M N

end FurtherNotions

end
