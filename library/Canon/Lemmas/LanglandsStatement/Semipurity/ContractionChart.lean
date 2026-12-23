/-
Charts of contracting group actions on affine spaces.
-/
import Canon.Lemmas.Hopf.HopfModule
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Charts of contracting group actions on affine spaces

A map of polynomial rings with positive weights that is homogeneous and bijective on linear parts
is bijective. So, when a group `U` with coordinates of positive weights acts homogeneously on an
affine space `W` with positive weights and some of the coordinates of `W` restrict to a basis of
forms on the tangent of the orbit at the origin, the action is an isomorphism `U × S → W` for the
subspace `S` where these coordinates vanish. It commutes with `U`, so an equivariant module on
`W` is the functions of `U` tensor its invariants.

## Main results

* `MvPolynomial.bijective_of_bijective_linearPart`: triangularity by weights.
* `Semipurity.exists_complement_coordinates`: the coordinates of a slice exist.
* `Semipurity.bijective_sliceMap`, `Semipurity.sliceMap_equivariant`: the product chart.
* `Semipurity.bijective_invariants`: equivariant modules on the product.
-/

noncomputable section

open MvPolynomial

universe u

namespace MvPolynomial

variable {k : Type u} [Field k] {σ τ : Type*}

/-- The coefficient of a variable in a product. -/
theorem coeff_single_one_mul (j : σ) (p q : MvPolynomial σ k) :
    coeff (Finsupp.single j 1) (p * q) =
      constantCoeff p * coeff (Finsupp.single j 1) q +
        coeff (Finsupp.single j 1) p * constantCoeff q := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map,
    show Finset.antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), (1, 0)} by decide,
    Finset.sum_pair (by decide)]
  simp [constantCoeff_eq]

/-- The linear part of a substitution without constant terms is the composite of the linear
parts. -/
theorem coeff_single_one_aeval [Fintype σ] (g : σ → MvPolynomial τ k)
    (hg : ∀ i, constantCoeff (g i) = 0) (p : MvPolynomial σ k) (j : τ) :
    coeff (Finsupp.single j 1) (aeval g p) =
      ∑ i, coeff (Finsupp.single i 1) p * coeff (Finsupp.single j 1) (g i) := by
  classical
  have h0 : ∀ q, constantCoeff (aeval g q) = constantCoeff q := fun q => by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a i _ => simp [hg i]
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_eq, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm]
    simp [coeff_C, (Finsupp.single_ne_zero.2 (one_ne_zero (α := ℕ))).symm]
  | add a b ha hb => simp only [map_add, coeff_add, ha, hb, add_mul, Finset.sum_add_distrib]
  | mul_X a i _ =>
    rw [map_mul, aeval_X, coeff_single_one_mul, hg, mul_zero, add_zero, h0,
      Finset.sum_eq_single i]
    · rw [coeff_single_one_mul, constantCoeff_X, mul_zero, add_zero, coeff_X, if_pos rfl, mul_one]
    · intro l _ hl
      rw [coeff_single_one_mul, constantCoeff_X, mul_zero, add_zero, coeff_X,
        if_neg fun h => hl (Finsupp.single_left_injective one_ne_zero h).symm, mul_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ i) h

/-- A substitution of homogeneous polynomials of the weights keeps weighted homogeneity. -/
theorem IsWeightedHomogeneous.aeval {wσ : σ → ℕ} {wτ : τ → ℕ} {g : σ → MvPolynomial τ k}
    (hg : ∀ i, IsWeightedHomogeneous wτ (g i) (wσ i)) {p : MvPolynomial σ k} {d : ℕ}
    (hp : IsWeightedHomogeneous wσ p d) : IsWeightedHomogeneous wτ (MvPolynomial.aeval g p) d := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simpa using isWeightedHomogeneous_zero k wτ d
  | add p q _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial e r he =>
    rw [aeval_monomial, algebraMap_eq, ← he, Finsupp.weight_apply]
    exact (IsWeightedHomogeneous.prod _ _ (fun i => e i • wσ i) fun i _ => (hg i).pow _).C_mul r

/-- Outside a variable, a monomial of weight `d` has only variables of weight below `d`. -/
theorem weight_lt_of_ne_single {w : τ → ℕ} (hw : ∀ j, 0 < w j) {m : τ →₀ ℕ} {d : ℕ}
    (hm : Finsupp.weight w m = d) {j : τ} (hj : j ∈ m.support) (hne : m ≠ Finsupp.single j 1) :
    w j < d := by
  classical
  have h1 : 1 ≤ m j := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hj)
  obtain ⟨r, rfl⟩ : ∃ r, m = Finsupp.single j 1 + r :=
    ⟨m - Finsupp.single j 1, (add_tsub_cancel_of_le (Finsupp.single_le_iff.2 h1)).symm⟩
  have hr : r ≠ 0 := fun h => hne (by rw [h, add_zero])
  obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hr
  have hle : w l ≤ Finsupp.weight w r :=
    Finsupp.le_weight_of_ne_zero' (w := w) (Finsupp.mem_support_iff.1 hl)
  rw [map_add, Finsupp.weight_apply, Finsupp.sum_single_index (by simp), one_smul] at hm
  have := hw l
  omega

/-- A homogeneous map of polynomial rings with positive weights that is bijective on linear
parts is bijective. -/
theorem bijective_of_bijective_linearPart [Fintype σ] [Fintype τ] {wσ : σ → ℕ} {wτ : τ → ℕ}
    (hτ : ∀ j, 0 < wτ j) (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (hφ : ∀ i, IsWeightedHomogeneous wτ (φ (X i)) (wσ i))
    (hlin : Function.Bijective (Fintype.linearCombination k
      fun i j => coeff (Finsupp.single j 1) (φ (X i)))) :
    Function.Bijective φ := by
  classical
  have key : ∀ d j, wτ j = d → X j ∈ φ.range := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro j hjd
    obtain ⟨c, hc⟩ := hlin.2 (Pi.single j 1)
    let q := ∑ i with wσ i = d, C (c i) * X i
    have hq : IsWeightedHomogeneous wτ (φ q - X j) d := by
      refine IsWeightedHomogeneous.sub ?_ (hjd ▸ isWeightedHomogeneous_X k wτ j)
      simp only [q, map_sum, map_mul, MvPolynomial.algHom_C, algebraMap_eq]
      exact IsWeightedHomogeneous.sum _ _ _ fun i hi =>
        ((Finset.mem_filter.1 hi).2 ▸ hφ i).C_mul (c i)
    have hlinq : ∀ l, coeff (Finsupp.single l 1) (φ q - X j) = 0 := fun l => by
      by_cases hl : wτ l = d
      · rw [coeff_sub, coeff_X, sub_eq_zero]
        simp only [q, map_sum, map_mul, MvPolynomial.algHom_C, algebraMap_eq, coeff_sum,
          coeff_C_mul]
        have h := congrFun hc l
        rw [Fintype.linearCombination_apply, Finset.sum_apply] at h
        simp only [Pi.smul_apply, smul_eq_mul] at h
        rw [Finset.sum_filter_of_ne fun i _ hne => ?_, h, Pi.single_apply]
        · exact if_congr ⟨fun h => by rw [h],
            fun h => (Finsupp.single_left_injective one_ne_zero h).symm⟩ rfl rfl
        · by_contra hi
          exact hne (by
            rw [(hφ i).coeff_eq_zero _ (by
              rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), one_smul, hl]
              exact Ne.symm hi), mul_zero])
      · refine hq.coeff_eq_zero _ ?_
        rwa [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), one_smul]
    have hmem : φ q - X j ∈ φ.range := by
      rw [as_sum (φ q - X j)]
      refine sum_mem fun m hm => ?_
      have hwm := hq (mem_support_iff.1 hm)
      rw [monomial_eq, ← algebraMap_eq]
      refine mul_mem (φ.range.algebraMap_mem _) (prod_mem fun l hl => pow_mem ?_ _)
      refine ih _ (weight_lt_of_ne_single hτ hwm hl ?_) l rfl
      rintro rfl
      exact mem_support_iff.1 hm (hlinq l)
    simpa using sub_mem (show φ q ∈ φ.range from ⟨q, rfl⟩) hmem
  have hsurj : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_range_X, Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact key _ j rfl
  obtain ⟨eq⟩ : Nonempty (σ ≃ τ) := Fintype.card_eq.1 <| by
    have := LinearEquiv.finrank_eq (LinearEquiv.ofBijective _ hlin)
    simpa using this
  let ψ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k := (rename eq.symm).comp φ
  have hs : Function.Surjective ψ := (renameEquiv k eq.symm).surjective.comp hsurj
  let I : ℕ →o Ideal (MvPolynomial σ k) :=
    ⟨fun m => RingHom.ker (ψ ^ m).toRingHom, monotone_nat_of_le_succ fun m x hx => by
      rw [RingHom.mem_ker] at hx ⊢
      change (ψ ^ (m + 1)) x = 0
      rw [pow_succ']
      exact (congrArg ψ hx).trans (map_zero ψ)⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.2
    (inferInstanceAs (IsNoetherian (MvPolynomial σ k) (MvPolynomial σ k))) I
  have hψ : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 fun x hx => by
    have hsN : Function.Surjective ⇑(ψ ^ N) := by
      rw [AlgHom.coe_pow]
      exact hs.iterate N
    obtain ⟨y, rfl⟩ := hsN x
    have hy : y ∈ I (N + 1) := by
      change (ψ ^ (N + 1)) y = 0
      rw [pow_succ']
      exact hx
    rw [← hN (N + 1) N.le_succ] at hy
    exact hy
  exact ⟨Function.Injective.of_comp (f := rename eq.symm) hψ, hsurj⟩

end MvPolynomial

open scoped TensorProduct

namespace Semipurity

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {α β : Type}
  [Fintype α] [Fintype β] (e : MvPolynomial α k ≃ₐ[k] H)

/-- Functions on the product of a group with coordinates and an affine space, as polynomials. -/
def productEquiv (β : Type) : H ⊗[k] MvPolynomial β k ≃ₐ[k] MvPolynomial (α ⊕ β) k :=
  (Algebra.TensorProduct.congr e.symm (AlgEquiv.refl (A₁ := MvPolynomial β k))).trans
    (tensorEquivSum k α β k)

/-- The restriction to the subspace where the coordinates outside `S` vanish. -/
def sliceRestriction (S : Set β) : MvPolynomial β k →ₐ[k] MvPolynomial S k :=
  killCompl (Subtype.val_injective (p := (· ∈ S)))

/-- The map of functions of the orbit map on the product with a slice. -/
def sliceMap (ρ : MvPolynomial β k →ₐ[k] H ⊗[k] MvPolynomial β k) (S : Set β) :
    MvPolynomial β k →ₐ[k] H ⊗[k] MvPolynomial S k :=
  (Algebra.TensorProduct.map (AlgHom.id k H) (sliceRestriction S)).comp ρ

open scoped Classical in
/-- The substitution restricting functions on the product to the product with a slice. -/
def sliceSubst (α : Type) {β : Type} (S : Set β) : α ⊕ β → MvPolynomial (α ⊕ S) k :=
  Sum.elim (fun i => X (Sum.inl i)) fun b => if h : b ∈ S then X (Sum.inr ⟨b, h⟩) else 0

/-- The substitution keeps the coordinates of the group. -/
theorem sliceSubst_inl {α β : Type} (S : Set β) (i : α) :
    sliceSubst (k := k) α S (Sum.inl i) = X (Sum.inl i) := rfl

/-- The substitution keeps the coordinates of the slice. -/
theorem sliceSubst_inr_of_mem {α β : Type} {S : Set β} {b : β} (h : b ∈ S) :
    sliceSubst (k := k) α S (Sum.inr b) = X (Sum.inr ⟨b, h⟩) := dif_pos h

/-- The substitution kills the other coordinates. -/
theorem sliceSubst_inr_of_notMem {α β : Type} {S : Set β} {b : β} (h : b ∉ S) :
    sliceSubst (k := k) α S (Sum.inr b) = 0 := dif_neg h

/-- The substitution keeps weights. -/
theorem isWeightedHomogeneous_sliceSubst {α β : Type} (S : Set β) (wα : α → ℕ) (wβ : β → ℕ)
    (i : α ⊕ β) : IsWeightedHomogeneous (Sum.elim wα fun s : S => wβ s)
      (sliceSubst (k := k) α S i) (Sum.elim wα wβ i) := by
  rcases i with i | i
  · rw [sliceSubst_inl]
    exact isWeightedHomogeneous_X k (Sum.elim wα fun s : S => wβ s) (Sum.inl i)
  · by_cases hi : i ∈ S
    · rw [sliceSubst_inr_of_mem hi]
      exact isWeightedHomogeneous_X k (Sum.elim wα fun s : S => wβ s) (Sum.inr ⟨i, hi⟩)
    · rw [sliceSubst_inr_of_notMem hi]
      exact isWeightedHomogeneous_zero k _ _

/-- The substitution has no constant terms. -/
theorem constantCoeff_sliceSubst {α β : Type} (S : Set β) (i : α ⊕ β) :
    constantCoeff (sliceSubst (k := k) α S i) = 0 := by
  rcases i with i | i
  · simp [sliceSubst_inl]
  · by_cases hi : i ∈ S
    · simp [sliceSubst_inr_of_mem hi]
    · simp [sliceSubst_inr_of_notMem hi]

omit [Fintype α] [Fintype β] in
/-- Vectors spanning forms have a subfamily that is a basis, by coordinates of a slice. -/
theorem exists_complement_coordinates (L : β → α → k)
    (hL : Submodule.span k (Set.range L) = ⊤) :
    ∃ S : Set β, LinearIndependent k (fun b : (Sᶜ : Set β) => L b) ∧
      Submodule.span k (Set.range fun b : (Sᶜ : Set β) => L b) = ⊤ := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' k L
  refine ⟨(Set.range a)ᶜ, ?_, ?_⟩
  · rw [compl_compl]
    exact (linearIndependent_equiv (Equiv.ofInjective a ha)).1 hli
  · rw [compl_compl, ← hL, ← hspan]
    congr 1
    ext x
    simp [eq_comm]

omit [Fintype α] [Fintype β] in
/-- The substitution of the slice restriction into functions on the product. -/
theorem productEquiv_map_sliceRestriction (S : Set β) :
    (productEquiv e S).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) (sliceRestriction S)) =
      (aeval (sliceSubst α S)).comp (productEquiv e β).toAlgHom := by
  refine Algebra.TensorProduct.ext ?_ (MvPolynomial.algHom_ext fun b => ?_)
  · refine AlgHom.ext fun h => ?_
    obtain ⟨q, rfl⟩ := e.surjective h
    induction q using MvPolynomial.induction_on with
    | C a => simp [productEquiv]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, map_mul, ha]
      simp [productEquiv, sliceSubst_inl]
  · by_cases hb : b ∈ S
    · have : sliceRestriction (k := k) S (X b) = X ⟨b, hb⟩ := by
        conv_lhs => rw [← rename_X (Subtype.val : S → β) ⟨b, hb⟩]
        exact killCompl_rename_app _ _
      simp [productEquiv, this, sliceSubst_inr_of_mem hb]
    · have : sliceRestriction (k := k) S (X b) = 0 := by
        simp [sliceRestriction, killCompl, hb]
      simp [productEquiv, this, sliceSubst_inr_of_notMem hb]

omit [Fintype α] [Fintype β] in
/-- Setting the coordinates of the group to zero is the counit. -/
theorem aeval_productEquiv_counit (he : ∀ i, Coalgebra.counit (R := k) (e (X i)) = 0)
    (x : H ⊗[k] MvPolynomial β k) :
    aeval (Sum.elim (fun _ => 0) X : α ⊕ β → MvPolynomial β k) (productEquiv e β x) =
      TensorProduct.lid k _ ((Coalgebra.counit (R := k)).rTensor _ x) := by
  have : (aeval (Sum.elim (fun _ => 0) X : α ⊕ β → MvPolynomial β k)).comp
      (productEquiv e β).toAlgHom =
      Algebra.TensorProduct.lift
        ((Algebra.ofId k (MvPolynomial β k)).comp (Bialgebra.counitAlgHom k H))
        (AlgHom.id k _) (fun _ _ => Commute.all _ _) := by
    refine Algebra.TensorProduct.ext ?_ (MvPolynomial.algHom_ext fun b => ?_)
    · refine AlgHom.ext fun h => ?_
      obtain ⟨q, rfl⟩ := e.surjective h
      induction q using MvPolynomial.induction_on with
      | C a => rw [← algebraMap_eq, AlgEquiv.commutes]; simp [productEquiv]
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | mul_X a i ha =>
        rw [map_mul, map_mul, map_mul, ha]
        simp [productEquiv, he]
    · simp [productEquiv]
  refine (AlgHom.congr_fun this x).trans ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul h r => simp [Algebra.smul_def]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

open scoped Classical in
/-- With homogeneous action of positive weights and coordinates outside `S` forming a chart of
the orbit at the origin, the product of the group and the slice is the whole space. -/
theorem bijective_sliceMap (he : ∀ i, Coalgebra.counit (R := k) (e (X i)) = 0)
    (ρ : MvPolynomial β k →ₐ[k] H ⊗[k] MvPolynomial β k)
    (hcounit : ∀ r, TensorProduct.lid k _ ((Coalgebra.counit (R := k)).rTensor _ (ρ r)) = r)
    {wα : α → ℕ} {wβ : β → ℕ} (hwα : ∀ i, 0 < wα i) (hwβ : ∀ b, 0 < wβ b)
    (hhom : ∀ b, IsWeightedHomogeneous (Sum.elim wα wβ) (productEquiv e β (ρ (X b))) (wβ b))
    (S : Set β)
    (hli : LinearIndependent k fun (b : (Sᶜ : Set β)) i =>
      coeff (Finsupp.single (Sum.inl i) 1) (productEquiv e β (ρ (X b.1))))
    (hspan : Submodule.span k (Set.range fun (b : (Sᶜ : Set β)) i =>
      coeff (Finsupp.single (Sum.inl i) 1) (productEquiv e β (ρ (X b.1)))) = ⊤) :
    Function.Bijective (sliceMap ρ S) := by
  set p : β → MvPolynomial (α ⊕ β) k := fun b => productEquiv e β (ρ (X b)) with hp
  let g : α ⊕ β → MvPolynomial (α ⊕ S) k := sliceSubst α S
  let g₀ : α ⊕ β → MvPolynomial β k := Sum.elim (fun _ => 0) X
  have hg : (productEquiv e S).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) (sliceRestriction S)) =
      (aeval g).comp (productEquiv e β).toAlgHom := productEquiv_map_sliceRestriction e S
  have hg₀ : ∀ x, aeval g₀ (productEquiv e β x) =
      TensorProduct.lid k _ ((Coalgebra.counit (R := k)).rTensor _ x) :=
    aeval_productEquiv_counit e he
  have hzero : ∀ b, constantCoeff (p b) = 0 := fun b =>
    (hhom b).coeff_eq_zero _ (by simpa using (hwβ b).ne)
  have hinr : ∀ b b', coeff (Finsupp.single (Sum.inr b') 1) (p b) = if b = b' then 1 else 0 :=
    fun b b' => by
    have h := congrArg (coeff (Finsupp.single b' 1)) ((hg₀ _).trans (hcounit (X b)))
    rw [coeff_single_one_aeval g₀ (fun i => by rcases i with i | i <;> simp [g₀]),
      coeff_X, Fintype.sum_sum_type] at h
    simpa [g₀, coeff_X, Finsupp.single_left_inj] using h
  let φ : MvPolynomial β k →ₐ[k] MvPolynomial (α ⊕ S) k :=
    (productEquiv e S).toAlgHom.comp (sliceMap ρ S)
  have hφX : ∀ b, φ (X b) = aeval g (p b) := fun b => AlgHom.congr_fun hg (ρ (X b))
  suffices hbij : Function.Bijective φ from
    (Function.Bijective.of_comp_iff' (productEquiv e S).bijective (sliceMap ρ S)).1 hbij
  refine bijective_of_bijective_linearPart (wσ := wβ)
    (wτ := Sum.elim wα fun s : S => wβ s) (fun j => by rcases j with j | j <;> simp [hwα, hwβ])
    φ (fun b => ?_) ?_
  · rw [hφX]
    exact (hhom b).aeval (isWeightedHomogeneous_sliceSubst S wα wβ)
  -- the linear part
  let L : (Sᶜ : Set β) → α → k := fun b i => coeff (Finsupp.single (Sum.inl i) 1) (p b)
  have hlin : ∀ b j, coeff (Finsupp.single j 1) (φ (X b)) = Sum.elim
      (fun i => coeff (Finsupp.single (Sum.inl i) 1) (p b))
      (fun s : S => if b = s then 1 else 0) j := fun b j => by
    rw [hφX, coeff_single_one_aeval g (constantCoeff_sliceSubst S), Fintype.sum_sum_type]
    rcases j with j | s
    · rw [Finset.sum_eq_zero (s := (Finset.univ : Finset β)) fun x _ => ?_, add_zero,
        Finset.sum_eq_single j]
      · simp [g, sliceSubst_inl]
      · intro l _ hl
        simp [g, sliceSubst_inl, coeff_X, Finsupp.single_left_inj, hl]
      · exact fun h => absurd (Finset.mem_univ j) h
      · by_cases hx : x ∈ S
        · simp [g, sliceSubst_inr_of_mem hx, coeff_X, Finsupp.single_left_inj]
        · simp [g, sliceSubst_inr_of_notMem hx]
    · rw [Finset.sum_eq_zero fun x _ => ?_, zero_add, Finset.sum_eq_single (s : β)]
      · simp [g, hinr, sliceSubst_inr_of_mem s.2]
      · intro l _ hl
        by_cases hm : l ∈ S
        · simp [g, sliceSubst_inr_of_mem hm, coeff_X, Finsupp.single_left_inj, Subtype.ext_iff, hl]
        · simp [g, sliceSubst_inr_of_notMem hm]
      · exact fun h => absurd (Finset.mem_univ _) h
      · simp [g, sliceSubst_inl, coeff_X, Finsupp.single_left_inj]
  have key : ∀ (c : β → k), Fintype.linearCombination k
      (fun b j => coeff (Finsupp.single j 1) (φ (X b))) c =
      Sum.elim (fun i => ∑ b, c b * coeff (Finsupp.single (Sum.inl i) 1) (p b))
        fun s : S => c s := fun c => funext fun j => by
    rw [Fintype.linearCombination_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hlin]
    rcases j with j | s
    · rfl
    · simp
  have hsplit : ∀ (c : β → k) i, ∑ b, c b * coeff (Finsupp.single (Sum.inl i) 1) (p b) =
      (∑ b : (Sᶜ : Set β), c b • L b) i +
        ∑ b : S, c b * coeff (Finsupp.single (Sum.inl i) 1) (p b) := fun c i => by
    rw [Finset.sum_apply, ← (Equiv.Set.sumCompl S).sum_comp, Fintype.sum_sum_type, add_comm]
    rfl
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    rw [key] at hc
    have hS : ∀ s : S, c s = 0 := fun s => congrFun hc (Sum.inr s)
    have hL : ∑ b : (Sᶜ : Set β), c b • L b = 0 := funext fun i => by
      have h := congrFun hc (Sum.inl i)
      simp only [Sum.elim_inl, hsplit, hS, zero_mul, Finset.sum_const_zero, add_zero] at h
      exact h
    funext b
    by_cases hb : b ∈ S
    · exact hS ⟨b, hb⟩
    · exact Fintype.linearIndependent_iff.1 hli (fun b => c b.1) hL ⟨b, hb⟩
  · intro y
    let t : α → k := fun i => y (Sum.inl i) -
      ∑ s : S, y (Sum.inr s) * coeff (Finsupp.single (Sum.inl i) 1) (p s)
    obtain ⟨c₀, hc₀⟩ := (Submodule.mem_span_range_iff_exists_fun k).1
      (hspan ▸ (Submodule.mem_top : t ∈ (⊤ : Submodule k (α → k))))
    let c : β → k := fun b => if h : b ∈ S then y (Sum.inr ⟨b, h⟩) else c₀ ⟨b, h⟩
    have hcS : ∀ s : S, c s = y (Sum.inr s) := fun s => dif_pos s.2
    have hcC : ∀ b : (Sᶜ : Set β), c b = c₀ b := fun b => dif_neg b.2
    refine ⟨c, funext fun j => ?_⟩
    rw [key]
    rcases j with i | s
    · rw [Sum.elim_inl, hsplit]
      simp only [hcS, hcC]
      rw [hc₀]
      exact sub_add_cancel _ _
    · exact hcS s

omit [Fintype α] [Fintype β] in
/-- The slice map commutes with the action of the group on the first factor. -/
theorem sliceMap_equivariant (ρ : MvPolynomial β k →ₐ[k] H ⊗[k] MvPolynomial β k)
    (hcoassoc : ∀ r, TensorProduct.assoc k H H _ (Coalgebra.comul.rTensor _ (ρ r)) =
      ρ.toLinearMap.lTensor H (ρ r)) (S : Set β) (r : MvPolynomial β k) :
    (sliceMap ρ S).toLinearMap.lTensor H (ρ r) =
      TensorProduct.assoc k H H _ (Coalgebra.comul.rTensor _ (sliceMap ρ S r)) := by
  have h₁ : ∀ x : (H ⊗[k] H) ⊗[k] MvPolynomial β k,
      (Algebra.TensorProduct.map (AlgHom.id k H) (sliceRestriction S)).toLinearMap.lTensor H
        (TensorProduct.assoc k H H _ x) =
      TensorProduct.assoc k H H _ ((sliceRestriction S).toLinearMap.lTensor (H ⊗[k] H) x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul hh r =>
      induction hh using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
  have h₂ : ∀ x : H ⊗[k] MvPolynomial β k,
      (Coalgebra.comul (R := k)).rTensor _ (Algebra.TensorProduct.map (AlgHom.id k H)
        (sliceRestriction S) x) =
      (sliceRestriction S).toLinearMap.lTensor (H ⊗[k] H) (Coalgebra.comul.rTensor _ x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [sliceMap, AlgHom.comp_toLinearMap, LinearMap.lTensor_comp, LinearMap.comp_apply, ← hcoassoc,
    h₁, ← h₂]
  rfl

/-- Functions on a product of a group with a space act on the functions of the group tensor a
module on the space, factor by factor. -/
def productAct (R M : Type u) [CommRing R] [Algebra k R] [AddCommGroup M] [Module k M]
    [Module R M] [IsScalarTower k R M] : H ⊗[k] R →ₐ[k] Module.End k (H ⊗[k] M) :=
  Algebra.TensorProduct.lift (Hopf.leftAct k H M)
    ((Module.End.lTensorAlgHom k M H).comp (Algebra.lsmul k k M)) fun x y =>
      LinearMap.ext fun u => by
        induction u using TensorProduct.induction_on with
        | zero => simp
        | tmul c m => rfl
        | add a b ha hb => simp only [map_add, ha, hb]

/-- The action factor by factor. -/
theorem productAct_tmul (R M : Type u) [CommRing R] [Algebra k R] [AddCommGroup M] [Module k M]
    [Module R M] [IsScalarTower k R M] (a c : H) (r : R) (m : M) :
    productAct R M (a ⊗ₜ[k] r) (c ⊗ₜ[k] m) = (a * c) ⊗ₜ[k] (r • m) := by
  exact congrArg (fun f : Module.End k (H ⊗[k] M) => f (c ⊗ₜ[k] m))
    (Algebra.TensorProduct.lift_tmul (S := k) (Hopf.leftAct k H M)
      ((Module.End.lTensorAlgHom k M H).comp (Algebra.lsmul k k M)) _ a r)

/-- An equivariant module on a product of a group with a slice is free over the group on its
invariants: functions of the group times invariants. -/
theorem bijective_invariants {R C : Type u} [CommRing R] [Algebra k R] [CommRing C] [Algebra k C]
    (φ : R ≃ₐ[k] H ⊗[k] C) (ρ : R →ₐ[k] H ⊗[k] R)
    (hφ : ∀ r, φ.toLinearMap.lTensor H (ρ r) =
      TensorProduct.assoc k H H C (Coalgebra.comul.rTensor C (φ r)))
    {M : Type u} [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
    (ρM : M →ₗ[k] H ⊗[k] M)
    (hcoassoc : ∀ m, TensorProduct.assoc k H H M (Coalgebra.comul.rTensor M (ρM m)) =
      ρM.lTensor H (ρM m))
    (hcounit : ∀ m, TensorProduct.lid k M ((Coalgebra.counit (R := k)).rTensor M (ρM m)) = m)
    (hcompat : ∀ (r : R) m, ρM (r • m) = productAct (H := H) R M (ρ r) (ρM m)) :
    Function.Bijective (Hopf.coinvLift
      ((Algebra.lsmul k k M).comp (φ.symm.toAlgHom.comp Algebra.TensorProduct.includeLeft)) ρM) ∧
    ∀ (c : C), ∀ m ∈ Hopf.coinvariants ρM,
      φ.symm (Algebra.TensorProduct.includeRight c) • m ∈ Hopf.coinvariants ρM := by
  let ι : H →ₐ[k] R := φ.symm.toAlgHom.comp Algebra.TensorProduct.includeLeft
  let ι' : C →ₐ[k] R := φ.symm.toAlgHom.comp Algebra.TensorProduct.includeRight
  have hinv : ∀ x y, φ.toLinearMap.lTensor H x = φ.toLinearMap.lTensor H y → x = y :=
    fun x y h => (TensorProduct.congr (LinearEquiv.refl k H) φ.toLinearEquiv).injective h
  have hι : ∀ h, ρ (ι h) = ι.toLinearMap.lTensor H (Coalgebra.comul h) := fun h => hinv _ _ <| by
    rw [hφ, show φ (ι h) = h ⊗ₜ 1 from φ.apply_symm_apply _, LinearMap.rTensor_tmul]
    induction Coalgebra.comul (R := k) h using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [ι]
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  have hι' : ∀ c, ρ (ι' c) = 1 ⊗ₜ ι' c := fun c => hinv _ _ <| by
    rw [hφ, show φ (ι' c) = 1 ⊗ₜ c from φ.apply_symm_apply _, LinearMap.rTensor_tmul,
      Bialgebra.comul_one]
    simp [ι', Algebra.TensorProduct.one_def]
  refine ⟨Hopf.coinvLift_bijective _ ρM hcoassoc hcounit fun h m => (hcompat (ι h) m).trans ?_,
    fun c m hm => ?_⟩
  · rw [hι]
    rw [Hopf.tensorAct, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
    induction Coalgebra.comul (R := k) h using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  · rw [Hopf.mem_coinvariants] at hm ⊢
    rw [show φ.symm (Algebra.TensorProduct.includeRight c) = ι' c from rfl, hcompat, hι', hm,
      productAct_tmul, one_mul]

end Semipurity
