import Canon.Lemmas.GroupTheory.JohnsonBracketKernel
import Canon.Lemmas.GroupTheory.LowerCentralGeneration
import Canon.Lemmas.HomologyCylinder.JohnsonTensor

/-!
# Johnson tensors lie in the kernel of the bracket

Let a basis of the fundamental group of the surface be symplectic for the intersection form, and
let two homomorphisms agree modulo the term `k ≥ 1` of the lower central series and on the product
of the commutators of the pairs of the basis. Then the tensor of their Johnson homomorphism lies
in `D_k(H)`. Conversely every element of `D_k(H)` is the tensor of values on the basis for which
that product is fixed modulo the term `k + 2`.

## Main results

* `Surface.OneBoundary.IsSymplecticBasis.bijective_flip`: a symplectic form is unimodular.
* `Surface.OneBoundary.IsJohnsonPairTensor.mem_bracketKernelB`: membership in the kernel.
* `Surface.OneBoundary.IsSymplecticBasis.exists_tensor_eq`: the converse at the level of groups.
-/

noncomputable section

open AlgebraicTopology
open scoped commutatorElement TensorProduct

namespace Subgroup

variable {G : Type*} [Group G]

/-- Changing both entries of a commutator by elements of the term `k + 1` does not change it
modulo the term `k + 2`. -/
theorem mk_commutator_eq_of_mk_eq {k : ℕ} {x x' y y' : G}
    (hx : (QuotientGroup.mk x : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) =
      QuotientGroup.mk x')
    (hy : (QuotientGroup.mk y : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) =
      QuotientGroup.mk y') :
    (QuotientGroup.mk ⁅x, y⁆ : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 2)) =
      QuotientGroup.mk ⁅x', y'⁆ := by
  let π := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (k + 2))
  have hz : ∀ {c : G}, c ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 1) →
      π c ∈ Subgroup.center _ := fun hc =>
    Group.lowerCentralPiece_le_center (k + 1) ⟨_, hc, rfl⟩
  change π ⁅x, y⁆ = π ⁅x', y'⁆
  have hx' : π x' = π x * π (x⁻¹ * x') := by rw [← map_mul, mul_inv_cancel_left]
  have hy' : π y' = π y * π (y⁻¹ * y') := by rw [← map_mul, mul_inv_cancel_left]
  rw [map_commutatorElement, map_commutatorElement, hx', hy',
    commutatorElement_mul_left_of_mem_center (hz (QuotientGroup.eq.1 hx)),
    commutatorElement_mul_right_of_mem_center (hz (QuotientGroup.eq.1 hy))]

/-- A homomorphism maps a product of commutators to the product of the commutators of the
images. -/
theorem map_list_prod_commutator {H : Type*} [Group H] (φ : G →* H) {ι : Type*} (l : List ι)
    (x y : ι → G) :
    φ (l.map fun i => ⁅x i, y i⁆).prod = (l.map fun i => ⁅φ (x i), φ (y i)⁆).prod := by
  rw [map_list_prod, List.map_map]
  simp only [Function.comp_def, map_commutatorElement]

/-- A product of commutators of entries congruent modulo the term `k + 1` is congruent modulo
the term `k + 2`. -/
theorem mk_prod_commutator_eq {k : ℕ} {ι : Type*} {x x' y y' : ι → G} (l : List ι)
    (hx : ∀ i, (QuotientGroup.mk (x i) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) =
      QuotientGroup.mk (x' i))
    (hy : ∀ i, (QuotientGroup.mk (y i) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1)) =
      QuotientGroup.mk (y' i)) :
    (QuotientGroup.mk (l.map fun i => ⁅x i, y i⁆).prod :
        G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 2)) =
      QuotientGroup.mk (l.map fun i => ⁅x' i, y' i⁆).prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, QuotientGroup.mk_mul, ih,
      mk_commutator_eq_of_mk_eq (hx i) (hy i)]

end Subgroup

namespace FreeLieAlgebra

variable {R : Type*} [CommRing R] {X : Type*} {n : ℕ}

/-- The contraction of an alternating sum of pure tensors at pairs of generators. -/
theorem contract_smul_sum_sub (χ : (X →₀ R) →ₗ[R] R) (c : R) (a b : Fin n → X)
    (y y' : Fin n → FreeLieAlgebra R X) :
    contract χ (c • ∑ i, (Finsupp.single (a i) (1 : R) ⊗ₜ[R] y i -
      Finsupp.single (b i) (1 : R) ⊗ₜ[R] y' i)) =
      c • ∑ i, (χ (Finsupp.single (a i) 1) • y i - χ (Finsupp.single (b i) 1) • y' i) := by
  simp [contract]

/-- Such a sum with entries in a submodule comes from that submodule. -/
theorem smul_sum_sub_mem_range (M : Submodule R (FreeLieAlgebra R X)) (c : R) (a b : Fin n → X)
    (y y' : Fin n → M) :
    c • ∑ i, (Finsupp.single (a i) (1 : R) ⊗ₜ[R] (y i : FreeLieAlgebra R X) -
      Finsupp.single (b i) (1 : R) ⊗ₜ[R] (y' i : FreeLieAlgebra R X)) ∈
        LinearMap.range (LinearMap.lTensor (X →₀ R) M.subtype) :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
    ⟨Finsupp.single (a i) (1 : R) ⊗ₜ y i - Finsupp.single (b i) (1 : R) ⊗ₜ y' i, by simp⟩)

/-- A scalar that is its own inverse acts twice as the identity. -/
theorem smul_smul_of_mul_self_eq_one {c : R} (hc : c * c = 1)
    (t : (X →₀ R) ⊗[R] FreeLieAlgebra R X) : c • c • t = t := by
  rw [smul_smul, hc, one_smul]

end FreeLieAlgebra

namespace Surface.OneBoundary

variable {g : ℕ} {S : OneBoundary g} {X : Type}

/-- The classes of a basis of the fundamental group, paired off by `e`, are a symplectic basis
for the form, up to the global sign `ε`. -/
structure IsSymplecticBasis (b : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint))
    (ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier)))
    (e : Fin g ⊕ Fin g ≃ X) (ε : ℤ) : Prop where
  /-- The sign is a unit. -/
  sign_mul_self : ε * ε = 1
  /-- The first members of the pairs are orthogonal. -/
  inl_inl : ∀ i j, ω (S.homologyClass (b (e (.inl i)))) (S.homologyClass (b (e (.inl j)))) = 0
  /-- The second members of the pairs are orthogonal. -/
  inr_inr : ∀ i j, ω (S.homologyClass (b (e (.inr i)))) (S.homologyClass (b (e (.inr j)))) = 0
  /-- A first against a second member. -/
  inl_inr : ∀ i j, ω (S.homologyClass (b (e (.inl i)))) (S.homologyClass (b (e (.inr j)))) =
    if i = j then ε else 0
  /-- A second against a first member. -/
  inr_inl : ∀ i j, ω (S.homologyClass (b (e (.inr i)))) (S.homologyClass (b (e (.inl j)))) =
    if i = j then -ε else 0

variable {b : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint)}
  {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
  {e : Fin g ⊕ Fin g ≃ X} {ε : ℤ} {k : ℕ}
  {Φ : Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k) ≃+
    FreeLieAlgebra.gradedPart ℤ X (k + 1)}

/-- An additive map on first homology is determined by its values on the basis classes. -/
theorem addMonoidHom_ext_homologyClass {M : Type*} [AddCommGroup M]
    (b : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint))
    {φ ψ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+ M}
    (h : ∀ x, φ (S.homologyClass (b x)) = ψ (S.homologyClass (b x))) : φ = ψ := by
  refine AddMonoidHom.ext fun c => ?_
  obtain ⟨v, rfl⟩ := (basisClass_bijective b).2 c
  have hv : φ.comp (S.basisClass b).toAddMonoidHom = ψ.comp (S.basisClass b).toAddMonoidHom := by
    refine Finsupp.addHom_ext' fun x => AddMonoidHom.ext_int ?_
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Finsupp.singleAddHom_apply,
      basisClass_single, h]
  exact DFunLike.congr_fun hv v

/-- A form that is symplectic on a basis is unimodular. -/
theorem IsSymplecticBasis.bijective_flip (hb : IsSymplecticBasis b ω e ε) :
    Function.Bijective ω.flip := by
  classical
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun χ => ?_⟩
  · obtain ⟨v, rfl⟩ := (basisClass_bijective b).2 c
    let _ : Fintype X := Fintype.ofEquiv _ e
    have hv : v = 0 := by
      have hval : ∀ y, ω (S.homologyClass (b y)) (S.basisClass b v) =
          ∑ x, v x * ω (S.homologyClass (b y)) (S.homologyClass (b x)) := by
        intro y
        have h : (ω (S.homologyClass (b y))).comp (S.basisClass b) =
            ∑ x, ω (S.homologyClass (b y)) (S.homologyClass (b x)) • Finsupp.lapply x := by
          refine Finsupp.lhom_ext' fun z => LinearMap.ext_ring ?_
          simp [basisClass_single, Finsupp.single_apply]
        have h2 := LinearMap.congr_fun h v
        simpa [LinearMap.sum_apply, mul_comm] using h2
      have hzero : ∀ y, ∑ x, v x * ω (S.homologyClass (b y)) (S.homologyClass (b x)) = 0 :=
        fun y => (hval y).symm.trans (LinearMap.congr_fun hc (S.homologyClass (b y)))
      have hε : ε ≠ 0 := fun h => by simpa [h] using hb.sign_mul_self
      ext x
      obtain ⟨i | i, rfl⟩ := e.surjective x
      · have h := hzero (e (.inr i))
        rw [← e.sum_comp, Fintype.sum_sum_type] at h
        simpa [hb.inr_inl, hb.inr_inr, hε] using h
      · have h := hzero (e (.inl i))
        rw [← e.sum_comp, Fintype.sum_sum_type] at h
        simpa [hb.inl_inr, hb.inl_inl, hε] using h
    rw [hv, map_zero]
  · refine ⟨∑ i, ((ε * χ (S.homologyClass (b (e (.inl i))))) •
      S.homologyClass (b (e (.inr i))) - (ε * χ (S.homologyClass (b (e (.inr i))))) •
      S.homologyClass (b (e (.inl i)))),
      LinearMap.toAddMonoidHom_injective (addMonoidHom_ext_homologyClass b fun x => ?_)⟩
    simp only [LinearMap.toAddMonoidHom_coe]
    rw [_root_.map_sum, LinearMap.sum_apply]
    obtain ⟨i | i, rfl⟩ := e.surjective x
    · rw [Finset.sum_eq_single i]
      · rw [map_sub, map_zsmul, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.smul_apply]
        simp only [LinearMap.BilinForm.flip_apply, hb.inl_inr, hb.inl_inl, if_true, smul_eq_mul]
        rw [mul_zero, sub_zero, mul_comm ε, mul_assoc, hb.sign_mul_self, mul_one]
      · intro j _ hj
        rw [map_sub, map_zsmul, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.smul_apply]
        simp [hb.inl_inr, hb.inl_inl, Ne.symm hj]
      · simp
    · rw [Finset.sum_eq_single i]
      · rw [map_sub, map_zsmul, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.smul_apply]
        simp only [LinearMap.BilinForm.flip_apply, hb.inr_inl, hb.inr_inr, if_true, smul_eq_mul]
        rw [mul_zero, zero_sub, mul_neg, neg_neg, mul_comm ε, mul_assoc, hb.sign_mul_self, mul_one]
      · intro j _ hj
        rw [map_sub, map_zsmul, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.smul_apply]
        simp [hb.inr_inl, hb.inr_inr, Ne.symm hj]
      · simp

/-- The tensor of the substitution by representatives of the values on a symplectic basis is,
up to the sign, the tensor of the homomorphism. -/
theorem IsSymplecticBasis.isJohnsonPairTensor_johnsonTensor (hb : IsSymplecticBasis b ω e ε)
    (hI : S.IsIntersectionForm ω) (hL : b.IsLieClassEquiv k Φ)
    (hΦ : ∀ z, Φ (Additive.ofMul (FreeGroupBasis.toPiece k z)) = (b.termLie k z).toAdd)
    (τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k))
    (z : X → (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k)
    (hz : ∀ x, τ (S.homologyClass (b x)) = Additive.ofMul (FreeGroupBasis.toPiece k (z x))) :
    S.IsJohnsonPairTensor b ω Φ τ (ε • FreeGroup.johnsonTensor (fun i => e (.inl i))
      (fun i => e (.inr i)) fun x => b.termRepr k (z x)) := by
  refine ⟨⟨hI, hL⟩, FreeLieAlgebra.smul_sum_sub_mem_range (FreeLieAlgebra.gradedPart ℤ X (k + 1)) ε
    (fun i => e (.inl i)) (fun i => e (.inr i)) (fun i => (b.termLie k (z (e (.inr i)))).toAdd)
    (fun i => (b.termLie k (z (e (.inl i)))).toAdd), fun h => ?_⟩
  let T := FreeGroup.johnsonTensor (fun i => e (.inl i)) (fun i => e (.inr i))
    fun x => b.termRepr k (z x)
  let L : X → FreeLieAlgebra ℤ X := fun x => ((b.termLie k (z x)).toAdd : FreeLieAlgebra ℤ X)
  have hcontract : ∀ χ : (X →₀ ℤ) →ₗ[ℤ] ℤ, FreeLieAlgebra.contract χ (ε • T) =
      ε • ∑ i, (χ (Finsupp.single (e (.inl i)) 1) • L (e (.inr i)) -
        χ (Finsupp.single (e (.inr i)) 1) • L (e (.inl i))) :=
    fun χ => FreeLieAlgebra.contract_smul_sum_sub χ ε _ _ _ _
  refine (hcontract _).trans ?_
  -- both sides are additive in `h`: compare them on the basis classes
  let lhs : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] FreeLieAlgebra ℤ X :=
    ε • ∑ i, ((LinearMap.toSpanSingleton ℤ _ (L (e (.inr i)))).comp
        (ω (S.homologyClass (b (e (.inl i))))) -
      (LinearMap.toSpanSingleton ℤ _ (L (e (.inl i)))).comp
        (ω (S.homologyClass (b (e (.inr i))))))
  let L' : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      FreeLieAlgebra.gradedPart ℤ X (k + 1) := Φ.toAddMonoidHom.comp τ
  let rhs : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+ FreeLieAlgebra ℤ X :=
    (FreeLieAlgebra.gradedPart ℤ X (k + 1)).subtype.toAddMonoidHom.comp L'
  have hlr : lhs.toAddMonoidHom = rhs := by
    refine addMonoidHom_ext_homologyClass b fun x => ?_
    change lhs (S.homologyClass (b x)) =
      (Φ (τ (S.homologyClass (b x))) : FreeLieAlgebra ℤ X)
    simp only [lhs, LinearMap.smul_apply, LinearMap.sum_apply, hz, hΦ]
    obtain ⟨j | j, rfl⟩ := e.surjective x
    · rw [Finset.sum_eq_single j]
      · simp [hb.inl_inl, hb.inr_inl, smul_smul, hb.sign_mul_self, L]
      · intro i _ hij
        simp [hb.inl_inl, hb.inr_inl, hij]
      · simp
    · rw [Finset.sum_eq_single j]
      · simp [hb.inr_inr, hb.inl_inr, smul_smul, hb.sign_mul_self, L]
      · intro i _ hij
        simp [hb.inr_inr, hb.inl_inr, hij]
      · simp
  refine Eq.trans ?_ (DFunLike.congr_fun hlr h)
  simp only [lhs, LinearMap.toAddMonoidHom_coe, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, LinearMap.BilinForm.flip_apply, basisClass_single]

/-- If two homomorphisms agree modulo the term `k ≥ 1` and on the product of the commutators of
a symplectic basis, the first injective modulo the term `k + 2`, then the tensor of their Johnson
homomorphism lies in the kernel of the bracket map. -/
theorem IsJohnsonPairTensor.mem_bracketKernelB (hb : IsSymplecticBasis b ω e ε) (hk : 1 ≤ k)
    (hΦ : ∀ z, Φ (Additive.ofMul (FreeGroupBasis.toPiece k z)) = (b.termLie k z).toAdd)
    {P : Type} [Group P] {f f' : FundamentalGroup S.carrier S.basepoint →* P}
    (hf : Function.Injective (QuotientGroup.map _ _ f
        (Group.lowerCentralSeries_le_comap _ (k + 2))))
    {τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)}
    (hτ : S.IsJohnsonPair f f' k τ)
    (hw : f' (List.ofFn fun i => ⁅b (e (.inl i)), b (e (.inr i))⁆).prod =
      f (List.ofFn fun i => ⁅b (e (.inl i)), b (e (.inr i))⁆).prod)
    {t : (X →₀ ℤ) ⊗[ℤ] FreeLieAlgebra ℤ X} (ht : S.IsJohnsonPairTensor b ω Φ τ t) :
    t ∈ FreeLieAlgebra.bracketKernelB ℤ X (k + 1) := by
  have hrep : ∀ x, ∃ z, τ (S.homologyClass (b x)) =
      Additive.ofMul (FreeGroupBasis.toPiece k z) := fun x => by
    obtain ⟨w, hw, hwx⟩ := (τ (S.homologyClass (b x))).toMul.2
    exact ⟨⟨w, hw⟩, Additive.toMul.injective (Subtype.ext hwx.symm)⟩
  choose z hz using hrep
  rw [ht.eq b hb.bijective_flip.2 (hb.isJohnsonPairTensor_johnsonTensor ht.1.1 ht.1.2 hΦ τ z hz)]
  refine Submodule.smul_mem _ _ (FreeGroup.johnsonTensor_mem_bracketKernelB _ _ hk _ ?_)
  -- the two products agree modulo the term `k + 2`
  rw [List.ofFn_eq_map] at hw
  have hcong : ∀ x, (QuotientGroup.mk (f' (b x)) :
      P ⧸ (⊤ : Subgroup P).lowerCentralSeries (k + 1)) = QuotientGroup.mk (f ((z x).1 * b x)) := by
    intro x
    have h := hτ (b x)
    rw [hz] at h
    exact h.symm
  have hP := Subgroup.mk_prod_commutator_eq (List.finRange g)
    (fun i => hcong (e (.inl i))) (fun i => hcong (e (.inr i)))
  rw [← Subgroup.map_list_prod_commutator f', hw, ← Subgroup.map_list_prod_commutator f] at hP
  have h2 := QuotientGroup.eq.1 (hf (a₁ := QuotientGroup.mk _) (a₂ := QuotientGroup.mk _) hP)
  have h3 := Subgroup.map_mem_lowerCentralSeries b.repr.toMonoidHom le_top h2
  rw [map_mul, map_inv, Subgroup.map_list_prod_commutator,
    Subgroup.map_list_prod_commutator] at h3
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  simp only [MulEquiv.coe_toMonoidHom, map_mul, FreeGroupBasis.repr_apply_coe] at h3
  exact h3

/-- Every element of the kernel of the bracket map is the tensor of values on a symplectic basis
for which the product of the commutators of the pairs is fixed modulo the term `k + 2`. -/
theorem IsSymplecticBasis.exists_tensor_eq (hb : IsSymplecticBasis b ω e ε)
    (hI : S.IsIntersectionForm ω) (hL : b.IsLieClassEquiv k Φ) (hk : 1 ≤ k)
    (hΦ : ∀ z, Φ (Additive.ofMul (FreeGroupBasis.toPiece k z)) = (b.termLie k z).toAdd)
    {t : (X →₀ ℤ) ⊗[ℤ] FreeLieAlgebra ℤ X}
    (ht : t ∈ FreeLieAlgebra.bracketKernelB ℤ X (k + 1)) :
    ∃ z : X → (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k,
      (List.ofFn fun i => ⁅b (e (.inl i)), b (e (.inr i))⁆).prod⁻¹ *
          (List.ofFn fun i => ⁅(z (e (.inl i))).1 * b (e (.inl i)),
            (z (e (.inr i))).1 * b (e (.inr i))⁆).prod ∈
        (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 2) ∧
      ∀ τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
          Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k),
        (∀ x, τ (S.homologyClass (b x)) = Additive.ofMul (FreeGroupBasis.toPiece k (z x))) →
        S.IsJohnsonPairTensor b ω Φ τ t := by
  obtain ⟨u, hu, hprod⟩ := FreeGroup.exists_johnsonTensor_eq e hk
    (Submodule.smul_mem _ ε ht)
  let z : X → (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k :=
    fun x => ⟨b.repr.symm (u x).1,
      Subgroup.map_mem_lowerCentralSeries b.repr.symm.toMonoidHom le_top (u x).2⟩
  have hzu : ∀ x, b.termRepr k (z x) = u x := fun x =>
    Subtype.ext (b.repr.apply_symm_apply _)
  refine ⟨z, ?_, fun τ hτ => ?_⟩
  · rw [List.ofFn_eq_map, List.ofFn_eq_map] at hprod
    have h3 := Subgroup.map_mem_lowerCentralSeries b.repr.symm.toMonoidHom le_top hprod
    rw [map_mul, map_inv, Subgroup.map_list_prod_commutator,
      Subgroup.map_list_prod_commutator] at h3
    rw [List.ofFn_eq_map, List.ofFn_eq_map]
    simp only [MulEquiv.coe_toMonoidHom, map_mul] at h3
    exact h3
  · have h := hb.isJohnsonPairTensor_johnsonTensor hI hL hΦ τ z hτ
    simp only [hzu, hu] at h
    exact FreeLieAlgebra.smul_smul_of_mul_self_eq_one hb.sign_mul_self t ▸ h

end Surface.OneBoundary

end
