/-
The Johnson homomorphism of a homology cylinder as the sum of the Massey products of its closure.
-/
import Canon.Bridge.Proofs.HomologyCylinder.ClosureDuality
import Canon.HomologyCylinder.NilpotentAut
import Canon.Lemmas.FurtherTheorems.JohnsonMassey.Coefficient
import Canon.Lemmas.FurtherTheorems.JohnsonMassey.CupCap

/-!
# The Johnson homomorphism as a sum of Massey products

For a homology cylinder in level `k ≥ 1` the products of `k + 1` classes of degree one on the
closure are single classes, and the tensor of the Johnson homomorphism has the values of the
products of dual classes on the fundamental class as coefficients, with the sign `(-1) ^ (k + 1)`.

## Main results

* `FurtherTheorems.JohnsonMassey.existsUnique_isMasseyProduct`: the products are defined without
  indeterminacy.
* `FurtherTheorems.JohnsonMassey.lTensor_toFreeAlgebra_johnsonTensor`: the formula.
-/

open CategoryTheory AlgebraicTopology TopManifold
open scoped TensorProduct

noncomputable section

namespace FurtherTheorems.JohnsonMassey

variable {g : ℕ} {S : Surface.OneBoundary g} {M : HomologyCylinder S} {k : ℕ}

/-- The intersection form is unimodular. -/
theorem bijective_flip_of_isIntersectionForm
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    (hω : S.IsIntersectionForm ω) : Function.Bijective ω.flip := by
  obtain ⟨ω', hω', hb⟩ := S.exists_isIntersectionForm_bijective
  rwa [← hω.eq hω']

/-- Classes with the same intersection numbers are equal. -/
theorem eq_of_forall_intersection_eq
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    (hω : S.IsIntersectionForm ω) {a a' : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)}
    (h : ∀ c, ω a c = ω a' c) : a = a' := by
  obtain ⟨b⟩ := S.nonempty_freeGroupBasis
  obtain ⟨v, rfl⟩ := (Surface.OneBoundary.basisClass_bijective b).2 a
  obtain ⟨v', rfl⟩ := (Surface.OneBoundary.basisClass_bijective b).2 a'
  congr 1
  ext x
  obtain ⟨c, hc⟩ := Surface.OneBoundary.exists_dual b (bijective_flip_of_isIntersectionForm hω).2 x
  exact (LinearMap.congr_fun hc v).symm.trans ((h c).trans (LinearMap.congr_fun hc v'))

/-- A Massey product on the closure gives an element of the transported set. -/
theorem exists_mem_masseySet {n : ℕ} {U : Fin n → singularCohomologyB ℤ M.Closure ℤ 1}
    {m : singularCohomologyB ℤ M.Closure ℤ 2} (hm : IsMasseyProduct U m)
    {w : (singularHomologyB ℤ (1 + 2)).obj (TopCat.of M.Closure)} (hw : M.IsClosureClass w) :
    ∃ a ∈ M.masseySet fun j =>
        (singularCohomologyB.kronecker ℤ M.Closure ℤ 1 (U j)).comp M.closurePlus,
      IsCapProduct m w (M.closurePlus a) := by
  obtain ⟨y, hy, -⟩ := hw.existsUnique_isCapProduct m
  obtain ⟨a, rfl⟩ := M.closurePlus_surjective y
  exact ⟨a, ⟨U, m, w, fun _ _ => rfl, hm, hw, hy⟩, hy⟩

/-- **The Massey products of a cylinder in level `k` are defined and have no indeterminacy.** -/
theorem existsUnique_isMasseyProduct (hk : 1 ≤ k) (hM : M.InJohnsonTerm (k + 1))
    (U : Fin (k + 1) → singularCohomologyB ℤ M.Closure ℤ 1) : ∃! m, IsMasseyProduct U m := by
  have h1 : M.InJohnsonTerm 2 := Group.map_lowerCentralQuotient_eq_of_le hk hM
  obtain ⟨b⟩ := S.nonempty_freeGroupBasis
  obtain ⟨a, U', m, w, hU', hm, hw, -⟩ := HomologyCylinder.masseySet_nonempty b.repr.symm
    (fun v => (HomologyCylinder.existsUnique_kronecker_closurePlus h1 v).exists)
    (fun w hw => ⟨hw.existsUnique_isCapProduct, hw.existsUnique_of_isCapProduct⟩) hk hM
    fun j => (singularCohomologyB.kronecker ℤ M.Closure ℤ 1 (U j)).comp M.closurePlus
  obtain rfl : U' = U := funext fun i =>
    (HomologyCylinder.existsUnique_kronecker_closurePlus h1 _).unique (hU' i) fun _ => rfl
  refine ⟨m, hm, fun m' hm' => ?_⟩
  obtain ⟨a, ha, hac⟩ := exists_mem_masseySet hm hw
  obtain ⟨a', ha', hac'⟩ := exists_mem_masseySet hm' hw
  obtain ⟨ω, hω, -⟩ := S.exists_isIntersectionForm_bijective
  obtain ⟨Φ, hΦ, -⟩ := b.exists_isLieClassEquiv k
  have hbij := fun k => M.bijective_piPlus_piMinus b.repr.symm S.subsingleton_homology_two k
  obtain ⟨τ, hτ⟩ := Surface.OneBoundary.exists_isJohnsonPair (hbij k).2.1 (hbij (k + 1)).2 hM.symm
  have haa : a = a' := eq_of_forall_intersection_eq hω fun c => by
    rw [intersection_eq_neg_corner M h1 hω hk hτ b hΦ ha c,
      intersection_eq_neg_corner M h1 hω hk hτ b hΦ ha' c]
  exact (hw.existsUnique_of_isCapProduct _).unique hac' (haa ▸ hac)

/-- The coordinates determine an element of `ℤ^X ⊗ P`. -/
theorem eq_of_forall_contract_eq {X : Type*} {P : Type*} [AddCommGroup P]
    {t t' : (X →₀ ℤ) ⊗[ℤ] P}
    (h : ∀ x, TensorProduct.lid ℤ P (LinearMap.rTensor P (Finsupp.lapply x) t) =
      TensorProduct.lid ℤ P (LinearMap.rTensor P (Finsupp.lapply x) t')) : t = t' := by
  classical
  apply (TensorProduct.finsuppScalarLeft ℤ P X).injective
  ext x
  rw [TensorProduct.finsuppScalarLeft_apply, TensorProduct.finsuppScalarLeft_apply]
  exact h x

/-- The contraction commutes with a map of the second factor. -/
theorem contract_lTensor {X : Type*} {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
    (χ : (X →₀ ℤ) →ₗ[ℤ] ℤ) (f : P →ₗ[ℤ] Q) (t : (X →₀ ℤ) ⊗[ℤ] P) :
    TensorProduct.lid ℤ Q (LinearMap.rTensor Q χ (LinearMap.lTensor (X →₀ ℤ) f t)) =
      f (TensorProduct.lid ℤ P (LinearMap.rTensor P χ t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a y => simp
  | add u v hu hv => simp only [map_add, hu, hv]

/-- **The products of dual classes on the fundamental class.**  The value of
`U_x ∪ ⟨U_{x_1}, …, U_{x_{k+1}}⟩` is minus the coefficient of `x_1 ⋯ x_{k+1}` in the Lie element of
`τ_k(d)`, for the class `d` with which the intersection number is the coordinate at `x`. -/
theorem kronecker_cupProduct_eq_neg_repr {X : Type} [DecidableEq X]
    (b : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint)) (h1 : M.InJohnsonTerm 2)
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    (hω : S.IsIntersectionForm ω) (hk : 1 ≤ k)
    {τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)}
    (hτ : S.IsJohnsonPair M.piMinus M.piPlus k τ)
    {Φ : Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k) ≃+
      FreeLieAlgebra.gradedPart ℤ X (k + 1)} (hΦ : b.IsLieClassEquiv k Φ)
    {U : X → singularCohomologyB ℤ M.Closure ℤ 1}
    (hU : ∀ x y, singularCohomologyB.kronecker ℤ M.Closure ℤ 1 (U x)
      (M.closurePlus (S.homologyClass (b y))) = if y = x then 1 else 0)
    {I : Fin (k + 1) → X} {m : singularCohomologyB ℤ M.Closure ℤ 2}
    (hm : IsMasseyProduct (fun j => U (I j)) m)
    {w : (singularHomologyB ℤ (1 + 2)).obj (TopCat.of M.Closure)} (hw : M.IsClosureClass w)
    {x : X} {d : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)}
    (hd : (ω.flip d).comp (S.basisClass b) = Finsupp.lapply x) :
    singularCohomologyB.kronecker ℤ M.Closure ℤ (1 + 2)
        (cupProductB (LinearMap.mul ℤ ℤ) (U x) m) w =
      -(FreeAlgebra.basisFreeMonoid ℤ X).repr (FreeLieAlgebra.toFreeAlgebra ℤ X (Φ (τ d)))
        (FreeMonoid.ofList (List.ofFn I)) := by
  obtain ⟨a, ha, hac⟩ := exists_mem_masseySet hm hw
  rw [kronecker_cupProduct_eq_of_isCapProduct (U x) hac,
    ← intersection_eq_neg_repr M h1 hω hk hτ b hΦ (u := fun x =>
      (singularCohomologyB.kronecker ℤ M.Closure ℤ 1 (U x)).comp M.closurePlus) hU I ha d]
  obtain ⟨v, rfl⟩ := (Surface.OneBoundary.basisClass_bijective b).2 a
  refine Eq.trans ?_ (LinearMap.congr_fun hd v).symm
  refine LinearMap.congr_fun (f := ((singularCohomologyB.kronecker ℤ M.Closure ℤ 1 (U x)).comp
    M.closurePlus).comp (S.basisClass b)) (g := Finsupp.lapply x) ?_ v
  refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
  have h := congrArg (fun c => singularCohomologyB.kronecker ℤ M.Closure ℤ 1 (U x)
    (M.closurePlus c)) (Surface.OneBoundary.basisClass_single b y)
  refine Eq.trans h ((hU x y).trans ?_)
  simp [Finsupp.single_apply]

/-- **The Johnson homomorphism of a cylinder is the sum of the Massey products of its closure.**
For the dual classes `U_x` of a free basis the coefficient at `x ⊗ x_1 ⋯ x_{k+1}` is the value of
`U_x ∪ ⟨U_{x_1}, …, U_{x_{k+1}}⟩` on the fundamental class, with the sign `(-1) ^ (k + 1)`. -/
theorem lTensor_toFreeAlgebra_johnsonTensor {X : Type} [Fintype X] [DecidableEq X]
    (b : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint)) (hk : 1 ≤ k)
    (hM : M.InJohnsonTerm (k + 1)) {t : (X →₀ ℤ) ⊗[ℤ] FreeLieAlgebra ℤ X}
    (ht : S.IsJohnsonTensor b k (M.nilpotentAut (k + 2)) t)
    {U : X → singularCohomologyB ℤ M.Closure ℤ 1}
    (hU : ∀ x y, singularCohomologyB.kronecker ℤ M.Closure ℤ 1 (U x)
      (M.closurePlus (S.homologyClass (b y))) = if y = x then 1 else 0)
    {m : (Fin (k + 1) → X) → singularCohomologyB ℤ M.Closure ℤ 2}
    (hm : ∀ I, IsMasseyProduct (fun j => U (I j)) (m I))
    {w : (singularHomologyB ℤ (1 + 2)).obj (TopCat.of M.Closure)} (hw : M.IsClosureClass w)
    {f : FreeLieAlgebra ℤ X →ₗ[ℤ] FreeAlgebra ℤ X}
    (hf : ∀ y, f y = FreeLieAlgebra.toFreeAlgebra ℤ X y) :
    LinearMap.lTensor (X →₀ ℤ) f t =
      (-1 : ℤ) ^ (k + 1) • ∑ x, ∑ I : Fin (k + 1) → X,
        singularCohomologyB.kronecker ℤ M.Closure ℤ (1 + 2)
            (cupProductB (LinearMap.mul ℤ ℤ) (U x) (m I)) w •
          (Finsupp.single x (1 : ℤ) ⊗ₜ[ℤ] (List.ofFn fun j => FreeAlgebra.ι ℤ (I j)).prod) := by
  have h1 : M.InJohnsonTerm 2 := Group.map_lowerCentralQuotient_eq_of_le hk hM
  obtain ⟨τ, ω, Φ, hτ, hω, hΦ, -, hc⟩ := ht
  have hbij := fun k => M.bijective_piPlus_piMinus b.repr.symm S.subsingleton_homology_two k
  replace hτ := (Surface.OneBoundary.isJohnsonHom_iff_pair (τ := τ)
    (M.piMinus_nilpotentAut (k + 2)) (hbij (k + 1)).2.1).1 hτ
  refine eq_of_forall_contract_eq fun x => ?_
  obtain ⟨d, hd⟩ := Surface.OneBoundary.exists_dual b (bijective_flip_of_isIntersectionForm hω).2 x
  rw [contract_lTensor, ← hd, hc d, hd, map_zsmul, hf,
    eq_sum_repr_smul_prod (FreeLieAlgebra.toFreeAlgebra_mem_gradedPart (Φ (τ d)).2)]
  have hcoef := fun I => kronecker_cupProduct_eq_neg_repr b h1 hω hk hτ hΦ hU (hm I) hw hd
  simp only [map_zsmul, map_sum]
  rw [Finset.sum_eq_single x]
  · rw [pow_succ, mul_neg_one, neg_smul, ← smul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Finsupp.lapply_apply,
      Finsupp.single_eq_same, one_smul, hcoef, neg_smul, neg_neg]
  · intro y _ hy
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Finsupp.lapply_apply,
      Finsupp.single_eq_of_ne hy.symm, zero_smul, smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

end FurtherTheorems.JohnsonMassey

end
