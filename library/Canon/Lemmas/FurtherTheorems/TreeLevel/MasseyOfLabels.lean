/-
Massey products of a space whose singular edges have labels in a free group.
-/
import Canon.Lemmas.FurtherTheorems.JohnsonMassey.Coefficient
import Canon.Lemmas.FurtherTheorems.MasseyInvariant.Lifting

/-!
# Massey products from labels

Let the singular edges of a space have labels in a group `F`, with defects around triangles in a
term of the lower central series.  A unitriangular representation of `F` turns the labels into a
defining system of a Massey product, and the corner entries of the defects represent the product
with the opposite sign.  For a free group the coefficients of the defects in the free Lie ring are
found in this way.

## Main results

* `FurtherTheorems.TreeLevel.exists_isSystem_of_labels`: the defining system.
* `FurtherTheorems.TreeLevel.exists_isMasseyProduct_corner`: the product of any classes.
* `FurtherTheorems.TreeLevel.exists_isMasseyProduct_of_labels`: the values of the product.
-/

open CategoryTheory AlgebraicTopology Simplicial
open AlgebraicTopology.Massey (IsSystem level cupSum)
open FurtherTheorems.JohnsonMassey

noncomputable section

namespace FurtherTheorems.TreeLevel

variable {M : Type} [TopologicalSpace M] {F : Type} [Group F]

/-- The identity plus a strictly triangular matrix is invertible, with unitriangular inverse. -/
theorem exists_mem_level_sub_one_eq {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (hA : A ∈ diagonalGE n 1) :
    ∃ g ∈ level n 0, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) - 1 = A := by
  have hpow : ∀ i, (-A) ^ i ∈ diagonalGE n i := fun i => by
    induction i with
    | zero =>
      exact fun p q h => Matrix.one_apply_ne fun e => by
        rw [e, add_zero] at h
        exact lt_irrefl _ h
    | succ i ih =>
      rw [pow_succ]
      exact mul_mem_diagonalGE rfl ih (Submodule.neg_mem _ hA)
  have hzero : (-A) ^ (n + 1) = 0 := Matrix.ext fun p q =>
    hpow (n + 1) p q (by have := q.isLt; omega)
  let B := ∑ i ∈ Finset.range (n + 1), (-A) ^ i
  have h1 : (1 + A) * B = 1 := by
    have h := mul_neg_geom_sum (-A) (n + 1)
    rwa [sub_neg_eq_add, hzero, sub_zero] at h
  have h2 : B * (1 + A) = 1 := by
    have h := geom_sum_mul_neg (-A) (n + 1)
    rwa [sub_neg_eq_add, hzero, sub_zero] at h
  have hB : B ∈ diagonalGE n 0 := Submodule.sum_mem _ fun i _ =>
    diagonalGE_antitone (Nat.zero_le i) (hpow i)
  have hB1 : B - 1 ∈ diagonalGE n 1 := by
    have e : B - 1 = -(A * B) := by
      rw [← h1, add_mul, one_mul]
      abel
    rw [e]
    exact Submodule.neg_mem _ (mul_mem_diagonalGE rfl hA hB)
  refine ⟨⟨1 + A, B, h1, h2⟩, fun i j h => ⟨?_, ?_⟩, add_sub_cancel_left 1 A⟩
  · change (1 + A) i j = _
    rw [Matrix.add_apply, hA i j (by omega), add_zero]
  · exact sub_eq_zero.1 (hB1 i j (by omega))

/-- A free group has unitriangular representations with any strictly triangular differences from
the identity on a basis. -/
theorem exists_hom_level {X : Type*} (b : FreeGroupBasis X F) {n : ℕ}
    {N : X → Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hN : ∀ y, N y ∈ diagonalGE n 1) :
    ∃ θ : F →* (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ, (∀ f, θ f ∈ level n 0) ∧
      ∀ y, (θ (b y) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) - 1 = N y := by
  choose g hg hgN using fun y => exists_mem_level_sub_one_eq (hN y)
  let θ : F →* ↥(level n 0) := b.lift fun y => ⟨g y, hg y⟩
  refine ⟨(level n 0).subtype.comp θ, fun f => (θ f).2, fun y => ?_⟩
  rw [← hgN y]
  exact congrArg (fun h : ↥(level n 0) => Units.val h.1 - 1)
    (congrFun (b.lift.symm_apply_apply _) y)

/-- **The defining system of labels.**  If the defects of the labels lie in the term `k`, a
unitriangular representation of size `k + 2` gives a system of length `k + 1`, whose last sum is,
up to a coboundary, minus the corner entry of the defects. -/
theorem exists_isSystem_of_labels {k : ℕ} {ℓ : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌ → F}
    (hℓ : ∀ σ, ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
      ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
        (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹ ∈
          (⊤ : Subgroup F).lowerCentralSeries k)
    {θ : F →* (Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) ℤ)ˣ} (hθ : ∀ f, θ f ∈ level (k + 1) 0) :
    ∃ a : ℕ → ℕ → singularCochain M ℤ 1, IsSystem (k + 1) k a ∧
      (∀ σ (r : Fin (k + 1)), a r (r + 1) σ = Units.val (θ (ℓ σ)) r.castSucc r.succ) ∧
      ∀ σ, cupSum a 0 (k + 1) σ = singularCoboundary ℤ M ℤ 1 (a 0 (k + 1)) σ -
        Units.val (θ (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
          ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
            (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹)) 0 (Fin.last (k + 1)) := by
  let a : ℕ → ℕ → singularCochain M ℤ 1 := fun i j σ =>
    if h : i < k + 1 + 1 ∧ j < k + 1 + 1 then -Units.val (θ (ℓ σ))⁻¹ ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
  have ha : ∀ σ (i j : Fin (k + 1 + 1)), a i j σ = -Units.val (θ (ℓ σ))⁻¹ i j := fun σ i j =>
    dif_pos ⟨i.isLt, j.isLt⟩
  have hmat : ∀ σ, Massey.matrix (k + 1) a σ = Units.val (θ (ℓ σ))⁻¹ := fun σ => by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · rw [Massey.matrix_apply_of_lt h, ha, neg_neg]
    · rw [Massey.matrix_apply_self, ((hθ (ℓ σ)) i i (Nat.le_refl _)).2, Matrix.one_apply_eq]
    · rw [Massey.matrix_apply_of_gt h, ((hθ (ℓ σ)) i j (Fin.lt_def.1 h).le).2,
        Matrix.one_apply_ne h.ne']
  -- the defect of the equations is the defect of the labels
  have key : ∀ σ (i j : Fin (k + 1 + 1)), i < j →
      cupSum a i j σ - singularCoboundary ℤ M ℤ 1 (a i j) σ =
        (Units.val (θ (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
          ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
            (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹))⁻¹ - 1) i j := fun σ i j hij => by
    have h := Massey.matrix_triangle_apply (n := k + 1) (a := a) σ hij
    rw [hmat, hmat, hmat, ← Units.val_mul, ← mul_inv_rev, ← map_mul] at h
    have hc := (level (k + 1) k).inv_mem
      (Massey.map_lowerCentralSeries_le_level θ hθ k _ (hℓ σ))
    generalize ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) = f₀ at h hc ⊢
    generalize ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ) = f₁ at h hc ⊢
    generalize ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) = f₂ at h hc ⊢
    have e : (θ (f₀ * f₂))⁻¹ = (θ f₁)⁻¹ * (θ (f₀ * f₂ * f₁⁻¹))⁻¹ := by
      rw [← mul_inv_rev, ← map_mul, inv_mul_cancel_right]
    have hz := mul_mem_diagonalGE rfl
      (sub_one_mem_diagonalGE ((level (k + 1) 0).inv_mem (hθ f₁)))
      (sub_one_mem_diagonalGE hc) i j (by have := j.isLt; omega)
    rw [e, Units.val_mul] at h
    rw [sub_mul, one_mul, mul_sub, mul_one, Matrix.sub_apply, Matrix.sub_apply] at hz
    linarith
  refine ⟨a, fun i j hij hj hji => funext fun σ => ?_, fun σ r => ?_, fun σ => ?_⟩
  · have h := key σ ⟨i, by omega⟩ ⟨j, by omega⟩ hij
    rw [sub_one_mem_diagonalGE ((level (k + 1) k).inv_mem
      (Massey.map_lowerCentralSeries_le_level θ hθ k _ (hℓ σ))) _ _ (by simp only; omega)] at h
    exact (sub_eq_zero.1 h).symm
  · rw [inv_apply_of_mem_level (hθ (ℓ σ)) (by simp), ← ha]
    rfl
  · have h := key σ 0 (Fin.last (k + 1)) Fin.last_pos
    have hc := Massey.map_lowerCentralSeries_le_level θ hθ k _ (hℓ σ)
    rw [Matrix.sub_apply, Matrix.one_apply_ne (Fin.last_pos).ne, sub_zero] at h
    rw [inv_apply_of_mem_level hc (by simp), ← h]
    simp

/-- The entries next to the diagonal add up on products of unitriangular matrices. -/
theorem nextEntry_mul {n : ℕ} {g h : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ} (hg : g ∈ level n 0)
    (hh : h ∈ level n 0) (r : Fin n) :
    Units.val (g * h) r.castSucc r.succ =
      Units.val g r.castSucc r.succ + Units.val h r.castSucc r.succ := by
  have hz := mul_mem_diagonalGE rfl (sub_one_mem_diagonalGE hg) (sub_one_mem_diagonalGE hh)
    r.castSucc r.succ (by simp)
  have hne : r.castSucc ≠ r.succ := (Fin.castSucc_lt_succ).ne
  rw [sub_mul, one_mul, mul_sub, mul_one, ← Units.val_mul, Matrix.sub_apply, Matrix.sub_apply,
    Matrix.sub_apply, Matrix.one_apply_ne hne] at hz
  linarith

/-- The value of a class of degree one on the homology class of a loop. -/
theorem kronecker_loopClass_eq [PathConnectedSpace M] {x : M} (V : singularCohomologyB ℤ M ℤ 1)
    (g : Additive (FundamentalGroup M x)) :
    singularCohomologyB.kronecker ℤ M ℤ 1 V
        (Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x g) =
      singularCohomologyOneEquivHom ℤ M ℤ x V g := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ V
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toMul
  obtain rfl : Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = g :=
    congrArg Additive.ofMul hγ
  rw [Massey.kronecker_loopClass, singularCohomologyOneEquivHom_mk, Hurewicz.pathSimplex_eq_ofPath]

/-- **A Massey product from labels.**  Let the edges of a path connected space have labels in a free
group `F` for a homomorphism `p : F → π₁(M)`, with defects in the term `k` of the lower central
series, and let `V_0, …, V_j` be classes of degree one with `1 ≤ j ≤ k`.  There is a unitriangular
representation of `F` with the values of the classes on the basis next to the diagonal, such that
the corner entries of the defects are, up to the sign and a coboundary, a cocycle of the Massey
product of the classes. -/
theorem exists_isMasseyProduct_corner [PathConnectedSpace M] {X : Type} (b : FreeGroupBasis X F)
    {x : M} {p : F →* FundamentalGroup M x} {k : ℕ}
    {ℓ : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌ → F} (hℓ : EdgeLabel.IsLifting p k ℓ) {j : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) (V : Fin (j + 1) → singularCohomologyB ℤ M ℤ 1) :
    ∃ θ : F →* (Matrix (Fin (j + 1 + 1)) (Fin (j + 1 + 1)) ℤ)ˣ, (∀ f, θ f ∈ level (j + 1) 0) ∧
      (∀ y, (θ (b y) : Matrix (Fin (j + 1 + 1)) (Fin (j + 1 + 1)) ℤ) - 1 = nearDiagonal fun r =>
        singularCohomologyB.kronecker ℤ M ℤ 1 (V r)
          (Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x
            (Additive.ofMul (p (b y))))) ∧
      ∃ (a : singularCochain M ℤ 1) (φ : singularCocyclesB ℤ M ℤ 2),
        IsMasseyProduct V (Submodule.Quotient.mk φ) ∧ ∀ σ, (φ : singularCochain M ℤ 2) σ =
          singularCoboundary ℤ M ℤ 1 a σ -
            Units.val (θ (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
              ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
                (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹)) 0 (Fin.last (j + 1)) := by
  obtain ⟨θ, hθ, hθb⟩ := exists_hom_level b (N := fun y => nearDiagonal fun r =>
    singularCohomologyB.kronecker ℤ M ℤ 1 (V r)
      (Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x (Additive.ofMul (p (b y)))))
    fun _ => nearDiagonal_mem _
  obtain ⟨a, ha, hval, hcup⟩ := exists_isSystem_of_labels
    (fun σ => Subgroup.lowerCentralSeries_antitone _ hjk (hℓ.2 σ)) hθ
  have hcoc : ∀ r : Fin (j + 1), a r (r + 1) ∈ singularCocyclesB ℤ M ℤ 1 := fun r => by
    rw [mem_singularCocycles_iff, ha r (r + 1) (Nat.lt_succ_self _) r.isLt (by omega),
      Massey.cupSum_self_succ]
  -- the entries next to the diagonal are the given classes
  have hcls : ∀ r : Fin (j + 1), Submodule.Quotient.mk ⟨_, hcoc r⟩ = V r := fun r => by
    let χ := singularCohomologyOneEquivHom ℤ M ℤ x (V r)
    have hhom : (AddMonoidHom.toMultiplicativeRight χ).comp p =
        MonoidHom.mk' (fun f => Multiplicative.ofAdd (Units.val (θ f) r.castSucc r.succ))
          fun f f' => by rw [map_mul, nextEntry_mul (hθ f) (hθ f'), ofAdd_add] := by
      refine b.ext_hom _ _ fun y => congrArg Multiplicative.ofAdd ?_
      have h2 := congrFun (congrFun (hθb y) r.castSucc) r.succ
      rw [Matrix.sub_apply, Matrix.one_apply_ne (Fin.castSucc_lt_succ).ne, sub_zero,
        nearDiagonal_apply, kronecker_loopClass_eq] at h2
      exact h2.symm
    refine (singularCohomologyOneEquivHom ℤ M ℤ x).injective (AddMonoidHom.ext fun g => ?_)
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toMul
    obtain rfl : Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = g :=
      congrArg Additive.ofMul hγ
    rw [singularCohomologyOneEquivHom_mk, ← Hurewicz.pathSimplex_eq_ofPath]
    refine (hval _ r).trans ?_
    have h1 := HomologyCylinder.apply_eq_zero_of_mem_lowerCentralSeries χ (hj.trans hjk)
      (QuotientGroup.eq.1 (hℓ.1 γ))
    rw [ofMul_mul, ofMul_inv, map_add, map_neg, neg_add_eq_zero] at h1
    rw [← show χ _ = _ from rfl, ← h1]
    exact (congrArg Multiplicative.toAdd
      (DFunLike.congr_fun hhom (ℓ (Hurewicz.pathSimplex γ)))).symm
  exact ⟨θ, hθ, hθb, a 0 (j + 1), ⟨cupSum a 0 (j + 1),
      mem_singularCocycles_iff.2 (Massey.singularCoboundary_cupSum_eq_zero ha)⟩,
    ⟨a, fun r => ⟨⟨_, hcoc r⟩, rfl, hcls r⟩, fun i j hij hj hne => ha i j (by omega) hj (by omega),
      _, rfl, rfl⟩, hcup⟩

/-- **The coefficients of the defects are values of Massey products.**  Let the edges of a path
connected space have labels in a free group `F` for a homomorphism `p : F → π₁(M)`, with defects in
the term `k ≥ 1`, and let `U_y` be dual to the images of the basis.  Then some element of the
Massey product `⟨U_{I 0}, …, U_{I k}⟩` has on every cycle minus the coefficient of the word `I` in
the Lie element of the sum of the defects as value. -/
theorem exists_isMasseyProduct_of_labels [PathConnectedSpace M] {X : Type} [DecidableEq X]
    (b : FreeGroupBasis X F) {x : M} {p : F →* FundamentalGroup M x} {k : ℕ} (hk : 1 ≤ k)
    {Φ : Additive (Group.lowerCentralPiece F k) ≃+ FreeLieAlgebra.gradedPart ℤ X (k + 1)}
    (hΦ : b.IsLieClassEquiv k Φ) {ℓ : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌ → F}
    {K : singularChain M 2 →+ Additive (Group.lowerCentralPiece F k)}
    (hℓ : EdgeLabel.IsLifting p k ℓ)
    (hK : ∀ σ, (K (Finsupp.single σ 1)).toMul.1 =
      QuotientGroup.mk (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 0 σ) *
        ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 2 σ) *
          (ℓ ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ))⁻¹))
    {U : X → singularCohomologyB ℤ M ℤ 1}
    (hU : ∀ y z, singularCohomologyB.kronecker ℤ M ℤ 1 (U y)
      (Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x
        (Additive.ofMul (p (b z)))) = if z = y then 1 else 0) (I : Fin (k + 1) → X) :
    ∃ m, IsMasseyProduct (fun r => U (I r)) m ∧ ∀ c, singularChainBoundary M 2 c = 0 →
      singularCohomologyB.kronecker ℤ M ℤ 2 m (cycleClass ℤ (singularChainComplexB ℤ M) 2
          ((singularChainLinearEquivFinsupp ℤ M 2).symm c)) =
        -(FreeAlgebra.basisFreeMonoid ℤ X).repr (FreeLieAlgebra.toFreeAlgebra ℤ X (Φ (K c)))
          (FreeMonoid.ofList (List.ofFn I)) := by
  obtain ⟨θ, hθ, hθb, a, φ, hm, hφ⟩ :=
    exists_isMasseyProduct_corner b hℓ hk le_rfl fun r => U (I r)
  simp only [hU] at hθb
  refine ⟨_, hm, fun c hc => ?_⟩
  let R : Additive (Group.lowerCentralPiece F k) →+ ℤ := AddMonoidHom.mk'
    (fun y => (FreeAlgebra.basisFreeMonoid ℤ X).repr (FreeLieAlgebra.toFreeAlgebra ℤ X (Φ y))
      (FreeMonoid.ofList (List.ofFn I)))
    fun y y' => by rw [map_add, Submodule.coe_add, map_add, map_add, Finsupp.add_apply]
  have hsum : (Finsupp.linearCombination ℤ (φ : singularCochain M ℤ 2)).toAddMonoidHom =
      (Finsupp.linearCombination ℤ (singularCoboundary ℤ M ℤ 1 a)).toAddMonoidHom -
        R.comp K := EdgeLabel.chainHom_ext fun σ => ?_
  · have h := DFunLike.congr_fun hsum c
    refine (kronecker_mk_cycleClass_symm _ c hc).trans (h.trans ?_)
    change Finsupp.linearCombination ℤ (singularCoboundary ℤ M ℤ 1 a) c - R (K c) = _
    rw [linearCombination_singularCoboundary_eq, hc, map_zero, zero_sub]
    rfl
  · have h1 := corner_eq_of_isLieClassEquiv (b := b) hθ hΦ (K (Finsupp.single σ 1)).toMul
      (hK σ).symm
    rw [evalMatrix, corner_lift_eq_repr (I := I) (fun y => by rw [hθb]; exact nearDiagonal_mem _)
      (fun r y => by rw [hθb, nearDiagonal_apply])
      (FreeLieAlgebra.toFreeAlgebra_mem_gradedPart (Φ _).2)] at h1
    change Finsupp.linearCombination ℤ (φ : singularCochain M ℤ 2) (Finsupp.single σ 1) =
      Finsupp.linearCombination ℤ (singularCoboundary ℤ M ℤ 1 a) (Finsupp.single σ 1) -
        R (K (Finsupp.single σ 1))
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
      hφ σ, h1]
    rfl

end FurtherTheorems.TreeLevel

end
