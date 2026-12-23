/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.LinesInjective
import Canon.Lemmas.KTheory.Banach.Periodicity
import Canon.Lemmas.FurtherProofs.PushForward.SpectralParts
import Mathlib.Topology.Separation.Lemmas

/-!
# Classes that a circle moves freely

The product of a class with the Bott element of the line of a character has at the origin of the
line the value `1 - χ` times the class.  If a circle acts trivially on an algebra and by
non-trivial characters on lines, then `1 - χ` is injective on the classes over the algebra, so a
class of functions on the sum of the lines is determined by its value at the origin.

## Main results

* `KTheory.map_evalHom_bottMul`, `KTheory.AlgAction.k0Map_bottHom`: the value at the origin of a
  product with the Bott element.
* `KTheory.AlgAction.eq_zero_of_twistK0_eq`: no class is fixed by a character that is not trivial
  on a circle that acts trivially.
* `KTheory.eq_zero_of_map_evalZero`: a class of functions on a sum of lines that is zero at the
  origin is zero.
-/

noncomputable section

open Matrix Topology
open scoped ZeroAtInfty OnePoint

namespace KTheory

section Value

variable {G : Type*} [Group G] [TopologicalSpace G] (χ : G →ₜ* Circle)

/-- A character as a homomorphism to the complex numbers. -/
abbrev complexChar : G →* ℂ := Circle.coeHom.comp χ.toMonoidHom

/-- It is continuous. -/
theorem continuous_complexChar : Continuous (complexChar χ) :=
  continuous_subtype_val.comp χ.continuous

/-- The origin of a line is fixed. -/
theorem smul_lineOrigin (g : G) :
    g • (WeightLine.toComplex χ).symm 0 = (WeightLine.toComplex χ).symm 0 :=
  (WeightLine.toComplex χ).injective (by simp)

/-- The origin of a line. -/
abbrev lineOrigin : OnePoint (WeightLine χ) := ((WeightLine.toComplex χ).symm 0 : WeightLine χ)

/-- The tautological projection at the origin. -/
theorem bottProjection_lineOrigin (i j : Fin 2) :
    bottProjection χ i j (lineOrigin χ) = if i = 0 ∧ j = 0 then 1 else 0 := by
  have h := bottProjection_sphereToLine χ i j ⟨![1, 0], by simp [Bergman.sq]⟩
  rw [sphereToLine_apply, if_neg (by simp)] at h
  simp only [cons_val_one, cons_val_zero, div_one] at h
  rw [lineOrigin, h]
  fin_cases i <;> fin_cases j <;> simp

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (σ : G →* (R →ₐ[ℂ] R))
  (hσ : ∀ g, Continuous (σ g))

/-- **The value at the origin of a product with the Bott element.** -/
theorem map_evalHom_bottMul
    (h₀ : ∀ g F, evalHom (lineOrigin χ) (lineValuesAction χ σ hσ g F) =
      σ g (evalHom (lineOrigin χ) F)) (r : equivariantK0 σ) :
    equivariantK0.map (evalHom (lineOrigin χ)) h₀ (bottMul χ σ hσ r) =
      r - twistClass (continuous_complexChar χ) r := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (equivariantK0.map _ h₀).comp (bottMul χ σ hσ))
    (ψ := AddMonoidHom.id _ - twistClass (continuous_complexChar χ)) fun P => ?_) r
  have hP : Intertwines σ P.rep P.rep P.matrix := P.equivariant
  rw [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, twistClass_of,
    ← idemClass_matrix (twistIdempotent (continuous_complexChar χ) P),
    show equivariantK0.of P = idemClass σ P.rep P.continuous_rep P.matrix P.isIdempotentElem hP
      from (idemClass_matrix P).symm, bottMul, bottElement, map_sub, AddMonoidHom.sub_apply,
    k0Product_idemClass, k0Product_idemClass, map_sub, map_idemClass, map_idemClass]
  congr 1
  · let S : Matrix (Fin P.rank) (Fin 2 × Fin P.rank) ℂ :=
      Matrix.of fun a p => if p.1 = 0 then (1 : Matrix _ _ ℂ) a p.2 else 0
    have hS : ∀ g, P.rep g * S = S * tensorRep (bottRep χ) P.rep g := fun g => by
      ext a ⟨j, b⟩
      fin_cases j <;> simp [S, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    have hS' : ∀ g, tensorRep (bottRep χ) P.rep g * Sᵀ = Sᵀ * P.rep g := fun g => by
      ext ⟨j, b⟩ a
      fin_cases j <;> simp [S, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    have hSS : S * Sᵀ = 1 := by
      ext a b
      simp [S, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    refine idemClass_congr _ _ _ _ _ _ ⟨P.matrix * S.map (algebraMap ℂ R),
      Sᵀ.map (algebraMap ℂ R) * P.matrix, ?_, ?_, hP.mul (intertwines_map_algebraMap hS),
      (intertwines_map_algebraMap hS').mul hP⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P.matrix, P.isIdempotentElem.eq]
      ext ⟨i, a⟩ ⟨j, b⟩
      fin_cases i <;> fin_cases j <;>
        simp [S, Matrix.mul_apply, Matrix.one_apply, bottProjection_lineOrigin]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (S.map _), ← Matrix.map_mul, hSS,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, P.isIdempotentElem.eq]
  · refine idemClass_congr _ _ _ _ _ _ (IdemEquiv.symm ?_)
    set a : Fin 1 × Fin P.rank ≃ Fin P.rank := Equiv.uniqueProd (Fin P.rank) (Fin 1)
    have hrep : ∀ g, tensorRep (lineRep χ) P.rep g =
        ((twistIdempotent (continuous_complexChar χ) P).rep g).submatrix a a := by
      intro g
      ext ⟨i, x⟩ ⟨j, y⟩
      obtain rfl := Subsingleton.elim i j
      simp [a, twistIdempotent]
      rfl
    have hmat : (tensorMatrix (scalarFun R (WeightLine χ)) (constAlgHom (X := WeightLine χ))
        (1 : Matrix (Fin 1) (Fin 1) C(OnePoint (WeightLine χ), ℂ)) P.matrix).map
          (evalHom (lineOrigin χ)) = P.matrix.submatrix a a := by
      ext ⟨i, x⟩ ⟨j, y⟩
      obtain rfl := Subsingleton.elim i j
      simp [a]
    rw [hmat, funext hrep]
    exact idemEquiv_submatrix a P.isIdempotentElem
      (twistIdempotent (continuous_complexChar χ) P).equivariant

end Value

namespace AlgAction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] (α : AlgAction G A)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The evaluation at a fixed point is equivariant. -/
theorem isEquivariant_evalHom_of_fixed {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [MulAction G X] [ContinuousSMul G X] {x : X} (hx : ∀ g : G, g • x = x) :
    (α.zeroAtInftySpace X).IsEquivariant α (ZeroAtInftyContinuousMap.evalHom x) := fun g F =>
  congrArg (fun y => α.toFun g (F y)) (hx g⁻¹)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The inclusion of the constant functions on a compact space is equivariant. -/
theorem isEquivariant_constHom_space (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [LocallyCompactSpace X] [MulAction G X] [ContinuousSMul G X] :
    α.IsEquivariant (α.zeroAtInftySpace X) (ZeroAtInftyContinuousMap.constHom X) := fun _ _ =>
  ZeroAtInftyContinuousMap.ext fun _ => rfl

/-- **The value at the origin of a product with the Bott element.** -/
theorem k0Map_bottHom (χ : G →ₜ* Circle) {ev : C₀(WeightLine χ, A) →ₙₐ[ℂ] A}
    (hev : ∀ F, ev F = F ((WeightLine.toComplex χ).symm 0))
    (he : (α.zeroAtInftySpace (WeightLine χ)).IsEquivariant α ev) (y : α.k0) :
    k0Map ev he (α.bottHom χ y) = y - twistK0 (continuous_complexChar χ) y := by
  have h₀ : ∀ g F, KTheory.evalHom (lineOrigin χ)
      (lineValuesAction χ α.l1Action α.continuous_l1Action g F) =
        α.l1Action g (KTheory.evalHom (lineOrigin χ) F) := fun g F => by
    rw [KTheory.evalHom_apply, onePointAction_apply, onePointTranslation_coe, smul_lineOrigin,
      KTheory.evalHom_apply]
  refine Subtype.ext (Function.LeftInverse.injective α.k0OfL1_k0ToL1 ?_)
  have hk : ∀ g F, (toL1Hom A).comp (unitMap ev)
      ((α.zeroAtInftySpace (WeightLine χ)).unitAction g F) =
        α.l1Action g ((toL1Hom A).comp (unitMap ev) F) := fun g F =>
    congrArg (toL1Hom A) (he.unitMap g F)
  refine (k0_map_map_eq (unitMap ev) he.unitMap (toL1Hom A) α.toL1Hom_equivariant _ hk
    (fun _ => rfl) _).trans ?_
  refine (k0_map_map_eq _ (α.onePointHom_equivariant (WeightLine χ)) _ h₀ _ hk (fun F => ?_)
    _).symm.trans ?_
  · refine WithLp.ofLp_injective 1 (Eq.trans (ofLp_onePointHom_coe (WeightLine χ) F _) ?_)
    ext <;> simp [hev]
  · refine (congrArg (equivariantK0.map _ h₀) (α.sectionsHom_bottHom χ y)).trans ?_
    rw [map_evalHom_bottMul]
    refine Eq.trans ?_ (map_sub α.k0ToL1 _ _).symm
    exact congrArg (α.k0ToL1 y - ·)
      (map_twistClass (continuous_complexChar χ) _ α.toL1Hom_equivariant _).symm

end AlgAction

section Circle

variable {K : Type*} [Group K] [TopologicalSpace K] {A : Type*} [NonUnitalNormedRing A]
  [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

/-- A character that is not trivial on a circle has infinite order at one of its elements. -/
theorem exists_forall_pow_ne_one {χ : (K × Circle) →ₜ* Circle} (hχ : ∃ s : Circle, χ (1, s) ≠ 1) :
    ∃ s : Circle, ∀ n : ℕ, 0 < n → complexChar χ (1, s) ^ n ≠ 1 := by
  obtain ⟨s, hs⟩ := hχ
  by_contra! h
  have hf : Continuous fun s : Circle => complexChar χ (1, s) :=
    (continuous_complexChar χ).comp (continuous_const.prodMk continuous_id)
  have hc : {w : ℂ | ∃ n : ℕ, 0 < n ∧ w ^ n = 1}.Countable := by
    rw [Set.ofPred_exists]
    exact Set.countable_iUnion fun n => ((Polynomial.nthRootsFinset n (1 : ℂ)).finite_toSet.subset
      fun w hw => (Polynomial.mem_nthRootsFinset hw.1 1).2 hw.2).countable
  refine hs (Circle.coe_injective ?_)
  have h1 : χ (1, 1) = 1 := map_one χ
  rw [← h1]
  exact hc.isTotallyDisconnected _ (Set.range_subset_iff.2 h) (isPreconnected_range hf)
    ⟨s, rfl⟩ ⟨1, rfl⟩

/-- A circle that acts trivially on an algebra: no class but zero is fixed by a character that is
not trivial on the circle. -/
theorem AlgAction.eq_zero_of_twistK0_eq {α : AlgAction (K × Circle) A}
    (hα : ∀ (s : Circle) a, α.toFun (1, s) a = a) {χ : (K × Circle) →ₜ* Circle}
    (hχ : ∃ s : Circle, χ (1, s) ≠ 1) {y : α.k0}
    (hy : twistK0 (continuous_complexChar χ) y = y) : y = 0 := by
  obtain ⟨s, hs⟩ := exists_forall_pow_ne_one hχ
  refine Subtype.ext (eq_zero_of_twistClass_eq (z := ((1, s) : K × Circle))
    (fun g => Prod.ext (by simp) (mul_comm _ _)) (fun r => ?_) (continuous_complexChar χ) hs
    (congrArg Subtype.val hy))
  ext <;> simp [unitAction_apply, hα]

variable [IsTopologicalGroup K] [CompleteSpace A]

/-- **Classes that a circle moves freely vanish.**  A circle acts trivially on `A` and by
non-trivial characters on each of the lines; a class of functions on the sum of the lines with
values in `A` that is zero at the origin is zero. -/
theorem eq_zero_of_map_evalZero (α : AlgAction (K × Circle) A)
    (hα : ∀ (s : Circle) a, α.toFun (1, s) a = a) {n : ℕ} (χ : Fin n → ((K × Circle) →ₜ* Circle))
    (hχ : ∀ i, ∃ s : Circle, χ i (1, s) ≠ 1)
    (ev : C₀(∀ i, WeightLine (χ i), A) →ₙₐ[ℂ] A)
    (hev : ∀ F, ev F = F fun i => (WeightLine.toComplex (χ i)).symm 0)
    (he : (α.zeroAtInftySpace (∀ i, WeightLine (χ i))).IsEquivariant α ev)
    {x : (α.zeroAtInftySpace (∀ i, WeightLine (χ i))).k0} (hx : AlgAction.k0Map ev he x = 0) :
    x = 0 := by
  induction n with
  | zero =>
    refine ((AlgAction.k0Map_k0Map he (α.isEquivariant_constHom_space _) x).trans
      (AlgAction.k0Map_eq_id _ (fun F => ?_) x)).symm.trans ((congrArg _ hx).trans (map_zero _))
    ext v
    exact (hev F).trans (congrArg F (Subsingleton.elim _ _))
  | succ n ih =>
    let L := LinesSpace fun i => χ i.succ
    let e := linesConsHomeomorph χ
    let β := α.zeroAtInftySpace L
    let x' : (β.zeroAtInftySpace (WeightLine (χ 0))).k0 :=
      α.k0EquivSpaceCurry (α.k0EquivSpaceHomeomorph e (linesConsHomeomorph_smul χ) x)
    obtain ⟨y, hy⟩ := β.bottHom_surjective (χ 0) x'
    let ev₀ : C₀(WeightLine (χ 0), C₀(L, A)) →ₙₐ[ℂ] C₀(L, A) :=
      ZeroAtInftyContinuousMap.evalHom ((WeightLine.toComplex (χ 0)).symm 0)
    let ev' : C₀(L, A) →ₙₐ[ℂ] A :=
      ZeroAtInftyContinuousMap.evalHom fun i => (WeightLine.toComplex (χ i.succ)).symm 0
    have h₀ : (β.zeroAtInftySpace (WeightLine (χ 0))).IsEquivariant β ev₀ :=
      β.isEquivariant_evalHom_of_fixed (smul_lineOrigin (χ 0))
    have h' : β.IsEquivariant α ev' :=
      α.isEquivariant_evalHom_of_fixed fun g => funext fun i => smul_lineOrigin (χ i.succ) g
    have hxx : AlgAction.k0Map ev' h' (AlgAction.k0Map ev₀ h₀ x') = AlgAction.k0Map ev he x := by
      refine (AlgAction.k0Map_k0Map h₀ h' x').trans ((AlgAction.k0Map_k0Map _ _ _).trans
        ((AlgAction.k0Map_k0Map _ _ _).trans (AlgAction.k0Map_congr _ he (fun F => ?_) x)))
      refine Eq.trans (congrArg F (funext fun i => ?_)) (hev F).symm
      exact Fin.cases rfl (fun _ => rfl) i
    rw [hx, ← hy, β.k0Map_bottHom (χ 0) (fun _ => rfl) h₀ y, map_sub, AlgAction.k0Map_twistK0,
      sub_eq_zero] at hxx
    have hy0 : y = 0 := ih (fun i => χ i.succ) (fun i => hχ i.succ) ev' (fun _ => rfl) h'
      (AlgAction.eq_zero_of_twistK0_eq hα (hχ 0) hxx.symm)
    rw [hy0, map_zero] at hy
    exact (AddEquiv.map_eq_zero_iff _).1 ((AddEquiv.map_eq_zero_iff _).1 hy.symm)

end Circle

end KTheory
