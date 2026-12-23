/-
Identities in the quantised quiver algebra from its representations.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Induction
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.LoopLarge
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.MatrixFibres
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.CentralCharacter.MomentQDet

/-!
# Identities in the quantised quiver algebra from its representations

At a primitive root of unity of odd order the localised algebra of a quiver is free over the image
of its Frobenius embedding, with matrix algebras as fibres over the big cell.  So an element
vanishes if its images under the representations over an open set of points do.  This file applies
it to the quantum determinants of the moment matrices.

## Main results

* `FurtherProofs.QuiverAzumaya.eq_zero_of_forall_point`: the criterion.
* `FurtherProofs.QuiverAzumaya.hasEdgeQDet_of_forall_hasCorners`,
  `hasLoopQDet_of_forall_hasCorners`: it is enough to know the product of the quantum determinants
  over an open set of points.
-/

noncomputable section

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius FurtherTheory.QuiverAzumaya SourceTargetQuiver

namespace FurtherProofs.QuiverAzumaya

section Points

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀] [LinearOrder Q.I₁]
  [Fintype Q.I₁] {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
  (hq : IsPrimitiveRoot (q : ℂ) ℓ)

/-- An element of the localised algebra vanishes if it does so over the points of the big cell where
a given function does not vanish. -/
theorem eq_zero_of_forall_point {g : FramedCoordinateRing ℂ Q d} (hg : g ≠ 0)
    {a : DetLocalizedQuantumQuiverAlgebra q Q d}
    (H : ∀ (r : ℕ) (ρ : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)
      (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ), r ≠ 0 →
      (∀ z, ρ (frobeniusEmbedding Q d hℓ hℓ1 hq z) = Matrix.scalar (Fin r) (x z)) →
      (∀ v, HasCorners (momentValue ρ v)) → x g ≠ 0 → ρ a = 0) : a = 0 := by
  let Fr := frobeniusEmbedding Q d hℓ hℓ1 hq
  have hcen := frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq
  have hc : ∀ (z : FramedCoordinateRing ℂ Q d) (a : DetLocalizedQuantumQuiverAlgebra q Q d),
      Fr z * a = a * Fr z := fun z a => (Subalgebra.mem_center_iff.1 (hcen z) a).symm
  have hM : HasMatrixFibres hℓ hℓ1 hq hc := hasMatrixFibres_of_hasLargeModules hℓ hℓ1 hq hc
    (hasLargeModules_of_hasLargeLoops hℓ hℓ1 hq
      (fun N => hasLargeLoops hℓ hℓ1 hq (hasLargeEdges_of_isPrimitiveRoot hℓ hℓ1 hq N N)) Q d)
  let := Fr.toRingHom.toAlgebra' hc
  obtain ⟨b, hb⟩ := ShortProofs.QuiverFinite.exists_span_frobeniusEmbedding hℓ hℓ1 hq hc
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (FramedCoordinateRing ℂ Q d)).1
    (show a ∈ Submodule.span _ (Set.range b) from hb ▸ Submodule.mem_top)
  have hc0 : ∀ i, c i = 0 := fun i => by
    obtain ⟨m, hm⟩ := exists_dvd_pow (K := ℂ) (d := 0) (h := c i * (momentMinors Q d * g))
      fun x _ => by
        by_cases hx : x (momentMinors Q d * g) = 0
        · rw [map_mul, hx, mul_zero]
        rw [map_mul] at hx
        obtain ⟨ρ, hρ, hρx⟩ := hM.hasMatrixPoint x (left_ne_zero_of_mul hx)
        have hr : ℓ ^ ∑ e, d (Q.s e) * d (Q.t e) ≠ 0 := (pow_pos hℓ.pos _).ne'
        have : NeZero (ℓ ^ ∑ e, d (Q.s e) * d (Q.t e)) := ⟨hr⟩
        let ρ' : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[ℂ] Matrix _ _ ℂ :=
          { ρ with
            commutes' := fun r => by
              refine (congrArg ρ (Fr.commutes r).symm).trans ((hρx _).trans ?_)
              exact congrArg (Matrix.scalar _) (x.commutes r) }
        have h0 : ρ (∑ i, c i • b i) = 0 := H _ ρ' x hr hρx
          (fun v => (hasCorners_momentMap_iff hℓ hℓ1 hq (π := ρ') hρx v).2
            ((isUnit_map_momentMinors (x : FramedCoordinateRing ℂ Q d →+* ℂ)).1
              (IsUnit.mk0 _ (left_ne_zero_of_mul hx)) v)) (right_ne_zero_of_mul hx)
        obtain ⟨e, he⟩ := exists_basis_matrix hb (card_exponents ℓ) hρ hρx
        have h1 : ∑ i, x (c i) • e i = 0 := by
          rw [← h0, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Algebra.smul_def (c i), map_mul, hρx, he, Matrix.scalar_apply,
            ← Matrix.smul_eq_diagonal_mul]
          rfl
        rw [map_mul, Fintype.linearIndependent_iff.mp e.linearIndependent _ h1 i, zero_mul]
    by_contra hi
    exact pow_ne_zero m (mul_ne_zero hi (mul_ne_zero momentMinors_ne_zero hg)) (zero_dvd_iff.mp hm)
  simp [hc0]

end Points

section OneArrowPoints

set_option backward.isDefEq.respectTransparency false

variable {q : ℂˣ} {ℓ N M : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)

/-- The moment matrices of one arrow between different vertices. -/
theorem momentProduct_oneArrow {B : Type*} [Ring B] [Algebra ℂ B] (c : ℂ)
    {G : oneArrow.MatrixFamily ![N, M] B}
    (Gs : ∀ e, Matrix (Fin (![N, M] (oneArrow.s e))) (Fin (![N, M] (oneArrow.s e))) B)
    (Gt : ∀ e, Matrix (Fin (![N, M] (oneArrow.t e))) (Fin (![N, M] (oneArrow.t e))) B)
    {X : Matrix (Fin N) (Fin M) B} {D : Matrix (Fin M) (Fin N) B} (hX : G (.inl (0 : Fin 1)) = X)
    (hD : G (.inr (0 : Fin 1)) = D) : momentProduct c G Gs Gt (0 : Fin 2) = Gs (0 : Fin 1) ∧
      momentProduct c G Gs Gt (1 : Fin 2) = 1 + c • (D * X) := by
  have h : ∀ v, momentProduct c G Gs Gt v = arrowMoment c G Gs Gt v (0 : Fin 1) := fun v =>
    momentProduct_of_forall_eq (Q := oneArrow) c G Gs Gt v fun e => Subsingleton.elim e 0
  refine ⟨(h 0).trans ?_, (h 1).trans ?_⟩
  · rw [arrowMoment, dif_pos rfl, dif_neg Fin.zero_ne_one.symm]
    rfl
  · rw [arrowMoment, dif_neg Fin.zero_ne_one, dif_pos rfl, targetFactor, dif_neg Fin.zero_ne_one]
    subst hX hD
    rfl

/-- A localised family of matrices of one arrow gives the matrices of an edge. -/
theorem exists_edge_eq_momentProduct {B : Type*} [Ring B] [Algebra ℂ B]
    {G : oneArrow.MatrixFamily ![N, M] B}
    {Gs : ∀ e, Matrix (Fin (![N, M] (oneArrow.s e))) (Fin (![N, M] (oneArrow.s e))) B}
    {Gt : ∀ e, Matrix (Fin (![N, M] (oneArrow.t e))) (Fin (![N, M] (oneArrow.t e))) B}
    (h : IsLocalizedFamily q G Gs Gt) :
    ∃ (X : Matrix (Fin N) (Fin M) B) (D : Matrix (Fin M) (Fin N) B) (F : Matrix (Fin N) (Fin N) B),
      IsEdgePair q X D ∧ (1 + ((q : ℂ) - ↑q⁻¹) • (X * D)) * F = 1 ∧
        F * (1 + ((q : ℂ) - ↑q⁻¹) • (X * D)) = 1 ∧
        momentProduct ((q : ℂ) - ↑q⁻¹) G Gs Gt (0 : Fin 2) = F ∧
        momentProduct ((q : ℂ) - ↑q⁻¹) G Gs Gt (1 : Fin 2) = 1 + ((q : ℂ) - ↑q⁻¹) • (D * X) := by
  have h₁ := h.source_mul (0 : Fin 1)
  have h₂ := h.mul_source (0 : Fin 1)
  rw [sourceFactor, dif_neg Fin.zero_ne_one] at h₁ h₂
  exact ⟨_, _, _, h.edge (0 : Fin 1) Fin.zero_ne_one, h₁, h₂,
    momentProduct_oneArrow _ Gs Gt rfl rfl⟩

/-- The matrices of an arrow are the moment matrices of a representation. -/
theorem exists_momentValue_of_edge {B : Type*} [Ring B] [Algebra ℂ B]
    {X : Matrix (Fin N) (Fin M) B} {D : Matrix (Fin M) (Fin N) B} {F : Matrix (Fin N) (Fin N) B}
    (h : IsEdgePair q X D) (h₁ : (1 + ((q : ℂ) - ↑q⁻¹) • (X * D)) * F = 1)
    (h₂ : F * (1 + ((q : ℂ) - ↑q⁻¹) • (X * D)) = 1) :
    ∃ π : DetLocalizedQuantumQuiverAlgebra q oneArrow ![N, M] →ₐ[ℂ] B,
      momentValue π (0 : Fin 2) = F ∧
        momentValue π (1 : Fin 2) = 1 + ((q : ℂ) - ↑q⁻¹) • (D * X) := by
  obtain ⟨U, hU, hU'⟩ : ∃ U, (1 + ((q : ℂ) - ↑q⁻¹) • (D * X)) * U = 1 ∧
      U * (1 + ((q : ℂ) - ↑q⁻¹) • (D * X)) = 1 := by
    refine isUnit_iff_exists.1 ?_
    rw [← Matrix.mul_smul]
    refine isUnit_one_add_mul_swap ?_
    rw [Matrix.smul_mul]
    exact ⟨⟨_, _, h₁, h₂⟩, rfl⟩
  let G : oneArrow.MatrixFamily ![N, M] B := fun
    | .inl _ => X
    | .inr _ => D
  have hG : IsLocalizedFamily q G (fun _ => F) (fun _ => U) := by
    refine ⟨⟨fun e he => absurd he Fin.zero_ne_one, fun _ _ => h,
      fun x y hxy => absurd (Subsingleton.elim (α := Fin 1) _ _) hxy.ne⟩, fun e => ?_, fun e => ?_,
      fun e => ?_, fun e => ?_⟩
    · rw [sourceFactor, dif_neg Fin.zero_ne_one]
      exact h₁
    · rw [sourceFactor, dif_neg Fin.zero_ne_one]
      exact h₂
    · rw [targetFactor, dif_neg Fin.zero_ne_one]
      exact hU
    · rw [targetFactor, dif_neg Fin.zero_ne_one]
      exact hU'
  obtain ⟨π, -, hπ⟩ := exists_algHom_of_isLocalizedFamily hG
  obtain ⟨e₀, e₁⟩ := momentProduct_oneArrow ((q : ℂ) - ↑q⁻¹) (G := G) (fun _ => F) (fun _ => U) rfl
    rfl
  exact ⟨π, (hπ 0).trans e₀, (hπ 1).trans e₁⟩

include hℓ hℓ1 hq in
/-- The value of the product of the two quantum determinants of an arrow is that where the corner
blocks of both moment matrices are invertible. -/
theorem hasEdgeQDet_of_forall_hasCorners
    (H : ∀ r : ℕ, r ≠ 0 → ∀ (X : Matrix (Fin N) (Fin M) (Matrix (Fin r) (Fin r) ℂ))
      (D : Matrix (Fin M) (Fin N) (Matrix (Fin r) (Fin r) ℂ))
      (F : Matrix (Fin N) (Fin N) (Matrix (Fin r) (Fin r) ℂ)), IsEdgePair q X D →
      (1 + ((q : ℂ) - ↑q⁻¹) • (X * D)) * F = 1 → F * (1 + ((q : ℂ) - ↑q⁻¹) • (X * D)) = 1 →
      HasCorners F → HasCorners (1 + ((q : ℂ) - ↑q⁻¹) • (D * X)) →
        reflectionQDet q F * reflectionQDet q (1 + ((q : ℂ) - ↑q⁻¹) • (D * X)) =
          algebraMap ℂ _ ((q : ℂ) ^ (2 * (N * M)))) : HasEdgeQDet q N M := by
  have key : reflectionQDet q (DetLocalizedQuantumQuiverAlgebra.momentMap q oneArrow ![N, M]
      (0 : Fin 2)) * reflectionQDet q (DetLocalizedQuantumQuiverAlgebra.momentMap q oneArrow ![N, M]
        (1 : Fin 2)) = algebraMap ℂ _ ((q : ℂ) ^ (2 * (N * M))) := by
    refine sub_eq_zero.1 (eq_zero_of_forall_point hℓ hℓ1 hq one_ne_zero fun r ρ x hr hx hc _ => ?_)
    rw [map_sub, map_mul, map_reflectionQDet, map_reflectionQDet, AlgHom.commutes, sub_eq_zero]
    obtain ⟨X, D, F, h, h₁, h₂, e₀, e₁⟩ := exists_edge_eq_momentProduct
      ((DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := oneArrow)
        (d := ![N, M])).map ρ)
    replace e₀ := (DetLocalizedQuantumQuiverAlgebra.map_momentMap (Q := oneArrow) (d := ![N, M]) ρ
      (0 : Fin 2)).trans e₀
    replace e₁ := (DetLocalizedQuantumQuiverAlgebra.map_momentMap (Q := oneArrow) (d := ![N, M]) ρ
      (1 : Fin 2)).trans e₁
    have c₀ := hc (0 : Fin 2)
    have c₁ := hc (1 : Fin 2)
    exact (congrArg₂ (· * ·) (congrArg (reflectionQDet q) e₀)
      (congrArg (reflectionQDet q) e₁)).trans (H r hr X D F h h₁ h₂ ((congrArg HasCorners e₀).mp c₀)
        ((congrArg HasCorners e₁).mp c₁))
  intro B _ _ X D F h h₁ h₂
  obtain ⟨π, e₀, e₁⟩ := exists_momentValue_of_edge h h₁ h₂
  have e := congrArg π key
  rw [map_mul, map_reflectionQDet, map_reflectionQDet, AlgHom.commutes] at e
  rwa [← e₀, ← e₁]

include hℓ hℓ1 hq in
/-- The quantum determinant of the moment matrix of a loop has the value that it has where the
corner blocks of the second matrix and of the moment matrix are invertible. -/
theorem hasLoopQDet_of_forall_hasCorners
    (H : ∀ r : ℕ, r ≠ 0 → ∀ A D A' D' : Matrix (Fin N) (Fin N) (Matrix (Fin r) (Fin r) ℂ),
      IsLoopPair q A D → A * A' = 1 → A' * A = 1 → D * D' = 1 → D' * D = 1 → HasCorners D →
      HasCorners (D * A' * D' * A) → reflectionQDet q (D * A' * D' * A) =
        algebraMap ℂ _ ((q : ℂ) ^ (2 * (N * N)))) : HasLoopQDet q N := by
  have hg : cornerMinors (loopSnd N) ≠ 0 := fun h => by
    obtain ⟨φ, -, h₂⟩ := exists_map_loopFst (N := N) (B := ℂ) isUnit_one isUnit_one
    have e := map_cornerMinors φ.toRingHom (loopSnd N)
    rw [h, map_zero] at e
    exact (isUnit_cornerMinors.2 ((congrArg HasCorners h₂).mpr hasCorners_one)).ne_zero e.symm
  obtain ⟨fA, fD, -, hAD, -, hμ, hCD, -⟩ := exists_loopHoms (N := N) hℓ hℓ1 hq
  have key : reflectionQDet q (DetLocalizedQuantumQuiverAlgebra.momentMap q oneLoop (fun _ => N)
      (0 : Fin 1)) = algebraMap ℂ _ ((q : ℂ) ^ (2 * (N * N))) := by
    refine sub_eq_zero.1 (eq_zero_of_forall_point hℓ hℓ1 hq hg fun r ρ x hr hx hc hxg => ?_)
    have : NeZero r := ⟨hr⟩
    rw [map_sub, map_reflectionQDet, AlgHom.commutes, sub_eq_zero]
    have e := congrArg (fun M => M.map ρ) hμ
    simp only [Matrix.map_mul] at e
    have c₀ := hc (0 : Fin 1)
    refine (congrArg (reflectionQDet q) e).trans (H r hr _ _ _ _ (isLoopPair_map hAD ρ)
      (map_reflGen_mul (ρ.comp fA)) (map_reflInv_mul (ρ.comp fA)) (map_reflGen_mul (ρ.comp fD))
      (map_reflInv_mul (ρ.comp fD)) ((hasCorners_comp_iff hℓ hℓ1 hq hx hCD).2 ?_)
      ((congrArg HasCorners e).mp c₀))
    exact isUnit_cornerMinors.1 (isUnit_iff_ne_zero.2 ((map_cornerMinors x.toRingHom _).symm ▸ hxg))
  intro B _ _ A D A' D' h h₁ h₂ h₃ h₄
  have hs : ∀ e, sourceFactor ((q : ℂ) - ↑q⁻¹) (loopFamily A D) e = A := fun e => dif_pos rfl
  have ht : ∀ e, targetFactor ((q : ℂ) - ↑q⁻¹) (loopFamily A D) e = D := fun e => dif_pos rfl
  obtain ⟨π, -, hπ⟩ := exists_algHom_of_isLocalizedFamily (q := q) (Q := oneLoop)
    (G := loopFamily A D) (Gs := fun _ => A') (Gt := fun _ => D')
    { loop := fun _ _ => h
      edge := fun _ he => absurd rfl he
      braid := fun x y hxy => absurd (Subsingleton.elim (α := Fin 1) _ _) hxy.ne
      source_mul := fun e => (congrArg (· * A') (hs e)).trans h₁
      mul_source := fun e => (congrArg (A' * ·) (hs e)).trans h₂
      target_mul := fun e => (congrArg (· * D') (ht e)).trans h₃
      mul_target := fun e => (congrArg (D' * ·) (ht e)).trans h₄ }
  have e := momentProduct_of_forall_eq (Q := oneLoop) ((q : ℂ) - ↑q⁻¹) (loopFamily A D)
    (fun _ => A') (fun _ => D') 0 fun e => Subsingleton.elim e 0
  rw [arrowMoment, dif_pos rfl, dif_pos rfl, hs, ht] at e
  refine (congrArg (reflectionQDet q) ((hπ 0).trans e)).symm.trans ?_
  rw [← map_reflectionQDet, ← AlgHom.commutes π]
  exact congrArg π key

end OneArrowPoints

end FurtherProofs.QuiverAzumaya
