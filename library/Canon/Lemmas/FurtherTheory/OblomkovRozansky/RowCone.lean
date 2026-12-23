/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Cone
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.GeneratorProjection
import Canon.OblomkovRozansky.KoszulMatrices.Twist

/-!
# A Koszul matrix as a cone

Let two functions `f` and `g` be fixed by the radicals.  The matrices with the rows `[f ξ | g]` and
`[g ξ | f]`, the other rows being equal, have an odd operator from the first to the second, whose
cone is the matrix with the row `[ξ | f g]`.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky

namespace FurtherTheory

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {a b : ι → S.Point → ℂ} {ξ f g κ : S.Point → ℂ} {cX cY cC : ι → EquivGroup G n ℓ →* ℂˣ} {p q : ι}
  {r : Root n ℓ}

/-- The operator from the row `[f ξ | g]` to the row `[g ξ | f]`. -/
def rowOperator (ξ κ : S.Point → ℂ) (p q : ι) (r : Root n ℓ) :
    S.Field (ExteriorAlgebra ℂ (ι → ℂ)) (ExteriorAlgebra ℂ (ι → ℂ)) :=
  Forms.single ∅ (fun z => genContract q - ξ z • genMul q) +
    Forms.single {r} fun z => -κ z • generatorChange p q

omit [Fintype ι] in
theorem rowOperator_empty (z : S.Point) :
    rowOperator ξ κ p q r ∅ z = genContract q - ξ z • genMul q := by
  simp [rowOperator, Forms.single]

omit [Fintype ι] in
theorem rowOperator_of_ne {T : Finset (Root n ℓ)} (hT : T ≠ ∅) (z : S.Point) :
    rowOperator ξ κ p q r T z = if T = {r} then -κ z • generatorChange p q else 0 := by
  rw [rowOperator, Pi.add_apply, Pi.add_apply, Forms.single_apply_ne hT, Pi.zero_apply, zero_add]
  split_ifs with h
  · rw [h, Forms.single_apply_self]
  · rw [Forms.single_apply_ne h, Pi.zero_apply]

omit [Fintype ι] in
theorem rowOperator_ne_zero (z : S.Point) : rowOperator ξ κ p q r ∅ z ≠ 0 := fun h => by
  have h1 := LinearMap.congr_fun (rowOperator_empty (ξ := ξ) (κ := κ) (p := p) (q := q) (r := r) z)
    (genMul q 1)
  have h2 : genContract q (1 : ExteriorAlgebra ℂ (ι → ℂ)) = 0 :=
    CliffordAlgebra.contractLeft_one _ _
  rw [h] at h1
  simp [h2] at h1

theorem isHomogeneous_rowOperator
    (hC : IsInvariantMatrix F (Function.update a q ξ) (Function.update b q (f * g)) cC κ p q r)
    (hXC : ∀ k ≠ q, cX k = cC k) (hYC : ∀ k ≠ q, cY k = cC k) {ψ : EquivGroup G n ℓ →* ℂˣ}
    (hψ : ∀ s, cC q (strongIncl G n ℓ s) = ψ (strongIncl G n ℓ s) * cY q (strongIncl G n ℓ s))
    (hψ' : ∀ s, cX q (strongIncl G n ℓ s) = s.2.2.2 * ψ (strongIncl G n ℓ s)) {ρ}
    (hρ : ∀ h v, ρ h v = (ψ h : ℂ) • exteriorRep cY h v) :
    S.IsHomogeneous (exteriorRep cX) CliffordAlgebra.involute.toLinearMap ρ
      CliffordAlgebra.involute.toLinearMap 1 (rowOperator ξ κ p q r) := by
  have hXY : ∀ h, ∀ k ≠ q, cX k h = cY k h := fun h k hk => by rw [hXC k hk, hYC k hk]
  have hmul : ∀ h v, genMul q (exteriorRep cX h v) =
      (cY q h : ℂ)⁻¹ • exteriorRep cY h (genMul q v) := fun h v => by
    rw [← genMul_exteriorRep v (hXY h), inv_smul_smul₀ (Units.ne_zero _)]
  have hξ : ξ ∈ S.ring := by simpa using hC.left_mem q
  have hw : ∀ s z, ξ (strongIncl G n ℓ s • z) =
      s.2.2.2 * (ψ (strongIncl G n ℓ s) * cY q (strongIncl G n ℓ s)) * ξ z := fun s z => by
    simpa [hψ] using hC.left_weight q s z
  refine BorelSpace.IsHomogeneous.add (isHomogeneous_single (fun v => ?_) (fun z v => ?_)
    fun s z v => ?_) (isHomogeneous_single (fun v => ?_) (fun z v => ?_) fun s z v => ?_)
  · exact sub_mem (const_mem_regularMaps _) (smul_vec_mem_regularMaps hξ _)
  · simp [involute_genMul, involute_genContract]
    abel
  · rw [hρ]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, hmul, genContract_exteriorRep v (hXY _),
      hw, hψ', map_sub, map_smul, smul_sub, smul_smul]
    congr 2
    · simp
    · simp
      field_simp
  · exact smul_vec_mem_regularMaps (neg_mem hC.change_mem) _
  · simpa using congrArg (-κ z • ·) (involute_generatorChange p q v)
  · have h1 := hC.change_weight s z
    rw [hψ, ← hXC p hC.ne] at h1
    rw [hρ]
    simp only [LinearMap.smul_apply, generatorChange_eq, map_smul, hmul, smul_smul,
      genContract_exteriorRep v fun k (_ : k ≠ p) => rfl]
    congr 1
    rw [Units.val_mul] at h1
    field_simp
    linear_combination -h1

omit [Fintype ι] [DecidableEq ι] in
theorem genContract_comm (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    genContract p (genContract q v) = -genContract q (genContract p v) :=
  CliffordAlgebra.contractLeft_comm _ _ _

/-- The Koszul differential with its row at `q` apart, and its relations. -/
theorem exists_row (a b : ι → S.Point → ℂ) (hpq : p ≠ q) :
    ∃ K : S.Point → ExteriorAlgebra ℂ (ι → ℂ) →ₗ[ℂ] ExteriorAlgebra ℂ (ι → ℂ),
      (∀ (x y : S.Point → ℂ) z v, koszulMap (fun k => Function.update a q x k z)
        (fun k => Function.update b q y k z) v = K z v + x z • genMul q v + y z • genContract q v) ∧
      (∀ z v, K z (genMul q v) = -genMul q (K z v)) ∧
      (∀ z v, K z (genContract q v) = -genContract q (K z v)) ∧
      ∀ z v, K z (genContract p v) = a p z • v - genContract p (K z v) := by
  have h : ∀ (a : ι → S.Point → ℂ) x z, (fun k => Function.update a q x k z) =
      Function.update (fun k => a k z) q (x z) := fun a x z => funext fun k => by
    rcases eq_or_ne k q with rfl | hk
    · simp
    · simp [hk]
  refine ⟨fun z => koszulMap (Function.update (fun k => a k z) q 0)
    (Function.update (fun k => b k z) q 0), fun x y z v => ?_, fun z v => ?_, fun z v => ?_,
    fun z v => ?_⟩
  · rw [h, h, koszulMap_update]
  · simp [koszulMap_genMul]
  · simp [koszulMap_genContract]
  · simp [koszulMap_genContract, hpq]

/-- The derivative of a vector minus a function times a vector, where the radicals fix both. -/
theorem lie_sub_smul {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} (hρ : IsRationalRep R₀ ρ) {t : Root n ℓ}
    (hfix : ∀ x w, ρ (rootSubgroup t x) w = w) {φ : S.Point → ℂ} (hφ : φ ∈ S.ring) (w w' : W) :
    S.lie ρ t (fun z => w - φ z • w') =
      fun z => -(S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) t φ z • w') := by
  have h1 : S.lie ρ t (fun _ => w) = 0 := by
    rw [BorelSpace.lie, show (fun x => S.mapRep ρ (rootSubgroup t x) fun _ => w) =
      fun _ => fun _ => w from funext fun x => funext fun y => by simp [hfix]]
    exact curveDeriv_const _
  have h2 := lie_smul_fixed (ρ := ρ) (r := t) (w := -w') (fun x => hfix x _) hφ
  have h3 := BorelSpace.lie_add hρ t (S := S) (f := fun _ => w) (g := fun z => φ z • -w')
    (const_mem_regularMaps w) (smul_vec_mem_regularMaps hφ _)
  rw [h1, h2, zero_add] at h3
  refine Eq.trans ?_ (h3.trans (funext fun z => smul_neg _ _))
  congr 1
  funext z
  simp [sub_eq_add_neg]

theorem act_rowOperator_total
    (hX : IsInvariantMatrix F (Function.update a q (f * ξ)) (Function.update b q g) cX (f * κ) p q
      r)
    (hC : IsInvariantMatrix F (Function.update a q ξ) (Function.update b q (f * g)) cC κ p q r)
    {ρ : Representation ℂ (EquivGroup G n ℓ) (ExteriorAlgebra ℂ (ι → ℂ))} (hρ : IsRationalRep R₀ ρ)
    (hfix : ∀ t x w, ρ (rootSubgroup t x) w = w) (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    S.act CliffordAlgebra.involute.toLinearMap CliffordAlgebra.involute.toLinearMap
        (rowOperator ξ κ p q r) (S.totalOp (exteriorRep cX) CliffordAlgebra.involute.toLinearMap
          (changedField (Function.update a q (f * ξ)) (Function.update b q g) (f * κ) p q r)
          (Forms.single ∅ fun _ => v)) +
      S.totalOp ρ CliffordAlgebra.involute.toLinearMap
        (changedField (Function.update a q (g * ξ)) (Function.update b q f) (g * κ) p q r)
        (S.act CliffordAlgebra.involute.toLinearMap CliffordAlgebra.involute.toLinearMap
          (rowOperator ξ κ p q r) (Forms.single ∅ fun _ => v)) = 0 := by
  have hξ : ξ ∈ S.ring := by simpa using hC.left_mem q
  have hinv : ∀ w : ExteriorAlgebra ℂ (ι → ℂ), (CliffordAlgebra.involute.toLinearMap :
      ExteriorAlgebra ℂ (ι → ℂ) →ₗ[ℂ] _) ((CliffordAlgebra.involute.toLinearMap :
        ExteriorAlgebra ℂ (ι → ℂ) →ₗ[ℂ] _) w) = w := CliffordAlgebra.involute_involute
  have hodd : ∀ z (w : ExteriorAlgebra ℂ (ι → ℂ)), CliffordAlgebra.involute.toLinearMap
      ((genContract q - ξ z • genMul q) w) =
        -(genContract q - ξ z • genMul q) (CliffordAlgebra.involute.toLinearMap w) := fun z w => by
    simp [involute_genMul, involute_genContract]
    abel
  have hl : ∀ t, S.lie ρ t (fun z => (genContract q - ξ z • genMul q) v) = fun z =>
      -(S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) t ξ z • genMul q v) := fun t =>
    lie_sub_smul hρ (hfix t) hξ _ _
  have hξ' : ∀ t, S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) t ξ =
      if t = r then -(κ * a p) else 0 := fun t => by
    have h := hC.left_lie t q
    simpa [hC.ne] using h
  obtain ⟨K, hK, hE, hI, hJ⟩ := exists_row a b hC.ne
  have h2 : S.act CliffordAlgebra.involute.toLinearMap CliffordAlgebra.involute.toLinearMap
      (rowOperator ξ κ p q r) (Forms.single ∅ fun _ => v) =
        Forms.single ∅ (fun z => (genContract q - ξ z • genMul q) v) +
          Forms.single {r} fun z => -κ z • generatorChange p q v := by
    rw [const_eq_two r v, rowOperator, act_two hinv hodd]
    simp
  have lw : ∀ t ≠ r, S.lie ρ t (fun z => -κ z • generatorChange p q v) = 0 := fun t ht => by
    refine (lie_smul_fixed (hfix t · _) (neg_mem hC.change_mem)).trans ?_
    have h := BorelSpace.lie_smul isRationalRep_trivial t (-1) (regularMaps_complex.2 hC.change_mem)
    rw [hC.change_lie t ht, smul_zero, neg_one_smul] at h
    funext z
    simp [h]
  have hu : (fun z => (genContract q - ξ z • genMul q) v) ∈
      regularMaps S.ring (ExteriorAlgebra ℂ (ι → ℂ)) :=
    sub_mem (const_mem_regularMaps _) (smul_vec_mem_regularMaps hξ _)
  have hw : (fun z => -κ z • generatorChange p q v) ∈
      regularMaps S.ring (ExteriorAlgebra ℂ (ι → ℂ)) :=
    smul_vec_mem_regularMaps (neg_mem hC.change_mem) _
  rw [h2, hX.total_const, rowOperator, act_two hinv hodd, changedField,
    totalOp_two hρ hinv hC.simple (fun z w => involute_koszulMap _ _ w) hu hw
      (fun t ht => by rw [hl, hξ', if_neg ht]; simp; rfl) lw, hl, hξ', if_pos rfl]
  funext T z
  rcases eq_or_ne T ∅ with rfl | h0
  · simp [Forms.single, hK, hE, hI]
    module
  rcases eq_or_ne T {r} with rfl | h1
  · simp [Forms.single, hK, hE, hI, hJ, generatorChange_eq, genContract_genMul_of_ne _ hC.ne,
      genContract_comm (p := p) (q := q)]
    module
  · simp [Forms.single_apply_ne h0, Forms.single_apply_ne h1]

/-- The projection of the cone to the matrix with the row `[ξ | f g]`. -/
def rowProjection (q : ι) (y : ℂ) :
    ExteriorAlgebra ℂ (ι → ℂ) × ExteriorAlgebra ℂ (ι → ℂ) →ₗ[ℂ] ExteriorAlgebra ℂ (ι → ℂ) :=
  (genContract q ∘ₗ genMul q).coprod (-(y • genContract q ∘ₗ genMul q + genMul q ∘ₗ genContract q))

/-- Its inclusion in the cone. -/
def rowInclusion (q : ι) (x : ℂ) :
    ExteriorAlgebra ℂ (ι → ℂ) →ₗ[ℂ] ExteriorAlgebra ℂ (ι → ℂ) × ExteriorAlgebra ℂ (ι → ℂ) :=
  (genContract q ∘ₗ genMul q + x • genMul q ∘ₗ genContract q).prod (-(genMul q ∘ₗ genContract q))

omit [Fintype ι] in
theorem rowProjection_apply (y : ℂ) (w : ExteriorAlgebra ℂ (ι → ℂ) × ExteriorAlgebra ℂ (ι → ℂ)) :
    rowProjection q y w = genContract q (genMul q w.1) -
      (y • genContract q (genMul q w.2) + genMul q (genContract q w.2)) :=
  (LinearMap.coprod_apply _ _ _).trans (sub_eq_add_neg _ _).symm

omit [Fintype ι] in
theorem rowInclusion_apply (x : ℂ) (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    rowInclusion q x v = (genContract q (genMul q v) + x • genMul q (genContract q v),
      -genMul q (genContract q v)) :=
  rfl

omit [Fintype ι] in
theorem rowProjection_rowInclusion (x y : ℂ) (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    rowProjection q y (rowInclusion q x v) = v := by
  simp [rowProjection_apply, rowInclusion_apply]

omit [Fintype ι] in
theorem involute_rowProjection (y : ℂ)
    (w : ExteriorAlgebra ℂ (ι → ℂ) × ExteriorAlgebra ℂ (ι → ℂ)) :
    CliffordAlgebra.involute (rowProjection q y w) =
      rowProjection q y (CliffordAlgebra.involute w.1, CliffordAlgebra.involute w.2) := by
  simp [rowProjection_apply, involute_genMul, involute_genContract]

omit [Fintype ι] in
theorem involute_rowInclusion (x : ℂ) (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    (CliffordAlgebra.involute (rowInclusion q x v).1,
      CliffordAlgebra.involute (rowInclusion q x v).2) =
        rowInclusion q x (CliffordAlgebra.involute v) := by
  simp [rowInclusion_apply, involute_genMul, involute_genContract]

omit [Fintype ι] in
theorem rowProjection_mem {y : S.Point → ℂ} (hy : y ∈ S.ring)
    (w : ExteriorAlgebra ℂ (ι → ℂ) × ExteriorAlgebra ℂ (ι → ℂ)) :
    (fun z => rowProjection q (y z) w) ∈ regularMaps S.ring (ExteriorAlgebra ℂ (ι → ℂ)) := by
  simp only [rowProjection_apply]
  exact sub_mem (const_mem_regularMaps _)
    (add_mem (smul_vec_mem_regularMaps hy _) (const_mem_regularMaps _))

omit [Fintype ι] in
theorem rowInclusion_mem {x : S.Point → ℂ} (hx : x ∈ S.ring) (v : ExteriorAlgebra ℂ (ι → ℂ)) :
    (fun z => rowInclusion q (x z) v) ∈
      regularMaps S.ring (ExteriorAlgebra ℂ (ι → ℂ) × ExteriorAlgebra ℂ (ι → ℂ)) :=
  mk_mem_regularMaps (add_mem (const_mem_regularMaps _) (smul_vec_mem_regularMaps hx _))
    (const_mem_regularMaps _)

/-- The operators of the cone and its retraction, at a point. -/
theorem row_retraction (a b : ι → S.Point → ℂ) (ξ f g κ : S.Point → ℂ) (hpq : p ≠ q)
    (T : Finset (Root n ℓ)) (z : S.Point) :
    let DX := changedField (Function.update a q (f * ξ)) (Function.update b q g) (f * κ) p q r T z
    let DY := changedField (Function.update a q (g * ξ)) (Function.update b q f) (g * κ) p q r T z
    let DC := changedField (Function.update a q ξ) (Function.update b q (f * g)) κ p q r T z
    let D := (DX ∘ₗ LinearMap.fst ℂ _ _).prod
      (rowOperator ξ κ p q r T z ∘ₗ LinearMap.fst ℂ _ _ + DY ∘ₗ LinearMap.snd ℂ _ _)
    (∀ w, rowProjection q (g z) (D w) = DC (rowProjection q (g z) w)) ∧
      (∀ v, rowInclusion q (f z) (DC v) = D (rowInclusion q (f z) v)) ∧
      ∀ w, D (genMul q w.2, 0) + (-1 : ℂ) ^ T.card • (genMul q (D w).2, 0) =
        if T = ∅ then w - rowInclusion q (f z) (rowProjection q (g z) w) else 0 := by
  intro DX DY DC D
  obtain ⟨K, hK, hE, hI, hJ⟩ := exists_row a b hpq
  have hJE := fun v => genContract_genMul_of_ne v hpq
  have hJI := fun v => genContract_comm (p := p) (q := q) v
  rcases eq_or_ne T ∅ with rfl | h0
  · refine ⟨fun w => ?_, fun v => Prod.ext ?_ ?_, fun w => Prod.ext ?_ ?_⟩ <;>
      simp [DX, DY, DC, D, changedField_empty, rowOperator_empty, rowProjection, rowInclusion, hK,
        hE, hI] <;>
      module
  rcases eq_or_ne T {r} with rfl | h1
  · refine ⟨fun w => ?_, fun v => Prod.ext ?_ ?_, fun w => Prod.ext ?_ ?_⟩ <;>
      simp [DX, DY, DC, D, changedField_of_ne, rowOperator_of_ne, rowProjection, rowInclusion,
        generatorChange_eq, hJE, hJI] <;>
      module
  · simp [DX, DY, DC, D, changedField_of_ne, rowOperator_of_ne, h0, h1, Prod.mk_zero_zero]

/-- The matrix with the row `[ξ | f g]` is the cone of an operator from that with the row
`[f ξ | g]` to that with the row `[g ξ | f]`, twisted by the character `ψ`. -/
theorem exists_cone_iso
    (hX : IsInvariantMatrix F (Function.update a q (f * ξ)) (Function.update b q g) cX (f * κ) p q
      r)
    (hY : IsInvariantMatrix F (Function.update a q (g * ξ)) (Function.update b q f) cY (g * κ) p q
      r)
    (hC : IsInvariantMatrix F (Function.update a q ξ) (Function.update b q (f * g)) cC κ p q r)
    (hXC : ∀ k ≠ q, cX k = cC k) (hYC : ∀ k ≠ q, cY k = cC k)
    (hf : ∀ (t : Root n ℓ) x z, f (rootSubgroup (G := G) t x • z) = f z)
    (hg : ∀ (t : Root n ℓ) x z, g (rootSubgroup (G := G) t x • z) = g z)
    {ψ : EquivGroup G n ℓ →* ℂˣ} (hψ : (fun h => (ψ h : ℂ)) ∈ equivGroupRing R₀ n ℓ)
    (hCY : ∀ s, cC q (strongIncl G n ℓ s) = ψ (strongIncl G n ℓ s) * cY q (strongIncl G n ℓ s))
    (hX' : ∀ s, cX q (strongIncl G n ℓ s) = s.2.2.2 * ψ (strongIncl G n ℓ s)) :
    ∃ h h', Nonempty ((Quotient.functor EquivariantFactorization.homotopic).obj
      (cone (X := changedKoszul hX) (Y := (characterTwist ψ hψ).obj (changedKoszul hY))
        (rowOperator ξ κ p q r) h h') ≅
        (Quotient.functor EquivariantFactorization.homotopic).obj (changedKoszul hC)) := by
  let ρ : Representation ℂ (EquivGroup G n ℓ) (ExteriorAlgebra ℂ (ι → ℂ)) :=
    ((characterTwist ψ hψ).obj (changedKoszul hY)).rep
  have hρ : ∀ h v, ρ h v = (ψ h : ℂ) • exteriorRep cY h v := fun _ _ => rfl
  have hfixX := exteriorRep_rootSubgroup hX.character_mem
  have hfixC := exteriorRep_rootSubgroup hC.character_mem
  have hfix : ∀ t x v, ρ (rootSubgroup t x) v = v := fun t x v => by
    rw [hρ, character_rootSubgroup hψ, exteriorRep_rootSubgroup hY.character_mem, Units.val_one,
      one_smul]
  refine ⟨isHomogeneous_rowOperator hC hXC hYC hCY hX' hρ, act_rowOperator_total hX hC
    ((characterTwist ψ hψ).obj (changedKoszul hY)).rational hfix, ?_⟩
  have hXY : ∀ h, ∀ k ≠ q, cX k h = cY k h := fun h k hk => by rw [hXC k hk, hYC k hk]
  have hE : ∀ s v, genMul q (ρ (strongIncl G n ℓ s) v) =
      (s.2.2.2 : ℂ)⁻¹ • exteriorRep cX (strongIncl G n ℓ s) (genMul q v) := fun s v => by
    rw [hρ, map_smul, ← genMul_exteriorRep v fun k hk => (hXY _ k hk).symm, smul_smul, hX']
    congr 1
    simp
  have hretr := row_retraction a b ξ f g κ hC.ne (r := r)
  let Z := cone (X := changedKoszul hX) (Y := (characterTwist ψ hψ).obj (changedKoszul hY))
    (rowOperator ξ κ p q r) (isHomogeneous_rowOperator hC hXC hYC hCY hX' hρ)
    (act_rowOperator_total hX hC
      ((characterTwist ψ hψ).obj (changedKoszul hY)).rational hfix)
  have hgr : g ∈ S.ring := by simpa using hX.right_mem q
  have hfr : f ∈ S.ring := by simpa using hY.right_mem q
  have hgw : ∀ s z, ψ (strongIncl G n ℓ s) * g (strongIncl G n ℓ s • z) = g z := fun s z => by
    have h := hX.right_weight q s z
    rw [Function.update_self, hX', Units.val_mul, mul_assoc] at h
    exact mul_left_cancel₀ (Units.ne_zero _) h
  have hfw : ∀ s z, f (strongIncl G n ℓ s • z) * cC q (strongIncl G n ℓ s) =
      cX q (strongIncl G n ℓ s) * f z := fun s z => by
    have h := hY.right_weight q s z
    rw [Function.update_self] at h
    rw [hCY, hX', Units.val_mul, Units.val_mul]
    linear_combination (ψ (strongIncl G n ℓ s) : ℂ) * h
  have hXC' : ∀ h, ∀ k ≠ q, cX k h = cC k h := fun h k hk => by rw [hXC k hk]
  have hYC' : ∀ h, ∀ k ≠ q, cY k h = cC k h := fun h k hk => by rw [hYC k hk]
  have hPs : ∀ s z (w : ExteriorAlgebra ℂ (ι → ℂ) × ExteriorAlgebra ℂ (ι → ℂ)),
      rowProjection q (g (strongIncl G n ℓ s • z))
          (exteriorRep cX (strongIncl G n ℓ s) w.1, ρ (strongIncl G n ℓ s) w.2) =
        exteriorRep cC (strongIncl G n ℓ s) (rowProjection q (g z) w) := fun s z w => by
    rw [rowProjection_apply, rowProjection_apply, hρ, map_smul, map_smul, map_smul, map_smul,
      genContract_genMul_exteriorRep _ (hXC' _), genContract_genMul_exteriorRep _ (hYC' _),
      genMul_genContract_exteriorRep _ (hYC' _), smul_smul, smul_smul, mul_comm (g _), hgw, hCY,
      Units.val_mul, mul_div, div_self (by simp), one_smul, map_sub, map_add, map_smul]
  have hIs : ∀ s z (v : ExteriorAlgebra ℂ (ι → ℂ)),
      rowInclusion q (f (strongIncl G n ℓ s • z)) (exteriorRep cC (strongIncl G n ℓ s) v) =
        (exteriorRep cX (strongIncl G n ℓ s) (rowInclusion q (f z) v).1,
          ρ (strongIncl G n ℓ s) (rowInclusion q (f z) v).2) := fun s z v => by
    rw [rowInclusion_apply, rowInclusion_apply, hρ,
      genContract_genMul_exteriorRep _ fun k hk => (hXC' _ k hk).symm]
    refine Prod.ext ?_ ?_
    · rw [genMul_genContract_exteriorRep _ fun k hk => (hXC' _ k hk).symm, smul_smul, mul_div, hfw,
        mul_div_cancel_left₀ _ (Units.ne_zero _), map_add, map_smul]
    · rw [genMul_genContract_exteriorRep _ fun k hk => (hYC' _ k hk).symm, hCY, Units.val_mul,
        mul_div_cancel_right₀ _ (Units.ne_zero _), map_neg, smul_neg]
  have hPr : ∀ (t : Root n ℓ) x z (w : ExteriorAlgebra ℂ (ι → ℂ) × ExteriorAlgebra ℂ (ι → ℂ)),
      rowProjection q (g (rootSubgroup (G := G) t x • z))
          (exteriorRep cX (rootSubgroup t x) w.1, ρ (rootSubgroup t x) w.2) =
        exteriorRep cC (rootSubgroup t x) (rowProjection q (g z) w) := fun t x z w => by
    rw [hg, hfixX, hfix, hfixC]
  have hIr : ∀ (t : Root n ℓ) x z (v : ExteriorAlgebra ℂ (ι → ℂ)),
      rowInclusion q (f (rootSubgroup (G := G) t x • z)) (exteriorRep cC (rootSubgroup t x) v) =
        (exteriorRep cX (rootSubgroup t x) (rowInclusion q (f z) v).1,
          ρ (rootSubgroup t x) (rowInclusion q (f z) v).2) := fun t x z v => by
    rw [hf, hfixX, hfix, hfixC]
  let P : Z ⟶ changedKoszul hC := EquivariantFactorization.pointwiseHom
    (fun z => rowProjection q (g z)) (fun w => rowProjection_mem hgr w)
    (fun z w => involute_rowProjection (g z) w) hPs hPr fun T z w => (hretr T z).1 w
  let I : changedKoszul hC ⟶ Z := EquivariantFactorization.pointwiseHom
    (fun z => rowInclusion q (f z)) (fun v => rowInclusion_mem hfr v)
    (fun z v => involute_rowInclusion (f z) v) hIs hIr fun T z w => (hretr T z).2.1 w
  have hs : ∀ w : ExteriorAlgebra ℂ (ι → ℂ) × ExteriorAlgebra ℂ (ι → ℂ),
      (CliffordAlgebra.involute (genMul q w.2), CliffordAlgebra.involute 0) =
        -(genMul q (CliffordAlgebra.involute w.2), (0 : ExteriorAlgebra ℂ (ι → ℂ))) := fun w => by
    simp [involute_genMul]
  have ht : ∀ s (w : ExteriorAlgebra ℂ (ι → ℂ) × ExteriorAlgebra ℂ (ι → ℂ)),
      (genMul q (ρ (strongIncl G n ℓ s) w.2), (0 : ExteriorAlgebra ℂ (ι → ℂ))) =
        (s.2.2.2 : ℂ)⁻¹ • (exteriorRep cX (strongIncl G n ℓ s) (genMul q w.2),
          ρ (strongIncl G n ℓ s) 0) := fun s w => by
    simp [hE]
  have hr : ∀ (t : Root n ℓ) x (w : ExteriorAlgebra ℂ (ι → ℂ) × ExteriorAlgebra ℂ (ι → ℂ)),
      (genMul q (ρ (rootSubgroup t x) w.2), (0 : ExteriorAlgebra ℂ (ι → ℂ))) =
        (exteriorRep cX (rootSubgroup t x) (genMul q w.2), ρ (rootSubgroup t x) 0) :=
    fun t x w => by rw [hfix, hfixX, map_zero]
  exact EquivariantFactorization.nonempty_iso_of_pointwiseRetract P I rfl rfl
    (fun z w => rowProjection_rowInclusion _ _ w)
    (fun _ => (genMul q ∘ₗ LinearMap.snd ℂ _ _).prod 0) (fun w => const_mem_regularMaps _)
    (fun z w => hs w) (fun s z w => ht s w) (fun t x z w => hr t x w)
    fun T z w => (hretr T z).2.2 w

end FurtherTheory
