/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologyInclusion
import Canon.Lemmas.LanglandsStatement.Satake.CellChart
import Canon.Lemmas.LanglandsStatement.Satake.JetTranslation

/-!
# Translations by the torus as automorphisms of a large ambient

A translation `t^a` moves the slot `(c, v)` of a weight basis to `(c, v + a(χ c))`. If the weights
of `a` sum to zero in each representation there is a permutation of the slots of a large level `N`
that does this in the degrees `[-N₀, N₀)` and carries the degrees above and below to those above
and below. In the weight bases it is an automorphism of the ambient of level `N`, and it takes the
point of a loop `g` of level `N₀` to that of `t^a g`.

## Main definitions

* `MatrixRealisation.IsSlotShift`: the permutations.
* `MatrixRealisation.slotTranslation`: the automorphism.

## Main results

* `MatrixRealisation.exists_isSlotShift`
* `MatrixRealisation.slotTranslation_loopClosedPoint`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra
open scoped Matrix

namespace LaurentSeries

variable {k : Type*} [Field k] {n : ℕ} {N : ℕ}
  {A A' : Matrix (Fin n) (Fin n) (LaurentSeries k)}

/-- For a lattice in the band of radius `N` membership of a vector only depends on its
coefficients in the band and on whether it lies in `bound (-N)`. -/
theorem mulVec_mem_bound_iff_of_agree (h : A * A' = 1) (hA : ∀ i j, A i j ∈ degreeGE (-N : ℤ))
    (hA' : ∀ i j, A' i j ∈ degreeGE (-N : ℤ)) {u u' : Fin n → LaurentSeries k}
    (hlow : u ∈ bound (-N : ℤ) ↔ u' ∈ bound (-N : ℤ))
    (hmid : ∀ c (v : ℤ), -(N : ℤ) ≤ v → v < N → (u c).coeff v = (u' c).coeff v) :
    A' *ᵥ u ∈ bound 0 ↔ A' *ᵥ u' ∈ bound 0 := by
  have key : ∀ {u u' : Fin n → LaurentSeries k},
      (u ∈ bound (-N : ℤ) → u' ∈ bound (-N : ℤ)) →
      (∀ c (v : ℤ), -(N : ℤ) ≤ v → v < N → (u c).coeff v = (u' c).coeff v) →
      A' *ᵥ u ∈ bound 0 → A' *ᵥ u' ∈ bound 0 := by
    intro u u' hlow hmid hu
    have h1 := mulVec_mem_bound hA (q := (-N : ℤ)) (by omega) hu
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] at h1
    have h2 : u - u' ∈ bound (N : ℤ) := fun c v hv => by
      rw [Pi.sub_apply, HahnSeries.coeff_sub, sub_eq_zero]
      rcases lt_or_ge v (-(N : ℤ)) with hv' | hv'
      · rw [h1 c v hv', hlow h1 c v hv']
      · exact hmid c v hv' hv
    have h3 := mulVec_mem_bound hA' (q := (0 : ℤ)) (by omega) h2
    simpa [Matrix.mulVec_sub] using sub_mem hu h3
  exact ⟨key hlow.1 hmid, key hlow.2 fun c v hv hv' => (hmid c v hv hv').symm⟩

/-- Constant matrices with constant inverses keep the bounds. -/
theorem map_mulVec_mem_bound_iff {S S' : Matrix (Fin n) (Fin n) k} (h : S' * S = 1) {m : ℤ}
    (u : Fin n → LaurentSeries k) :
    S.map (algebraMap k (LaurentSeries k)) *ᵥ u ∈ bound m ↔ u ∈ bound m := by
  have hc : ∀ (T : Matrix (Fin n) (Fin n) k) i j,
      (T.map (algebraMap k (LaurentSeries k))) i j ∈ degreeGE (0 : ℤ) := fun T i j v hv => by
    rw [Matrix.map_apply, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
    exact HahnSeries.coeff_single_of_ne hv.ne
  refine ⟨fun hu => ?_, fun hu => mulVec_mem_bound (hc S) (by omega) hu⟩
  have h1 := mulVec_mem_bound (hc S') (q := m) (by omega) hu
  rwa [Matrix.mulVec_mulVec, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mulVec] at h1

end LaurentSeries

namespace LanglandsStatement.MatrixRealisation

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : BorelTorus k H X}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) (a : X →+ ℤ) {N₀ N : ℕ}

/-- A permutation of the slots of level `N` that is the shift by `a` in the degrees `[-N₀, N₀)`
and carries those above and below to those above and below. -/
structure IsSlotShift (N₀ N : ℕ) (σ : ∀ j, Equiv.Perm (ρ.Slots j N)) : Prop where
  /-- In the band it is the shift. -/
  middle : ∀ j (p : ρ.Slots j N), -(N₀ : ℤ) ≤ (p.down.2 : ℕ) - (N : ℤ) →
    ((p.down.2 : ℕ) : ℤ) - N < N₀ → (σ j p).down.1 = p.down.1 ∧
      (((σ j p).down.2 : ℕ) : ℤ) = (p.down.2 : ℕ) + a ((F j).weight p.down.1)
  /-- Above the band it stays above the shifted band. -/
  top : ∀ j (p : ρ.Slots j N), (N₀ : ℤ) ≤ (p.down.2 : ℕ) - (N : ℤ) →
    (N₀ : ℤ) + a ((F j).weight (σ j p).down.1) ≤ ((σ j p).down.2 : ℕ) - (N : ℤ)
  /-- Below the band it stays below the shifted band. -/
  bottom : ∀ j (p : ρ.Slots j N), ((p.down.2 : ℕ) : ℤ) - N < -N₀ →
    (((σ j p).down.2 : ℕ) : ℤ) - N < -(N₀ : ℤ) + a ((F j).weight (σ j p).down.1)

variable {F a}

/-- The preimage of a slot below the shifted band is below the band. -/
theorem IsSlotShift.symm_bottom {σ : ∀ j, Equiv.Perm (ρ.Slots j N)}
    (hσ : IsSlotShift F a N₀ N σ) (j : Fin ρ.count) {q : ρ.Slots j N}
    (hq : ((q.down.2 : ℕ) : ℤ) - N < -(N₀ : ℤ) + a ((F j).weight q.down.1)) :
    ((((σ j).symm q).down.2 : ℕ) : ℤ) - N < -(N₀ : ℤ) := by
  obtain ⟨p, rfl⟩ := (σ j).surjective q
  rw [Equiv.symm_apply_apply]
  by_contra h
  rcases lt_or_ge (((p.down.2 : ℕ) : ℤ) - N) N₀ with h' | h'
  · obtain ⟨e₁, e₂⟩ := hσ.middle j p (by omega) h'
    rw [e₁] at hq
    omega
  · have := hσ.top j p h'
    omega

/-- The slots of the lattice of `t^ν` go to those of `t^(ν + a)`. -/
theorem IsSlotShift.inLatticeSlot_iff {σ : ∀ j, Equiv.Perm (ρ.Slots j N)}
    (hσ : IsSlotShift F a N₀ N σ) {ν : X →+ ℤ}
    (hν : ∀ j c, -(N₀ : ℤ) ≤ ν ((F j).weight c) ∧ ν ((F j).weight c) ≤ N₀) (j : Fin ρ.count)
    (p : ρ.Slots j N) :
    InLatticeSlot (ν + a) (F j).weight N (σ j p) ↔ InLatticeSlot ν (F j).weight N p := by
  simp only [InLatticeSlot, AddMonoidHom.add_apply]
  have h1 := hν j p.down.1
  have h2 := hν j (σ j p).down.1
  rcases lt_or_ge (((p.down.2 : ℕ) : ℤ) - N) (-(N₀ : ℤ)) with h | h
  · have := hσ.bottom j p h
    omega
  rcases lt_or_ge (((p.down.2 : ℕ) : ℤ) - N) N₀ with h' | h'
  · obtain ⟨e₁, e₂⟩ := hσ.middle j p h h'
    rw [e₁]
    omega
  · have := hσ.top j p h'
    omega

variable (F a)

/-- Permutations of slots as above exist when the weights of `a` sum to zero and `N` is large. -/
theorem exists_isSlotShift (hsum : ∀ j, ∑ c, a ((F j).weight c) = 0)
    (hN : ∀ j c, (N₀ : ℤ) + |a ((F j).weight c)| ≤ N) :
    ∃ σ : ∀ j, Equiv.Perm (ρ.Slots j N), IsSlotShift F a N₀ N σ := by
  classical
  suffices h : ∀ j, ∃ σ : Equiv.Perm (ρ.Slots j N), ∀ p : ρ.Slots j N,
      (-(N₀ : ℤ) ≤ (p.down.2 : ℕ) - (N : ℤ) → ((p.down.2 : ℕ) : ℤ) - N < N₀ →
        (σ p).down.1 = p.down.1 ∧
          (((σ p).down.2 : ℕ) : ℤ) = (p.down.2 : ℕ) + a ((F j).weight p.down.1)) ∧
      ((N₀ : ℤ) ≤ (p.down.2 : ℕ) - (N : ℤ) →
        (N₀ : ℤ) + a ((F j).weight (σ p).down.1) ≤ ((σ p).down.2 : ℕ) - (N : ℤ)) ∧
      (((p.down.2 : ℕ) : ℤ) - N < -N₀ →
        (((σ p).down.2 : ℕ) : ℤ) - N < -(N₀ : ℤ) + a ((F j).weight (σ p).down.1)) by
    choose σ hσ using h
    exact ⟨σ, fun j p => (hσ j p).1, fun j p => (hσ j p).2.1, fun j p => (hσ j p).2.2⟩
  intro j
  set b : Fin (ρ.size j) → ℤ := fun c => a ((F j).weight c) with hb
  have hbN : ∀ c, -((N : ℤ) - N₀) ≤ b c ∧ b c ≤ (N : ℤ) - N₀ := fun c => by
    have h := hN j c
    constructor <;> cases abs_cases (a ((F j).weight c)) <;> simp only [b] <;> omega
  let cls : (Fin (ρ.size j) → ℤ) → ρ.Slots j N → Fin 3 := fun w p =>
    if ((p.down.2 : ℕ) : ℤ) - N < -(N₀ : ℤ) + w p.down.1 then 0
    else if (N₀ : ℤ) + w p.down.1 ≤ ((p.down.2 : ℕ) : ℤ) - N then 2 else 1
  have h0 : ∀ w p, cls w p = 0 ↔ ((p.down.2 : ℕ) : ℤ) - N < -(N₀ : ℤ) + w p.down.1 := by
    intro w p; simp only [cls]; split_ifs <;> simp <;> omega
  have h2 : ∀ w p, cls w p = 2 ↔ (N₀ : ℤ) + w p.down.1 ≤ ((p.down.2 : ℕ) : ℤ) - N := by
    intro w p; simp only [cls]; split_ifs <;> simp <;> omega
  have h1 : ∀ w p, cls w p = 1 ↔ -(N₀ : ℤ) + w p.down.1 ≤ ((p.down.2 : ℕ) : ℤ) - N ∧
      ((p.down.2 : ℕ) : ℤ) - N < (N₀ : ℤ) + w p.down.1 := by
    intro w p; simp only [cls]; split_ifs <;> simp <;> omega
  have hcard : ∀ (w : Fin (ρ.size j) → ℤ), (∀ c, -((N : ℤ) - N₀) ≤ w c ∧ w c ≤ (N : ℤ) - N₀) →
      ((Fintype.card {p // cls w p = 0} : ℤ) = ∑ c, ((N : ℤ) - N₀ + w c)) ∧
      ((Fintype.card {p // cls w p = 2} : ℤ) = ∑ c, ((N : ℤ) - N₀ - w c)) := by
    intro w hw
    constructor
    · let e : {p // cls w p = 0} ≃ Σ c : Fin (ρ.size j), Fin ((N : ℤ) - N₀ + w c).toNat :=
        { toFun := fun p => ⟨p.1.down.1, ⟨p.1.down.2.1, by
            have := (h0 w p.1).1 p.2; omega⟩⟩
          invFun := fun x => ⟨⟨x.1, ⟨x.2.1, by have := x.2.2; have := hw x.1; omega⟩⟩,
            (h0 w _).2 (by simp only; have := x.2.2; omega)⟩
          left_inv := fun p => rfl
          right_inv := fun x => rfl }
      rw [Fintype.card_congr e]
      simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
      exact Finset.sum_congr rfl fun c _ => Int.toNat_of_nonneg (by have := hw c; omega)
    · let e : {p // cls w p = 2} ≃ Σ c : Fin (ρ.size j), Fin ((N : ℤ) - N₀ - w c).toNat :=
        { toFun := fun p => ⟨p.1.down.1,
            ⟨(((p.1.down.2.1 : ℕ) : ℤ) - N - N₀ - w p.1.down.1).toNat, by
              have := (h2 w p.1).1 p.2; have := p.1.down.2.2; omega⟩⟩
          invFun := fun x => ⟨⟨x.1, ⟨((x.2.1 : ℤ) + N + N₀ + w x.1).toNat, by
              have := x.2.2; have := hw x.1; omega⟩⟩,
            (h2 w _).2 (by simp only; have := hw x.1; omega)⟩
          left_inv := fun p => by
            have := (h2 w p.1).1 p.2
            exact Subtype.ext (ULift.ext _ _ (Prod.ext rfl (Fin.ext (by simp only; omega))))
          right_inv := fun x => Sigma.ext rfl (heq_of_eq (Fin.ext (by
            simp only; have := x.2.2; have := hw x.1; omega))) }
      rw [Fintype.card_congr e]
      simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
      exact Finset.sum_congr rfl fun c _ => Int.toNat_of_nonneg (by have := hw c; omega)
  have hz : ∀ c : Fin (ρ.size j), -((N : ℤ) - N₀) ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ (N : ℤ) - N₀ :=
    fun c => by have := hbN c; omega
  have eBottom : {p // cls (fun _ => 0) p = 0} ≃ {p // cls b p = 0} :=
    Fintype.equivOfCardEq (Int.ofNat_inj.1 ((hcard _ hz).1.trans (Eq.trans (by
      simp [Finset.sum_add_distrib, b, hsum j]) (hcard b hbN).1.symm)))
  have eTop : {p // cls (fun _ => 0) p = 2} ≃ {p // cls b p = 2} :=
    Fintype.equivOfCardEq (Int.ofNat_inj.1 ((hcard _ hz).2.trans (Eq.trans (by
      simp [Finset.sum_sub_distrib, b, hsum j]) (hcard b hbN).2.symm)))
  let eMiddle : {p // cls (fun _ => 0) p = 1} ≃ {p // cls b p = 1} :=
    { toFun := fun p => ⟨⟨p.1.down.1,
          ⟨(((p.1.down.2.1 : ℕ) : ℤ) + b p.1.down.1).toNat, by
            have := (h1 (fun _ => 0) p.1).1 p.2; have := hbN p.1.down.1; omega⟩⟩,
        (h1 b _).2 (by
          have := (h1 (fun _ => 0) p.1).1 p.2; have := hbN p.1.down.1; simp only; omega)⟩
      invFun := fun p => ⟨⟨p.1.down.1,
          ⟨(((p.1.down.2.1 : ℕ) : ℤ) - b p.1.down.1).toNat, by
            have := (h1 b p.1).1 p.2; have := hbN p.1.down.1; omega⟩⟩,
        (h1 (fun _ => 0) _).2 (by
          have := (h1 b p.1).1 p.2; have := hbN p.1.down.1
          exact ⟨by simp only; omega, by simp only; omega⟩)⟩
      left_inv := fun p => by
        have := (h1 (fun _ => 0) p.1).1 p.2; have := hbN p.1.down.1
        exact Subtype.ext (ULift.ext _ _ (Prod.ext rfl (Fin.ext (by simp only; omega))))
      right_inv := fun p => by
        have := (h1 b p.1).1 p.2; have := hbN p.1.down.1
        exact Subtype.ext (ULift.ext _ _ (Prod.ext rfl (Fin.ext (by simp only; omega)))) }
  let e : ∀ i : Fin 3, {p // cls (fun _ => 0) p = i} ≃ {p // cls b p = i} :=
    Fin.cases eBottom (Fin.cases eMiddle (Fin.cases eTop finZeroElim))
  let σ : Equiv.Perm (ρ.Slots j N) := Equiv.ofFiberEquiv e
  have hσ : ∀ p, σ p = (e (cls (fun _ => 0) p) ⟨p, rfl⟩).1 := fun p => rfl
  have hval : ∀ (i : Fin 3) (q : {p // cls (fun _ => 0) p = i}), σ q.1 = (e i q).1 := by
    rintro i ⟨q, rfl⟩; rfl
  refine ⟨σ, fun p => ⟨fun h h' => ?_, fun h => ?_, fun h => ?_⟩⟩
  · rw [hval 1 ⟨p, (h1 (fun _ => 0) p).2 ⟨by omega, by omega⟩⟩]
    refine ⟨rfl, ?_⟩
    have := hbN p.down.1
    change (((((p.down.2 : ℕ) : ℤ) + b p.down.1).toNat : ℕ) : ℤ) = _
    simp only [b] at this ⊢
    omega
  · rw [hval 2 ⟨p, (h2 (fun _ => 0) p).2 (by omega)⟩]
    exact (h2 b _).1 (e 2 _).2
  · rw [hval 0 ⟨p, (h0 (fun _ => 0) p).2 (by omega)⟩]
    exact (h0 b _).1 (e 0 _).2

variable (σ : ∀ j, Equiv.Perm (ρ.Slots j N))

/-- The matrix of a permutation of slots in the weight bases. -/
def slotTranslationMatrix (j : Fin ρ.count) : Matrix (ρ.Slots j N) (ρ.Slots j N) k :=
  (↑(cellFrame F N j)⁻¹ : Matrix (ρ.Slots j N) (ρ.Slots j N) k) *
    (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) k).submatrix (σ j) id *
      (cellFrame F N j : Matrix (ρ.Slots j N) (ρ.Slots j N) k)

/-- The matrix of the inverse permutation is the inverse matrix. -/
theorem slotTranslationMatrix_mul_symm (j : Fin ρ.count) :
    slotTranslationMatrix F σ j * slotTranslationMatrix F (fun i => (σ i).symm) j = 1 := by
  classical
  have h : (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) k).submatrix (σ j) id *
      (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) k).submatrix (σ j).symm id = 1 := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id]
    rw [Finset.sum_eq_single (σ j p) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  simp only [slotTranslationMatrix, mul_assoc]
  rw [← mul_assoc (cellFrame F N j : Matrix (ρ.Slots j N) (ρ.Slots j N) k), Units.mul_inv, one_mul,
    ← mul_assoc ((1 : Matrix (ρ.Slots j N) (ρ.Slots j N) k).submatrix (σ j) id), h, one_mul,
    Units.inv_mul]

theorem exists_slotTranslationMatrix_mul (j : Fin ρ.count) :
    ∃ D, slotTranslationMatrix F σ j * D = 1 :=
  ⟨_, slotTranslationMatrix_mul_symm F σ j⟩

/-- **The automorphism of the ambient of a permutation of slots in the weight bases.** -/
def slotTranslation : ρ.latticeAmbient N k ≅ ρ.latticeAmbient N k where
  hom := ρ.linearTranslation N (slotTranslationMatrix F σ) (exists_slotTranslationMatrix_mul F σ)
  inv := ρ.linearTranslation N (slotTranslationMatrix F fun i => (σ i).symm)
    (exists_slotTranslationMatrix_mul F _)
  hom_inv_id := ρ.linearTranslation_comp_eq_id N _ _ fun j => slotTranslationMatrix_mul_symm F σ j
  inv_hom_id := ρ.linearTranslation_comp_eq_id N _ _ fun j => by
    simpa using slotTranslationMatrix_mul_symm F (fun i => (σ i).symm) j

/-- Multiplying by the frame reads a vector in the weight basis. -/
theorem windowVec_vecMul_cellFrame (j : Fin ρ.count) (z : ρ.Slots j N → k) :
    LaurentSeries.windowVec N
        (fun p => (z ᵥ* (cellFrame F N j : Matrix (ρ.Slots j N) (ρ.Slots j N) k)) (ULift.up p)) =
      (F j).basis.map (algebraMap k (LaurentSeries k)) *ᵥ
        LaurentSeries.windowVec N (fun p => z (ULift.up p)) := by
  classical
  have hfr : ∀ (c : Fin (ρ.size j)) (s : Fin (2 * N)),
      (z ᵥ* (cellFrame F N j : Matrix (ρ.Slots j N) (ρ.Slots j N) k)) ⟨c, s⟩ =
        ∑ b, (F j).basis c b * z ⟨b, s⟩ := fun c s => by
    simp only [Matrix.vecMul, dotProduct, cellFrame, slotShift, Matrix.of_apply]
    rw [← Equiv.ulift.symm.sum_comp, Fintype.sum_prod_type]
    simp [Fin.val_inj, mul_comm]
  funext c
  ext v
  simp only [LaurentSeries.windowVec, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
    hfr, Matrix.map_apply, Finset.mul_sum, HahnSeries.coeff_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
    HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add,
    HahnSeries.coeff_single]
  split_ifs <;> simp

omit [IsAlgClosed k] in
/-- Membership in the window of a loop of level `N`. -/
theorem mem_window_iff_bound {g : LoopGroup k H k} (hg : ρ.IsBounded N g) (j : Fin ρ.count)
    (y : ρ.Slots j N → k) :
    y ∈ ρ.window N g j ↔ ρ.matrix g⁻¹ j *ᵥ
      LaurentSeries.windowVec N (fun p => y (ULift.up p)) ∈ LaurentSeries.bound 0 := by
  obtain ⟨h₁, h₂⟩ := ((ρ.isBounded_iff N).1 hg j)
  rw [← LaurentSeries.mem_span_truncatedColumns_iff (ρ.matrix_inv_mul_matrix g j).2
    (ρ.matrix_inv_mul_matrix g j).1 h₁ h₂]
  have h : ρ.window N g j = (Submodule.span k (Set.range
      (LaurentSeries.truncatedColumn N (ρ.matrix g j)))).map
        (LinearEquiv.funCongrLeft k k Equiv.ulift).toLinearMap := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [h, Submodule.mem_map_equiv]
  rfl

/-- In a weight basis `t^a` is diagonal. -/
theorem matrix_loopPoint_eq (j : Fin ρ.count) :
    ρ.matrix (P.loopPoint a) j = (F j).basis.map (algebraMap k (LaurentSeries k)) *
        Matrix.diagonal (fun i => HahnSeries.single (a ((F j).weight i)) (1 : k)) *
          (F j).inv.map (algebraMap k (LaurentSeries k)) ∧
      ρ.matrix (P.loopPoint a)⁻¹ j = (F j).basis.map (algebraMap k (LaurentSeries k)) *
        Matrix.diagonal (fun i => HahnSeries.single (-a ((F j).weight i)) (1 : k)) *
          (F j).inv.map (algebraMap k (LaurentSeries k)) := by
  set S := (F j).basis.map (algebraMap k (LaurentSeries k))
  set S' := (F j).inv.map (algebraMap k (LaurentSeries k))
  have h1 : S * S' = 1 := by
    rw [← Matrix.map_mul, (F j).mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : S' * S = 1 := by
    rw [← Matrix.map_mul, (F j).inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have hM : ρ.matrix (P.loopPoint a) j =
      S * Matrix.diagonal (fun i => HahnSeries.single (a ((F j).weight i)) (1 : k)) * S' := by
    rw [← conj_loopPoint_eq_diagonal F a j]
    change _ = S * (S' * ρ.matrix (P.loopPoint a) j * S) * S'
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
    rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  refine ⟨hM, ?_⟩
  refine (left_inv_eq_right_inv (ρ.matrix_inv_mul_matrix (P.loopPoint a) j).1 ?_)
  rw [hM]
  have hd : Matrix.diagonal (fun i => HahnSeries.single (a ((F j).weight i)) (1 : k)) *
      Matrix.diagonal (fun i => HahnSeries.single (-a ((F j).weight i)) (1 : k)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    simp
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc S' S, h2, Matrix.one_mul, ← Matrix.mul_assoc
    (Matrix.diagonal _) (Matrix.diagonal _),
    hd, Matrix.one_mul, h1]

/-- A translation adds its weights to a level. -/
theorem IsBounded.loopPoint_mul {g : LoopGroup k H k} (hg : ρ.IsBounded N₀ g)
    (hN : ∀ j c, (N₀ : ℤ) + |a ((F j).weight c)| ≤ N) :
    ρ.IsBounded N (P.loopPoint a * g) := by
  rw [isBounded_iff] at hg ⊢
  intro j
  have hc : ∀ (T : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) k) i l,
      (T.map (algebraMap k (LaurentSeries k))) i l ∈ LaurentSeries.degreeGE (0 : ℤ) :=
    fun T i l v hv => by
      rw [Matrix.map_apply, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
        HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
      exact HahnSeries.coeff_single_of_ne hv.ne
  have hmul : ∀ {A B : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) (LaurentSeries k)} {p q : ℤ},
      (∀ i l, A i l ∈ LaurentSeries.degreeGE p) → (∀ i l, B i l ∈ LaurentSeries.degreeGE q) →
        ∀ i l, (A * B) i l ∈ LaurentSeries.degreeGE (p + q) := fun hA hB i l => by
    rw [Matrix.mul_apply]
    exact sum_mem fun c _ => LaurentSeries.mul_mem_degreeGE (hA i c) (hB c l)
  have hdiag : ∀ w : Fin (ρ.size j) → ℤ, (∀ i, (N₀ : ℤ) + |w i| ≤ N) → ∀ i l,
      ((F j).basis.map (algebraMap k (LaurentSeries k)) *
        Matrix.diagonal (fun i => HahnSeries.single (w i) (1 : k)) *
        (F j).inv.map (algebraMap k (LaurentSeries k))) i l ∈
        LaurentSeries.degreeGE ((N₀ : ℤ) - N) := by
    intro w hw
    have h : ∀ i l, Matrix.diagonal (fun i => HahnSeries.single (w i) (1 : k)) i l ∈
        LaurentSeries.degreeGE ((N₀ : ℤ) - N) := fun i l => by
      rcases eq_or_ne i l with rfl | hil
      · rw [Matrix.diagonal_apply_eq]
        exact LaurentSeries.degreeGE_anti
          (by have := hw i; cases abs_cases (w i) <;> omega) (LaurentSeries.single_mem_degreeGE _ _)
      · rw [Matrix.diagonal_apply_ne _ hil]
        exact zero_mem _
    intro i l
    simpa using hmul (hmul (hc (F j).basis) h) (hc (F j).inv) i l
  obtain ⟨h1, h2⟩ := matrix_loopPoint_eq F a j
  refine ⟨fun x y v hv => ?_, fun x y v hv => ?_⟩
  · rw [matrix_mul, h1]
    exact hmul (hdiag _ (hN j)) (hg j).1 x y v (by omega)
  · rw [mul_inv_rev, matrix_mul, h2]
    exact hmul (hg j).2 (hdiag _ fun c => by rw [abs_neg]; exact hN j c) x y v (by omega)

variable {σ}

/-- **The window of `t^a g`.** In the weight basis it is the window of `g` moved by the
permutation. -/
theorem window_loopPoint_mul (hσ : IsSlotShift F a N₀ N σ) {g : LoopGroup k H k}
    (hg : ρ.IsBounded N₀ g) (hle : N₀ ≤ N) (hN : ∀ j c, (N₀ : ℤ) + |a ((F j).weight c)| ≤ N)
    (j : Fin ρ.count) :
    ρ.window N (P.loopPoint a * g) j =
      (ρ.window N g j).map (slotTranslationMatrix F σ j).vecMulLinear := by
  classical
  have hgN := hg.mono hle
  have hprod := hg.loopPoint_mul F a hN
  set Fr : Matrix (ρ.Slots j N) (ρ.Slots j N) k := ↑(cellFrame F N j)
  set Fr' : Matrix (ρ.Slots j N) (ρ.Slots j N) k := ↑(cellFrame F N j)⁻¹
  set S := (F j).basis.map (algebraMap k (LaurentSeries k))
  set S' := (F j).inv.map (algebraMap k (LaurentSeries k))
  have key : ∀ z : ρ.Slots j N → k, z ᵥ* Fr ∈ ρ.window N (P.loopPoint a * g) j ↔
      (fun p => z (σ j p)) ᵥ* Fr ∈ ρ.window N g j := by
    intro z
    rw [mem_window_iff_bound hprod, mem_window_iff_bound hgN, windowVec_vecMul_cellFrame,
      windowVec_vecMul_cellFrame, mul_inv_rev, matrix_mul, (matrix_loopPoint_eq F a j).2]
    set D := Matrix.diagonal (fun i => HahnSeries.single (-a ((F j).weight i)) (1 : k))
    have h2 : S' * S = 1 := by
      rw [← Matrix.map_mul, (F j).inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [show (ρ.matrix g⁻¹ j * (S * D * S')) *ᵥ (S *ᵥ LaurentSeries.windowVec N
        fun p => z (ULift.up p)) = ρ.matrix g⁻¹ j *ᵥ (S *ᵥ (D *ᵥ LaurentSeries.windowVec N
          fun p => z (ULift.up p))) by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      simp only [Matrix.mul_assoc, h2, Matrix.mul_one]]
    set u := D *ᵥ LaurentSeries.windowVec N fun p => z (ULift.up p)
    set u' := LaurentSeries.windowVec N fun p => z (σ j (ULift.up p))
    have hu : ∀ c (v : ℤ), (u c).coeff v = (LaurentSeries.windowVec N
        (fun p => z (ULift.up p)) c).coeff (v + a ((F j).weight c)) := fun c v => by
      simp only [u, D, Matrix.mulVec_diagonal, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
    have hcoord : ∀ (x : Fin (ρ.size j) × Fin (2 * N) → k) (c : Fin (ρ.size j))
        (s : Fin (2 * N)), (LaurentSeries.windowVec N x c).coeff ((s : ℤ) - N) = x (c, s) :=
      fun x c s => congrFun (LaurentSeries.truncate_windowVec x) (c, s)
    have hlow : u ∈ LaurentSeries.bound (-N₀ : ℤ) ↔ u' ∈ LaurentSeries.bound (-N₀ : ℤ) := by
      constructor
      · intro h c v hv
        rcases lt_or_ge v (-(N : ℤ)) with hv' | hv'
        · exact LaurentSeries.coeff_windowVec_of_not_mem _ c (Or.inl hv')
        obtain ⟨s, rfl⟩ : ∃ s : Fin (2 * N), v = (s : ℤ) - N :=
          ⟨⟨(v + N).toNat, by omega⟩, by simp only; omega⟩
        rw [hcoord]
        have hb := hσ.bottom j ⟨c, s⟩ hv
        have := h (σ j ⟨c, s⟩).down.1
          (((σ j ⟨c, s⟩).down.2 : ℕ) - (N : ℤ) - a ((F j).weight (σ j ⟨c, s⟩).down.1)) (by omega)
        rw [hu, sub_add_cancel, hcoord] at this
        exact this
      · intro h c v hv
        rw [hu]
        rcases lt_or_ge (v + a ((F j).weight c)) (-(N : ℤ)) with hv' | hv'
        · exact LaurentSeries.coeff_windowVec_of_not_mem _ c (Or.inl hv')
        rcases le_or_gt (N : ℤ) (v + a ((F j).weight c)) with hv'' | hv''
        · exact LaurentSeries.coeff_windowVec_of_not_mem _ c (Or.inr hv'')
        obtain ⟨s, hs⟩ : ∃ s : Fin (2 * N), v + a ((F j).weight c) = (s : ℤ) - N :=
          ⟨⟨(v + a ((F j).weight c) + N).toNat, by omega⟩, by simp only; omega⟩
        rw [hs, hcoord]
        have hb := hσ.symm_bottom j (q := ⟨c, s⟩) (by simp only; omega)
        have := h ((σ j).symm ⟨c, s⟩).down.1 _ hb
        rw [hcoord] at this
        exact (congrArg z ((σ j).apply_symm_apply _).symm).trans this
    refine LaurentSeries.mulVec_mem_bound_iff_of_agree (ρ.matrix_inv_mul_matrix g j).2
      ((ρ.isBounded_iff N₀).1 hg j).1 ((ρ.isBounded_iff N₀).1 hg j).2 ?_ fun c v hv hv' => ?_
    · rw [LaurentSeries.map_mulVec_mem_bound_iff (F j).inv_mul,
        LaurentSeries.map_mulVec_mem_bound_iff (F j).inv_mul]
      exact hlow
    · simp only [S, Matrix.mulVec, dotProduct, HahnSeries.coeff_sum, Matrix.map_apply,
        HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
        HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      obtain ⟨s, rfl⟩ : ∃ s : Fin (2 * N), v = (s : ℤ) - N :=
        ⟨⟨(v + N).toNat, by omega⟩, by simp only; omega⟩
      obtain ⟨e₁, e₂⟩ := hσ.middle j ⟨b, s⟩ hv hv'
      simp only at e₁ e₂
      rw [hu, hcoord, show ((s : ℕ) : ℤ) - N + a ((F j).weight b) =
        (((σ j ⟨b, s⟩).down.2 : ℕ) : ℤ) - N by omega, hcoord]
      exact congrArg z (ULift.ext _ _ (Prod.ext e₁.symm rfl))
  ext y
  have hinv : (y ᵥ* Fr') ᵥ* Fr = y := by
    rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
  rw [← hinv, key, Submodule.mem_map]
  have hP : ∀ (z : ρ.Slots j N → k) (τ : Equiv.Perm (ρ.Slots j N)),
      z ᵥ* (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) k).submatrix τ id = fun p => z (τ.symm p) := by
    intro z τ
    funext p
    simp [Matrix.vecMul, dotProduct, Matrix.one_apply, ← Equiv.eq_symm_apply]
  have hC : ∀ w : ρ.Slots j N → k, (slotTranslationMatrix F σ j).vecMulLinear w =
      (fun p => (w ᵥ* Fr') ((σ j).symm p)) ᵥ* Fr := fun w => by
    rw [← hP, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc]
    rfl
  have hFF : ∀ w : ρ.Slots j N → k, (w ᵥ* Fr) ᵥ* Fr' = w := fun w => by
    rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    rw [hC, hFF, hinv]
    simp only [Equiv.apply_symm_apply]
    exact hinv
  · rintro ⟨w, hw, hwy⟩
    rw [hC, hinv] at hwy
    rw [← hwy, hFF]
    simp only [Equiv.symm_apply_apply]
    rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
    exact hw

/-- **The automorphism takes the point of `g` to that of `t^a g`.** -/
theorem slotTranslation_loopClosedPoint (hσ : IsSlotShift F a N₀ N σ) {g : LoopGroup k H k}
    (hg : ρ.IsBounded N₀ g) (hle : N₀ ≤ N) (hN : ∀ j c, (N₀ : ℤ) + |a ((F j).weight c)| ≤ N) :
    (slotTranslation F σ).hom.left (ρ.loopClosedPoint N g) =
      ρ.loopClosedPoint N (P.loopPoint a * g) := by
  suffices h : ρ.loopPoint N g ≫ (slotTranslation F σ).hom =
      ρ.loopPoint N (P.loopPoint a * g) by
    rw [loopClosedPoint, loopClosedPoint, ← h]
    rfl
  refine Over.OverMorphism.ext (ρ.ambient_hom_ext N ?_ fun j => ?_)
  · rw [Over.w, Over.w]
  · rw [Over.comp_left, Category.assoc]
    refine (congrArg ((ρ.loopPoint N g).left ≫ ·) (ρ.ambientMap_factor N _ _ _ j)).trans ?_
    rw [← Category.assoc, loopPoint_left_factor, loopPoint_left_factor]
    exact subspacePoint_latticeFactorMap _ _ _ _ (window_loopPoint_mul F a hσ hg hle hN j)

end LanglandsStatement.MatrixRealisation

end
