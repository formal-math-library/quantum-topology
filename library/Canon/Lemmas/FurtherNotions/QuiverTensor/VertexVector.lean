/-
The vector representations of the vertices as representations of a product of general linear groups.
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.GlVector
import Canon.Lemmas.FurtherNotions.QuiverTensor.VertexProjection

/-!
# The vector representations of `∏ GL_(d v)`

* `FurtherNotions.QuiverTensor.vertexVector d q v`: the space `ℂ ^ (d v)`, on which the factor at `v`
  acts by its vector representation and the others trivially.
-/

noncomputable section

open QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.QuiverFrobenius
open FurtherProofs.QuiverAzumaya FurtherNotions.ModuliAlgebra

namespace FurtherNotions.QuiverTensor

variable {V : Type*} [DecidableEq V] [Fintype V] (d : V → ℕ) (q : ℂˣ) (v : V)

/-- The weights of the vectors of `ℂ ^ (d v)`. -/
abbrev vertexDegree (x : (Σ v, Fin (d v)) → ℤ) : Submodule ℂ (Fin (d v) → ℂ) :=
  coordDegree ℂ (fun a => (Pi.single (slot d v a) 1 : (Σ v, Fin (d v)) → ℤ)) x

variable {d v} in
/-- A diagonal matrix whose entries depend on the weights multiplies a vector of weight `x`. -/
theorem diagonal_mulVec_vertex (c : ((Σ v, Fin (d v)) → ℤ) → ℂ) {x : (Σ v, Fin (d v)) → ℤ}
    {u : Fin (d v) → ℂ} (hu : u ∈ vertexDegree d v x) :
    (Matrix.diagonal fun a => c (Pi.single (slot d v a) 1)).mulVec u = c x • u := by
  funext a
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases h : (Pi.single (slot d v a) 1 : (Σ v, Fin (d v)) → ℤ) = x
  · rw [h]
  · rw [hu a h, mul_zero, mul_zero]

omit [Fintype V] in
variable {d v} in
/-- A matrix unit changes the weights. -/
theorem single_mulVec_vertex {a b : Fin (d v)} {x y : (Σ v, Fin (d v)) → ℤ} {u : Fin (d v) → ℂ}
    (hu : u ∈ vertexDegree d v x)
    (h : y = x + (Pi.single (slot d v a) 1 - Pi.single (slot d v b) 1)) :
    (Matrix.single a b (1 : ℂ)).mulVec u ∈ vertexDegree d v y := by
  intro c hc
  rw [Matrix.single_mulVec_eq, one_mul, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs with hca
  · rw [hu b fun hb => hc (by rw [h, ← hb, hca]; abel), zero_mul]
  · rw [mul_zero]

/-- The vector representation of the factor at `v` as an action of the product. -/
def vertexAction :
    RestrictedUq (vertexDatum d).latticeDatum ℂ q →ₐ[ℂ] Module.End ℂ (Fin (d v) → ℂ) :=
  (vectorAction (d v) q).comp (vertexHom d v q : _ →ₐ[ℂ] _)

theorem vertexAction_apply (a : RestrictedUq (vertexDatum d).latticeDatum ℂ q)
    (u : Fin (d v) → ℂ) :
    vertexAction d q v a u = (vectorRep (d v) q (vertexHom d v q a)).mulVec u :=
  rfl

theorem vertexAction_E_self (r : Fin (d v - 1)) (n : ℕ) (u : Fin (d v) → ℂ) :
    vertexAction d q v (RestrictedUq.E _ ℂ q ⟨v, r⟩ n) u = (eMat ℂ r n).mulVec u := by
  rw [vertexAction_apply, vertexHom_E_self, vectorRep_E]

theorem vertexAction_F_self (r : Fin (d v - 1)) (n : ℕ) (u : Fin (d v) → ℂ) :
    vertexAction d q v (RestrictedUq.F _ ℂ q ⟨v, r⟩ n) u = (fMat ℂ r n).mulVec u := by
  rw [vertexAction_apply, vertexHom_F_self, vectorRep_F]

variable {v} in
theorem vertexAction_E_of_ne {p : Σ v, Fin (d v - 1)} (h : p.1 ≠ v) (n : ℕ) (u : Fin (d v) → ℂ) :
    vertexAction d q v (RestrictedUq.E _ ℂ q p n) u = if n = 0 then u else 0 := by
  rw [vertexAction_apply, vertexHom_E_of_ne d q h]
  split_ifs <;> simp

variable {v} in
theorem vertexAction_F_of_ne {p : Σ v, Fin (d v - 1)} (h : p.1 ≠ v) (n : ℕ) (u : Fin (d v) → ℂ) :
    vertexAction d q v (RestrictedUq.F _ ℂ q p n) u = if n = 0 then u else 0 := by
  rw [vertexAction_apply, vertexHom_F_of_ne d q h]
  split_ifs <;> simp

/-- The vector representation of the factor at `v`, without its finiteness. -/
def vertexVectorObj : LusztigRep (vertexDatum d) ℂ q where
  V := Fin (d v) → ℂ
  ρ := vertexAction d q v
  weight := vertexDegree d v
  iSupIndep_weight := iSupIndep_coordDegree ℂ _
  iSup_weight := iSup_coordDegree ℂ _
  K_apply μ x u hu := by
    rw [vertexAction_apply, vertexHom_K, vectorRep_K, kMat]
    simp only [AddMonoidHom.comp_apply, vertexWeights_single]
    exact diagonal_mulVec_vertex (fun x => ((q ^ μ x : ℂˣ) : ℂ)) hu
  kBinomial_apply p c t x u hu := by
    rw [← diagonal_mulVec_vertex (fun x => qBinomialInt (q ^ (vertexDatum d).cartan.d p)
      ((vertexDatum d).coroot p x + c) t) hu]
    simp only [← vertexWeights_single]
    by_cases h : p.1 = v
    · obtain ⟨v, p⟩ := p
      subst h
      rw [vertexAction_apply, vertexHom_kBinomial_self, vectorRep_kBinomial]
      simp only [coroot_vertexWeights]
      rfl
    · rw [vertexAction_apply, vertexHom_kBinomial_of_ne d q h, map_smul, map_one,
        Matrix.smul_one_eq_diagonal]
      simp only [coroot_vertexWeights_of_ne d v h, zero_add]
  E_mem p r x u hu := by
    by_cases h : p.1 = v
    · obtain ⟨v, p⟩ := p
      subst h
      rw [vertexAction_E_self]
      match r with
      | 0 => simpa [eMat] using hu
      | 1 => exact single_mulVec_vertex hu (by rw [one_smul]; rfl)
      | r + 2 => simp [eMat]
    · rw [vertexAction_E_of_ne d q h]
      split_ifs with hr
      · simpa [hr] using hu
      · exact zero_mem _
  F_mem p r x u hu := by
    by_cases h : p.1 = v
    · obtain ⟨v, p⟩ := p
      subst h
      rw [vertexAction_F_self]
      match r with
      | 0 => simpa [fMat] using hu
      | 1 => exact single_mulVec_vertex hu (by rw [one_smul, sub_eq_add_neg, ← neg_sub]; rfl)
      | r + 2 => simp [fMat]
    · rw [vertexAction_F_of_ne d q h]
      split_ifs with hr
      · simpa [hr] using hu
      · exact zero_mem _
  finite_E p u := (Set.finite_le_nat 1).subset fun r hr => by
    by_contra h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt (not_le.mp h))
    refine hr ?_
    by_cases h : p.1 = v
    · obtain ⟨v, p⟩ := p
      subst h
      rw [vertexAction_E_self]
      exact Matrix.zero_mulVec u
    · rw [vertexAction_E_of_ne d q h, if_neg (by omega)]
  finite_F p u := (Set.finite_le_nat 1).subset fun r hr => by
    by_contra h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt (not_le.mp h))
    refine hr ?_
    by_cases h : p.1 = v
    · obtain ⟨v, p⟩ := p
      subst h
      rw [vertexAction_F_self]
      exact Matrix.zero_mulVec u
    · rw [vertexAction_F_of_ne d q h, if_neg (by omega)]

/-- **The vector representation of the factor at `v`** in `Rep_q(∏ GL_(d v))`. -/
def vertexVector : FreeLusztigRep (vertexDatum d) ℂ q :=
  ⟨vertexVectorObj d q v, inferInstanceAs (Module.Finite ℂ (Fin (d v) → ℂ)),
    inferInstanceAs (Module.Free ℂ (Fin (d v) → ℂ))⟩

end FurtherNotions.QuiverTensor

end
