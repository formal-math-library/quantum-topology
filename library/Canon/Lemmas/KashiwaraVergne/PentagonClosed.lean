import Canon.Lemmas.KashiwaraVergne.PentagonDegree

/-!
# The obstruction in the pentagon induction is closed

The proof of Theorem 7.1 of Alekseev and Torossian constructs, degree by degree, a tangential
automorphism `F` whose pentagon solution `Φ_F` is a given special solution `Ψ = exp ψ` of the
pentagon equation. If `Φ_F = exp φ` agrees with `Ψ` up to degree `d`, the obstruction to the
next step is the part of degree `d` of `ψ - φ`. This file proves that it is closed for the
differential of tuples in three variables:

* `KV.dThree_homTuple_sub_eq_zero`: `d ((ψ - φ)_d) = 0`.

The proof compares the two sides of the pentagon equation for `ψ`, where it holds, and for `φ`,
where it holds up to degree `d + 1`, to first order in `ψ - φ`.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

section Closed

/-- A product of two operators to first order: if `A - 1` and `B - 1` raise degrees by one and
`A' - A`, `B' - B` raise degrees by `d ≥ 1`, then `A' B' - A B - ((A' - A) + (B' - B))` raises
degrees by `d + 1`. -/
private theorem raisesDegreeBy_mul_sub_mul_sub {X : Type*} {A B A' B' : Module.End K (Ass K X)}
    {d : ℕ} (hd : 1 ≤ d) (hA : RaisesDegreeBy 1 (A - 1)) (hB : RaisesDegreeBy 1 (B - 1))
    (ha : RaisesDegreeBy d (A' - A)) (hb : RaisesDegreeBy d (B' - B)) :
    RaisesDegreeBy (d + 1) (A' * B' - A * B - ((A' - A) + (B' - B))) := by
  have e : A' * B' - A * B - ((A' - A) + (B' - B)) =
      (A - 1) * (B' - B) + (A' - A) * (B - 1) + (A' - A) * (B' - B) := by
    refine LinearMap.ext fun f => ?_
    simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply,
      Module.End.one_apply, map_sub]
    abel
  rw [e]
  refine (RaisesDegreeBy.add ?_ (ha.mul hB)).add ((ha.mul hb).mono (by omega))
  rw [add_comm d 1]
  exact hA.mul hb

/-- A product of three operators to first order: if `A - 1`, `B - 1` and `C - 1` raise degrees by
one and `A' - A`, `B' - B`, `C' - C` raise degrees by `d ≥ 1`, then
`A' B' C' - A B C - ((A' - A) + (B' - B) + (C' - C))` raises degrees by `d + 1`. -/
private theorem raisesDegreeBy_mul_mul_sub_mul_mul_sub {X : Type*}
    {A B C A' B' C' : Module.End K (Ass K X)} {d : ℕ} (hd : 1 ≤ d)
    (hA : RaisesDegreeBy 1 (A - 1)) (hB : RaisesDegreeBy 1 (B - 1))
    (hC : RaisesDegreeBy 1 (C - 1)) (ha : RaisesDegreeBy d (A' - A))
    (hb : RaisesDegreeBy d (B' - B)) (hc : RaisesDegreeBy d (C' - C)) :
    RaisesDegreeBy (d + 1)
      (A' * B' * C' - A * B * C - ((A' - A) + (B' - B) + (C' - C))) := by
  have h2 := raisesDegreeBy_mul_sub_mul_sub hd hA hB ha hb
  have hB0 : RaisesDegreeBy 0 B := fun m f hf => by
    have h1 := Submodule.add_mem _ (degreeGE_antitone (Nat.le_succ m) (hB m f hf)) hf
    rwa [LinearMap.sub_apply, Module.End.one_apply, sub_add_cancel] at h1
  have hAB : RaisesDegreeBy 1 (A * B - 1) := by
    have e : A * B - 1 = (A - 1) * B + (B - 1) := by
      refine LinearMap.ext fun f => ?_
      simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply,
        Module.End.one_apply]
      abel
    rw [e]
    exact (hA.mul hB0).add hB
  have he : RaisesDegreeBy d (A' * B' - A * B) :=
    (h2.mono (Nat.le_succ d)).of_sub (ha.add hb)
  have h3 := raisesDegreeBy_mul_sub_mul_sub hd hAB hC he hc
  have e : A' * B' * C' - A * B * C - ((A' - A) + (B' - B) + (C' - C)) =
      A' * B' * C' - A * B * C - ((A' * B' - A * B) + (C' - C)) +
        (A' * B' - A * B - ((A' - A) + (B' - B))) := by
    abel
  rw [e]
  exact h3.add h2

/-- The first-order comparison of two pentagon equations: if the operators `B₁, …, B₅` satisfy
the pentagon equation `B₁ B₂ = B₃ B₄ B₅`, the operators `A₁, …, A₅` satisfy it up to operators
that raise degrees by `n`, the products agree to first order, and `B_i - A_i` is `D_i` up to such
operators, then `D₅ - D₁ + D₄ - D₂ + D₃` raises degrees by `n`. -/
private theorem raisesDegreeBy_pentagon_difference {X : Type*} {n : ℕ}
    {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ D₁ D₂ D₃ D₄ D₅ : Module.End K (Ass K X)}
    (hpent : B₁ * B₂ = B₃ * B₄ * B₅) (hP : RaisesDegreeBy n (A₁ * A₂ - A₃ * A₄ * A₅))
    (hP2 : RaisesDegreeBy n (B₁ * B₂ - A₁ * A₂ - ((B₁ - A₁) + (B₂ - A₂))))
    (hP3 : RaisesDegreeBy n
      (B₃ * B₄ * B₅ - A₃ * A₄ * A₅ - ((B₃ - A₃) + (B₄ - A₄) + (B₅ - A₅))))
    (h₁ : RaisesDegreeBy n (B₁ - A₁ - D₁)) (h₂ : RaisesDegreeBy n (B₂ - A₂ - D₂))
    (h₃ : RaisesDegreeBy n (B₃ - A₃ - D₃)) (h₄ : RaisesDegreeBy n (B₄ - A₄ - D₄))
    (h₅ : RaisesDegreeBy n (B₅ - A₅ - D₅)) :
    RaisesDegreeBy n (D₅ - D₁ + D₄ - D₂ + D₃) := by
  have e : D₅ - D₁ + D₄ - D₂ + D₃ =
      (B₁ - A₁ - D₁ + (B₂ - A₂ - D₂) - (B₃ - A₃ - D₃) - (B₄ - A₄ - D₄) - (B₅ - A₅ - D₅)) -
        (B₃ * B₄ * B₅ - A₃ * A₄ * A₅ - ((B₃ - A₃) + (B₄ - A₄) + (B₅ - A₅)) -
          (B₁ * B₂ - A₁ * A₂ - ((B₁ - A₁) + (B₂ - A₂))) - (A₁ * A₂ - A₃ * A₄ * A₅)) := by
    rw [hpent]
    abel
  rw [e]
  exact ((((h₁.add h₂).sub h₃).sub h₄).sub h₅).sub ((hP3.sub hP2).sub hP)

variable [CharZero K]

/-- If `Ψ = exp ψ` is special and satisfies the pentagon equation, and `Φ_F = exp φ` agrees with
it up to degree `d`, then the part of degree `d` of `ψ - φ` is closed for the differential
(proof of Theorem 7.1 of Alekseev–Torossian). -/
theorem dThree_homTuple_sub_eq_zero {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2)
    {φ ψ : Fin 3 → Ass K (Fin 3)} (hφ : φ ∈ tder K 3) (hψ : ψ ∈ tder K 3)
    (hφu : tanExp φ = pentagonSolution u) (hsp : tupleDer ψ (gen 0 + gen 1 + gen 2) = 0)
    (hpent : tanExp (ins ![some 0, some 0, some 1, some 2] ψ) *
          tanExp (ins ![some 0, some 1, some 2, some 2] ψ) =
        tanExp (ins ![some 0, some 1, some 2, none] ψ) *
          tanExp (ins ![some 0, some 1, some 1, some 2] ψ) *
          tanExp (ins ![none, some 0, some 1, some 2] ψ))
    {d : ℕ} (hd : 1 ≤ d) (h : ψ - φ ∈ tupleDegGE K 3 d) :
    dThree (homTuple d (ψ - φ)) = 0 := by
  have hφ1 := tder_le_tupleDegGE_one 3 hφ
  have hψ1 := tder_le_tupleDegGE_one 3 hψ
  -- the factors of the pentagon equation to first order in `ψ - φ`
  have key : ∀ σ : Fin 4 → Option (Fin 3),
      RaisesDegreeBy 1 (tanExp (ins σ φ) - 1) ∧
      RaisesDegreeBy d (tanExp (ins σ ψ) - tanExp (ins σ φ)) ∧
      RaisesDegreeBy (d + 1)
        (tanExp (ins σ ψ) - tanExp (ins σ φ) - tupleDer (ins σ (ψ - φ))) := by
    intro σ
    have h1 : ins σ (ψ - φ) ∈ tupleDegGE K 4 d := ins_mem_tupleDegGE σ h
    have h2 := raisesDegreeBy_tanExp_sub (ins_mem_tupleDegGE σ hψ1) (ins_mem_tupleDegGE σ hφ1)
      hd (by rw [← ins_sub]; exact h1)
    rw [← ins_sub] at h2
    exact ⟨raisesDegreeBy_tanExp_sub_one le_rfl (ins_mem_tupleDegGE σ hφ1),
      (h2.mono (Nat.le_succ d)).of_sub (raisesDegreeBy_tupleDer h1), h2⟩
  obtain ⟨hA1, ha1, hr1⟩ := key ![some 0, some 0, some 1, some 2]
  obtain ⟨hA2, ha2, hr2⟩ := key ![some 0, some 1, some 2, some 2]
  obtain ⟨hA3, ha3, hr3⟩ := key ![some 0, some 1, some 2, none]
  obtain ⟨hA4, ha4, hr4⟩ := key ![some 0, some 1, some 1, some 2]
  obtain ⟨hA5, ha5, hr5⟩ := key ![none, some 0, some 1, some 2]
  have hP2 := raisesDegreeBy_mul_sub_mul_sub hd hA1 hA2 ha1 ha2
  have hP3 := raisesDegreeBy_mul_mul_sub_mul_mul_sub hd hA3 hA4 hA5 ha3 ha4 ha5
  have hP := raisesDegreeBy_pentagon hu hφ hψ hφu hsp hd
    (by rw [← neg_sub]; exact Submodule.neg_mem _ h)
  -- the derivation of `d (ψ - φ)` raises degrees by `d + 1`
  have hD : RaisesDegreeBy (d + 1) (tupleDer (dThree (ψ - φ))) := by
    rw [dThree_apply, tupleDer_add, tupleDer_sub, tupleDer_add, tupleDer_sub]
    exact raisesDegreeBy_pentagon_difference hpent hP hP2 hP3 hr1 hr2 hr3 hr4 hr5
  -- pass to the part of degree `d`
  have hδ : ψ - φ ∈ tder K 3 := Submodule.sub_mem _ hψ hφ
  have hrest : dThree (ψ - φ - homTuple d (ψ - φ)) ∈ tupleDegGE K 4 (d + 1) := by
    have h1 := sub_homTuple_mem_tupleDegGE h
    rw [dThree_apply]
    exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
      (ins_mem_tupleDegGE _ h1) (ins_mem_tupleDegGE _ h1)) (ins_mem_tupleDegGE _ h1))
      (ins_mem_tupleDegGE _ h1)) (ins_mem_tupleDegGE _ h1)
  have hhom : RaisesDegreeBy (d + 1) (tupleDer (dThree (homTuple d (ψ - φ)))) := by
    have h1 := hD.sub (raisesDegreeBy_tupleDer hrest)
    rwa [← tupleDer_sub, ← map_sub, sub_sub_cancel] at h1
  have hmem : dThree (homTuple d (ψ - φ)) ∈ tder K 4 := by
    have h1 := homTuple_mem_tder hδ d
    rw [dThree_apply]
    exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
      (ins_mem_tder _ h1) (ins_mem_tder _ h1)) (ins_mem_tder _ h1)) (ins_mem_tder _ h1))
      (ins_mem_tder _ h1)
  have hh : dThree (homTuple d (ψ - φ)) ∈ tupleHom K 4 d := by
    have h1 := homTuple_mem_tupleHom d (ψ - φ)
    rw [dThree_apply]
    exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
      (ins_mem_tupleHom _ h1) (ins_mem_tupleHom _ h1)) (ins_mem_tupleHom _ h1))
      (ins_mem_tupleHom _ h1)) (ins_mem_tupleHom _ h1)
  exact eq_zero_of_raisesDegreeBy_tupleDer hmem hh hhom

end Closed

end KV
