import Canon.Lemmas.LieAlgebra.Classification.EvenClassification
import Canon.Lemmas.LieSuper.Ladder.SpecialLinear
import Canon.Lemmas.LieSuper.Ladder.OrthosymplecticModel
import Canon.Lemmas.LieSuper.Ladder.GThree
import Canon.Lemmas.LieSuper.Ladder.FFour
import Canon.Lemmas.LieSuper.Ladder.Vanishing

/-!
# The character of Vogel's element on the basic simple Lie superalgebras

The element `Jacobi.Lambda.vogelU` of Vogel's algebra `Λ` is a product of five factors, and on
every basic simple Lie superalgebra that is not a `D(2,1;α)` the character of one of them
vanishes. A simple Lie algebra is `sl(m)`, orthogonal, symplectic or has Vogel parameters
`a`, `b`, `2 (a + b)`; the superalgebras `sl(m|n)` and `psl(n|n)` have Vogel parameters with
`a + b = 0`, the superalgebras `osp(m|2n)` have `b + 2 a = 0`, and on `G(3)` and `F(4)` the
ladder with three rungs has the value `4 t³` and `7 t³ / 3`.

## Main results

* `LieSuperalgebraB.IsSimple.not_isSl_zero_zero`: the Lie superalgebra `sl(0|0)` is zero, so it
  is not simple.
* `LieSuperalgebraB.IsBasicSimple.vogelCharacter_vogelU`: the character of `vogelU` vanishes on
  every basic simple Lie superalgebra that is not isomorphic to any `D(2,1;α)`, for every
  metrizing form.
-/

namespace LieSuperalgebraB

open Jacobi

/-- A Lie superalgebra isomorphic to `sl(0|0)` is zero, so a simple Lie superalgebra is not
`sl(0|0)`. -/
theorem IsSimple.not_isSl_zero_zero {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L]
    [Module R L] {g : LieSuperalgebraB R L} (hs : g.IsSimple) : ¬g.IsSl 0 0 := by
  rintro ⟨-, -, φ, hφ, -⟩
  obtain ⟨⟨x, y, hxy⟩, -⟩ := hs
  obtain ⟨x', rfl⟩ := hφ x
  have hx : x' = 0 := Subsingleton.elim _ _
  exact hxy (by rw [hx, map_zero, map_zero, LinearMap.zero_apply])

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Algebra ℚ K]
  {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- **The character of Vogel's element vanishes on the basic simple Lie superalgebras other than
`D(2,1;α)`.** For a basic simple Lie superalgebra `g` over an algebraically closed field of
characteristic zero that is not isomorphic to `D(2,1;α)` for any `α`, and every form `B` that
metrizes `g`, the character of `g` and `B` at the element `vogelU` of `Λ` is zero. -/
theorem IsBasicSimple.vogelCharacter_vogelU (hs : g.IsBasicSimple)
    (hD : ¬∃ α : K, g.IsDTwoOneAlpha α) (h : g.IsMetrized B) :
    g.vogelCharacter B Lambda.vogelU = 0 := by
  obtain ⟨hfin, hsim, hcase⟩ := hs
  have sl : ∀ {m n : ℕ}, g.IsSl m n → m ≠ n → g.vogelCharacter B Lambda.vogelU = 0 :=
    fun hg hmn => by
      obtain ⟨s, hv⟩ := hg.exists_hasVogelParameters hmn hsim h
      exact hv.vogelCharacter_vogelU h hsim (Or.inl (by ring))
  have osp : ∀ {m n : ℕ}, g.IsOsp m (2 * n) → g.vogelCharacter B Lambda.vogelU = 0 :=
    fun hg => by
      obtain ⟨s, hv⟩ := hg.exists_hasVogelParameters hsim h
      exact hv.vogelCharacter_vogelU h hsim (Or.inr (Or.inl (by ring)))
  rcases hcase with hodd | ⟨m, n, hmn, hg⟩ | ⟨n, hg⟩ | ⟨m, n, hg⟩ | ⟨α, -, -, hg⟩ | hg | hg
  · rcases exists_isSl_or_isOsp_or_hasVogelParameters hsim hodd h with
      ⟨m, hg⟩ | ⟨m, n, hg⟩ | ⟨a, b, hv⟩
    · refine sl hg ?_
      rintro rfl
      exact hsim.not_isSl_zero_zero hg
    · exact osp hg
    · exact hv.vogelCharacter_vogelU h hsim (Or.inr (Or.inr rfl))
  · exact sl hg hmn
  · obtain ⟨s, hv⟩ := hg.exists_hasVogelParameters hsim h
    exact hv.vogelCharacter_vogelU h hsim (Or.inl (by ring))
  · exact osp hg
  · exact absurd ⟨α, hg⟩ hD
  · obtain ⟨t, ht, hc⟩ := hg.exists_hasLadderValue hsim h
    exact hc.vogelCharacter_vogelU h hsim ht (Or.inr rfl)
  · obtain ⟨t, ht, hc⟩ := hg.exists_hasLadderValue hsim h
    exact hc.vogelCharacter_vogelU h hsim ht (Or.inl rfl)

end LieSuperalgebraB
