/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Braid.Markov.Proofs
import Canon.Lemmas.StatementNotions.OblomkovRozansky.Markov.KinkHomology
import Canon.OblomkovRozansky.Proofs.BraidHomologyConj

/-!
# The normalised homology of a braid as an invariant of its closure

Oblomkov and Rozansky normalise the homology of a braid so that it depends only on the link to which
the braid closes.  By Markov's theorem a braid has to be compared with its conjugates and with its
stabilisations.  A positive crossing with a new last strand changes neither the homology nor the
normalisation.  A negative one raises the exterior power by one and lowers the weight of `q` by two,
which the normalisation makes up for.

## Main results

* `FurtherNotions.OblomkovRozansky.exists_normalisedBraidHomology_iso`: braids with isotopic closures
  have the same normalised homology.
-/

open CategoryTheory Braid FurtherTheory OblomkovRozansky
open scoped Manifold

noncomputable section

namespace FurtherNotions.OblomkovRozansky

/-- Two spaces on which the scalings act by one character are isomorphic as representations if they
are as vector spaces. -/
theorem nonempty_weightRep_iso (a b : ℤ) {V W : ModuleCat.{0} ℂ} (h : Nonempty (V ≃ₗ[ℂ] W)) :
    Nonempty (weightRep a b V ≅ weightRep a b W) :=
  h.map fun e => Rep.mkIso (.mk e fun g => LinearMap.ext fun v =>
    e.map_smul ((g.1 ^ a * g.2 ^ b : ℂˣ) : ℂ) v)

/-- If the number of strands minus the writhe grows by `2 d`, the exterior power by `d` and the
weight of `q` falls by `2 d`, then the normalised homology stays the same. -/
theorem nonempty_normalisedBraidHomology_iso {n n' : ℕ} {β : BraidGroup n} {β' : BraidGroup n'}
    (d : ℕ) (s : ZMod 2)
    (hd : (n' : ℤ) - Multiplicative.toAdd (BraidGroup.exponentSum n' β') =
      n - Multiplicative.toAdd (BraidGroup.exponentSum n β) + 2 * d)
    (h : ∀ (m : ℕ) (ε : ZMod 2) (i j : ℤ), Nonempty (unshiftedHypercohomology β m ε (i, j) ≃ₗ[ℂ]
      unshiftedHypercohomology β' (m + d) (ε + s) (i - 2 * d, j)))
    (h0 : ∀ m < d, ∀ (ε : ZMod 2) (i : ℤ × ℤ), Subsingleton (unshiftedHypercohomology β' m ε i))
    (k i j : ℤ) (ε : ZMod 2) :
    Nonempty (normalisedBraidHomology β k i j ε ≅ normalisedBraidHomology β' k i j (ε + s)) := by
  unfold normalisedBraidHomology
  dsimp only
  generalize Multiplicative.toAdd (BraidGroup.exponentSum n β) = w at hd
  generalize Multiplicative.toAdd (BraidGroup.exponentSum n' β') = w' at hd
  refine nonempty_weightRep_iso i j ?_
  by_cases hr : Even (k - w + n - 1) ∧ 0 ≤ k - w + n - 1
  · obtain ⟨m, hm⟩ := hr.1
    rw [if_pos hr, if_pos ⟨⟨m + d, by omega⟩, by omega⟩, characterShift, characterShift,
      show ((k - w' + n' - 1) / 2).toNat = ((k - w + n - 1) / 2).toNat + d by omega,
      show ((i, j) - (-w' + (n' : ℤ), 0) : ℤ × ℤ) = (i - (-w + n) - 2 * d, j) from
        Prod.ext (by show i - (-w' + n') = _; omega) (sub_zero j),
      show ((i, j) - (-w + (n : ℤ), 0) : ℤ × ℤ) = (i - (-w + n), j) from
        Prod.ext rfl (sub_zero j)]
    exact h _ ε _ j
  · rw [if_neg hr]
    have : Subsingleton (if Even (k - w' + n' - 1) ∧ 0 ≤ k - w' + n' - 1 then
        characterShift (-w' + n', 0) (unshiftedHypercohomology β' ((k - w' + n' - 1) / 2).toNat
          (ε + s)) (i, j) else ModuleCat.of ℂ PUnit : ModuleCat ℂ) := by
      split_ifs with hr'
      · obtain ⟨m, hm⟩ := hr'.1
        exact h0 _ (by by_contra hc; exact hr ⟨⟨m - d, by omega⟩, by omega⟩) _ _
      · exact inferInstanceAs (Subsingleton PUnit)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- A crossing with a new last strand adds these degrees to the homology of a braid. -/
theorem nonempty_braidHypercohomology_kink {m : ℕ} (β : BraidGroup (m + 1)) :
    let σ : BraidGroup (m + 1 + 1) := BraidGroup.σ (Fin.last m)
    (∀ (k : ℕ) (q t : ℤ) (ε : ZMod 2), Nonempty (braidHypercohomology β k q t ε ≃ₗ[ℂ]
      braidHypercohomology (BraidGroup.inclSucc (m + 1) β * σ) (k + 0) (q + (2 * m + 3)) (t + 1)
        (ε + 0))) ∧
    (∀ (k : ℕ) (q t : ℤ) (ε : ZMod 2), Nonempty (braidHypercohomology β k q t ε ≃ₗ[ℂ]
      braidHypercohomology (BraidGroup.inclSucc (m + 1) β * σ⁻¹) (k + 1) (q + (2 * m + 3)) (t + 0)
        (ε + 1))) ∧
    ∀ k < 1, ∀ (q t : ℤ) (ε : ZMod 2),
      Subsingleton (braidHypercohomology (BraidGroup.inclSucc (m + 1) β * σ⁻¹) k q t ε) := by
  intro σ
  obtain ⟨w, rfl⟩ := exists_braidWord β
  have hU := isUnitFactorization_unitMatrixFactorization
  have hP := fun n => isPositiveCrossing_positiveCrossingFactorization (n := n)
  have hN := fun n => isNegativeCrossing_negativeCrossingFactorization (n := n)
  let w' (s : Bool) : List (Fin (m + 1) × Bool) :=
    w.map (fun a => (⟨a.1, by omega⟩, a.2)) ++ [(⟨m, by omega⟩, s)]
  have hw' (s : Bool) : BraidGroup.mk (m + 1 + 1) (FreeGroup.mk (w' s)) =
      BraidGroup.inclSucc (m + 1) (BraidGroup.mk (m + 1) (FreeGroup.mk w)) *
        if s then σ else σ⁻¹ := by
    rw [BraidGroup.inclSucc_mk_mk, ← FreeGroup.mul_mk, map_mul]
    cases s <;> rfl
  have ht := Markov.homology_positiveKink (hU _) (hP _) (hN _) (hU _) (hP _) (hN _) w
  have hf := Markov.homology_negativeKink (hU _) (hP _) (hN _) (hU _) (hP _) (hN _) w
  have key (s : Bool) (k : ℕ) (q t : ℤ) (ε : ZMod 2) :
      Nonempty (braidHypercohomology (BraidGroup.inclSucc (m + 1)
          (BraidGroup.mk (m + 1) (FreeGroup.mk w)) * if s then σ else σ⁻¹) k q t ε ≃ₗ[ℂ]
        BraidHomology (n := m + 1 + 1) (unitMatrixFactorization (m + 1 + 1))
          positiveCrossingFactorization negativeCrossingFactorization (w' s) k q t ε) := by
    rw [← hw']
    exact nonempty_braidHypercohomology_mk (n := m + 1 + 1) (w' s) k q t ε
  refine ⟨fun k q t ε => ?_, fun k q t ε => ?_, fun k hk q t ε => ?_⟩
  · exact ⟨((nonempty_braidHypercohomology_mk w k q t ε).some.trans (ht k q t ε).some.symm).trans
      (key true _ _ _ _).some.symm⟩
  · exact ⟨((nonempty_braidHypercohomology_mk w k q t ε).some.trans (hf.1 k q t ε).some.symm).trans
      (key false _ _ _ _).some.symm⟩
  · have := hf.2 k hk q t ε
    exact (key false k q t ε).some.toEquiv.subsingleton

/-- The same in terms of weights, which are counted down from numbers that depend on the writhe. -/
theorem nonempty_unshiftedHypercohomology_kink {m d : ℕ} {s : ZMod 2} {r : ℤ} (hr : r = 1 - d)
    {β : BraidGroup (m + 1)} {β' : BraidGroup (m + 1 + 1)}
    (he : Multiplicative.toAdd (BraidGroup.exponentSum (m + 1 + 1) β') =
      Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) β) + 1 - 2 * d)
    (h : ∀ (k : ℕ) (q t : ℤ) (ε : ZMod 2), Nonempty (braidHypercohomology β k q t ε ≃ₗ[ℂ]
      braidHypercohomology β' (k + d) (q + (2 * m + 3)) (t + r) (ε + s)))
    (k : ℕ) (ε : ZMod 2) (i j : ℤ) : Nonempty (unshiftedHypercohomology β k ε (i, j) ≃ₗ[ℂ]
      unshiftedHypercohomology β' (k + d) (ε + s) (i - 2 * d, j)) := by
  obtain ⟨a⟩ := nonempty_weight_equiv β k ε i j
  obtain ⟨a'⟩ := nonempty_weight_equiv β' (k + d) (ε + s) (i - 2 * d) j
  rw [he] at a'
  generalize Multiplicative.toAdd (BraidGroup.exponentSum (m + 1) β) = e at a a'
  rw [show ((m + 1 + 1 : ℕ) : ℤ) * ((m + 1 + 1 : ℕ) - 1) + (e + 1 - 2 * d) - (i - 2 * d) =
      (m + 1 : ℕ) * ((m + 1 : ℕ) - 1) + e - i + (2 * m + 3) by push_cast; ring,
    show ((k + d : ℕ) : ℤ) + (e + 1 - 2 * d) - j = k + e - j + r by rw [hr]; push_cast; ring] at a'
  obtain ⟨b⟩ := h k ((m + 1 : ℕ) * ((m + 1 : ℕ) - 1) + e - i) (k + e - j) ε
  exact ⟨(a.trans b).trans a'.symm⟩

/-- A stabilised braid has the same normalised homology, up to the parity. -/
theorem exists_normalisedBraidHomology_iso_of_isStabilisation {x y : Σ n, BraidGroup n}
    (h : IsStabilisation x y) : ∃ s : ZMod 2, ∀ (k i j : ℤ) (ε : ZMod 2),
      Nonempty (normalisedBraidHomology x.2 k i j ε ≅
        normalisedBraidHomology y.2 k i j (ε + s)) := by
  obtain ⟨n, β⟩ := x
  obtain ⟨⟨m, hm⟩, hi, hy⟩ := h
  obtain rfl : n = m + 1 := hi.symm
  obtain ⟨h1, h2, h3⟩ := nonempty_braidHypercohomology_kink β
  rcases hy with rfl | rfl
  · have he := BraidGroup.toAdd_exponentSum_inclSucc_mul_σ m β
    exact ⟨0, nonempty_normalisedBraidHomology_iso 0 0
      (by refine (congrArg (((m + 1 + 1 : ℕ) : ℤ) - ·) he).trans ?_; push_cast; ring)
      (nonempty_unshiftedHypercohomology_kink (by simp) (he.trans (by simp)) h1)
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · have he := BraidGroup.toAdd_exponentSum_inclSucc_mul_σ_inv m β
    refine ⟨1, nonempty_normalisedBraidHomology_iso 1 1
      (by refine (congrArg (((m + 1 + 1 : ℕ) : ℤ) - ·) he).trans ?_; push_cast; ring)
      (nonempty_unshiftedHypercohomology_kink (by simp) (he.trans (by push_cast; ring)) h2)
      fun k hk ε i => ?_⟩
    obtain ⟨a⟩ := nonempty_weight_equiv (n := m + 1 + 1) _ k ε i.1 i.2
    exact a.toEquiv.subsingleton_congr.2 (h3 k hk _ _ ε)

/-- **The homology of a braid is an isotopy invariant of its closure.**  If the closures of two
braids are equivalent oriented links, then the spaces `𝓗^k` of the two braids are isomorphic, with
the action of the two scalings; the isomorphism keeps the parity or changes it everywhere. -/
theorem exists_normalisedBraidHomology_iso {n n' l l' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n')
    {β : BraidGroup n} {β' : BraidGroup n'}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l'}
    (hL : IsClosure β L) (hL' : IsClosure β' L') (h : ∃ e : l = l', (e ▸ L).Equivalent L') :
    ∃ s : ZMod 2, ∀ (k i j : ℤ) (ε : ZMod 2),
      Nonempty (normalisedBraidHomology β k i j ε ≅
        normalisedBraidHomology β' k i j (ε + s)) := by
  have key (x y : Σ n, BraidGroup n) (h : MarkovEquiv x y) :
      ∃ s : ZMod 2, ∀ (k i j : ℤ) (ε : ZMod 2), Nonempty (normalisedBraidHomology x.2 k i j ε ≅
        normalisedBraidHomology y.2 k i j (ε + s)) := by
    have symm {x y : Σ n, BraidGroup n} : (∃ s : ZMod 2, ∀ (k i j : ℤ) (ε : ZMod 2),
        Nonempty (normalisedBraidHomology x.2 k i j ε ≅
          normalisedBraidHomology y.2 k i j (ε + s))) → ∃ s : ZMod 2, ∀ (k i j : ℤ) (ε : ZMod 2),
        Nonempty (normalisedBraidHomology y.2 k i j ε ≅
          normalisedBraidHomology x.2 k i j (ε + s)) := fun ⟨s, hs⟩ =>
      ⟨-s, fun k i j ε => by
        obtain ⟨e⟩ := hs k i j (ε + -s)
        rw [neg_add_cancel_right] at e
        exact ⟨e.symm⟩⟩
    induction h with
    | rel x y h =>
      rcases h with ⟨α, rfl⟩ | h | h
      · refine ⟨0, fun k i j ε => ?_⟩
        have h := (braidHomology_conj_proved x.1 x.2 α⁻¹).2.2.2 k i j ε
        rw [inv_inv] at h
        rw [add_zero]
        exact nonempty_weightRep_iso i j h
      · exact exists_normalisedBraidHomology_iso_of_isStabilisation h
      · exact symm (exists_normalisedBraidHomology_iso_of_isStabilisation h)
    | refl x => exact ⟨0, fun k i j ε => by rw [add_zero]; exact ⟨Iso.refl _⟩⟩
    | symm x y _ ih => exact symm ih
    | trans x y z _ _ ih ih' =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨s', hs'⟩ := ih'
      refine ⟨s + s', fun k i j ε => ?_⟩
      obtain ⟨e⟩ := hs k i j ε
      obtain ⟨e'⟩ := hs' k i j (ε + s)
      rw [add_assoc] at e'
      exact ⟨e ≪≫ e'⟩
  exact key ⟨n, β⟩ ⟨n', β'⟩
    ((equivalent_closures_iff_markovEquiv_proved hn hn' β β' L L' hL hL').1 h)

end FurtherNotions.OblomkovRozansky

end
