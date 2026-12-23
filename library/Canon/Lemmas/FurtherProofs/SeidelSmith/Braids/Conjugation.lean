import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Grading
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.ExactIsotopic
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Independence
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Nested.Lagrangian
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.DataExist
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.SymmetricTwist
import Canon.Lemmas.FurtherProofs.SeidelSmith.Mirror.Joined
import Canon.Lemmas.FurtherProofs.SeidelSmith.Mirror.Nested
import Canon.SymplecticKhovanov.Invariant.SpherePower

/-!
# Conjugation of the braid

The Floer cohomology of data does not change when the braid is conjugated with a generator.
The motion that exchanges two neighbours on the left and their mirror images on the right stays
symmetric, so it carries the Lagrangian of the nested matching to itself.

## Main results

* `SeidelSmith.exists_isJoinedTo_conj`, `SeidelSmith.nonempty_cohomology_equiv_conj`
-/

open Braid EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Set SymplecticKhovanov
open scoped ComplexConjugate ContDiff

namespace SeidelSmith

variable {n : ℕ}

/-- The generators on the right commute with the braids on the left. -/
theorem σ_mul_addTrivialStrands {j : Fin (2 * n - 1)} (hj : n ≤ j.val) (β : BraidGroup n) :
    BraidGroup.σ j * addTrivialStrands n β = addTrivialStrands n β * BraidGroup.σ j := by
  have h : (MulAut.conj (BraidGroup.σ j)).toMonoidHom.comp (addTrivialStrands n) =
      addTrivialStrands n := BraidGroup.hom_ext fun i => by
    have h1 : BraidGroup.σ (n := 2 * n) ⟨i.val, by omega⟩ * BraidGroup.σ j =
        BraidGroup.σ j * BraidGroup.σ ⟨i.val, by omega⟩ :=
      BraidGroup.σ_comm (by simp only; omega)
    simp [addTrivialStrands, ← h1]
  have h2 := DFunLike.congr_fun h β
  exact mul_inv_eq_iff_eq_mul.1 h2

/-- At symmetric points the Lagrangian consists of the points that are their own mirror images. -/
theorem lagrangian_eq_of_symmetric (hn : 1 ≤ n) {β : BraidGroup n} (D : InvariantData n β)
    (hs : ∀ k, D.points k.rev = -D.points k) :
    D.lagrangian = {y | y ∈ fibre n (fun k => (D.points k : ℂ)) ∧ mirror n y = y} :=
  eq_of_isNested hn D.strictMono hs D.isNestedMatchingLagrangian

/-- Some data for a braid and for its conjugate by a generator are joined. -/
theorem exists_isJoinedTo_conj (hn : 1 ≤ n) (i : Fin (n - 1)) (β : BraidGroup n) :
    ∃ (D : InvariantData n β) (D' : InvariantData n ((BraidGroup.σ i)⁻¹ * β * BraidGroup.σ i)),
      IsJoinedTo D' D := by
  have ht := strictMono_symmetricPoints n
  have h0 := sum_symmetricPoints n
  obtain ⟨D, hD⟩ := exists_invariantData hn ht h0 β
  obtain ⟨D', hD'⟩ := exists_invariantData hn ht h0 ((BraidGroup.σ i)⁻¹ * β * BraidGroup.σ i)
  refine ⟨D, D', ?_⟩
  obtain ⟨c, hc, hcs⟩ := exists_symmetric_isBraidLoop i ht symmetricPoints_rev
  have hb := D.isBraidLoop
  have hb' := D'.isBraidLoop
  rw [hD] at hb
  rw [hD'] at hb'
  -- the loops are conjugate by the symmetric motion
  have ha := isConfigurationOf_real ht
  obtain ⟨p, hp⟩ := exists_hasTrace_loop hb.1 ha
  obtain ⟨p', hp'⟩ := exists_hasTrace_loop hb'.1 ha
  obtain ⟨q, hq⟩ := exists_hasTrace_loop hc.1 ha
  have H : (p'.trans q).Homotopic (q.trans p) := by
    obtain ⟨γ, hγ⟩ := exists_isBraidLoop ht h0
      (BraidGroup.σ (n := 2 * n) ⟨i.val, by omega⟩ *
        (BraidGroup.σ (n := 2 * n) ⟨2 * n - 2 - i.val, by omega⟩)⁻¹ *
          addTrivialStrands n ((BraidGroup.σ i)⁻¹ * β * BraidGroup.σ i))
    obtain ⟨p'', hp''⟩ := exists_hasTrace_loop hγ.1 ha
    refine (homotopic_trans_of_isBraidLoop ht hc hb' hγ hq hp' hp'').symm.trans
      (homotopic_trans_of_isBraidLoop ht hb hc ?_ hp hq hp'')
    have h1 : BraidGroup.σ (n := 2 * n) ⟨i.val, by omega⟩ =
        addTrivialStrands n (BraidGroup.σ i) := by simp [addTrivialStrands]
    have h2 : ∀ γ, Commute (BraidGroup.σ (n := 2 * n) ⟨2 * n - 2 - i.val, by omega⟩)⁻¹
        (addTrivialStrands n γ) := fun γ =>
      (show Commute _ _ from σ_mul_addTrivialStrands (by simp only; omega) γ).inv_left
    rwa [h1, mul_assoc, (h2 _).eq, ← mul_assoc, ← map_mul, ← mul_assoc, mul_inv_cancel_left,
      map_mul, mul_assoc] at hγ
  have hL := lagrangian_eq_of_symmetric hn D (hD ▸ symmetricPoints_rev)
  have hL' := lagrangian_eq_of_symmetric hn D' (hD' ▸ symmetricPoints_rev)
  have hLL : D.lagrangian = D'.lagrangian := by rw [hL, hL', hD, hD']
  have hc0 : c 0 = fun k => (symmetricPoints n k : ℂ) := hc.1.2.1
  obtain ⟨m, hm⟩ := exists_areJoined_mirror hn hc.1.1 hc.1.2.2.2
    (hc.1.2.2.1.trans (congrArg range hc0.symm)) hcs (fun k => by
      rw [hc0, Complex.ofReal_re]
      exact ne_zero_of_symmetric ht symmetricPoints_rev k) (L := D'.lagrangian)
    (by rw [hL', hD', hc0]) D'.isGrading (hLL ▸ D.isGrading)
  exact isJoinedTo_of_homotopic hn hc.1.1 hp' hp hq H (by rw [hLL]; exact hm)

/-- **The first Markov move**: conjugation with a generator. -/
theorem nonempty_cohomology_equiv_conj (hn : 1 ≤ n) (i : Fin (n - 1)) {β : BraidGroup n}
    (D : InvariantData n β) (D' : InvariantData n ((BraidGroup.σ i)⁻¹ * β * BraidGroup.σ i))
    (k : ℤ) : Nonempty (D.floer.cohomology k ≃ₗ[ZMod 2] D'.floer.cohomology k) := by
  obtain ⟨D₁, D₁', h⟩ := exists_isJoinedTo_conj hn i β
  obtain ⟨e₁⟩ := nonempty_cohomology_equiv_of_data hn D D₁ k
  obtain ⟨e₂⟩ := h.nonempty_cohomology_equiv hn k
  obtain ⟨e₃⟩ := nonempty_cohomology_equiv_of_data hn D₁' D' k
  exact ⟨(e₁.trans e₂.symm).trans e₃⟩

end SeidelSmith
