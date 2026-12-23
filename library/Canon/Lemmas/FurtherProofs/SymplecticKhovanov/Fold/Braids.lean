import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Nested.Lagrangian
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.FloerShift
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.StabilisedLoop
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Joined
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Transported
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Calculus

/-!
# Braids act on graded submanifolds

Every braid carries every graded submanifold of the fibre over the symmetric points to another one,
and products, inverses and shifts of gradings are respected.

## Main results

* `SeidelSmith.exists_carries`
* `SeidelSmith.Carries.mul`, `SeidelSmith.Carries.inv`, `SeidelSmith.Carries.shift`
-/

open Set Function EmbeddedKahler SymplecticKhovanov Braid UnorderedConfigurationSpace
open FurtherTheory.SymplecticKhovanov FurtherProofs.SeidelSmith
open scoped ContDiff

namespace SeidelSmith

variable {n : ℕ} {A B C : GradedSubmanifold n} {β γ : BraidGroup (2 * n)}
  {x : UnorderedConfigurationSpace (Fin (2 * n)) ℂ}

/-- A submanifold joined to a product of spheres is such a product. -/
theorem isSpherePower_of_areJoined {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {d k : ℕ} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {F : ℝ → Set E} {L L' : Set E}
    {a a' : E → ℝ} (h : AreJoined η F L a L' a') (hL : SymplecticKhovanov.IsSpherePower k L) :
    SymplecticKhovanov.IsSpherePower k L' := by
  obtain ⟨f, θ, hf, -, rfl, -⟩ := h
  obtain ⟨ρ, hρ, h1⟩ := hf.toIsExactPath.exists_leftInverse (right_mem_Icc.2 zero_le_one)
  exact isSpherePower_image hL (hf.contDiff.comp (contDiff_prodMk_right 1)) hρ h1

/-- A braid carries a submanifold along all loops of its class. -/
theorem Carries.exists_hasBraid (h : Carries β A B)
    (hx : IsConfigurationOf (fun k => (symmetricPoints n k : ℂ)) x) :
    ∃ p : Path x x, HasBraid (symmetricPoints n) β p ∧
      JoinedAlong p A.carrier A.grading B.carrier B.grading := by
  obtain ⟨γ, y, p, hγ, hp, h⟩ := h
  obtain rfl : y = x := by
    have h1 := hp 0
    rw [Icc.coe_zero, hγ.1.2.1, p.source] at h1
    exact h1.2.trans hx.2.symm
  exact ⟨p, hasBraid_of_isBraidLoop hγ hp, h⟩

/-- Only the class of the loop matters. -/
theorem HasBraid.carries {p : Path x x} (hp : HasBraid (symmetricPoints n) β p)
    (h : JoinedAlong p A.carrier A.grading B.carrier B.grading) : Carries β A B := by
  obtain ⟨γ, q, hγ, hq, H⟩ := hp
  exact ⟨γ, x, q, hγ, hq, h.of_homotopic H⟩

/-- The right factor of a product acts first. -/
theorem Carries.mul (h : Carries β A B) (h' : Carries γ B C) : Carries (γ * β) A C := by
  have ht := strictMono_symmetricPoints n
  obtain ⟨p, hp, h⟩ := h.exists_hasBraid (isConfigurationOf_real ht)
  obtain ⟨q, hq, h'⟩ := h'.exists_hasBraid (isConfigurationOf_real ht)
  exact (hq.mul ht hp).carries (h.trans h')

/-- The inverse braid carries back. -/
theorem Carries.inv (h : Carries β A B) : Carries β⁻¹ B A := by
  have ht := strictMono_symmetricPoints n
  obtain ⟨p, hp, h⟩ := h.exists_hasBraid (isConfigurationOf_real ht)
  exact (hp.inv ht).carries h.symm

/-- Integers may be added to the gradings. -/
theorem JoinedAlong.add_int {m : ℕ} {x y : UnorderedConfigurationSpace (Fin (2 * m)) ℂ}
    {p : Path x y} {L L' : Set (Slice m)} {a a' : Slice m → ℝ} (h : JoinedAlong p L a L' a')
    (k : ℤ) : JoinedAlong p L (fun y => a y + k) L' fun y => a' y + k := by
  obtain ⟨c, q, hc, hq, H, f, θ, hf, h0, h1, h2⟩ := h
  refine ⟨c, q, hc, hq, H, f, fun y r => θ y r + k, ⟨hf.toIsExactPath,
    hf.continuousOn.add continuousOn_const, fun y hy r hr => ?_⟩, fun y hy => congrArg (· + _)
      (h0 y hy), h1, fun y hy => congrArg (· + _) (h2 y hy)⟩
  rw [KhovanovStudies.SymplecticKhovanov.exp_two_pi_add_intCast]
  exact hf.hasSquaredPhase y hy r hr

/-- Braids respect the shifts of gradings. -/
theorem Carries.shift (h : Carries β A B) (k : ℤ) : Carries β (A.shift k) (B.shift k) := by
  obtain ⟨γ, x, p, hγ, hp, h⟩ := h
  exact ⟨γ, x, p, hγ, hp, h.add_int k⟩

/-- **Braids act.** -/
theorem exists_carries (hn : 1 ≤ n) (β : BraidGroup (2 * n)) (A : GradedSubmanifold n) :
    ∃ B, Carries β A B := by
  have ht := strictMono_symmetricPoints n
  obtain ⟨γ, hγ⟩ := exists_isBraidLoop ht (sum_symmetricPoints n) β
  obtain ⟨p, hp⟩ := exists_hasTrace_loop hγ.1 (isConfigurationOf_real ht)
  obtain ⟨L', a', h⟩ := exists_areJoined hn hγ.1.1 (fun r hr => (hγ.1.2.2.2 r hr).1)
    (hγ.1.2.1 ▸ A.isExactPath) A.isGrading
  have h1 : IsExactPath (2 * n) (fun _ => fibre n fun k => (symmetricPoints n k : ℂ)) L'
      fun _ => id := by
    obtain ⟨f, θ, hf, -, rfl, -⟩ := h
    have h1 := hf.toIsExactPath.member (right_mem_Icc.2 zero_le_one)
    rwa [← fibre_eq_of_range_eq (hγ.1.2.2.2 1 (right_mem_Icc.2 zero_le_one)).1
      (Complex.ofReal_injective.comp ht.injective) hγ.1.2.2.1.symm] at h1
  exact ⟨⟨L', a', h1, h.isGrading_right, isSpherePower_of_areJoined h A.isSpherePower⟩, γ, _, p, hγ,
    hp, γ, p, hγ.1.1, hp, .refl p, h⟩

/-- The trivial braid carries a submanifold to itself. -/
theorem carries_one (A : GradedSubmanifold n) : Carries 1 A A := by
  have ht := strictMono_symmetricPoints n
  have hγ := isBraidLoop_one ht (sum_symmetricPoints n)
  obtain ⟨p, hp⟩ := exists_hasTrace_loop hγ.1 (isConfigurationOf_real ht)
  refine ⟨_, _, p, hγ, hp, _, p, hγ.1.1, hp, .refl p, fun _ => id, fun y _ => A.grading y,
    ⟨A.isExactPath, A.isGrading.1.comp continuousOn_fst fun z hz => hz.1, fun y hy r _ => ?_⟩,
      fun _ _ => rfl, image_id _, fun _ _ => rfl⟩
  rw [image_id]
  exact A.isGrading.2 y hy

end SeidelSmith
