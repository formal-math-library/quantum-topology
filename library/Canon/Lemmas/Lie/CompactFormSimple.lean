import Canon.Lemmas.Gauge.CompactSimpleLieAlgebra
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.SimpleEquiv
import Canon.Lie.CompactForm

/-!
# Simple compact groups and their complexified Lie algebras

## Main results

* `LieAlgebra.IsKilling.IsSimplyConnectedCompactForm.isCompactSimplyConnectedSimple_iff`: a simply
  connected compact group is simple if and only if its complexified Lie algebra is simple.
-/

open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.IsKilling

variable {L n : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- An element of the complex span of a real subspace is the sum of an element of the subspace and
of `i` times another one. -/
theorem exists_add_I_smul_eq {I : Submodule ℝ (Matrix n n ℂ)} {U : Matrix n n ℂ}
    (hU : U ∈ Submodule.span ℂ (I : Set (Matrix n n ℂ))) :
    ∃ X ∈ I, ∃ Y ∈ I, X + Complex.I • Y = U := by
  induction hU using Submodule.span_induction with
  | mem X hX => exact ⟨X, hX, 0, I.zero_mem, by simp⟩
  | zero => exact ⟨0, I.zero_mem, 0, I.zero_mem, by simp⟩
  | add U U' _ _ h h' =>
    obtain ⟨X, hX, Y, hY, rfl⟩ := h
    obtain ⟨X', hX', Y', hY', rfl⟩ := h'
    exact ⟨X + X', I.add_mem hX hX', Y + Y', I.add_mem hY hY', by rw [smul_add]; abel⟩
  | smul r U _ h =>
    obtain ⟨X, hX, Y, hY, rfl⟩ := h
    refine ⟨r.re • X - r.im • Y, I.sub_mem (I.smul_mem _ hX) (I.smul_mem _ hY),
      r.im • X + r.re • Y, I.add_mem (I.smul_mem _ hX) (I.smul_mem _ hY), ?_⟩
    ext i j
    simp [Complex.ext_iff]
    constructor <;> ring

variable [Fintype n]

/-- The commutators of the complex spans of two sets of matrices lie in the complex span of the
commutators. -/
theorem commutator_mem_span {S T : Set (Matrix n n ℂ)} {J : Submodule ℂ (Matrix n n ℂ)}
    (h : ∀ X ∈ S, ∀ Y ∈ T, X * Y - Y * X ∈ J) {X Y : Matrix n n ℂ}
    (hX : X ∈ Submodule.span ℂ S) (hY : Y ∈ Submodule.span ℂ T) : X * Y - Y * X ∈ J := by
  induction hX, hY using Submodule.span_induction₂ with
  | mem_mem X Y hX hY => exact h X hX Y hY
  | zero_left => simp
  | zero_right => simp
  | add_left X X' Y _ _ _ h h' => convert J.add_mem h h' using 1; noncomm_ring
  | add_right X Y Y' _ _ _ h h' => convert J.add_mem h h' using 1; noncomm_ring
  | smul_left r X Y _ _ h => simpa [smul_sub] using J.smul_mem r h
  | smul_right r X Y _ _ h => simpa [smul_sub] using J.smul_mem r h

variable [DecidableEq n]

/-- **A simply connected compact group is simple exactly when its complexified Lie algebra is.** -/
theorem IsSimplyConnectedCompactForm.isCompactSimplyConnectedSimple_iff
    {G : Submonoid (Matrix n n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ}
    (h : IsSimplyConnectedCompactForm G φ) :
    Gauge.IsCompactSimplyConnectedSimple G ↔ LieAlgebra.IsSimple ℂ L := by
  let f : L →ₗ⁅ℂ⁆ Matrix n n ℂ := { φ with map_lie' := h.map_lie _ _ }
  refine ⟨fun hG => isSimple_of_lieEquiv (LieEquiv.ofInjective f h.injective)
    (hG.isSimple h.range_eq), fun hL => ⟨h.isUnit, h.isCompact, h.simplyConnectedSpace, ?_,
    fun I hI hbr => ?_⟩⟩
  · by_contra! hc
    refine hL.non_abelian ⟨fun x y => h.injective ?_⟩
    rw [map_zero, h.map_lie]
    exact (Submodule.mem_bot ℂ).1 (commutator_mem_span
      (fun X hX Y hY => (Submodule.mem_bot ℂ).2 (sub_eq_zero.2 (hc X hX Y hY)))
      (h.range_eq.le ⟨x, rfl⟩) (h.range_eq.le ⟨y, rfl⟩))
  · let J : LieIdeal ℂ L :=
      { (Submodule.span ℂ (I : Set (Matrix n n ℂ))).comap φ with
        lie_mem := fun {x y} hy => by
          change φ ⁅x, y⁆ ∈ Submodule.span ℂ (I : Set (Matrix n n ℂ))
          rw [h.map_lie]
          exact commutator_mem_span (fun X hX Y hY => Submodule.subset_span (hbr X hX Y hY))
            (h.range_eq.le ⟨x, rfl⟩) hy }
    have hmem {X : Matrix n n ℂ} (hX : X ∈ Gauge.lieAlgebra G) : ∃ x, φ x = X :=
      h.range_eq.ge (Submodule.subset_span hX)
    refine (hL.eq_bot_or_eq_top J).imp (fun hJ => (Submodule.eq_bot_iff _).2 fun X hX => ?_)
      fun hJ => hI.antisymm fun X hX => ?_
    · obtain ⟨x, rfl⟩ := hmem (hI hX)
      have hx : x ∈ J := Submodule.subset_span hX
      rw [hJ, LieSubmodule.mem_bot] at hx
      rw [hx, map_zero]
    · obtain ⟨x, rfl⟩ := hmem hX
      have hx : x ∈ J := hJ ▸ LieSubmodule.mem_top x
      obtain ⟨Y, hY, Z, hZ, e⟩ := exists_add_I_smul_eq hx
      obtain ⟨P, hP⟩ := Gauge.exists_submodule_lieAlgebra h.isCompact.isClosed
      rw [FurtherTheory.eq_zero_of_I_smul_mem_lieAlgebra h.isCompact (hI hZ) ((hP _).1 <|
        eq_sub_of_add_eq' e ▸ P.sub_mem ((hP _).2 hX) ((hP _).2 (hI hY))), smul_zero, add_zero] at e
      exact e ▸ hY

end LieAlgebra.IsKilling
