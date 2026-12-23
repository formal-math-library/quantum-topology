import Canon.Lemmas.Braid.GammaGroup.ClosureRel
import Canon.Lemmas.Braid.GammaGroup.ClosureSum
import Canon.Lemmas.Knot.ParametrizedBridge
import Canon.Published3.Braid.ClosureExtension
import Canon.Published3.Braid.ClosureGamma
import Canon.Published3.Braid.GrowthMove

/-!
# Closed braids in the proof of Stanford's theorem

The proof that two knots which no Vassiliev invariant of small order tells apart are closures of
braids that differ deep in the pure braid group works with a relation between knots, with steps
between closed braids and with knot invariants on the group rings of the braid groups. They are the
official notions.

The proof closes a braid in the usual way, so that the closure is a knot for the braids with one
cycle, on any number of strands. The official functional closes a pure braid by the short-circuit
closure, and is defined on the group ring of the union `P_∞` of the pure braid groups. A pure braid
followed by a fixed braid with one cycle is closed to the short-circuit closure of a pure braid on
about twice as many strands, which depends on it by a homomorphism.

## Main results

* `Published3.Links.ClosedBraids.closureGammaRel_iff`: the relation between knots.
* `Published3.Links.ClosedBraids.growthStep_iff`: the steps between closed braids.
* `Published3.Links.ClosedBraids.exists_closureSum_eq`: the functional of the proof is the official
  one after an additive map that does not depend on the invariant.
* `Published3.Links.ClosedBraids.exists_closureExtension_eq`: all values of the official functional
  at pure braids arise in this way.
* `Published3.Links.ClosedBraids.existsUnique_comp_knotType`: an invariant of knots is a function of
  the knot type.
-/

open scoped Manifold
open Braid Braid.BraidGroup Published3.Braid

namespace Published3.Links.ClosedBraids

/-- **The relation of Stanford's theorem.** The proof numbers the relations from one, so that its
relation number `n + 1` is the official one for invariants of order at most `n`. -/
theorem closureGammaRel_iff (n : ℕ)
    (K₁ K₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ClosureGammaRel (n + 1) K₁ K₂ ↔ ClosureGammaEquivalent n K₁ K₂ :=
  Iff.rfl

/-- **A growth step is a conjugation or a stabilisation of closed braids.** -/
theorem growthStep_iff (x y : Σ n, BraidGroup n) :
    GrowthStep x y ↔ (∃ α : BraidGroup x.1, y = ⟨x.1, α⁻¹ * x.2 * α⟩) ∨ GrowthMove x y := by
  constructor
  · rintro (⟨a, b⟩ | ⟨e, u, v, b⟩)
    · exact Or.inl ⟨a⁻¹, by simp⟩
    · refine Or.inr ⟨v⁻¹, ⟨_, inclSucc _ (v * b * v⁻¹) * if e then σ (n := _ + 2) (Fin.last _) else
        (σ (n := _ + 2) (Fin.last _))⁻¹⟩, u⁻¹, ⟨Fin.last _, rfl, ?_⟩, by simp⟩
      cases e
      · exact Or.inr (by simp)
      · exact Or.inl (by simp)
  · obtain ⟨m, b⟩ := x
    rintro (⟨α, rfl⟩ | ⟨α, z, β, ⟨i, hi, h⟩, rfl⟩)
    · exact GrowthStep.conj_of_eq α⁻¹ b (by group)
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨i, hi.symm⟩
      obtain rfl : i = Fin.last k := Fin.ext (Nat.succ_injective hi)
      rcases h with rfl | rfl
      · exact GrowthStep.stab_of_eq true β⁻¹ α⁻¹ b (by simp)
      · exact GrowthStep.stab_of_eq false β⁻¹ α⁻¹ b (by simp)

universe u

variable {A : Type u}

/-- An invariant of knots is a function of the knot type. -/
theorem existsUnique_comp_knotType
    {v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : ∀ K K', K.IsotopicB K' → v K = v K') :
    ∃! v' : KnotType → A, (fun K => v' K.knotType) = v := by
  have hs := Knot.Link.knotType_surjective
  refine ⟨v ∘ Function.surjInv hs, funext fun K => hv _ _ (Knot.Link.knotType_eq_iff.1
    (Function.surjInv_eq hs _)), fun w hw => ?_⟩
  subst hw
  exact funext fun T => congrArg w (Function.surjInv_eq hs T).symm

variable [AddCommGroup A]

/-- The official functional at a pure braid is the value of the invariant at a knot that closes
it. -/
private theorem closureExtension_of (v : KnotType → A) {x : InfinitePureBraidGroup}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsShortCircuitClosure x K) :
    closureExtension v (MonoidAlgebra.of ℤ _ x) = v K.knotType := by
  rw [((existsUnique_knotType x).exists.choose_spec K).1 h]
  simp [closureExtension, shortCircuitMap]

/-- The functional of the proof at a braid is the value of the invariant at a knot that closes
it. -/
private theorem knotValue_of (v : KnotType → A) {N : ℕ} {β : BraidGroup N}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsClosure β K) : knotValue (fun K => v K.knotType) β = v K.knotType :=
  knotValue_eq (fun _ _ i => congrArg v (Knot.Link.knotType_eq_iff.2 i)) h

/-- **The functional of the proof is the official one**, after an additive map `T` from the group
rings of the braid groups to the group ring of `P_∞` that does not depend on the invariant. It takes
a pure braid `q` followed by the braid `c k`, whose permutation is one cycle, to the pure braid
`ι k q`, for homomorphisms `ι k` of the pure braid groups. -/
theorem exists_closureSum_eq :
    ∃ (c : ∀ k : ℕ, BraidGroup (k + 1))
      (ι : ∀ k : ℕ, ↥(PureBraidGroup (k + 1)) →* ↥(PureBraidGroup (2 * k + 1)))
      (T : ∀ N : ℕ, MonoidAlgebra ℤ (BraidGroup N) →+ MonoidAlgebra ℤ InfinitePureBraidGroup),
      (∀ (k : ℕ) (i j : Fin (k + 1)), (toPerm (k + 1) (c k)).SameCycle i j) ∧
      (∀ (k : ℕ) (q : ↥(PureBraidGroup (k + 1))), T (k + 1) (MonoidAlgebra.of ℤ _ (q * c k)) =
        MonoidAlgebra.of ℤ _ (InfinitePureBraidGroup.of k (ι k q))) ∧
      ∀ {A : Type u} [AddCommGroup A] (v : KnotType → A) (N : ℕ),
        closureSum (fun K => v K.knotType) N = (closureExtension v).comp (T N) := by
  obtain ⟨c, ι, hc, hι⟩ := exists_cycle_hom_isShortCircuitClosure
  have hval : ∀ (k : ℕ) (q : ↥(PureBraidGroup (k + 1))) {A : Type u} [AddCommGroup A]
      (v : KnotType → A), knotValue (fun K => v K.knotType) ((q : BraidGroup (k + 1)) * c k) =
        closureExtension v (MonoidAlgebra.of ℤ _ (InfinitePureBraidGroup.of k (ι k q))) := by
    intro k q A _ v
    obtain ⟨K, hK⟩ := (exists_isClosure_mul_iff q.2 (c k)).2
      (exists_isClosure_of_sameCycle k.succ_pos (hc k))
    rw [knotValue_of v hK, closureExtension_of v (hι k q K hK)]
  have key : ∀ (k : ℕ) (β : BraidGroup (k + 1)), ∃ t : MonoidAlgebra ℤ InfinitePureBraidGroup,
      (∀ q : ↥(PureBraidGroup (k + 1)), β = q * c k →
        t = MonoidAlgebra.of ℤ _ (InfinitePureBraidGroup.of k (ι k q))) ∧
      ∀ {A : Type u} [AddCommGroup A] (v : KnotType → A),
        knotValue (fun K => v K.knotType) β = closureExtension v t := by
    intro k β
    by_cases h : ∃ q : ↥(PureBraidGroup (k + 1)), β = q * c k
    · obtain ⟨q, rfl⟩ := h
      refine ⟨_, fun q' e => ?_, hval k q⟩
      rw [Subtype.ext (mul_right_cancel e)]
    by_cases h' : ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsClosure β K
    · obtain ⟨K, hK⟩ := h'
      obtain ⟨a, q, hq, e⟩ := exists_conj_eq_pure_mul hK (hc k)
      refine ⟨MonoidAlgebra.of ℤ _ (InfinitePureBraidGroup.of k (ι k ⟨q, hq⟩)),
        fun q e => (h ⟨q, e⟩).elim, fun v => ?_⟩
      rw [← hval k ⟨q, hq⟩ v, ← e, knotValue_conj]
    · exact ⟨0, fun q e => (h ⟨q, e⟩).elim, fun v => by rw [knotValue_of_not _ h', map_zero]⟩
  choose t ht ht' using key
  refine ⟨c, ι, fun N => match N with
    | 0 => 0
    | k + 1 => (Finsupp.liftAddHom fun β => zmultiplesHom _ (t k β)).comp
        (MonoidAlgebra.coeffAddEquiv (R := ℤ) (M := BraidGroup (k + 1))).toAddMonoidHom, hc,
    fun k q => ?_, fun {A} _ v N => MonoidAlgebra.addMonoidHom_ext fun β n => ?_⟩
  · simpa using ht k _ q rfl
  · rw [closureSum_single]
    match N with
    | 0 =>
      rw [knotValue_of_not _ fun ⟨K, hK⟩ => absurd hK.one_le (by simp)]
      simp
    | k + 1 => simp [ht' k β v, -zsmul_eq_mul]

/-- **The official functional at a pure braid is the functional of the proof at a braid**, which
does not depend on the invariant. -/
theorem exists_closureExtension_eq (x : InfinitePureBraidGroup) :
    ∃ (N : ℕ) (β : BraidGroup N), ∀ {A : Type u} [AddCommGroup A] (v : KnotType → A),
      closureExtension v (MonoidAlgebra.of ℤ _ x) =
        closureSum (fun K => v K.knotType) N (MonoidAlgebra.of ℤ _ β) := by
  obtain ⟨K, hK⟩ := exists_isShortCircuitClosure x
  obtain ⟨N, β, hβ⟩ := Vassiliev.exists_isClosure_knot K
  exact ⟨N, β, fun v => by rw [closureExtension_of v hK, closureSum_of_eq, knotValue_of v hβ]⟩

end Published3.Links.ClosedBraids
