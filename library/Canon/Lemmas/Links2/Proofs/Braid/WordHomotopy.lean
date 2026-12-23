import Canon.Braid.Geometric
import Canon.Braid.PlaneBraid
import Canon.Lemmas.Checks.GeometricBraid.WordLoop

/-!
# Deformable braids of words

`Braid.geometricBraid` draws a word in Artin's generators and their inverses. The drawings of two
words can be deformed into each other exactly when the words spell the same element of the braid
group.

## Main results

* `Published2.Links.Braid.homotopic_iff_mk_eq`
-/

open Set UnorderedConfigurationSpace
open scoped unitInterval ComplexConjugate

namespace Published2.Links.Braid

open _root_.Braid (PlaneBraid BraidGroup braidEnds strandGraph orderedBase)
open Checks.GeometricBraid (wordLoop)

variable {n : ℕ}

/-- The reflection in the real line of the strands of a braid. -/
private theorem mem_strandGraph_conj (f : Fin n → I → ℂ) : {x | (conj x.1, x.2) ∈ strandGraph f} =
    strandGraph fun k t => conj (f k t) := by
  ext x
  refine exists_congr fun k => ?_
  change f k x.2 = conj x.1 ↔ conj (f k x.2) = x.1
  rw [← (starRingEnd ℂ).injective.eq_iff, Complex.conj_conj]

/-- The loop of configurations of a word is the reflection of its geometric braid. -/
private theorem graph_wordLoop {u : List (Fin (n - 1) × Bool)} {α : PlaneBraid n}
    (h : α.carrier = {x : ℂ × I |
      !₂[x.1.re - 1, x.1.im, 1 - (x.2 : ℝ)] ∈ _root_.Braid.geometricBraid u}) :
    graph (wordLoop u) = {x | (conj x.1, x.2) ∈ α.carrier} := by
  ext ⟨z, t⟩
  rw [h, mem_ofPred_eq, mem_ofPred_eq, _root_.Braid.mk_mem_geometricBraid_iff, sub_sub_cancel]
  refine ⟨fun ⟨k, hk⟩ => ⟨by linarith [t.2.2], by linarith [t.2.1], k, ?_⟩, fun ⟨_, _, k, hk⟩ =>
    ⟨k, ?_⟩⟩
  · change conj (_root_.Braid.strand u k (u.length * t)) + 1 = z at hk
    rw [← hk]
    apply Complex.ext <;> simp
  · change conj (_root_.Braid.strand u k (u.length * t)) + 1 = z
    rw [hk]
    apply Complex.ext <;> simp

/-- **Deformable braids of words.** Let `β` and `γ` be the geometric braids of the words `v` and
`w`, moved to the places `1, …, n` and run through from the top to the bottom. They can be deformed
into each other exactly when `v` and `w` spell the same element of the braid group. -/
theorem homotopic_iff_mk_eq {v w : List (Fin (n - 1) × Bool)} {β γ : PlaneBraid n}
    (hβ : β.carrier = {x : ℂ × I |
      !₂[x.1.re - 1, x.1.im, 1 - (x.2 : ℝ)] ∈ _root_.Braid.geometricBraid v})
    (hγ : γ.carrier = {x : ℂ × I |
      !₂[x.1.re - 1, x.1.im, 1 - (x.2 : ℝ)] ∈ _root_.Braid.geometricBraid w}) :
    β.Homotopic γ ↔ BraidGroup.mk n (FreeGroup.mk v) = BraidGroup.mk n (FreeGroup.mk w) := by
  obtain ⟨φ, hφ, hw⟩ := Checks.GeometricBraid.exists_hom_wordLoop n
  rw [← hφ.1.eq_iff, hw, hw, MulOpposite.op_injective.eq_iff]
  refine Iff.trans ?_ ((homotopic_iff_exists_deformation (w₀ := orderedBase n) _ _).symm.trans
    Path.Homotopic.Quotient.eq.symm)
  have hends : conj '' braidEnds n = braidEnds n := by
    rw [braidEnds, ← range_comp]
    exact congrArg range (funext fun k => by simp)
  constructor
  · rintro ⟨g, hc, hg, h0, h1⟩
    refine ⟨fun k => ⟨fun x => conj (g k x), Complex.continuous_conj.comp (hc k)⟩,
      fun x k l h => (hg x.1).injective x.2 ((starRingEnd ℂ).injective h), fun s k => ⟨?_, ?_⟩,
      ?_, ?_⟩
    · exact hends.subset ⟨_, (hg s).range_zero.subset ⟨k, rfl⟩, rfl⟩
    · exact hends.subset ⟨_, (hg s).range_one.subset ⟨k, rfl⟩, rfl⟩
    · exact (graph_wordLoop hβ).trans (by rw [← h0, mem_strandGraph_conj]; rfl)
    · exact (graph_wordLoop hγ).trans (by rw [← h1, mem_strandGraph_conj]; rfl)
  · rintro ⟨g, hg, hg', h0, h1⟩
    have hr : ∀ t : I, (∀ s k, g k (s, t) ∈ range (orderedBase n).1) → ∀ s,
        range (fun k => conj (g k (s, t))) = braidEnds n := fun t h s => by
      refine (range_comp conj fun k => g k (s, t)).trans (Eq.trans (congrArg _ ?_) hends)
      exact congrArg points (mk_eq_of_forall_mem (w := ⟨fun k => g k (s, t), hg (s, t)⟩) (h s))
    refine ⟨fun k x => conj (g k x), fun k => Complex.continuous_conj.comp (g k).continuous,
      fun s => ⟨fun k => Complex.continuous_conj.comp ((g k).continuous.comp (by fun_prop)),
        fun t k l h => hg (s, t) ((starRingEnd ℂ).injective h), hr 0 (fun s k => (hg' s k).1) s,
        hr 1 (fun s k => (hg' s k).2) s⟩, ?_, ?_⟩
    · have h : _ = strandGraph fun k t => g k (0, t) := (graph_wordLoop hβ).symm.trans h0
      rw [← mem_strandGraph_conj, ← h]
      simp
    · have h : _ = strandGraph fun k t => g k (1, t) := (graph_wordLoop hγ).symm.trans h1
      rw [← mem_strandGraph_conj, ← h]
      simp

end Published2.Links.Braid
