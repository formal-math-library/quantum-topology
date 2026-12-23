/-
The Jucys–Murphy elements commute with the idempotents of paths whose steps they separate.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Parameters.Weights

/-!
# Separation of the steps out of a path

If a path and its beginning are good and the Jucys–Murphy element has one eigenvalue on some of the
steps out of it and another one on all others but the step back, then the sum of the idempotents of
the former commutes with the next Jucys–Murphy element.

* `TubaWenzl.Tower.OnGraph.commute_jm_sum`: the commutation.
* `TubaWenzl.Tower.OnGraph.good_cons`: one step separated from all others is good.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat

universe w v u z

namespace TubaWenzl.Tower.OnGraph

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [BraidedCategory C] {ι : Type z}
  {nb : ι → Finset ι} {L : ι → C} {X : C} {P : Param k} {T : Tower P fun n => End (lpow X n)}
  {p : ExactPairing X X} {γ : k} {o : ι} {c : T.OnGraph p γ nb L o}

/-- Two levels above the step back commutes with the Jucys–Murphy element. -/
theorem commute_jm_turn {n : ℕ} {x : ι} {a : GraphPath nb o n x} (hg : c.Good a) {y : nb x}
    (hg' : c.Good (a.cons y)) :
    Commute (T.jm (n + 2)) (T.incl (n + 2) (c.idem ((a.cons y).cons (c.turn y)))) := by
  obtain ⟨-, hw, hU, -⟩ := (c.isSplitting a).back (c.isSplitting (a.cons y))
    (e_mul_eq_zero_of_ne_turn a y) (c.cond_idem a y) (jm_mul_step hg y) (step_mul_jm hg y)
  have hz : Commute (T.jm (n + 2)) (T.incl (n + 2) (T.incl (n + 1) (c.idem (a.cons y)))) :=
    T.commute_jm_incl_incl hg'
  have h : Commute (T.jm (n + 2))
      (T.incl (n + 2) (c.weight a y • c.idem ((a.cons y).cons (c.turn y)))) := by
    rw [← hU, map_mul, map_mul]
    exact (hz.mul_right (T.commute_jm_e n)).mul_right hz
  rw [← inv_smul_smul₀ hw (c.idem ((a.cons y).cons (c.turn y))), map_smul]
  exact h.smul_right _

/-- **The steps with one eigenvalue**, none of them the step back, commute with the next
Jucys–Murphy element if all other steps but the step back have another eigenvalue. -/
theorem commute_jm_sum {n : ℕ} {x : ι} {a : GraphPath nb o n x} (hg : c.Good a) {y : nb x}
    (hg' : c.Good (a.cons y)) {out : Finset (nb (y : ι))} {u v : k} (huv : u ≠ v)
    (hturn : c.turn y ∉ out) (hu : ∀ z ∈ out, c.val (a.cons y) z = u)
    (hv : ∀ z ∉ out, z ≠ c.turn y → c.val (a.cons y) z = v) :
    Commute (T.jm (n + 2)) (T.incl (n + 2) (∑ z ∈ out, c.idem ((a.cons y).cons z))) := by
  classical
  set E := T.incl (n + 1) (c.idem (a.cons y))
  set t := c.idem ((a.cons y).cons (c.turn y))
  have hE : Commute (T.jm (n + 2)) (T.incl (n + 2) E) := T.commute_jm_incl_incl hg'
  have ht : Commute (T.jm (n + 2)) (T.incl (n + 2) t) := commute_jm_turn hg hg'
  have hj : Commute (T.jm (n + 2)) (T.incl (n + 2) (T.jm (n + 1) * E)) := by
    rw [map_mul]
    exact (T.commute_jm_succ (n + 1)).mul_right hE
  have key : T.jm (n + 1) * E - v • E - (c.val (a.cons y) (c.turn y) - v) • t =
      (u - v) • ∑ z ∈ out, c.idem ((a.cons y).cons z) := by
    simp only [E, ← (c.isSplitting (a.cons y)).sum, Finset.mul_sum, Finset.smul_sum,
      jm_mul_step hg', ← Finset.sum_sub_distrib, ← sub_smul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (c.turn y)), add_sub_cancel_left,
      ← Finset.sum_subset (s₁ := out)]
    · exact Finset.sum_congr rfl fun z hz => by rw [hu z hz]
    · exact fun z hz => Finset.mem_erase.2 ⟨fun h => hturn (h ▸ hz), Finset.mem_univ _⟩
    · exact fun z hz hz' => by rw [hv z hz' (Finset.ne_of_mem_erase hz), sub_self, zero_smul]
  rw [← inv_smul_smul₀ (sub_ne_zero.2 huv) (∑ z ∈ out, c.idem ((a.cons y).cons z)), map_smul,
    ← key, map_sub, map_sub, map_smul, map_smul]
  exact ((hj.sub_right (hE.smul_right _)).sub_right (ht.smul_right _)).smul_right _

/-- A step that does not turn back is good if its eigenvalue is not that of the other steps. -/
theorem good_cons {n : ℕ} {x : ι} {a : GraphPath nb o n x} (hg : c.Good a) {y : nb x}
    (hg' : c.Good (a.cons y)) {z : nb (y : ι)} (hz : (z : ι) ≠ x) {v : k}
    (hne : c.val (a.cons y) z ≠ v)
    (hv : ∀ z', z' ≠ z → z' ≠ c.turn y → c.val (a.cons y) z' = v) :
    c.Good ((a.cons y).cons z) := by
  have := commute_jm_sum hg hg' (out := {z}) hne
    (fun h => hz (congrArg Subtype.val (Finset.mem_singleton.1 h)).symm)
    (fun z' h => by rw [Finset.mem_singleton.1 h])
    fun z' h => hv z' fun h' => h (Finset.mem_singleton.2 h')
  rwa [Finset.sum_singleton] at this

end TubaWenzl.Tower.OnGraph
