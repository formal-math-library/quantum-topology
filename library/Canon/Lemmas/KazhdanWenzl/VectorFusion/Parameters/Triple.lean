/-
The generating function at a vertex of a straight path of labels.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Parameters.Weights

/-!
# The generating function at a vertex of a straight path

At the end of a straight path of labels the steps that go on straight have one eigenvalue. If the
other steps, except for the step back, have one eigenvalue as well, the generating function of a
column has three simple fractions.

* `TubaWenzl.Tower.OnGraph.isTriple`: the three fractions.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat Filter

universe w v u z

namespace TubaWenzl.Tower.OnGraph

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsTensor k C] [BraidedCategory C] {ι : Type z}
  {nb : ι → Finset ι} {L : ι → C} {X : C} {P : Param k} {T : Tower P fun n => End (lpow X n)}
  {p : ExactPairing X X} {γ : k} {o w : ι} {c : T.OnGraph p γ nb L o}
  (hw : ∀ a : GraphPath nb o 2 w, (T.g 0 : End (lpow X 2)) * c.idem a =
    (-(P.q : k)⁻¹) • c.idem a)

include hw in
/-- **The generating function at the end of a straight path**: `out` are steps that go on straight
and `rest` the others but the step back. -/
theorem isTriple {n : ℕ} {x : ι} {a : GraphPath nb o n x} {y : nb x}
    (h : (a.cons y).IsStraight w) (hg : c.AllGood (a.cons y)) {out rest : Finset (nb (y : ι))}
    (hout : ∀ z ∈ out, ((a.cons y).cons z).IsStraight w) (hd : Disjoint out rest)
    (hturn : c.turn y ∉ rest) (hcover : ∀ z, z = c.turn y ∨ z ∈ out ∨ z ∈ rest) {v : k}
    (hv : ∀ z ∈ rest, c.val (a.cons y) z = v) :
    P.IsTriple (n + 1) (c.weight a y)⁻¹ (∑ z ∈ out, c.weight (a.cons y) z)
      (∑ z ∈ rest, c.weight (a.cons y) z) v := by
  classical
  have hturn' : c.turn y ∉ out := fun h => (hout _ h).2.2.1 rfl
  filter_upwards [eventually_sum_eq_colGen hw _ h hg] with u hu
  rw [← hu, ← Finset.add_sum_erase _ _ (Finset.mem_univ (c.turn y)),
    show Finset.univ.erase (c.turn y) = out ∪ rest by
      ext z
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union]
      refine ⟨fun hz => (hcover z).resolve_left hz, ?_⟩
      rintro (hz | hz) rfl
      · exact hturn' hz
      · exact hturn hz,
    Finset.sum_union hd, ← add_assoc, (weight_back hg.1.good y).2, val_back hg.1.good y hg.2,
    val_eq_up hw hg.1.good h, P.conj_up, Finset.sum_div, Finset.sum_div]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun z hz => by rw [val_eq_up hw hg.2 (hout z hz)]
  · exact Finset.sum_congr rfl fun z hz => by rw [hv z hz]

end TubaWenzl.Tower.OnGraph
