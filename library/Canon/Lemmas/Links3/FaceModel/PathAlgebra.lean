import Canon.Lemmas.Links3.FaceModel.TemperleyLieb
import Canon.Published.Subfactor.PathAlgebra

/-!
# The Temperley–Lieb generators of path algebras on walks

The generators of Temperley and Lieb in the path algebras of a bipartite graph act on paths that
start at an extra vertex and run along edges of the graph.  If the graph has no multiple edges, such
a path is a first edge and a walk on the vertices, and the generators are those of a face model on
the walks with given ends.

## Main results

* `Published3.FaceModel.levelPathEquiv`: paths are walks.
* `Published3.FaceModel.generator_eq_loopGenerator`: the generators agree.
-/

universe u

namespace Published3.FaceModel

open Published.Subfactor MarkovDiagram

variable {V : Type u} [Fintype V] {D : MarkovDiagram V} (h : ∀ v w, D.adj v w ≤ 1) {n : ℕ}

include h

/-- Without multiple edges a step is determined by its ends. -/
private theorem dart_ext {e f : D.Dart} (h1 : e.src = f.src) (h2 : e.dst = f.dst) : e = f := by
  obtain ⟨v, w, i⟩ := e
  obtain ⟨_, _, j⟩ := f
  obtain rfl : v = _ := h1
  obtain rfl : w = _ := h2
  have := Fin.subsingleton_iff_le_one.2 (h v w)
  rw [Subsingleton.elim i j]

/-- In a bipartite graph without multiple edges the **paths are walks**: the paths of level `n` with
the first edge `x` and the last vertex `b` are the walks of `n` steps from the end of `x` to `b`. -/
def levelPathEquiv (n : ℕ) (x : Σ v, Fin (D.dim v)) (b : V) :
    {p : D.LevelPath n // p.first = x ∧ p.last = b} ≃ Walk (fun v w => D.adj v w ≠ 0) n x.1 b where
  toFun p := ⟨p.1.vertex, p.1.vertex_zero.trans (congrArg Sigma.fst p.2.1), p.2.2, fun j => by
    rw [← p.1.src_dart, ← p.1.dst_dart]
    exact Nat.ne_zero_of_lt (p.1.dart j).index.2⟩
  invFun p := ⟨⟨x, p.1, fun j => ⟨p.1 j.castSucc, p.1 j.succ, ⟨0, Nat.pos_of_ne_zero (p.2.2.2 j)⟩⟩,
    p.2.1, fun _ => rfl, fun _ => rfl⟩, rfl, p.2.2.1⟩
  left_inv p := Subtype.ext <| LevelPath.ext p.2.1.symm rfl <| funext fun j =>
    dart_ext h (p.1.src_dart j).symm (p.1.dst_dart j).symm
  right_inv _ := rfl

/-- Two paths are related by a generator exactly when they visit the same vertices except one, and
turn back there. -/
private theorem related_iff {i : Fin (n + 1)} {p q : D.LevelPath (n + 2)} (h0 : p.first = q.first) :
    LevelPath.Related i p q ↔ (∀ j : Fin (n + 3), (j : ℕ) ≠ i + 1 → p.vertex j = q.vertex j) ∧
      q.vertex i.castSucc.castSucc = q.vertex i.succ.succ := by
  constructor
  · intro hr
    refine ⟨fun j hj => hr.vertex_eq fun hj' => hj (by simp [hj']), ?_⟩
    rw [← q.src_dart, ← q.dst_dart, hr.2.2.2]
    rfl
  · rintro ⟨h1, h2⟩
    have hrev : ∀ r : D.LevelPath (n + 2), r.vertex i.castSucc.castSucc = r.vertex i.succ.succ →
        r.dart i.succ = (r.dart i.castSucc).rev := fun r hr =>
      dart_ext h ((r.src_dart _).trans (r.dst_dart i.castSucc).symm)
        ((r.dst_dart _).trans (hr.symm.trans (r.src_dart i.castSucc).symm))
    refine ⟨h0, fun j hj hj' => dart_ext h ?_ ?_, hrev p ?_, hrev q h2⟩
    · rw [p.src_dart, q.src_dart]
      exact h1 _ fun e => hj' (Fin.ext e)
    · rw [p.dst_dart, q.dst_dart]
      exact h1 _ fun e => hj (Fin.ext (by simpa using e))
    · rw [h1 _ (by simp), h1 _ (by simp), h2]

/-- **The generators agree**: in a bipartite graph without multiple edges the generator of Temperley
and Lieb in the path algebra is, on the paths with given first edge and last vertex, the generator
of the same number of the face model with the Boltzmann weights `loopWeight` of the weights of the
vertices. -/
theorem generator_eq_loopGenerator [DecidableEq V] (i : Fin (n + 1)) (x : Σ v, Fin (D.dim v))
    (b : V) (p q : {p : D.LevelPath (n + 2) // p.first = x ∧ p.last = b}) :
    (D.generator n i).1 p.1 q.1 =
      generator (fun v w => D.adj v w ≠ 0) (loopWeight D.weight) (n + 2) x.1 b i
        (levelPathEquiv h _ x b p) (levelPathEquiv h _ x b q) := by
  have h1 := related_iff h (i := i) (p.2.1.trans q.2.1.symm)
  by_cases hr : LevelPath.Related i p.1 q.1
  · obtain ⟨h3, h4⟩ := h1.1 hr
    refine (if_pos hr).trans (congrArg Complex.ofReal (Eq.symm ?_))
    rw [generator, Matrix.of_apply]
    refine (if_pos h3).trans ((if_pos h4).trans ?_)
    rw [p.1.dst_dart, q.1.dst_dart, p.1.src_dart, h3 i.castSucc.castSucc (by simp)]
    rfl
  · refine (if_neg hr).trans (Complex.ofReal_eq_zero.2 ?_).symm
    rw [generator, Matrix.of_apply, loopWeight, ← ite_and]
    exact if_neg fun h2 => hr (h1.2 h2)

end Published3.FaceModel
