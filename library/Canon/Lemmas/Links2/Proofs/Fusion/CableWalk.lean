import Canon.CategoryTheory.Monoidal.Fusion.Examples
import Canon.Lemmas.JonesRep.Cable.Coarse

/-!
# The walks of cables and the fusion rules of `SU(2)`

The proofs on cabled braids work with walks on the vertices `1, …, r - 1` whose steps are
admissible for cables of `m` strands. This file says what these steps and walks are in terms of
the official fusion numbers `AffineSl2.fusionCoeff` of level `r - 2`, whose labels are
`0, …, r - 2`, and of the official walks `JonesRep.Path` of the path model.

## Main results

* `Published2.Links.CableWalk.adm_iff`, `Published2.Links.CableWalk.topAdm_iff`: a step from `a` to
  `d` is admissible if and only if the fusion number of the labels `a - 1`, `d - 1` and `m` is `1`;
  for the top channel of two cables the label `m` is replaced by `2 m`.
* `Published2.Links.CableWalk.cPathEquivPath`: for cables of one strand the walks are those of the
  path model.
* `Published2.Links.CableWalk.cPathEquiv`: for all cables the walks are the fusion paths of the
  label `m`.
-/

namespace Published2.Links.CableWalk

open _root_.JonesRep _root_.JonesRep.Cable

variable {r m n ℓ : ℕ}

/-- The official fusion number of three labels is `1` if and only if their sum is even and at most
twice the level and each label is at most the sum of the other two. -/
theorem fusionCoeff_eq_one_iff (l i j m : ℕ) :
    AffineSl2.fusionCoeff l i j m = 1 ↔
      i ≤ j + m ∧ j ≤ i + m ∧ m ≤ i + j ∧ i + j + m ≤ 2 * l ∧ (i + j + m) % 2 = 0 := by
  rw [AffineSl2.fusionCoeff, ite_eq_left_iff]
  omega

/-- The step from `a` to `d` is admissible for cables of `m` strands if and only if both are
positive and the official fusion number of the labels `a - 1`, `d - 1` and `m` at the level `r - 2`
is `1`. For `r < 2` there is no such step. -/
theorem adm_iff (r m a d : ℕ) :
    Adm r m a d ↔ 0 < a ∧ 0 < d ∧ 2 ≤ r ∧ AffineSl2.fusionCoeff (r - 2) (a - 1) (d - 1) m = 1 := by
  rw [Adm, fusionCoeff_eq_one_iff]
  omega

/-- The top channel of two cables of `m` strands occurs between the vertices `a` and `d` if and only
if both are positive and the official fusion number of the labels `a - 1`, `d - 1` and `2 m` at the
level `r - 2` is `1`. For `r < 2` it never occurs. -/
theorem topAdm_iff (r m a d : ℕ) :
    TopAdm r m a d ↔
      0 < a ∧ 0 < d ∧ 2 ≤ r ∧ AffineSl2.fusionCoeff (r - 2) (a - 1) (d - 1) (2 * m) = 1 := by
  have h : TopAdm r m a d ↔ Adm r (2 * m) a d := by
    unfold TopAdm Adm
    omega
  rw [h, adm_iff]

/-- A sequence of vertices is a walk of cables of one strand if and only if it is a walk of the
official path model. -/
theorem isWalk_one_iff_isPath (c : Fin (n + 1) → Fin r) :
    Face.IsWalk r (Adm r 1) n ℓ c ↔ IsPath r n ℓ c := by
  refine and_congr_right fun h0 => and_congr_right fun _ => ⟨fun h => ⟨fun j => ?_, fun j => ?_⟩,
    fun h j => ?_⟩
  · induction j using Fin.cases with
    | zero => omega
    | succ j => exact (h j).2.1.ne'
  · have := h j
    unfold Adm at this
    omega
  · have h1 := h.1 j.castSucc
    have h2 := h.1 j.succ
    have h3 := h.2 j
    unfold Adm
    omega

/-- The walks of `n` cables of one strand are the official walks of `n` steps of the path model,
with the same vertices. -/
def cPathEquivPath (r n ℓ : ℕ) : CPath r 1 n ℓ ≃ Path r n ℓ :=
  Equiv.subtypeEquivRight isWalk_one_iff_isPath

/-- The walk of the path model that belongs to a walk of cables of one strand visits the same
vertices. -/
theorem vertex_cPathEquivPath (c : CPath r 1 n ℓ) (j : ℕ) :
    (cPathEquivPath r n ℓ c).vertex j = c.vertex j :=
  rfl

/-- The walks of `n` cables of `m` strands from the vertex `1` to the vertex `ℓ + 1`, for
`r = l + 2`, are the fusion paths of `n` copies of the label `m` from the label `0` to the label `ℓ`
at the level `l`, for the official fusion numbers. A vertex is its label plus one. -/
def cPathEquiv (l m n ℓ : ℕ) :
    CPath (l + 2) m n (ℓ + 1) ≃
      {w : Fin (n + 1) → Fin (l + 1) // w 0 = 0 ∧ (w (Fin.last n) : ℕ) = ℓ ∧
        ∀ j : Fin n, AffineSl2.fusionCoeff l (w j.castSucc) m (w j.succ) = 1} where
  toFun c := ⟨fun j => ⟨c.1 j - 1, by omega⟩, by
    obtain ⟨c, h0, hn, h⟩ := c
    refine ⟨by ext; simp [h0], by simp [hn], fun j => ?_⟩
    have := h j
    unfold Adm at this
    rw [fusionCoeff_eq_one_iff]
    dsimp only
    omega⟩
  invFun w := ⟨fun j => (w.1 j).succ, by
    obtain ⟨w, h0, hn, h⟩ := w
    refine ⟨by simp [h0], by simp [hn], fun j => ?_⟩
    have := (fusionCoeff_eq_one_iff _ _ _ _).1 (h j)
    unfold Adm
    simp only [Fin.val_succ]
    omega⟩
  left_inv c := Subtype.ext <| funext fun j => Fin.ext <| by
    obtain ⟨c, h0, hn, h⟩ := c
    have : 0 < (c j : ℕ) := by
      induction j using Fin.cases with
      | zero => omega
      | succ j => exact (h j).2.1
    simp only [Fin.val_succ]
    omega
  right_inv w := rfl

end Published2.Links.CableWalk
