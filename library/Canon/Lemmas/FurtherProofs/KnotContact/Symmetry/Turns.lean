/-
The turns of the boundary of a disc without negative punctures.
-/
import Canon.Lemmas.KnotContact.WeightUnique

/-!
# Turns of the boundary

The boundary of a disc without negative punctures is one path on the conormal torus, from the end of
its chord to the beginning.  It turns by real numbers along the knot and about it, which do not
depend on any choice of paths.

## Main definition

* `KnotContact.ConeDisc.Turns D N α`: the boundary of `D` turns by `α`.

## Main results

* `KnotContact.ConeDisc.Turns.eq`: the disc determines its turns.
* `KnotContact.ConeDisc.HasFramedWeight.turns`: the turns from the weight.
-/

open Filter Set Topology

noncomputable section

namespace KnotContact.ConeDisc

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {N : ℝ → Space} {D : ConeDisc K J}

/-- The disc has no negative punctures, and its boundary turns by `α 0` along the knot and by `α 1`
about it, the angle being measured from the normal field `N`. -/
def Turns (D : ConeDisc K J) (N : ℝ → Space) (α : Fin 2 → ℝ) : Prop :=
  D.arity = 0 ∧ ∃ (lift : ℝ → Fin 2 → ℝ) (top bot : Fin 2 → ℝ), Continuous lift ∧
    (∀ s : ℝ, torusPoint K N (lift s 0) (lift s 1) = ((D.toFun s).1, direction (D.toFun s))) ∧
    Tendsto lift atTop (𝓝 top) ∧ Tendsto lift atBot (𝓝 bot) ∧ α = top - bot

/-- The turns of the boundary of a disc are determined by the disc. -/
theorem Turns.eq (hN : IsSeifertNormal K N) {α β : Fin 2 → ℝ} (h : D.Turns N α)
    (h' : D.Turns N β) : α = β := by
  obtain ⟨-, f, top, bot, hf, hfD, ht, hb, rfl⟩ := h
  obtain ⟨-, g, top', bot', hg, hgD, ht', hb', rfl⟩ := h'
  funext l
  have h1 := eq_of_tendsto_of_integer (I := univ) (G := fun s => (f s l - g s l) / (2 * Real.pi))
    isPreconnected_univ (fun s _ => (((continuous_apply l).comp hf).sub
      ((continuous_apply l).comp hg)).continuousAt.div_const _) (fun s _ => by
        obtain ⟨n, hn⟩ := (exists_int_torusPoint hN ((hfD s).trans (hgD s).symm)).2 l
        exact ⟨n, by rw [hn]; field_simp⟩) univ_mem univ_mem
    (((tendsto_pi_nhds.1 ht l).sub (tendsto_pi_nhds.1 ht' l)).div_const _)
    (((tendsto_pi_nhds.1 hb l).sub (tendsto_pi_nhds.1 hb' l)).div_const _)
  have h2 := (div_left_inj' (by positivity)).1 h1
  simp only [Pi.sub_apply]
  linarith

/-- The turns of a disc without negative punctures from its weight. -/
theorem HasFramedWeight.turns {hN : IsSeifertNormal K N} {path : ∀ c, FramedPath K N c}
    {m : Fin 3 → ℤ} (h : D.HasFramedWeight hN path m) (h0 : D.arity = 0) :
    D.Turns N fun l => 2 * Real.pi * m l.castSucc + (path D.positive).jump l.castSucc := by
  obtain ⟨⟨A, ⟨f, top, bot, left, right, hf, ht, hb, -, hA⟩, hm⟩, -⟩ := h
  have : IsEmpty (Fin D.arity) := by
    rw [h0]
    infer_instance
  have e : (0 : Fin (D.arity + 1)) = Fin.last D.arity := Fin.ext (by simp [h0])
  refine ⟨h0, f, top, bot, continuous_iff_continuousAt.2 fun s => (hf s isEmptyElim).1,
    fun s => (hf s isEmptyElim).2, ht, hb, funext fun l => ?_⟩
  have h1 := hA 0 l
  rw [hm, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, ← h1]
  rw [Fin.cons_zero, Fin.cons_zero, e, Fin.snoc_last, Fin.snoc_last]
  fin_cases l <;> simp [CappingCoord.finishAngles, CappingCoord.startAngles, FramedPath.jump]

end KnotContact.ConeDisc

end
