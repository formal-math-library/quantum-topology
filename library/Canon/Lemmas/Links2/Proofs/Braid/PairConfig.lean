import Canon.Braid.Homological.PairConfig
import Canon.Lemmas.Braid.Homological.Conf.Transfer

/-!
# The action of homeomorphisms of a punctured disc on pairs of points

`Braid.PairConfig P` is the space of unordered pairs of distinct unmarked points of the closed unit
disc, and `Braid.Config.Space P n` the space of unordered configurations of `n` such points. For
`n = 2` they are homeomorphic, the pair `{x, y}` corresponding to the configuration `{x, y}`. Under
this homeomorphism `Braid.PairConfig.map P h`, for a homeomorphism `h` of the disc that fixes the
boundary and preserves the marked points, is the special case `n = 2` of `Braid.Config.spaceHomeo`,
which is defined for every number of points and every homeomorphism that carries one set of marked
points onto another.

## Main results

* `Published2.Links.Braid.pairHomeo`: the homeomorphism of the two spaces.
* `Published2.Links.Braid.spaceHomeo_pairHomeo`: it exchanges the two actions.
-/

open Metric UnorderedConfigurationSpace
open _root_.Braid

noncomputable section

namespace Published2.Links.Braid

variable (P : Finset (ball (0 : ℂ) 1))

/-- The two points of an ordered pair, as a tuple. -/
private def pairTuple (w : orderedConfig P) : Config.Tuples P 2 :=
  ⟨![⟨w.1.1, w.2.1⟩, ⟨w.1.2, w.2.2.1⟩], fun i j h => by
    have hne : w.1.1 ≠ w.1.2 := w.2.2.2
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (congrArg Subtype.val h) hne
    · exact absurd (congrArg Subtype.val h).symm hne
    · rfl⟩

/-- The two points of a tuple, as an ordered pair. -/
private def tuplePair (w : Config.Tuples P 2) : orderedConfig P :=
  ⟨((w.1 0).1, (w.1 1).1), (w.1 0).2, (w.1 1).2,
    fun h => absurd (w.2 (Subtype.ext h)) (by decide)⟩

/-- The unordered pairs of distinct unmarked points of the disc are the configurations of two
distinct unmarked points: the pair `{x, y}` goes to the configuration `{x, y}`. -/
def pairHomeo : PairConfig P ≃ₜ Config.Space P 2 where
  toFun := Quotient.lift (fun w => UnorderedConfigurationSpace.mk (pairTuple P w)) fun a b h => by
    refine mk_eq_mk_iff.2 ?_
    rcases h with h | h
    · exact ⟨Equiv.refl _, by rw [Subtype.ext h]; rfl⟩
    · exact ⟨Equiv.swap 0 1, funext fun i => by fin_cases i <;> simp [pairTuple, h]⟩
  invFun := descend (fun w => Quotient.mk _ (tuplePair P w)) fun σ w => by
    refine Quotient.sound ?_
    have h : σ 0 = 0 ∧ σ 1 = 1 ∨ σ 0 = 1 ∧ σ 1 = 0 := by revert σ; decide
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl (by simp [tuplePair, permute, h0, h1])
    · exact Or.inr (by simp [tuplePair, permute, h0, h1])
  left_inv c := by
    induction c using Quotient.inductionOn with
    | _ w => rfl
  right_inv c := by
    obtain ⟨w, rfl⟩ := mk_surjective c
    exact congrArg UnorderedConfigurationSpace.mk
      (Subtype.ext (funext fun i => by fin_cases i <;> rfl))
  continuous_toFun := Continuous.quotient_lift (continuous_mk.comp (continuous_tuple fun i => by
    fin_cases i
    · exact (continuous_fst.comp continuous_subtype_val).subtype_mk _
    · exact (continuous_snd.comp continuous_subtype_val).subtype_mk _)) _
  continuous_invFun := continuous_descend _ (continuous_quotient_mk'.comp
    (((continuous_subtype_val.comp (continuous_entry 0)).prodMk
      (continuous_subtype_val.comp (continuous_entry 1))).subtype_mk _))

/-- The homeomorphism sends the pair `{x, y}` to the configuration of the tuple `(x, y)`. -/
theorem pairHomeo_mk {x y : closedBall (0 : ℂ) 1} (hx : (x : ℂ) ∉ punctures P)
    (hy : (y : ℂ) ∉ punctures P) (hxy : x ≠ y) (w : Config.Tuples P 2) (h0 : (w.1 0).1 = x)
    (h1 : (w.1 1).1 = y) :
    pairHomeo P (PairConfig.mk P x y hx hy hxy) = UnorderedConfigurationSpace.mk w :=
  congrArg UnorderedConfigurationSpace.mk (Subtype.ext (funext fun i => Subtype.ext (by
    fin_cases i
    exacts [h0.symm, h1.symm])))

/-- **The actions on pairs agree.** For every finite set `P` of marked points and every member `h`
of `Braid.discHomeoGroup P` the action `Braid.PairConfig.map P h` on unordered pairs is the action
`Braid.Config.spaceHomeo` of the homeomorphism `h` on configurations of two points. The latter is
also defined for other numbers of points, for homeomorphisms that move the boundary, and for those
that carry the marked points onto another set. -/
theorem spaceHomeo_pairHomeo (h : discHomeoGroup P) (c : PairConfig P) :
    Config.spaceHomeo h.2.2 2 (pairHomeo P c) = pairHomeo P (PairConfig.map P h c) := by
  induction c using Quotient.inductionOn with
  | _ w =>
    exact congrArg UnorderedConfigurationSpace.mk
      (Subtype.ext (funext fun i => by fin_cases i <;> rfl))

end Published2.Links.Braid

end
