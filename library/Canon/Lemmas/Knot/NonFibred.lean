/-
A knot of the 3-sphere that is not fibred.
-/
import Canon.Lemmas.Braid.ArtinAffine
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraidGroup
import Canon.Lemmas.Knot.FibreCommutator
import Canon.Lemmas.Knot.SphereComplementGroup

/-!
# A knot that is not fibred

The commutator subgroup of the group of a fibred knot of the 3-sphere is finitely generated
(`Knot.IsFibred.fg_commutator`).  The group of a closed braid is presented by the Artin relators
of its word (`Braid.IsClosedBraid.exists_mulEquiv_presentedGroup`), and a representation of this
group by affine maps `x ↦ 2 * x + b` of the rational line shows that its commutator subgroup is
not finitely generated as soon as the word fixes a tuple of rationals that is not constant
(`Braid.not_fg_commutator_presentedGroup_artinRelator`).  The word
`σ₀ σ₀ σ₁ σ₀⁻¹ σ₂⁻¹ σ₁ σ₂⁻¹` on four strands, a braid word of the knot `6₁` of the tables, is
an example.

## Main results

* `Knot.not_isFibred_toSphere_of_isClosedBraid`: the criterion for closed braids.
* `Knot.not_isFibred_toSphere_of_isClosedBraid_stevedoreWord`: the closed braids of
  `Braid.stevedoreWord` are not fibred.
* `Knot.exists_not_isFibred`: some knot of the 3-sphere is not fibred.
-/

open Set Metric Topology
open scoped Manifold ContDiff

namespace Knot

/-- **A criterion for a closed braid not to be fibred.**  Let `L` be a knot of `ℝ³` that is the
closed braid of a word `w` on `n` strands, and suppose that some tuple `b` of `n` rationals, not
all equal, is fixed by the action `Braid.affineWord w` of the word.  Then the knot of the
3-sphere defined by `L` is not fibred: the commutator subgroup of its group is not finitely
generated. -/
theorem not_isFibred_toSphere_of_isClosedBraid {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hL : Braid.IsClosedBraid w L)
    (b : Fin n → ℚ) (hb : Braid.affineWord w b = b) {j k : Fin n} (hjk : b j ≠ b k) :
    ¬ IsFibred L.toSphere := by
  intro hfib
  have hw : w ≠ [] := by
    rintro rfl
    obtain ⟨f, hf, -⟩ := hL
    obtain ⟨c, hc, -⟩ := hf j
    obtain ⟨c', hc', -⟩ := hf k
    rw [Braid.strandPerm_nil, Equiv.Perm.sameCycle_one] at hc hc'
    rw [Subsingleton.elim c' c] at hc'
    exact hjk (by rw [← hc, hc'])
  obtain ⟨hpc, hiso⟩ := hL.exists_mulEquiv_presentedGroup hw
  obtain ⟨hpcS, hS⟩ := nonempty_mulEquiv_fundamentalGroup_compl_stereoInv L.isCompact_carrier hpc
  have hfg := hfib.fg_commutator
  rw [Link.carrier_toSphere] at hfg
  obtain ⟨x, hx⟩ := hpc.nonempty
  obtain ⟨y, hy⟩ := hpcS.nonempty
  obtain ⟨e₁⟩ := hiso ⟨x, hx⟩
  obtain ⟨e₂⟩ := hS ⟨x, hx⟩ ⟨y, hy⟩
  exact Braid.not_fg_commutator_presentedGroup_artinRelator w b hb hjk
    ((e₂.trans e₁.symm).fg_commutator (hfg ⟨y, hy⟩))

/-- The word `Braid.stevedoreWord` has a closed braid with one component: the permutation of
its four strands is a cycle. -/
theorem exists_isClosedBraid_stevedoreWord :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, Braid.IsClosedBraid Braid.stevedoreWord L := by
  have hf : ∀ k : Fin 4, ∃! c : Fin 1,
      (Braid.strandPerm Braid.stevedoreWord).SameCycle ((fun _ => 0) c) k := by
    intro k
    refine ⟨0, ?_, fun c _ => Subsingleton.elim _ _⟩
    revert k
    decide
  exact ⟨_, Braid.ClosedBraid.isClosedBraid_closedBraid Braid.stevedoreWord (fun _ => 0) hf⟩

/-- **The closed braids of `σ₀ σ₀ σ₁ σ₀⁻¹ σ₂⁻¹ σ₁ σ₂⁻¹` are not fibred**, as knots of the
3-sphere. -/
theorem not_isFibred_toSphere_of_isClosedBraid_stevedoreWord
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : Braid.IsClosedBraid Braid.stevedoreWord L) : ¬ IsFibred L.toSphere :=
  not_isFibred_toSphere_of_isClosedBraid hL ![3, -1, 2, 0] Braid.affineWord_stevedoreWord
    (j := 0) (k := 1) (by norm_num)

/-- **There is a knot of the 3-sphere that is not fibred.** -/
theorem exists_not_isFibred :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, ¬ IsFibred K := by
  obtain ⟨L, hL⟩ := exists_isClosedBraid_stevedoreWord
  exact ⟨L.toSphere, not_isFibred_toSphere_of_isClosedBraid_stevedoreWord hL⟩

end Knot
