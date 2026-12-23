import Canon.Bridge.Proofs.Braid.Pure
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.ForgetStrands
import Canon.Lemmas.Links2.Proofs.Braid.ConfigurationErasing
import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.RootLoops
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidLevels

/-!
# Erasing a strand of a pure braid: words and configurations

Braids are words in Artin's generators, or classes of loops of configurations of points of the
plane. The deletion of the last strand of a pure braid, defined by combing the word, is the erasing
of the last point of the configurations.

## Main definitions

* `Published2.Links.EraseStrand.braidEquiv`, `pureEquiv`: the two descriptions of braids and of pure
  braids.

## Main results

* `Published2.Links.EraseStrand.eraseStrand_pureEquiv`: `Canon.BraidGroup.deleteLast` is
  `Braid.ConfigPureBraidGroup.eraseStrand`.
* `Published2.Links.EraseStrand.eraseStrand_pureEquiv_conj`: so is `Canon.BraidGroup.deleteStrand`
  when the strand is first carried to the end.
* `Published2.Links.EraseStrand.braidEquiv_forgetLastStrand`: `Canon.BraidGroup.forgetLastStrand`
  is the erasing on pure braids and keeps the braids of the other strands.
-/

open Function

noncomputable section

namespace Published2.Links.EraseStrand

open Braid.ConfigPureBraidGroup Canon Canon.BraidGroup

variable {n : ℕ}

/-- The braids of Artin's presentation as classes of loops of configurations. -/
def braidEquiv (n : ℕ) : Canon.BraidGroup n ≃* Braid.ConfigBraidGroup n :=
  (Bridge.Braid.groupEquiv n).symm.trans (Braid.exists_mulEquiv_configBraidGroup n).choose

/-- Artin's generators are the half twists. -/
theorem braidEquiv_σ (j : Fin (n - 1)) : braidEquiv n (σ j) = Braid.halfTwistClass j :=
  (congrArg _ (Bridge.Braid.groupEquiv_symm_σ j)).trans
    ((Braid.exists_mulEquiv_configBraidGroup n).choose_spec.1 j)

theorem toBraid_injective (n : ℕ) : Injective (toBraid n) :=
  MulOpposite.op_injective.comp
    ((ConfigurationSpace.map_mk_injective (Braid.orderedBase n)).comp MulOpposite.unop_injective)

theorem range_toBraid (n : ℕ) :
    (toBraid n).range = (pureBraidGroup n).map (braidEquiv n).toMonoidHom := by
  rw [(Braid.exists_mulEquiv_configBraidGroup n).choose_spec.2,
    ← Braid.map_groupEquiv_pureBraidGroup, Subgroup.map_map]
  exact congrArg (Subgroup.map · _) (MonoidHom.ext fun β =>
    congrArg _ ((Bridge.Braid.groupEquiv n).symm_apply_apply β).symm)

/-- The pure braids of Artin's presentation as classes of loops of ordered configurations. -/
def pureEquiv (n : ℕ) : pureBraidGroup n ≃* Braid.ConfigPureBraidGroup n :=
  ((braidEquiv n).subgroupMap (pureBraidGroup n)).trans
    ((MulEquiv.subgroupCongr (range_toBraid n).symm).trans
      (MonoidHom.ofInjective (toBraid_injective n)).symm)

/-- The two descriptions of pure braids agree with those of all braids. -/
theorem toBraid_pureEquiv (β : pureBraidGroup n) :
    toBraid n (pureEquiv n β) = braidEquiv n β :=
  congrArg Subtype.val ((MonoidHom.ofInjective (toBraid_injective n)).apply_symm_apply _)

theorem pureEquiv_eq_iff {β : pureBraidGroup n} {x : Braid.ConfigPureBraidGroup n} :
    pureEquiv n β = x ↔ braidEquiv n β = toBraid n x := by
  rw [← toBraid_pureEquiv, (toBraid_injective n).eq_iff]

/-- A straight strand on the right of a braid. -/
theorem adjoinBraid_braidEquiv (b : Canon.BraidGroup n) :
    adjoinBraid n (braidEquiv n b) = braidEquiv (n + 1) (inclusion n.le_succ b) :=
  DFunLike.congr_fun (Canon.BraidGroup.hom_ext
    (φ := (adjoinBraid n).comp (braidEquiv n).toMonoidHom)
    (ψ := (braidEquiv (n + 1)).toMonoidHom.comp (inclusion n.le_succ)) fun j => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, braidEquiv_σ, inclusion_σ]
      exact adjoinBraid_halfTwistClass j) b

/-- A straight strand on the right of a pure braid. -/
theorem pureEquiv_pureInclusion (b : pureBraidGroup n) :
    pureEquiv (n + 1) (pureInclusion n b) = adjoinStrand n (pureEquiv n b) := by
  rw [pureEquiv_eq_iff, coe_pureInclusion, toBraid_adjoinStrand, toBraid_pureEquiv,
    adjoinBraid_braidEquiv]

/-- The braids of the first strands carry every loop of the last strand around one other strand to
the loop around its neighbour. -/
theorem exists_loopAction_last (m : ℕ) (k : Fin (m + 1)) :
    ∃ b : Canon.BraidGroup (m + 1),
      loopAction b (FreeGroup.of (Fin.last m)) = FreeGroup.of k := by
  induction k using Fin.reverseInduction with
  | last => exact ⟨1, by simp⟩
  | cast i ih =>
    obtain ⟨b, hb⟩ := ih
    have h : loopAction (σ (n := m + 1) i) (FreeGroup.of i.castSucc) = FreeGroup.of i.succ :=
      (loopAction_σ_of (n := m + 1) i _).trans (artinImageInv_left (n := m + 1) i)
    exact ⟨(σ (n := m + 1) i)⁻¹ * b, by
      rw [map_mul, MulAut.mul_apply, hb, ← h, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel,
        map_one, MulAut.one_apply]⟩

theorem lastLoop_last (m : ℕ) :
    lastLoop (m + 1) (Fin.last m) = σ (n := m + 1 + 1) ⟨m, by omega⟩ ^ 2 := by
  rw [lastLoop, toLast_of_le _ (by simp), one_mul, inv_one, mul_one,
    natGen_of_lt (show (Fin.last m : ℕ) < m + 1 + 1 - 1 by simp)]
  rfl

/-- The loops of the last strand become trivial without it. -/
theorem eraseStrand_pureLoop (x : FreeGroup (Fin n)) :
    eraseStrand n (pureEquiv (n + 1) (pureLoop n x)) = 1 := by
  refine DFunLike.congr_fun (f := ((eraseStrand n).comp (pureEquiv (n + 1)).toMonoidHom).comp
    (pureLoop n)) (g := 1) (FreeGroup.ext_hom _ _ fun k => ?_) x
  obtain - | m := n
  · exact k.elim0
  obtain ⟨b, hb⟩ := exists_loopAction_last m k
  obtain ⟨y, hy, hyb⟩ := exists_conj_toBraid (eraseStrand_fullTurn m) (braidEquiv (m + 1) b)
  refine (congrArg (eraseStrand (m + 1)) (pureEquiv_eq_iff.2 ?_)).trans hy
  rw [hyb, toBraid_fullTurn, adjoinBraid_braidEquiv, coe_pureLoop, ← hb, inclusion_conj,
    FreeGroup.lift_apply_of, lastLoop_last, map_mul, map_mul, map_inv, map_pow, braidEquiv_σ]

/-- **Deletion of the last strand.** -/
theorem eraseStrand_pureEquiv (β : pureBraidGroup (n + 1)) :
    eraseStrand n (pureEquiv (n + 1) β) = pureEquiv n (deleteLast n β) := by
  obtain ⟨x, hx⟩ := exists_pureLoop_mul_deleteLast β
  conv_lhs => rw [hx]
  rw [map_mul, map_mul, eraseStrand_pureLoop, one_mul, pureEquiv_pureInclusion,
    eraseStrand_adjoinStrand]

/-- **Deletion of the strand at a position.** Erasing the last strand of a braid whose strand from
the position `p` was carried to the end is the deletion of that strand. -/
theorem eraseStrand_pureEquiv_conj (p : Fin (n + 1)) {β γ : pureBraidGroup (n + 1)}
    (h : (γ : Canon.BraidGroup (n + 1)) = (fromLast n p)⁻¹ * β * fromLast n p) :
    eraseStrand n (pureEquiv (n + 1) γ) = pureEquiv n (deleteStrand p β) := by
  rw [eraseStrand_pureEquiv, deleteStrand_apply p h]

/-- For the last position nothing has to be carried. -/
theorem eraseStrand_pureEquiv_last (β : pureBraidGroup (n + 1)) :
    eraseStrand n (pureEquiv (n + 1) β) = pureEquiv n (deleteStrand (Fin.last n) β) :=
  eraseStrand_pureEquiv_conj _ (by simp [fromLast_of_le])

/-- A braid that keeps the last position is a pure braid followed by a braid of the other
strands. -/
theorem exists_pure_mul_inclusion {x : Canon.BraidGroup (n + 1)}
    (hx : toPerm x (Fin.last n) = Fin.last n) :
    ∃ (β : pureBraidGroup (n + 1)) (c : Canon.BraidGroup n), β * inclusion n.le_succ c = x := by
  obtain ⟨f, c, h⟩ := exists_lastLoops_mul_inclusion hx
  exact ⟨pureLoop n f, c, by rw [coe_pureLoop]; exact h⟩

/-- **Forgetting the last strand of a braid that keeps the last position.** Of a pure braid followed
by a braid of the other strands the first is treated by the official erasing and the second is
kept. -/
theorem braidEquiv_forgetLastStrand (β : pureBraidGroup (n + 1)) (c : Canon.BraidGroup n) :
    braidEquiv n (forgetLastStrand n (β * inclusion n.le_succ c)) =
      toBraid n (eraseStrand n (pureEquiv (n + 1) β)) * braidEquiv n c := by
  rw [eraseStrand_pureEquiv, toBraid_pureEquiv, ← map_mul]
  obtain ⟨x, hx⟩ := exists_pureLoop_mul_deleteLast β
  refine congrArg _ ?_
  conv_lhs => rw [hx, Subgroup.coe_mul, coe_pureLoop, coe_pureInclusion, mul_assoc, ← map_mul]
  exact forgetLastStrand_lastLoops_mul x _

end Published2.Links.EraseStrand

end
