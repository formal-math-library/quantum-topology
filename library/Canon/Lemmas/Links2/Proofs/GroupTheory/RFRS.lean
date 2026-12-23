import Canon.Lemmas.GroupTheory.VirtualFibring.Chain
import Canon.Lemmas.Links2.RFRS.RationalKernel

/-!
# Filtrations of residually finite rationally solvable groups in two versions

`Published2.RFRS.rationalKernel G` is the kernel of the map from a group `G` to its abelianization
modulo torsion. It is the common kernel of all real characters of `G`, which is how
`VirtualFibring.charRadical` defines it for the subgroups of a group. So the chains of subgroups
`VirtualFibring.IsChain` are the filtrations `Published2.RFRS.IsFiltration` of their first terms.

## Main results

* `Published2.Links.RFRS.charRadical_eq`: the two kernels agree.
* `Published2.Links.RFRS.isChain_iff`: the two kinds of filtrations agree.
-/

namespace Published2.Links.RFRS

open Published2.RFRS

variable {Γ : Type*} [Group Γ]

/-- **The kernels of the characters agree.** For every subgroup `H` of a group the common kernel
`VirtualFibring.charRadical H` of the real characters of `H` is the kernel
`Published2.RFRS.rationalKernel H` of the map from `H` to its abelianization modulo torsion. -/
theorem charRadical_eq (H : Subgroup Γ) :
    VirtualFibring.charRadical H = (rationalKernel H).map H.subtype := by
  ext x
  rw [VirtualFibring.mem_charRadical_iff, Subgroup.mem_map]
  constructor
  · intro hx
    refine ⟨⟨x, VirtualFibring.charRadical_le H (VirtualFibring.mem_charRadical_iff.2 hx)⟩,
      mem_rationalKernel_iff.2 fun f => ?_, rfl⟩
    obtain ⟨_, h⟩ := hx ⟨fun y => (f y).toAdd, fun a b => congrArg _ (map_mul f a b)⟩
    exact h
  · rintro ⟨y, hy, rfl⟩ ψ
    exact ⟨y.2, mem_rationalKernel_iff.1 hy (MonoidHom.mk' (fun z => .ofAdd (ψ.1 z)) ψ.2)⟩

/-- **The filtrations agree.** A sequence of subgroups is a chain in the sense of
`VirtualFibring.IsChain` exactly if its terms lie in the first one and form a filtration of the
first one in the sense of `Published2.RFRS.IsFiltration`. -/
theorem isChain_iff (G : ℕ → Subgroup Γ) :
    VirtualFibring.IsChain G ↔
      (∀ n, G n ≤ G 0) ∧ IsFiltration fun n => (G n).subgroupOf (G 0) := by
  constructor
  · intro h
    refine ⟨fun n => h.antitone n.zero_le, Subgroup.subgroupOf_self _,
      fun n => Subgroup.subgroupOf_mono _ (h.antitone n.le_succ), ?_, fun n => ⟨?_⟩, h.finiteIndex,
      ?_⟩
    · refine (Subgroup.eq_bot_iff_forall _).2 fun x hx => Subtype.ext (h.separated x fun n => ?_)
      exact Subgroup.mem_iInf.1 hx n
    · exact fun x hx g => h.normalised n g g.2 x hx
    · intro n x hx
      let e := Subgroup.subgroupOfEquivOfLe (h.antitone n.zero_le)
      exact h.radical_le n ((charRadical_eq _).ge
        ⟨e x, map_mem_rationalKernel e.toMonoidHom hx, rfl⟩)
  · rintro ⟨h0, h⟩
    refine ⟨antitone_nat_of_succ_le fun n x hx => ?_, h.finiteIndex, ?_, ?_, ?_⟩
    · exact h.succ_le n (x := ⟨x, h0 _ hx⟩) hx
    · exact fun n g hg x hx => (h.normal n).conj_mem ⟨x, h0 n hx⟩ hx ⟨g, hg⟩
    · intro x hx
      exact congrArg Subtype.val (h.iInf_eq_bot.le (x := ⟨x, hx 0⟩) (Subgroup.mem_iInf.2 hx))
    · intro n x hx
      obtain ⟨y, hy, rfl⟩ := (charRadical_eq _).le hx
      exact h.rationalKernel_le n
        (map_mem_rationalKernel (Subgroup.subgroupOfEquivOfLe (h0 n)).symm.toMonoidHom hy)

end Published2.Links.RFRS
