/-
The lowest weight of an irreducible representation.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Weights.Module

noncomputable section

open RootPairing RootPairing.Base Set

namespace FurtherTheory.GinzburgKazhdan

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} {b : P.Base}
  {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] {ρ : WeightRep k b V}

/-- Exchanging the raising and the lowering operators keeps a representation irreducible. -/
theorem isSimple_opposite (hρ : ρ.IsSimple) : ρ.opposite.IsSimple where
  nontrivial := hρ.nontrivial
  eq_bot_or_eq_top S hS := hρ.eq_bot_or_eq_top S
    { le_iSup := hS.le_iSup.trans (iSup_le fun μ ↦ le_iSup (fun μ ↦ S ⊓ ρ.wt μ) (-μ))
      e_mem := hS.f_mem
      f_mem := hS.e_mem }

/-- **The lowest weight.**  An irreducible representation with a highest weight has a vector killed
by the lowering operators whose weight is conjugate to the highest weight. -/
theorem exists_isSingular_opposite [CharZero k] [FiniteDimensional k V] [Finite ι] [P.IsReduced]
    (hρ : ρ.IsSimple) {l : X} {v : V} (hv : ρ.IsSingular l v) (hv0 : v ≠ 0) :
    ∃ w ∈ b.flip.coweightWeyl, ∃ m x, w m = l ∧ ρ.opposite.IsSingular (-m) x ∧ x ≠ 0 := by
  have := Fintype.ofFinite ι
  have := isReduced_flip (P := P)
  obtain ⟨g, hg⟩ := b.exists_list_neg_root_mem_closure
  set w := (g.map fun j : b.support ↦ P.reflection (j : ι)).prod
  have hw : w ∈ b.flip.coweightWeyl := list_prod_mem fun u hu ↦ by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hu
    exact Subgroup.subset_closure ⟨j, j.2, rfl⟩
  have hl : ρ.wt l ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨v, hv.mem, hv0⟩
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (wt_apply_ne_bot hl (inv_mem hw))
  have hwl : w (w⁻¹ l) = l := w.apply_symm_apply l
  refine ⟨w, hw, w⁻¹ l, x, hwl, ⟨?_, fun i ↦ ?_⟩, hx0⟩
  · change x ∈ ρ.wt (- -(w⁻¹ l))
    rwa [neg_neg]
  · by_contra h0
    have h1 := wt_apply_ne_bot ((Submodule.ne_bot_iff _).2 ⟨_, ρ.f_mem i _ _ hx, h0⟩) hw
    have h2 := sub_mem_corootCone_of_wt_ne_bot hρ hv hv0 h1
    rw [map_sub, hwl, sub_sub_cancel] at h2
    have h3 := b.flip.eq_zero_of_mem_corootCone h2 (hg i i.2)
    have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
    exact P.ne_zero i (w.map_eq_zero_iff.1 h3)

end FurtherTheory.GinzburgKazhdan
