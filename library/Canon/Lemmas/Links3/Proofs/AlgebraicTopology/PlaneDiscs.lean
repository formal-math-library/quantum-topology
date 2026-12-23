import Canon.AlgebraicTopology.Operad.LittleDisks.Composition
import Canon.Other.Proofs.Lemmas.FactorizationHomology.RowConfigurations

/-!
# Discs inside discs in the plane

A configuration `Canon.DiscConfiguration s r` of the proofs has `s` round discs inside `r` unit
discs of the plane, each disc being shrunk by a complex factor, so that it may also be turned.  The
configurations without turning, those with positive real factors, are the families of official
configurations `Operad.LittleDiskConfig ℂ j`, and for them the composition of the proofs is the
official one.

## Main definitions and results

* `Published3.Links.discsInOne`: an official configuration as a configuration in one disc, with
  `mem_range_discsInOne_iff`.
* `Published3.Links.discsInEach`: official configurations in each of `k` discs.
* `Published3.Links.discsInOne_comp`: the compositions agree.
-/

noncomputable section

namespace Published3.Links

open Operad

/-- An official configuration of little discs in the unit disc of the plane. -/
@[simps]
def discsInOne {k : ℕ} (c : LittleDiskConfig ℂ k) : Canon.DiscConfiguration k 1 where
  target _ := 0
  centre i := (c.1 i).centre
  scale i := (c.1 i).radius
  scale_ne_zero i := Complex.ofReal_ne_zero.2 (c.1 i).radius_pos.ne'
  inside i := by
    rw [Complex.norm_of_nonneg (c.1 i).radius_pos.le, add_comm]
    exact (c.1 i).radius_add_norm_le
  separated i j h _ := by
    rw [Complex.norm_of_nonneg (c.1 i).radius_pos.le, Complex.norm_of_nonneg (c.1 j).radius_pos.le]
    exact (LittleDisk.apart_iff _ _).1 (c.2 h)

/-- The official configurations are those of the proofs in which no disc is turned. -/
theorem mem_range_discsInOne_iff {k : ℕ} (C : Canon.DiscConfiguration k 1) :
    C ∈ Set.range discsInOne ↔ ∀ i, ∃ a : ℝ, 0 < a ∧ C.scale i = a := by
  constructor
  · rintro ⟨c, rfl⟩ i
    exact ⟨_, (c.1 i).radius_pos, rfl⟩
  · intro h
    choose a ha hC using h
    have hn (i : Fin k) : ‖C.scale i‖ = a i := by rw [hC, Complex.norm_of_nonneg (ha i).le]
    refine ⟨⟨fun i => ⟨a i, C.centre i, ha i, ?_, fun _ => absurd ‹_› (not_subsingleton ℂ)⟩,
      fun i j hij => (LittleDisk.apart_iff _ _).2 ?_⟩, ?_⟩
    · rw [← hn, add_comm]
      exact C.inside i
    · simpa only [hn] using C.separated i j hij (Subsingleton.elim _ _)
    · exact Canon.DiscConfiguration.ext (Subsingleton.elim _ _) rfl (funext fun i => (hC i).symm)

/-- Official configurations of little discs in each of `k` unit discs of the plane, with the discs
numbered lexicographically. -/
@[simps]
def discsInEach {k : ℕ} (js : Fin k → ℕ) (d : ∀ i, LittleDiskConfig ℂ (js i)) :
    Canon.DiscConfiguration (∑ i, js i) k where
  target m := (finSigmaFinEquiv.symm m).1
  centre m := ((d _).1 (finSigmaFinEquiv.symm m).2).centre
  scale m := ((d _).1 (finSigmaFinEquiv.symm m).2).radius
  scale_ne_zero m := (discsInOne (d _)).scale_ne_zero (finSigmaFinEquiv.symm m).2
  inside m := (discsInOne (d _)).inside (finSigmaFinEquiv.symm m).2
  separated m m' h := by
    have h' : finSigmaFinEquiv.symm m ≠ finSigmaFinEquiv.symm m' :=
      finSigmaFinEquiv.symm.injective.ne h
    generalize finSigmaFinEquiv.symm m = p at h' ⊢
    generalize finSigmaFinEquiv.symm m' = p' at h' ⊢
    obtain ⟨i, l⟩ := p
    obtain ⟨i', l'⟩ := p'
    rintro ⟨⟩
    exact (discsInOne (d i)).separated l l' (fun e => h' (by rw [e])) rfl

/-- **Discs inside discs.**  The composition of the proofs is the official composition. -/
theorem discsInOne_comp {k : ℕ} (js : Fin k → ℕ) (c : LittleDiskConfig ℂ k)
    (d : ∀ i, LittleDiskConfig ℂ (js i)) :
    discsInOne (c.comp js d) = (discsInOne c).comp (discsInEach js d) := by
  refine Canon.DiscConfiguration.ext rfl (funext fun m => ?_) (funext fun m => ?_)
  · change _ • _ + _ = _ + _ * _
    rw [Complex.real_smul, add_comm]
    rfl
  · exact Complex.ofReal_mul _ _

end Published3.Links
