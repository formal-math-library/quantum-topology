/-
A braid cobordism for every permutation of the copies, without the models.
-/
import Canon.Lemmas.Lasagna.CableBraid.AdjacentSwaps
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidMaps
import Canon.Lemmas.Lasagna.CableBraid.Reduction.ComponentLoops

/-!
# Braid cobordisms with given permutations

Half turns of neighbours realise the swaps of neighbours, and paths of configurations can be
composed, so every permutation of the copies of a cable is that of a braid with a cobordism.
Unlike `Lasagna.nonempty_path_conf` this needs nothing about cabled homology.

## Main results

* `FloerLinks.CabledHomology.exists_isBraid_perm`: the statement.
-/

open scoped Manifold ContDiff
open Metric Lasagna
open ConfigurationSpace (natTuple)

noncomputable section

namespace FloerLinks.CabledHomology

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- A swap of neighbours along the line of a component is that of a path. -/
theorem nonempty_path_swap {l : Fin m} {a b : Strand k} {τ : CablePerm k} (ha : a.1 = l)
    (hb : b.1 = l) (h : a.rank + 1 = b.rank) (hτ : τ.onStrands = Equiv.swap a b) :
    Nonempty (Path (1 : CablePerm k).conf τ.conf) := by
  have hlt := Strand.rank_lt hb
  let i : Fin (k.2 l + k.1 l - 1) := ⟨a.rank, by omega⟩
  have e₁ : Strand.atRank l (lineFst i) = a := Strand.atRank_rank ha
  have e₂ : Strand.atRank l (lineSnd i) = b :=
    (congrArg (Strand.atRank l) (Fin.ext h :
      lineSnd i = (⟨b.rank, Strand.rank_lt hb⟩ : Fin _))).trans (Strand.atRank_rank hb)
  have e : τ.conf = componentEmbed l (swapLabels i (natTuple (k.2 l + k.1 l))) := by
    rw [componentEmbed_swapLabels i (τ := τ) (by rw [e₁, e₂, hτ]), componentEmbed_natTuple,
      confRelabel_conf, one_mul]
  exact ⟨((lineHalfTurn i).map (componentEmbed l).continuous).cast
    (componentEmbed_natTuple l).symm e⟩

/-- **Every permutation of the copies is that of a braid with a cobordism.** -/
theorem exists_isBraid_perm {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (T : Knot.Tube L) (σ : CablePerm k) :
    ∃ (b : CableBraid k) (E : Diagram (fun _ : Unit => cable T k) (cable T k)),
      E.IsBraid T b ∧ b.perm = σ := by
  classical
  let P : Submonoid (CablePerm k) :=
    { carrier := {τ | Nonempty (Path (1 : CablePerm k).conf τ.conf)}
      one_mem' := ⟨Path.refl _⟩
      mul_mem' := fun {τ₂ τ₁} ⟨p₂⟩ ⟨p₁⟩ => ⟨p₁.trans ((p₂.map (confRelabel τ₁).continuous).cast
        (confRelabel_one_conf τ₁) (confRelabel_conf τ₁ τ₂).symm)⟩ }
  have hP : P = ⊤ := CablePerm.eq_top_of_adjacent_swaps P
    (fun i x hx => nonempty_path_swap (l := i) (a := ⟨i, Sum.inl ⟨x, by omega⟩⟩)
      (b := ⟨i, Sum.inl ⟨x + 1, hx⟩⟩) rfl rfl (by simp [Strand.rank]; omega)
      (onStrands_mulSingle_swap_inl i _ _))
    (fun i x hx => nonempty_path_swap (l := i) (a := ⟨i, Sum.inr ⟨x + 1, hx⟩⟩)
      (b := ⟨i, Sum.inr ⟨x, by omega⟩⟩) rfl rfl (by simp [Strand.rank]; omega)
      ((onStrands_mulSingle_swap_inr i _ _).trans (Equiv.swap_comm _ _)))
  obtain ⟨p⟩ : σ ∈ P := hP ▸ Submonoid.mem_top σ
  obtain ⟨γ, hγ, -⟩ := exists_isBraidPath_segments_mem p isOpen_univ fun _ => Set.mem_univ _
  obtain ⟨E, hE⟩ := hγ.exists_isBraidDiagram T
  exact ⟨⟨σ, γ, hγ⟩, E, hE.isBraid, rfl⟩

end FloerLinks.CabledHomology

end
