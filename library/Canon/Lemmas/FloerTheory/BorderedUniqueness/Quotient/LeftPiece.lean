/-
The unit generators of a left piece are shielded.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.CodeGenerators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.Realised
import Canon.Lemmas.FloerTheory.BorderedUniqueness.ReadCode

/-!
# The quotient of a left piece

The chosen generators of a left piece are those with a turning crossing of the diagonal piece, so
they are shielded, and different generators of the structure give different ones.

## Main results

* `FloerTheory.BorderedUniqueness.IsLeftPiece.isShielded`: they are shielded.
* `FloerTheory.BorderedUniqueness.IsLeftPiece.injective`: they are different.
-/

open scoped Topology
open Set Filter HeegaardFloer BorderedFloer BorderedFloer.CodeGluing BorderedFloer.CurvePairing
  FloerTheory.DiagonalPiece FloerTheory.BorderedUniqueness.Mirror
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {m g : ℕ} {p₀ : Fin m} {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)}
  {L : AnalyticBorderedDiagram torusCircle.reverse}
  {N : TypeD (BorderedGenerators p₀ low up)} {hi : ∀ x, N.idem x = generatorIdem low x.1}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {P : Finset (Fin m × ZMod 4)}
  {eL : BorderedGenerators p₀ low up → L.Generator}

/-- **The unit generators are shielded.** -/
theorem IsLeftPiece.isShielded (hL : IsLeftPiece L N hi edge P eL) : IsShielded L eL := by
  obtain ⟨α, β, pt, c, w, h, hbase, hchart, heL⟩ := hL.read
  have hl : ∀ s : Fin 2, range (L.arc s.rev) = range (L.arc (Fin.revPerm s)) := fun s => rfl
  obtain ⟨φ, hφ, -⟩ := exists_generatorEquiv (π := Fin.revPerm) h (α := α) (β := β)
    (fun _ => rfl) (fun _ => rfl) hl
  refine isShielded_of_code h (alphaSet_eq (α := α) (fun _ => rfl) hl)
    (Fin.rev_surjective.iUnion_comp fun i => range (L.arc i)) (betaSet_eq (β := β) fun _ => rfl)
    (Complex.exp_ne_zero _)
    (eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) hchart) hbase fun x => ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    refine ⟨unitPath (N.idem y), ?_, heL y ▸ mem_image_of_mem pt (Finset.mem_coe.2 ?_)⟩
    · exact (exists_unitPath_iff _).1 (by rw [(start_unitPath _).1])
    · rw [unitCapped, coe_cappedGenerators, newPoint_mem_capGenerator]
  · rintro ⟨q, hq, hqx⟩
    obtain ⟨z, rfl⟩ := φ.surjective x
    rw [hφ] at hqx
    obtain ⟨p, hp, hpq⟩ := hqx
    obtain rfl := h.1.1 hpq
    obtain ⟨⟨⟨y, q'⟩, hy⟩, rfl⟩ := (cappedGenerators (p₀ := p₀) hi).surjective z
    rw [Finset.mem_coe, coe_cappedGenerators, newPoint_mem_capGenerator] at hp
    change q = q' at hp
    subst hp
    refine ⟨y, Subtype.ext ?_⟩
    rw [heL, hφ, unitCapped]
    have hq' : q = unitPath (N.idem y) := by
      rw [show N.idem y = q.start from hy]
      exact (exists_unitPath_iff q).2 hq
    subst hq'
    rfl

/-- **Different generators give different ones.** -/
theorem IsLeftPiece.injective (hL : IsLeftPiece L N hi edge P eL) : Function.Injective eL := by
  obtain ⟨_, _, pt, _, _, h, _, _, heL⟩ := hL.read
  intro x y hxy
  have hset : (unitCapped hi x).1 = (unitCapped hi y).1 := Finset.coe_injective
    (h.1.1.image_injective (by rw [← heL, ← heL, hxy]))
  rw [unitCapped, unitCapped, coe_cappedGenerators, coe_cappedGenerators] at hset
  exact Subtype.ext (capGenerator_inj.1 hset).1

end FloerTheory.BorderedUniqueness

end
