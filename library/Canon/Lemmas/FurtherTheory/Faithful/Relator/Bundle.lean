/-
The circle bundle over the moduli space of flat SU(n)-connections is connected.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Relator.Moduli
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Quantum

/-!
# The circle bundle is connected

The fibres of the prequantum circle bundle are circles, so the bundle is connected over a connected
irreducible locus.

## Main results

* `FurtherTheory.Faithful.preconnectedSpace_irrTotal`
* `FurtherTheory.Faithful.preconnectedSpace_irrTotal_of_eq_univ`: when every representation
  is irreducible.
-/

open QuantumRep.SUn Set Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- The circle bundle over a connected irreducible locus is connected. -/
theorem preconnectedSpace_irrTotal [PreconnectedSpace (irreducibleModuli g n d)] :
    PreconnectedSpace (IrrTotal Q) := by
  let := Q.charted
  have := Q.isManifold
  have ho : IsOpenQuotientMap Q.projIrr :=
    ⟨surjective_projIrr Q, Q.contMDiff_proj.continuous, isOpenMap_iff_nhds_le.2 fun p s hs => by
      obtain ⟨U, hUs, hU, hp⟩ := mem_nhds_iff.1 hs
      filter_upwards [exists_projIrr_eq_mem_nhds Q hU hp] with x ⟨q, hq, hqx⟩
      exact hqx ▸ hUs hq⟩
  have hf (m : irreducibleModuli g n d) : IsConnected (Q.projIrr ⁻¹' {m}) := by
    obtain ⟨p, rfl⟩ := surjective_projIrr Q m
    convert isConnected_range (f := fun t : ℝ => (⟨Circle.exp t • p.1,
      ((Q.proj_eq_iff _ _).2 ⟨_, rfl⟩) ▸ p.2⟩ : IrrTotal Q)) (continuous_induced_rng.2
        (Circle.exp.continuous.smul continuous_const)) using 1
    ext q
    constructor
    · intro hq
      obtain ⟨c, hc⟩ := (Q.proj_eq_iff p.1 q.1).1 (congrArg Subtype.val hq).symm
      obtain ⟨t, rfl⟩ := Circle.exp_surjective c
      exact ⟨t, Subtype.ext hc⟩
    · rintro ⟨t, rfl⟩
      exact Subtype.ext ((Q.proj_eq_iff _ _).2 ⟨_, rfl⟩).symm
  obtain h | ⟨⟨p⟩⟩ := isEmpty_or_nonempty (IrrTotal Q)
  · exact ⟨Subsingleton.isPreconnected (Set.subsingleton_of_subsingleton)⟩
  · have : ConnectedSpace (irreducibleModuli g n d) := { toNonempty := ⟨Q.projIrr p⟩ }
    exact ⟨(ho.isQuotientMap.isCoinducing.isConnected_preimage_of_isClosed hf isClosed_univ
      isConnected_univ).2⟩

/-- The circle bundle is connected where every representation is irreducible. -/
theorem preconnectedSpace_irrTotal_of_eq_univ (h : irreducibleModuli g n d = univ) :
    PreconnectedSpace (IrrTotal Q) := by
  have := connectedSpace_irreducibleModuli Q.two_le_genus Q.rank_pos h
  exact preconnectedSpace_irrTotal Q

end FurtherTheory.Faithful
