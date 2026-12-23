/-
The algebra of a subinterval in the Fock net is not central.
-/
import Canon.Lemmas.FurtherNotions.FockNet.Operators

/-!
# Subintervals of the Fock net

The algebras of the Fock net are factors that grow with the interval, so an embedding does not send
all elements into the centre.

## Main results

* `FurtherNotions.FockNet.exists_map_mul_ne`
-/

open ConformalNet VonNeumannAlgebra

noncomputable section

namespace FurtherNotions.FockNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- **Some element of a subinterval is not central.** -/
theorem exists_map_mul_ne {K I : Interval} (f : Interval.Emb K I) :
    ∃ (x : (net.alg K).Elements) (y : (net.alg I).Elements),
      net.map f x * y ≠ y * net.map f x := by
  by_contra! h
  obtain ⟨m, hm, hm'⟩ := exists_between K.lt
  refine not_surjective_map (Interval.Emb.incl (I := ⟨K.lo, m, hm⟩) (J := K) le_rfl hm'.le)
    (fun he => ?_) fun x => ?_
  · obtain ⟨t, ht⟩ := he.ge K.hi_mem
    exact (ht.symm.trans_le t.2.2).not_gt hm'
  · obtain ⟨c, hc⟩ := isFactor_iff_isFactorB.1 (isIrreducible I) _ (net.map f x).2
      (mem_commutant_iff.2 fun g hg => congrArg Subtype.val (h x ⟨g, hg⟩).symm)
    refine ⟨c • 1, net.map_injective f ?_⟩
    rw [map_smul, net.map_one, map_smul, net.map_one]
    exact Subtype.ext hc.symm

end FurtherNotions.FockNet
