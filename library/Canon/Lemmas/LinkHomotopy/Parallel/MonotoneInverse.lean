/-
The inverse of a strictly increasing continuous function.
-/
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.Order.ProjIcc

/-!
# The inverse of a strictly increasing continuous function
-/

open Set Metric Filter
open scoped Topology ComplexConjugate
noncomputable section

namespace LinkHomotopy

/-- A continuous strictly increasing function on an interval has a continuous inverse. -/
theorem exists_monotone_inverse {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hm : StrictMonoOn f (Icc a b)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ y, g y ∈ Icc a b) ∧ (∀ s ∈ Icc a b, g (f s) = s) ∧
      ∀ y ∈ Icc (f a) (f b), f (g y) = y := by
  have hfab : f a ≤ f b := hm.monotoneOn (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have hmaps : ∀ s : Icc a b, f s ∈ Icc (f a) (f b) := fun s =>
    ⟨hm.monotoneOn (left_mem_Icc.2 hab) s.2 s.2.1, hm.monotoneOn s.2 (right_mem_Icc.2 hab) s.2.2⟩
  let F : Icc a b → Icc (f a) (f b) := fun s => ⟨f s, hmaps s⟩
  have hF : Function.Bijective F :=
    ⟨fun s t e => Subtype.ext (hm.injOn s.2 t.2 (congrArg Subtype.val e)), fun y => by
      obtain ⟨s, hs, e⟩ := intermediate_value_Icc hab hf y.2
      exact ⟨⟨s, hs⟩, Subtype.ext e⟩⟩
  let H := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF)
    ((continuousOn_iff_continuous_domRestrict.1 hf).subtype_mk _)
  refine ⟨fun y => H.symm (projIcc _ _ hfab y), by fun_prop, fun y => (H.symm _).2,
    fun s hs => ?_, fun y hy => ?_⟩
  · show ((H.symm (projIcc _ _ hfab (f s)) : Icc a b) : ℝ) = s
    rw [projIcc_of_mem _ (hmaps ⟨s, hs⟩), show (⟨f s, hmaps ⟨s, hs⟩⟩ : Icc (f a) (f b)) = H ⟨s, hs⟩
      from rfl, H.symm_apply_apply]
  · have := congrArg Subtype.val (H.apply_symm_apply (projIcc _ _ hfab y))
    exact this.trans (congrArg Subtype.val (projIcc_of_mem _ hy))

end LinkHomotopy

end
