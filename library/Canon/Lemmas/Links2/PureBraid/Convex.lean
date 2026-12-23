/-
Loops of configurations of points of the plane in a convex set.
-/
import Canon.Topology.ConfigurationSpace.Maps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Complex.Basic

/-!
# Pure braids in a convex set of configurations

A loop of ordered configurations which stays in a convex set of configurations is null-homotopic,
because the straight lines from its points to the base point stay in this set.
-/

open Function FundamentalGroup

namespace Published2.PureBraid

/-- A loop of ordered configurations of the plane is null-homotopic if it stays in a convex set of
configurations. -/
theorem eq_one_of_convex {κ : Type*} {C : Set (κ → ℂ)} (hC : Convex ℝ C)
    (hinj : ∀ w ∈ C, Injective w) {w : TopCat.configurationSpace κ ℂ} (p : Path w w)
    (hp : ∀ t, (p t).1 ∈ C) : fromPath (Path.Homotopic.Quotient.mk p) = 1 := by
  have hw : w.1 ∈ C := by rw [← p.source]; exact hp 0
  have hmem (q : unitInterval × unitInterval) :
      (1 - (q.1 : ℝ)) • (p q.2).1 + (q.1 : ℝ) • w.1 ∈ C :=
    hC (hp _) hw (sub_nonneg.2 q.1.2.2) q.1.2.1 (sub_add_cancel _ _)
  refine Quotient.sound ⟨⟨⟨⟨fun q => ⟨_, hinj _ (hmem q)⟩, ?_⟩, fun t => ?_, fun t => ?_⟩, ?_⟩⟩
  · exact continuous_induced_rng.2 (((continuous_const.sub (continuous_subtype_val.comp
      continuous_fst)).smul (continuous_subtype_val.comp (p.continuous.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
  · exact Subtype.ext (by simp)
  · exact Subtype.ext (by simp)
  · intro s t ht
    have h : p t = w := by rcases ht with rfl | rfl; exacts [p.source, p.target]
    refine Subtype.ext ?_
    change (1 - (s : ℝ)) • (p t).1 + (s : ℝ) • w.1 = (p t).1
    rw [h, ← add_smul, sub_add_cancel, one_smul]

end Published2.PureBraid
