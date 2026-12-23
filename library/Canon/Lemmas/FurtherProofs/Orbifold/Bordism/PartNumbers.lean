/-
Numbers of solutions on a part of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Invariance
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Marks
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Reindex

/-!
# Numbers of solutions on parts

Two bordisms may be the same part of a four-orbifold, with another numbering of the ends.  Then they
have the same numbers of solutions, up to homotopy.

## Main result

* `FurtherProofs.Orbifold.Bordism.IsPart.exists_isCount`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

open SliceType

variable {M : Type} [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T} {U : Set M}
  {ι κ ι' κ' : Type} [Fintype ι'] [Fintype κ'] [DecidableEq ι'] [DecidableEq κ']
  {N : ι → FloerSlice} {N' : κ → FloerSlice} {P : ι' → FloerSlice} {P' : κ' → FloerSlice}
  {X : Bordism N N'} {Y : Bordism P P'}

/-- **The numbers of a part** do not depend on the numbering of its ends. -/
theorem IsPart.exists_isCount {e e' m m' a R g g' l l' b S} (h : X.IsPart F U e e' m m' a R)
    (h' : Y.IsPart F U g g' l l' b S) (f : ι' ≃ ι) (f' : κ' ≃ κ) (hP : ∀ i, P i = N (f i))
    (hP' : ∀ k, P' k = N' (f' k)) (hg : ∀ i, HEq (g i) (e (f i)))
    (hg' : ∀ k, HEq (g' k) (e' (f' k))) (hl : ∀ i, HEq (l i) (m (f i)))
    (hl' : ∀ k, HEq (l' k) (m' (f' k))) {r r' d} (hd : IsCount Y r r' d) :
    ∃ d' c, Entries.IsHomotopic r r' d d' ∧ IsCount X (r ∘ f.symm) (r' ∘ f'.symm) c ∧
      ∀ x y x' y', (∀ i, HEq (x' i) (x (f i))) → (∀ k, HEq (y' k) (y (f' k))) →
        d' x' y' = c x y := by
  obtain rfl : P = fun i => N (f i) := funext hP
  obtain rfl : P' = fun k => N' (f' k) := funext hP'
  obtain rfl : g = fun i => e (f i) := funext fun i => eq_of_heq (hg i)
  obtain rfl : g' = fun k => e' (f' k) := funext fun k => eq_of_heq (hg' k)
  obtain rfl : l = fun i => m (f i) := funext fun i => eq_of_heq (hl i)
  obtain rfl : l' = fun k => m' (f' k) := funext fun k => eq_of_heq (hl' k)
  have hr : r ∘ f.symm ∘ f = r := by rw [f.symm_comp_self, comp_id]
  have hr' : r' ∘ f'.symm ∘ f' = r' := by rw [f'.symm_comp_self, comp_id]
  obtain ⟨d', hd'⟩ := (X.reindex f f').exists_isCount hd.1 hd.2.1
  obtain ⟨W, hW⟩ := h'.isIsomorphism (h.reindex f f')
  refine ⟨d', _, hW.isHomotopic hd hd', IsCount.of_reindex (e := f) (e' := f') (c := d') ?_,
    fun x y x' y' hx hy => ?_⟩
  · rwa [comp_assoc, comp_assoc, hr, hr']
  · exact congrArg₂ d' (funext fun i => eq_of_heq (hx i)) (funext fun k => eq_of_heq (hy k))

end FurtherProofs.Orbifold.Bordism
