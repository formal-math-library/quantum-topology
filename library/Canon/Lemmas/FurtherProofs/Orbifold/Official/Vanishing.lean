/-
Official instanton homology without flat connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.EmptySlice
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Contractible
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Turns
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Bifold

/-!
# Vanishing instanton homology

If no marked connection of a closed bifold is flat then its instanton homology is zero, for all
data: the complex of each marked bundle is contractible by a homotopy which the automorphisms keep.

## Main result

* `FurtherProofs.Orbifold.Official.subsingleton_homology`
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection

noncomputable section

namespace FurtherProofs.Orbifold.Official

open OrbifoldSpace

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {K U w : Set M}

local instance : BorelSpace M := ⟨rfl⟩

/-- **Bifolds without flat connections** have no instanton homology. -/
theorem subsingleton_homology (a : FloerData (𝓡 3) K U w)
    (hA : ∀ i, Convex ℝ (a.atlas.domain i)) (hf : IsFree a)
    (h : ∀ (c : MarkedConnection a.atlas U w) b,
      (quaternionBundle a.metric a.isOriented hA c.isConnection).IsConnection b → ∃ i j q,
        (quaternionBundle a.metric a.isOriented hA c.isConnection).curvature b i j q ≠ 0) :
    Subsingleton a.homology := by
  have h1 : a.differential.ker ≤ a.differential.range := by
    refine ker_le_range_of_forall_isQuotient fun x => ?_
    obtain ⟨⟨c, hc⟩, rfl⟩ := Quot.exists_rep x
    obtain ⟨S, hS, hN, -⟩ := exists_isRegularModTwo a hA
      (isSlight_compl_regular a.atlas) c
    obtain ⟨Γ, h1, h2⟩ := exists_isQuotient_of_isBundleIso hS hf hN
    let b : {b // S.IsCritical b} := ⟨_, (isCritical_toForm_iff a.metric a.isOriented hA
      c.isConnection hS c.isConnection).2 hc⟩
    have hb : toClass hS ⟦b⟧ = Quot.mk _ ⟨c, hc⟩ := by
      refine (toClass_mk hS b).trans (congrArg (Quot.mk _) (Subtype.ext ?_))
      have h : c.form + ofForm a.metric hA c.bundle (toForm a.metric hA (c.form - c.form)) =
          c.form := by
        rw [ofForm_toForm a.metric hA (isOneForm_sub c.isConnection c.isConnection),
          add_sub_cancel]
      simp only [ofCritical, b, h]
    have : Nonempty {b // S.IsCritical b} := ⟨b⟩
    have : ConnectedSpace ((markedSlice a.metric a.isOriented hA c).datum S).Slice :=
      hN.connectedSpace
    have : Finite S.CriticalClass := inferInstanceAs (Finite hN.slice.Generator)
    obtain ⟨u, hu, hu'⟩ := (hf.isSymmetryGroup (c := c)).exists_symmetries (S := S) hS
      (fun _ => h1.mul_self) h2
    obtain ⟨n, hn, hn'⟩ := ModTwoSlice.exists_contraction (N := hN.slice) (h c) (u := u)
      (u.detects_of_areClosed (isSlight_compl_regular a.atlas) hu')
    refine ⟨hN.slice.Generator, inferInstance, inferInstance, _, n, toClass hS, Γ, h1, ⟨_, hb⟩,
      fun γ hγ s t => ?_, hn'⟩
    rw [← hn ⟨γ, hγ⟩ s t]
    exact congrArg₂ n (DFunLike.congr_fun (hu ⟨γ, hγ⟩) s).symm
      (DFunLike.congr_fun (hu ⟨γ, hγ⟩) t).symm
  exact (Submodule.Quotient.subsingleton_iff (p := a.boundaries)).2 (eq_top_iff.2 fun x _ => h1 x.2)

end FurtherProofs.Orbifold.Official
