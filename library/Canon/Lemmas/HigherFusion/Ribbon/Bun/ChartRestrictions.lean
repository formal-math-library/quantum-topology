import Canon.Lemmas.HigherFusion.Ribbon.Bun.Charts

/-!
# Restrictions of charts of families of manifolds with walls

The coordinates of a family of manifolds with walls restrict along smooth maps of the parameters.
They show that a space that is smooth across its walls has the same open sets as its conically
smooth structure.

## Main results

* `HigherFusion.SmoothSpace.IsChart.pull`
* `HigherFusion.SmoothSpace.isOpen_bend`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion.SmoothSpace

open ParameterSpace (IsSmooth)

variable {P Q : ParameterSpace}

/-- Coordinates restrict along smooth maps of the parameters. -/
theorem IsChart.pull {X : SmoothSpace Q 0} {e : Prop} {m : Set ℝ × Set ℝ} {O : Set (Q.Places 0)}
    {t : Q.Places 0 → Fin 3 → ℝ} {κ : (Fin 3 → ℝ) × Q.Point → Q.Places 0} (h : X.IsChart e m O t κ)
    {g : P.Point → Q.Point} (hg : IsSmooth g) :
    (X.pull g hg).IsChart e m {x | ((g x.1.1, x.1.2), x.2) ∈ O} (fun x => t ((g x.1.1, x.1.2), x.2))
      fun z => ((z.2, default), (κ (z.1, g z.2)).2) where
  isOpen j k _ hc v := h.isOpen j k _ hc v
  subset _ hx := h.subset hx
  left_inv x hx := ⟨(h.left_inv _ hx).1, Prod.ext (Prod.ext rfl (Subsingleton.elim _ _))
    (congrArg Prod.snd (h.left_inv _ hx).2 :)⟩
  right_inv x hx := by
    have hc : ContinuousAt (fun z : (Fin 3 → ℝ) × P.Point => (z.1, g z.2))
        (t ((g x.1.1, x.1.2), x.2), x.1.1) :=
      (continuous_fst.prodMk (hg.continuous.comp continuous_snd)).continuousAt
    filter_upwards [hc.eventually (h.right_inv _ hx)] with z hz hzm
    obtain ⟨h₁, h₂, h₃⟩ := hz hzm
    have e : ((g z.2, default), (κ (z.1, g z.2)).2) = κ (z.1, g z.2) :=
      Prod.ext (Prod.ext h₃.symm (Subsingleton.elim _ _)) rfl
    exact ⟨(congrArg (· ∈ O) e).mpr h₁, (congrArg t e).trans h₂, rfl⟩
  mem_wall _ hx := h.mem_wall _ hx
  mem_smooth k _ hc := h.mem_smooth k _ hc

/-- The open sets of a space that is smooth across its walls are those of its conically smooth
structure. -/
theorem isOpen_bend [FiniteDimensional ℝ P.Vec] {X : SmoothSpace P 0}
    (hX : ∀ x ∈ X.space, ∃ m ∈ wallModels, ∃ O t κ, x ∈ O ∧ X.IsChart False m O t κ)
    {O : Set (P.Places 0)} (hO : X.bend.IsOpen O) : X.IsOpen O := by
  intro j k c hc v hv hvO
  obtain rfl := Fin.fin_one_eq_zero j
  obtain ⟨m, hm, O', t, κ, hx, h⟩ := hX _ (X.mem_space 0 k c hc v hv)
  have ht : Tendsto (fun w => (t (c.point w), (c.point w).1.1)) (𝓝[c.domain] v)
      (𝓝 (t (c.point v), (c.point v).1.1)) :=
    (h.contDiffWithinAt hc hv hx).continuousWithinAt.prodMk
      (continuous_fst.continuousAt.comp_continuousWithinAt (c.continuousOn_point v hv))
  filter_upwards [ht.eventually ((h.bend hm).eventually_mem hx hO hvO), h.isOpen 0 k c hc v hv hx]
    with w hw hwO
  obtain ⟨h₁, h₂⟩ := h.left_inv _ hwO
  exact (congrArg (· ∈ O) h₂).mp (hw h₁)

end HigherFusion.SmoothSpace

end
