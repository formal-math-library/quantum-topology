/-
Pushing the curves of an oriented surface with boundary into its interior.
-/
import Canon.Lemmas.Manifold.InwardPush
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Topology.Homotopy.Basic

/-!
# Oriented pushes into the interior

A smooth family of maps of an oriented manifold into itself which starts at the identity and has
injective differentials preserves the orientation at every time.  So a compact subset of an
oriented manifold with boundary or corners can be moved into the interior by an injective smooth
map which preserves orientation and is homotopic to the identity, through maps that keep interior
points interior.

* `Manifold.Orientation.preservesAt_of_smoothFamily`: the orientation along such a family.
* `Manifold.exists_orientedPush`: the push.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth family of self-maps with injective differentials that starts at the identity
preserves orientation at every time. -/
theorem Orientation.preservesAt_of_smoothFamily (o : Orientation I M) {ψ : ℝ → M → M}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => ψ p.1 p.2) (h0 : ∀ x, ψ 0 x = x)
    (hinj : ∀ u x, Injective (mfderiv I I (ψ u) x)) (u : ℝ) (x : M) :
    o.PreservesAt o (ψ u) x := by
  have hopen : ∀ o' : Orientation I M, IsOpen {v : ℝ | o.PreservesAt o' (ψ v) x} := by
    intro o'
    rw [isOpen_iff_mem_nhds]
    intro v₀ hv₀
    have hD : ContinuousAt (inTangentCoordinates I I (fun _ : ℝ => x) (fun v => ψ v x)
        (fun v => mfderiv I I (ψ v) x) v₀) v₀ :=
      (ContMDiffAt.mfderiv (J := 𝓘(ℝ, ℝ)) (m := 0) ψ (fun _ => x) (hψ (v₀, x))
        contMDiffAt_const (by simp)).continuousAt
    have hc : Continuous fun v => ψ v x :=
      hψ.continuous.comp (continuous_id.prodMk continuous_const)
    have hx : x ∈ (chartAt H x).source := mem_chart_source H x
    have h4 : ∀ᶠ v in 𝓝 v₀, ψ v x ∈ (chartAt H (ψ v₀ x)).source :=
      hc.continuousAt.eventually ((chartAt H (ψ v₀ x)).open_source.mem_nhds (mem_chart_source H _))
    have heq : ∀ v, ψ v x ∈ (chartAt H (ψ v₀ x)).source → ∀ w : E,
        inTangentCoordinates I I (fun _ : ℝ => x) (fun v => ψ v x)
          (fun v => mfderiv I I (ψ v) x) v₀ v w =
          tangentCoordChange I (ψ v x) (ψ v₀ x) (ψ v x) (mfderiv I I (ψ v) x w) := by
      intro v hv w
      have key := inTangentCoordinates_eq (I := I) (I' := I) (fun _ : ℝ => x) (fun v => ψ v x)
        (fun v => mfderiv I I (ψ v) x) (x₀ := v₀) (x := v) hx hv
      have hs : tangentCoordChange I x x x w = w := tangentCoordChange_self (mem_extChartAt_source x)
      exact (congrArg (fun L : E →L[ℝ] E => L w) key).trans
        (congrArg (fun z => tangentCoordChange I (ψ v x) (ψ v₀ x) (ψ v x) (mfderiv I I (ψ v) x z))
          hs)
    have h0' : inTangentCoordinates I I (fun _ : ℝ => x) (fun v => ψ v x)
        (fun v => mfderiv I I (ψ v) x) v₀ v₀ = mfderiv I I (ψ v₀) x :=
      ContinuousLinearMap.ext fun w => (heq v₀ (mem_chart_source H _) w).trans
        (tangentCoordChange_self (mem_extChartAt_source _))
    have h3 : ∀ᶠ v in 𝓝 v₀, CarriesOrientation (E := E) (E' := E) (o.toFun x)
        (o'.toFun (ψ v₀ x))
        (inTangentCoordinates I I (fun _ : ℝ => x) (fun v => ψ v x)
          (fun v => mfderiv I I (ψ v) x) v₀ v) := by
      refine hD.eventually (p := fun L => CarriesOrientation (E := E) (E' := E) (o.toFun x)
        (o'.toFun (ψ v₀ x)) L) ?_
      rw [h0']
      exact CarriesOrientation.eventually hv₀
    filter_upwards [h3, h4, hc.continuousAt.eventually (o'.locally_const (ψ v₀ x))]
      with v h3v h4v hBv
    obtain ⟨B, hB, hBo⟩ := hBv
    refine CarriesOrientation.of_conj (E := E) (E' := E) (LinearEquiv.refl ℝ E) B ?_ hBo h3v
      fun w => (heq v h4v w).trans (hB _).symm
    simp only [_root_.Orientation.map_refl]
    rfl
  have hor : ∀ v, o.PreservesAt o (ψ v) x ∨ o.PreservesAt (-o) (ψ v) x := fun v =>
    Orientation.preservesAt_or_neg o o
      ⟨hinj v x, (LinearMap.injective_iff_surjective
        (f := (show E →L[ℝ] E from mfderiv I I (ψ v) x).toLinearMap)).1 (hinj v x)⟩
  have hzero : o.PreservesAt o (ψ 0) x :=
    (Orientation.preservesAt_id o x).congr_of_eventuallyEq
      (Eventually.of_forall fun y => (h0 y).symm)
  by_contra hcon
  obtain ⟨v, -, hv1, hv2⟩ := isPreconnected_univ (α := ℝ) _ _ (hopen o) (hopen (-o))
    (fun v _ => hor v) ⟨0, mem_univ _, hzero⟩ ⟨u, mem_univ _, (hor u).resolve_left hcon⟩
  exact Orientation.PreservesAt.not_neg hv1 hv2

/-- **Oriented push into the interior.**  For a compact set `K` of an oriented manifold with
boundary or corners there are a smooth injective map `h` that preserves orientation and sends `K`
to interior points, and a homotopy from the identity to `h` through maps that keep interior
points interior. -/
theorem exists_orientedPush [T2Space M] (o : Orientation I M) {K : Set M} (hK : IsCompact K) :
    ∃ h : C^∞⟮I, M; I, M⟯, Injective h ∧ (∀ x, o.PreservesAt o h x) ∧
      (∀ x ∈ K, I.IsInteriorPoint (h x)) ∧
      ∃ F : ContinuousMap.Homotopy (ContinuousMap.id M) ⟨h, h.contMDiff.continuous⟩,
        ∀ t x, I.IsInteriorPoint x → I.IsInteriorPoint (F (t, x)) := by
  obtain ⟨ψ, hψ, h0, hprop, hK1⟩ := exists_inward_push (I := I) hK
  refine ⟨⟨ψ 1, hψ.comp (contMDiff_const.prodMk contMDiff_id)⟩, (hprop 1).1,
    fun x => o.preservesAt_of_smoothFamily hψ h0 (fun v => (hprop v).2.1) 1 x,
    fun x hx => hK1 1 one_pos x hx, ?_, ?_⟩
  · exact
      { toFun := fun p => ψ p.1 p.2
        continuous_toFun :=
          hψ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        map_zero_left := fun x => h0 x
        map_one_left := fun _ => rfl }
  · exact fun t x hx => (hprop t).2.2 x hx

end Manifold

end
