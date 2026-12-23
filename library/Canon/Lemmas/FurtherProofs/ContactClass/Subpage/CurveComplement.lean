/-
Connected complements of curves and a closed set in a surface.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Mathlib.Analysis.Complex.Convex

/-!
# Complements of curves

A closed set that does not disconnect a surface does not disconnect it together with disjoint simple
closed curves, if every curve leaves it in one arc and these arcs all come to a connected part of
the complement.

## Main results

* `FurtherProofs.ContactClass.isPreconnected_compl_union_curves`
-/

open Set Function Filter Topology FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- At a point of a curve there is a neighbourhood off the curves of which there are two connected
parts that come near every point of the curve in it. -/
theorem exists_two_sides {c : Fin d → Circle → S} (hc : IsCurveFamily c) {x : S}
    (hx : x ∈ ⋃ k, range (c k)) {U : Set S} (hU : U ∈ 𝓝 x) :
    ∃ V A B : Set S, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsPreconnected A ∧ IsPreconnected B ∧
      V \ ⋃ k, range (c k) = A ∪ B ∧
      ∀ y ∈ V ∩ ⋃ k, range (c k), y ∈ closure A ∧ y ∈ closure B := by
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨r, Ψ, -, -, hΨ, hΨU, -, hax⟩ :=
    exists_straightening_arc (n := 1) one_ne_zero hc hc.contMDiff i θ hU
  have ht := hΨ.target_eq
  have hconv : ∀ P : Set ℂ, Convex ℝ P → IsPreconnected (Ψ.symm '' (Ψ.target ∩ P)) := fun P hP =>
    ((ht ▸ convex_ball (0 : ℂ) 1 : Convex ℝ Ψ.target).inter hP).isPreconnected.image _
      (Ψ.continuousOn_symm.mono inter_subset_left)
  have hclo : ∀ (P : Set ℂ) (y : S), y ∈ Ψ.source → Ψ y ∈ closure P →
      y ∈ closure (Ψ.symm '' (Ψ.target ∩ P)) := fun P y hy hyP => by
    have h1 : Ψ y ∈ closure (Ψ.target ∩ P) :=
      Ψ.open_target.inter_closure ⟨Ψ.map_source hy, hyP⟩
    have h2 := (Ψ.continuousAt_symm (Ψ.map_source hy)).continuousWithinAt.mem_closure_image
      (s := Ψ.target ∩ P) h1
    rwa [Ψ.left_inv hy] at h2
  refine ⟨Ψ.source, Ψ.symm '' (Ψ.target ∩ {z | 0 < z.im}), Ψ.symm '' (Ψ.target ∩ {z | z.im < 0}),
    Ψ.open_source, hΨ.mem_source, hΨU, hconv _ (convex_halfSpace_im_gt 0),
    hconv _ (convex_halfSpace_im_lt 0), ?_, fun y hy => ?_⟩
  · ext y
    constructor
    · rintro ⟨hy, hyc⟩
      rw [hax y hy] at hyc
      rcases lt_or_gt_of_ne hyc with h | h
      · exact Or.inr ⟨Ψ y, ⟨Ψ.map_source hy, h⟩, Ψ.left_inv hy⟩
      · exact Or.inl ⟨Ψ y, ⟨Ψ.map_source hy, h⟩, Ψ.left_inv hy⟩
    · rintro (⟨z, ⟨hz, h⟩, rfl⟩ | ⟨z, ⟨hz, h⟩, rfl⟩) <;>
        refine ⟨Ψ.map_target hz, fun hyc => ?_⟩ <;>
        rw [hax _ (Ψ.map_target hz), Ψ.right_inv hz] at hyc
      · exact h.ne' hyc
      · exact h.ne hyc
  · have h0 : (Ψ y).im = 0 := (hax y hy.1).1 hy.2
    refine ⟨hclo _ y hy.1 ?_, hclo _ y hy.1 ?_⟩
    · rw [Complex.closure_setOfPred_lt_im]
      exact h0.ge
    · rw [Complex.closure_setOfPred_im_lt]
      exact h0.le

/-- **Complements of curves.**  Let the closed set `C` not disconnect the surface.  If every curve
of a family leaves `C` in one arc, and these arcs come to a connected part `Y` of the complement,
then `C` and the curves do not disconnect the surface. -/
theorem isPreconnected_compl_union_curves {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    {C Y : Set S} (hC : IsClosed C) (hCc : IsPreconnected Cᶜ) (hY : IsPreconnected Y)
    (hY0 : Y.Nonempty) (hYC : Y ⊆ (C ∪ ⋃ i, range (c i))ᶜ)
    (harc : ∀ i, IsPreconnected (range (c i) \ C))
    (hend : ∀ i, ∃ x ∈ range (c i) \ C, ∀ᶠ y in 𝓝 x, y ∉ ⋃ i, range (c i) → y ∈ Y) :
    IsPreconnected (C ∪ ⋃ i, range (c i))ᶜ := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  set L := ⋃ i, range (c i)
  have hL : IsClosed L := isClosed_iUnion_of_finite hc.isClosed_range
  set V := (C ∪ L)ᶜ
  have hV : IsOpen V := (hC.union hL).isOpen_compl
  obtain ⟨y₀, hy₀⟩ := hY0
  set R := connectedComponentIn V y₀
  have hR : IsOpen R := hV.connectedComponentIn
  have hRV : R ⊆ V := connectedComponentIn_subset V y₀
  have hYR : Y ⊆ R := hY.subset_connectedComponentIn hy₀ hYC
  have hjoin : ∀ A : Set S, IsPreconnected A → A ⊆ V → (A ∩ R).Nonempty → A ⊆ R := by
    rintro A hA hAV ⟨x, hxA, hxR⟩
    rw [show R = connectedComponentIn V x from connectedComponentIn_eq hxR]
    exact hA.subset_connectedComponentIn hxA hAV
  -- the points near which the complement is in this component
  let W : Set S := {x | ∀ᶠ y in 𝓝 x, y ∈ V → y ∈ R}
  have hW : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, y ∈ W := fun x hx => hx.eventually_nhds
  have hcW : ∀ i, range (c i) \ C ⊆ W := by
    intro i x hx
    obtain ⟨z, hz, hzY⟩ := hend i
    have hzW : z ∈ W := hzY.mono fun y hy hyV => hYR (hy fun h => hyV (Or.inr h))
    refine ((harc i).induction₂ (fun x y => x ∈ W ↔ y ∈ W) (fun x hx => ?_)
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hz).2 hzW
    obtain ⟨U, A, B, hU, hxU, hUC, hA, hB, hUAB, hcl⟩ :=
      exists_two_sides hc (mem_iUnion.2 ⟨i, hx.1⟩) (hC.isOpen_compl.mem_nhds hx.2)
    have hsub : A ∪ B ⊆ V := fun y hy => by
      rw [← hUAB] at hy
      exact fun h => h.elim (hUC hy.1) hy.2
    have key : ∀ y ∈ U ∩ L, y ∈ W → U ⊆ W := by
      intro y hy hyW
      have hside : ∀ A' ⊆ A ∪ B, IsPreconnected A' → y ∈ closure A' → A' ⊆ R :=
        fun A' hA' hc' hya => hjoin A' hc' (hA'.trans hsub) <| by
          obtain ⟨z, hz, hzA⟩ := mem_closure_iff_nhds.1 hya _ hyW
          exact ⟨z, hzA, hz (hsub (hA' hzA))⟩
      intro z hz
      filter_upwards [hU.mem_nhds hz] with q hq hqV
      rcases hUAB.le ⟨hq, fun h => hqV (Or.inr h)⟩ with h | h
      · exact hside A subset_union_left hA (hcl y hy).1 h
      · exact hside B subset_union_right hB (hcl y hy).2 h
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hxU), self_mem_nhdsWithin] with y hy hyc
    exact ⟨fun h => key x ⟨hxU, mem_iUnion.2 ⟨i, hx.1⟩⟩ h hy,
      fun h => key y ⟨hy, mem_iUnion.2 ⟨i, hyc.1⟩⟩ h hxU⟩
  have hCW : Cᶜ ⊆ W := by
    intro x hx
    have hy₀W : y₀ ∈ W := (hR.eventually_mem (hYR hy₀)).mono fun y hy _ => hy
    refine (hCc.induction₂ (fun x y => x ∈ W ↔ y ∈ W) (fun x hx => ?_)
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx
        fun h => hYC hy₀ (Or.inl h)).2 hy₀W
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    by_cases hxW : x ∈ W
    · exact (hW x hxW).mono fun y hy => iff_of_true hxW hy
    have hxV : x ∈ V := fun h => hxW (h.elim (absurd · hx) fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hcW i ⟨hi, hx⟩)
    filter_upwards [hV.connectedComponentIn.mem_nhds (mem_connectedComponentIn hxV)] with y hy
    refine iff_of_false hxW fun hyW => hxW ?_
    have hyV := connectedComponentIn_subset V x hy
    have hyR : y ∈ R := hyW.self_of_nhds hyV
    have hxR := hjoin _ isPreconnected_connectedComponentIn (connectedComponentIn_subset V x)
      ⟨y, hy, hyR⟩ (mem_connectedComponentIn hxV)
    exact (hR.eventually_mem hxR).mono fun y hy _ => hy
  have : V = R := Subset.antisymm (fun x hx => (hCW fun h => hx (Or.inl h)).self_of_nhds hx) hRV
  rw [this]
  exact isPreconnected_connectedComponentIn

end FurtherProofs.ContactClass
