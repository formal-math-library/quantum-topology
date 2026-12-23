/-
A sheet of a twisted curve that is not constant at `-∞`.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.LevelNonconstant
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Transversality.TrivialComponent

/-!
# A sheet that is not constant at minus infinity

A simple twisted curve whose tautological map is not constant has a puncture at `-∞` near which its
surface projection is not constant: otherwise each component is a strip with one value, and over
every point of the strip the tuple is that of the values at `-∞`.

## Main results

* `BorderedFloer.Isotopy.IsSimpleCurve.exists_not_eventually_const`: the puncture.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Isotopy.IsSimpleCurve

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {V : Set H.Surface}
  {J : H.StructureFamily} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] [CompactSpace X]
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- **A moving sheet.**  If the tautological map is not constant, neither is the surface
projection near some puncture at `-∞`. -/
theorem exists_not_eventually_const
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (hw : IsTautological H.1 Pm Pp u v w)
    (hwne : ∃ z z', w z ≠ w z') : ∃ q₀ ∈ Pm, ¬ ∀ᶠ r in 𝓝 q₀, u r = u q₀ := by
  classical
  by_contra! hev
  choose root hroot using fun q => h.branchedCover.1 q
  have hmem : ∀ q, q ∈ connectedComponent (root q) := fun q =>
    connectedComponent_eq (hroot q).1 ▸ mem_connectedComponent
  have htriv := fun q => h.trivial_component hJ (hroot q).2 (hev (root q) (hroot q).2)
  have hroot' : ∀ q₀ ∈ Pm, ∀ q ∈ connectedComponent q₀, root q = q₀ := fun q₀ hq₀ q hq => by
    have h1 : q₀ ∈ connectedComponent (root q) ∩ Pm := ⟨by
      rw [← connectedComponent_eq (hroot q).1, ← connectedComponent_eq hq]
      exact mem_connectedComponent, hq₀⟩
    rw [(htriv q).2.1] at h1
    exact h1.symm
  have hPm : Pm.Finite := h.isStripMap.finite.subset subset_union_left
  -- every tuple is that of the punctures
  obtain ⟨B, hB, hBw⟩ := hw
  have hkey : ∀ p ∉ B, p.1 ∈ Ioo (0 : ℝ) 1 →
      SymmetricProductSpace.points (stripForm w p) = hPm.toFinset.val.map u := by
    intro p hp hp1
    obtain ⟨s, hs, hsw⟩ := hBw p hp hp1
    have hc : (p.1 : ℂ) + p.2 * Complex.I ∈ closedStrip := by
      simpa [closedStrip] using Ioo_subset_Icc_self hp1
    have hinj : InjOn root (s : Set X) := fun a ha b hb hab => by
      obtain ⟨haP, hav⟩ := (hs a).1 ha
      obtain ⟨hbP, hbv⟩ := (hs b).1 hb
      exact (htriv a).2.2.2.2.injOn ⟨hmem a, haP⟩ ⟨hab ▸ hmem b, hbP⟩ (hav.trans hbv.symm)
    have himg : s.image root = hPm.toFinset := by
      ext q₀
      rw [Finset.mem_image, Set.Finite.mem_toFinset]
      refine ⟨fun ⟨a, _, e⟩ => e ▸ (hroot a).2, fun hq₀ => ?_⟩
      obtain ⟨a, ⟨haC, haP⟩, hav⟩ :=
        (h.trivial_component hJ hq₀ (hev q₀ hq₀)).2.2.2.2.surjOn hc
      exact ⟨a, (hs a).2 ⟨haP, hav⟩, hroot' q₀ hq₀ a haC⟩
    rw [hsw, ← himg, Finset.image_val_of_injOn hinj, Multiset.map_map]
    exact Multiset.map_congr rfl fun a _ => (htriv a).1 (hmem a)
  obtain ⟨t, -, ht⟩ := ((Ioi_infinite (0 : ℝ)).sdiff (hB.image Prod.snd)).nonempty
  set T := stripForm w ((1 / 2 : ℝ), t)
  have hT := hkey ((1 / 2 : ℝ), t) (fun hh => ht ⟨_, hh, rfl⟩) (by norm_num)
  have hconst : IsTautological H.1 Pm Pp u v (ContinuousMap.const _ T) := by
    refine ⟨B, hB, fun p hp hp1 => (hBw p hp hp1).imp fun s hs => ⟨hs.1, ?_⟩⟩
    rw [← hs.2, hkey p hp hp1, ← hT]
    refine congrArg _ ?_
    show diskExtension (ContinuousMap.const _ T) _ = T
    unfold diskExtension
    split_ifs <;> rfl
  obtain ⟨z, z', hz⟩ := hwne
  exact hz (by rw [IsTautological.unique ⟨B, hB, hBw⟩ hconst]; rfl)

end BorderedFloer.Isotopy.IsSimpleCurve
