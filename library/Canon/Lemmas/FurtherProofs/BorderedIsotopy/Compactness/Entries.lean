/-
The twisted entries of orderings of tautological maps are curves into the surface.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Entries
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.CurveMap
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Inside.Sheets

/-!
# Entries of orderings for twisted curves

Over a convex open piece of the open strip on which the tuples of the tautological map of a twisted
curve are of distinct points, the twist applied to an entry of a continuous ordering follows the
structures at the real part: off the critical values it is a sheet of the moving map, and at the
other points it is continuous, so the removal theorem applies.

## Main results

* `BorderedFloer.Isotopy.IsCurveMap.isSurfaceCurveOn_entry`: the entries.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis BorderedRiemannSurface CauchyTransform

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {J : H.StructureFamily}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- The twist keeps continuous maps of the plane continuous. -/
theorem Twist.continuousOn_apply {H : AnalyticBorderedDiagram Z} (T : Twist H) {D : Set ℂ}
    {f : ℂ → H.Surface} (hf : ContinuousOn f D) : ContinuousOn (fun z => T z (f z)) D :=
  T.contMDiff_toFun.continuous.comp_continuousOn (f := fun z => (z, f z))
    (continuousOn_id.prodMk hf)

/-- **Twisted entries are curves.**  See the description of the file. -/
theorem IsCurveMap.isSurfaceCurveOn_entry {M : ℕ} {V : Set H.Surface}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsCurveMap H J x y ρs M w)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {D : Set ℂ}
    (hD : IsOpen D) (hDs : D ⊆ {z | z.re ∈ Ioo (0 : ℝ) 1}) {T : ℂ → Fin H.genus → H.Surface}
    (hT : ContinuousOn T D) (hmk : ∀ z ∈ D, SymmetricProductSpace.mk (T z) = atPoint H.1 w z)
    (hinj : ∀ z ∈ D, Function.Injective (T z)) (i : Fin H.genus) :
    IsSurfaceCurveOn J (fun z => H.twist z (T z i)) id D := by
  classical
  obtain ⟨X, _, _, Pm, Pp, E, u, v, n, h, -, -, hTaut⟩ := hw
  have := h.source.1
  have := h.source.2
  have hc := isSimpleCurve_of_isCurve h
  have hin := hc.isInsideCurve hJ
  obtain ⟨B₁, hB₁, hsheet⟩ := hc.isStripMap.exists_sheets
  rw [hc.ncard_bot] at hsheet
  obtain ⟨B₂, hB₂, hfib⟩ := hTaut
  set ι : ℝ × ℝ → ℂ := fun q => q.1 + q.2 * Complex.I
  set B := B₁ ∪ ι '' B₂
  have hBfin : B.Finite := hB₁.union (hB₂.image ι)
  -- off the bad values the twisted entry is a sheet of the moving map
  have hgood : ∀ z ∈ D, z ∉ B →
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun a => H.twist a (T a i)) z ∧
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun a => H.twist a (T a i)) z Complex.I =
          J z.re (H.twist z (T z i))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun a => H.twist a (T a i)) z (1 : ℂ)) := by
    intro z hz hzB
    obtain ⟨r, hr, ch, φ, hs⟩ := hsheet z (hDs hz) fun h' => hzB (.inl h')
    obtain ⟨ρ, hρ, hρD⟩ := Metric.isOpen_iff.1 ((hD.inter isOpen_ball).sdiff
      (hBfin.isClosed)) z ⟨⟨hz, mem_ball_self hr⟩, hzB⟩
    set σ : Fin H.genus → ℂ → X := fun j a => insideParam (ch j) (φ j a) with hσ
    set T' : ℂ → Fin H.genus → H.Surface := fun a j => u (σ j a)
    have hσc : ∀ j, ∀ a ∈ ball z r, ContinuousAt (σ j) a := fun j a ha =>
      (continuousAt_insideParam (hs.mem_insideTarget j a ha).2).comp
        ((hs.differentiableOn j).differentiableAt (isOpen_ball.mem_nhds ha)).continuousAt
    have hσP : ∀ j, ∀ a ∈ ball z r, σ j a ∉ Pm ∪ Pp := fun j a ha hp => hc.notMem_of_mem_interior
      (insideParam_mem_interior (hs.chart j) (hs.mem_insideTarget j a ha)) (.inl hp)
    have hmk' : ∀ a ∈ ball z ρ, SymmetricProductSpace.mk (T' a) = atPoint H.1 w a := fun a ha => by
      obtain ⟨⟨haD, har⟩, haB⟩ := hρD ha
      obtain ⟨s, hs', hsw⟩ := hfib (a.re, a.im)
        (fun h' => haB (.inr ⟨_, h', by simp [ι]⟩)) (hDs haD)
      have hinjσ : Function.Injective fun j => σ j a := fun j j' hjj => by
        obtain ⟨W, -, hWd, hWm⟩ := hs.separated
        by_contra hne
        exact disjoint_left.1 (hWd hne) (hWm j a har)
          (by rw [show insideParam (ch j) (φ j a) = _ from hjj]; exact hWm j' a har)
      have himg : s = Finset.univ.image fun j => σ j a := by
        ext q
        simp only [hs', Complex.re_add_im, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩
        · obtain ⟨j, hj⟩ := hs.fibre a har q h1 h2
          exact ⟨j, hj.symm⟩
        · rintro ⟨j, rfl⟩
          exact ⟨hσP j a har, hs.section_eq j a har⟩
      refine SymmetricProductSpace.ext ?_
      rw [hsw, himg, Finset.image_val_of_injOn hinjσ.injOn, Multiset.map_map,
        SymmetricProductSpace.points_mk, Fin.univ_val_map]
      rfl
    obtain ⟨τ, hτ⟩ := SymmetricProductSpace.exists_perm_of_ordering
      (convex_ball z ρ).isPreconnected (T := T') (T' := T)
      (continuousOn_pi.2 fun j a ha => (h.continuous.1.continuousAt.comp
        (hσc j a (hρD ha).1.2)).continuousWithinAt)
      (hT.mono fun a ha => (hρD ha).1.1)
      (fun a ha => SymmetricProductSpace.nodup_points_mk.1 (by
        rw [hmk' a ha, ← hmk a (hρD ha).1.1]
        exact SymmetricProductSpace.nodup_points_mk.2 (hinj a (hρD ha).1.1)))
      (fun a ha => (hmk a (hρD ha).1.1).trans (hmk' a ha).symm)
    have hcurve := hin.isSurfaceCurveOn_sheet hs (τ i)
    have hev : (fun a => H.twist a (T a i)) =ᶠ[𝓝 z]
        fun a => H.moving Pm Pp u v (insideParam (ch (τ i)) (φ (τ i) a)) :=
      eventually_of_mem (ball_mem_nhds z hρ) fun a ha => by
        have har := (hρD ha).1.2
        have h1 : v (σ (τ i) a) = a := hs.section_eq (τ i) a har
        show H.twist a (T a i) = H.moving Pm Pp u v (σ (τ i) a)
        rw [TwistedDiagram.moving_of_notMem (hσP (τ i) a har), h1]
        exact congrArg (H.twist a) (congrFun (hτ a ha) i)
    refine ⟨((hcurve.smooth z (mem_ball_self hr)).contMDiffAt
      (ball_mem_nhds z hr)).congr_of_eventuallyEq hev, ?_⟩
    rw [hev.mfderiv_eq, hev.eq_of_nhds]
    exact hcurve.equation z (mem_ball_self hr)
  have hall : ∀ z ∈ D, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun a => H.twist a (T a i)) z ∧
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun a => H.twist a (T a i)) z Complex.I =
        J z.re (H.twist z (T z i))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun a => H.twist a (T a i)) z (1 : ℂ)) := by
    intro z hz
    obtain ⟨ρ, hρ, hρD⟩ := Metric.isOpen_iff.1
      (hD.sdiff (hBfin.subset (sdiff_subset (t := {z}))).isClosed) z
      ⟨hz, fun h' => h'.2 rfl⟩
    have hball : ∀ a ∈ ball z ρ, a ≠ z → a ∉ B := fun a ha hne hB => (hρD ha).2 ⟨hB, hne⟩
    exact CurveBootstrap.contMDiffAt_of_continuousAt hJ.1
      (fun _ ht => area_nonneg (H := H.1) hJ ht) hρ differentiableOn_id
      (fun a ha => Ioo_subset_Icc_self (hDs (hρD ha).1))
      ((H.twist.continuousOn_apply ((continuous_apply i).comp_continuousOn hT)).continuousAt
        (hD.mem_nhds hz))
      (fun a ha hne => (hgood a (hρD ha).1 (hball a ha hne)).1)
      (fun a ha hne => (hgood a (hρD ha).1 (hball a ha hne)).2)
  exact ⟨hJ.1, fun t ht a e he => (hJ.2 t ht).1 a e he, hD,
    fun z hz => (hall z hz).1.contMDiffWithinAt, differentiableOn_id, fun z hz => hDs hz,
    fun z hz => (hall z hz).2⟩

end BorderedFloer.Isotopy
