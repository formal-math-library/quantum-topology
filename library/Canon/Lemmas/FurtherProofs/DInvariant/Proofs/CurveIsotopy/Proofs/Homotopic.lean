import Canon.Bridge.Proofs.BorderedFloer.CurveFloer.HalfPlaneRegion
import Canon.Bridge.Proofs.Heegaard.Stable.Bend
import Canon.Bridge.Proofs.Surface.CutSystem.Reduce
import Canon.Lemmas.Surface.LoopHomotopic
import Canon.Lemmas.Surface.NormalCurve.ReverseHomotopy

/-!
# Homotopic simple closed curves

Curves with the same points, and curves carried onto each other by an isotopy, are homotopic up
to direction.

## Main definitions

* `FurtherProofs.DInvariant.CurveIsotopy.IsHomotopicTo`: free homotopy up to direction.
* `FurtherProofs.DInvariant.CurveIsotopy.HasOtherCurves`: outside an open set there are only
  essential curves of other classes.

## Main results

* `FurtherProofs.DInvariant.CurveIsotopy.isHomotopicTo_of_isotopy`
-/

noncomputable section

open Set Function Surface Canon

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.CurveIsotopy

open FurtherProofs.DInvariant

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- The curves are freely homotopic up to direction. -/
def IsHomotopicTo (a b : SimpleClosedCurve (𝓡 2) F) : Prop :=
  ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ LoopHomotopic a.toFun fun t => b (ε * t)

/-- Homotopy up to direction is transitive. -/
theorem IsHomotopicTo.trans {a b c : SimpleClosedCurve (𝓡 2) F} (h : IsHomotopicTo a b)
    (h' : IsHomotopicTo b c) : IsHomotopicTo a c := by
  obtain ⟨ε, hε, hh⟩ := h
  obtain ⟨δ, hδ, hh'⟩ := h'
  refine ⟨δ * ε, ?_, ?_⟩
  · rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num
  · simpa only [mul_assoc] using hh.trans (hh'.comp_mul hε)

/-- Homotopy up to direction is symmetric. -/
theorem IsHomotopicTo.symm {a b : SimpleClosedCurve (𝓡 2) F} (h : IsHomotopicTo a b) :
    IsHomotopicTo b a := by
  obtain ⟨ε, hε, hh⟩ := h
  refine ⟨ε, hε, ?_⟩
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  simpa only [← mul_assoc, hεε, one_mul] using (hh.comp_mul hε).symm

/-- A curve homotopic to one that is not null-homotopic is not null-homotopic. -/
theorem IsHomotopicTo.not_null {a b : SimpleClosedCurve (𝓡 2) F} (h : IsHomotopicTo a b)
    (hb : ∀ z, ¬ LoopHomotopic b.toFun fun _ => z) (z : F) :
    ¬ LoopHomotopic a.toFun fun _ => z := fun hz => by
  obtain ⟨ε, hε, hh⟩ := h.symm
  exact hb z (hh.trans (hz.comp_mul hε))

/-- Curves with the same points are homotopic up to direction. -/
theorem isHomotopicTo_of_range_eq [T2Space F] [IsManifold (𝓡 2) ∞ F]
    {a b : SimpleClosedCurve (𝓡 2) F} (h : a.range = b.range) : IsHomotopicTo a b := by
  obtain ⟨u, d, hu, huc, hd, hs⟩ := exists_reparam_of_range_subset (I := 𝓡 2) a.contMDiff_toFun
    b.contMDiff_toFun a.periodic b.periodic a.immersion b.immersion a.injective_mod b.injective_mod
    h.le
  have hd' : d = 1 ∨ d = -1 := hd.imp And.left And.left
  refine ⟨d, hd', fun q => b ((1 - q.1) * u q.2 + q.1 * (d * q.2)),
    b.contMDiff_toFun.continuous.comp (by fun_prop), fun t => by simpa using hu t,
    fun t => by simp, fun s t => ?_⟩
  show b.toFun ((1 - s) * u (t + 1) + s * (d * (t + 1))) = b.toFun ((1 - s) * u t + s * (d * t))
  rw [hs, show (1 - s) * (u t + d) + s * (d * (t + 1)) = (1 - s) * u t + s * (d * t) + d by ring]
  rcases hd' with rfl | rfl
  exacts [b.periodic _, b.periodic.sub_eq _]

/-- A curve and its image under a map isotopic to the identity are homotopic. -/
theorem isHomotopicTo_of_isotopy [T2Space F] [IsManifold (𝓡 2) ∞ F] {U : Set F} {h : F → F}
    (hh : IsIsotopicToIdIn (𝓡 2) U h) {a b : SimpleClosedCurve (𝓡 2) F}
    (hab : h '' a.range = b.range) : IsHomotopicTo a b := by
  obtain ⟨Φ, hΦ, -, h0, rfl, -⟩ := hh
  refine IsHomotopicTo.trans (b := a.mapDiffeomorph (Φ 1)) ⟨1, .inl rfl,
    fun q => Φ q.1 (a q.2), hΦ.continuous.comp
      (continuous_fst.prodMk (a.contMDiff_toFun.continuous.comp continuous_snd)),
    fun t => h0 _, fun t => by simp, fun u t => congrArg (Φ u) (a.periodic t)⟩
    (isHomotopicTo_of_range_eq (by rw [SimpleClosedCurve.range_mapDiffeomorph, hab]))

/-- Each point outside the set lies on a simple closed curve outside it that is neither
null-homotopic nor homotopic to the given one. -/
def HasOtherCurves (U : Set F) (a : SimpleClosedCurve (𝓡 2) F) : Prop :=
  ∀ x ∉ U, ∃ k : SimpleClosedCurve (𝓡 2) F, x ∈ k.range ∧ Disjoint k.range U ∧
    (∀ z, ¬ LoopHomotopic k.toFun fun _ => z) ∧ ¬ IsHomotopicTo k a

/-- Only the class of the given curve matters. -/
theorem HasOtherCurves.congr {U : Set F} {a b : SimpleClosedCurve (𝓡 2) F}
    (h : HasOtherCurves U a) (hab : IsHomotopicTo a b) : HasOtherCurves U b := fun x hx => by
  obtain ⟨k, hxk, hkU, hk, hka⟩ := h x hx
  exact ⟨k, hxk, hkU, hk, fun hkb => hka (hkb.trans hab.symm)⟩

end FurtherProofs.DInvariant.CurveIsotopy
