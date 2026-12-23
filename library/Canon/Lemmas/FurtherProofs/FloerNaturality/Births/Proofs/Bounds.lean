/-
Closed curves that bound discs in a handlebody, under diffeomorphisms and surgery.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappedCurves
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Tower
import Canon.Surface.Wajnryb.Proofs.Relations.RoundBand

/-!
# Curves that bound in a handlebody

A closed curve bounds in a handlebody when one of the loops that it represents dies. For normal
subgroups this is the same for all these loops, and it depends only on the points of the curve.

## Main results

* `FurtherProofs.FloerNaturality.Body.Bounds.of_range_eq`: only the points of the curve matter;
* `FurtherProofs.FloerNaturality.Body.bounds_comap_iff`: diffeomorphisms;
* `FurtherProofs.FloerNaturality.Cut.Lifts.bounds_iff`: surgery on a circle off the curve.
-/

noncomputable section

open Set Function Canon
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface} {V V' : Body F} {γ δ : SimpleClosedCurve (𝓡 2) F}

namespace Body

/-- A closed curve bounds when a loop that it represents dies. -/
theorem bounds_iff : V.Bounds γ ↔ ∃ g ∈ V, LoopRepresents γ.toFun g :=
  ⟨fun ⟨u, p, hp, h⟩ => ⟨_, h, p, u, fun t => hp t, rfl⟩,
    fun ⟨_, h, p, u, hp, hg⟩ => ⟨u, p, hp, hg ▸ h⟩⟩

/-- In a normal subgroup all loops that a bounding curve represents die. -/
theorem Bounds.mem (h : V.Bounds γ) (hV : V.Normal) {g : FundamentalGroup F F.point}
    (hg : LoopRepresents γ.toFun g) : g ∈ V := by
  obtain ⟨z, hz, hzγ⟩ := bounds_iff.1 h
  obtain ⟨a, rfl⟩ := isConj_iff.1 (hzγ.isConj hg)
  exact hV.conj_mem z hz a

/-- Curves that bound in a handlebody bound in every larger one. -/
theorem Bounds.mono (h : V.Bounds γ) (hV : V ≤ V') : V'.Bounds γ :=
  let ⟨u, p, hp, hm⟩ := h
  ⟨u, p, hp, hV hm⟩

/-- A curve that bounds on two sides bounds in the intersection. -/
theorem Bounds.inf (h : V.Bounds γ) (h' : V'.Bounds γ) (hV' : V'.Normal) : (V ⊓ V').Bounds γ := by
  obtain ⟨g, hg, hgγ⟩ := bounds_iff.1 h
  exact bounds_iff.2 ⟨g, ⟨hg, h'.mem hV' hgγ⟩, hgγ⟩

end Body

/-- Curves with the same points represent the same loops up to the direction. -/
theorem loopRepresents_of_range_subset (h : γ.range ⊆ δ.range) {x : F} {z : FundamentalGroup F x}
    (hz : LoopRepresents γ.toFun z) :
    LoopRepresents δ.toFun z ∨ LoopRepresents δ.toFun z⁻¹ := by
  obtain ⟨u, hu, hγ⟩ := SimpleClosedCurve.exists_eq_reparam h
  obtain ⟨d, hd, hud⟩ := hu.exists_shift
  let H : C(ℝ × ℝ, F) := ⟨fun p => δ.toFun ((1 - p.1) * u p.2 + p.1 * (d * p.2)), by
    exact δ.contMDiff_toFun.continuous.comp (((continuous_const.sub continuous_fst).mul
      (hu.contDiff.continuous.comp continuous_snd)).add (continuous_fst.mul
        (continuous_const.mul continuous_snd)))⟩
  have hper : ∀ s t, H (s, t + 1) = H (s, t) := fun s t => by
    show δ.toFun _ = δ.toFun _
    rw [hud, show (1 - s) * (u t + d) + s * (d * (t + 1)) =
      (1 - s) * u t + s * (d * t) + d * 1 by ring]
    exact δ.periodic.int_mul d _
  have h0 : (fun t => H (0, t)) = γ.toFun := by
    rw [← hγ]
    funext t
    simp [H, SimpleClosedCurve.reparam]
  have h1 := LoopRepresents.of_homotopy hper (h0.symm ▸ hz)
  rcases hd with rfl | rfl
  · left
    have e : (fun t => H (1, t)) = δ.toFun := by funext t; simp [H]
    exact e ▸ h1
  · right
    have e : (fun t => H (1, -t)) = δ.toFun := by funext t; simp [H]
    exact e ▸ h1.reverse fun t => hper 1 t

namespace Body

/-- Only the points of a bounding curve matter. -/
theorem Bounds.of_range_eq (h : V.Bounds γ) (hr : γ.range = δ.range) : V.Bounds δ := by
  obtain ⟨g, hg, hgγ⟩ := bounds_iff.1 h
  exact (loopRepresents_of_range_subset hr.subset hgγ).elim (fun h => bounds_iff.2 ⟨g, hg, h⟩)
    fun h => bounds_iff.2 ⟨g⁻¹, V.inv_mem hg, h⟩

/-- A curve represents some loop. -/
theorem exists_loopRepresents (γ : SimpleClosedCurve (𝓡 2) F) :
    ∃ g : FundamentalGroup F F.point, LoopRepresents γ.toFun g := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine ⟨_, ⟨⟨fun t => γ t, γ.contMDiff_toFun.continuous.comp continuous_subtype_val⟩, by simp,
    by simpa using γ.periodic 0⟩, PathConnectedSpace.somePath F.point (γ 0), fun t => rfl, rfl⟩

/-- Diffeomorphisms carry curves that bound to curves that bound. -/
theorem bounds_comap_iff {V : Body F'} (hV : V.Normal) (g : Diffeo F F')
    {δ' : SimpleClosedCurve (𝓡 2) F'} (hr : g '' γ.range = δ'.range) :
    Body.Bounds (V.comap g.loops) γ ↔ V.Bounds δ' := by
  obtain ⟨z, hz⟩ := exists_loopRepresents γ
  have hn : (V.comap g.loops).Normal := hV.comap _
  have h1 : LoopRepresents (γ.mapDiffeomorph g.toDiffeomorph).toFun (g.loops z) :=
    hz.mapOfEq ⟨g, g.toDiffeomorph.continuous⟩ g.map_point
  have h2 : (γ.mapDiffeomorph g.toDiffeomorph).range = δ'.range :=
    (γ.range_mapDiffeomorph g.toDiffeomorph).trans hr
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact Bounds.of_range_eq (bounds_iff.2 ⟨_, h.mem hn hz, h1⟩) h2
  · exact bounds_iff.2 ⟨z, (h.of_range_eq h2.symm).mem hV h1, hz⟩

end Body

/-- The image of a loop that a closed curve represents, for a map that is continuous along it. -/
private theorem loopRepresents_map' {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {x : X} {c : ℝ → X} (u : Path x (c 0)) (l : Path (c 0) (c 0))
    (hl : ∀ t : unitInterval, l t = c t)
    (h : ContinuousOn f (range ((u.trans l).trans u.symm))) :
    LoopRepresents (f ∘ c)
      (FundamentalGroup.fromPath (.mk (((u.trans l).trans u.symm).map' h))) := by
  have hu : range u ⊆ range ((u.trans l).trans u.symm) := by
    rw [Path.trans_range, Path.trans_range]
    exact subset_union_left.trans subset_union_left
  have hl' : range l ⊆ range ((u.trans l).trans u.symm) := by
    rw [Path.trans_range, Path.trans_range]
    exact subset_union_right.trans subset_union_left
  refine ⟨l.map' (h.mono hl'), u.map' (h.mono hu), fun t => congrArg f (hl t),
    congrArg (fun p => FundamentalGroup.fromPath (.mk p)) ?_⟩
  refine Path.ext (funext fun t => ?_)
  show f (((u.trans l).trans u.symm) t) = _
  simp only [Path.trans_apply, Path.symm_apply]
  split_ifs <;> rfl

namespace Cut

variable {K : Cut F} {G : Type*} [Group G]

/-- A loop off the circle, after surgery. -/
def loop (K : Cut F) (p : Path F.point F.point) (hp : ∀ t, p t ∉ K.curve.range) :
    Path K.base.point K.base.point :=
  p.map' (K.cap.contMDiffOn_toFun.continuousOn.mono (range_subset_iff.2 hp))

/-- Two points off the circle are joined by a path off the circle. -/
theorem exists_path (K : Cut F) {x y : F} (hx : x ∉ K.curve.range) (hy : y ∉ K.curve.range) :
    ∃ p : Path x y, ∀ t, p t ∉ K.curve.range := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  exact ((K.curve.isCompact_range.isClosed.isOpen_compl.isConnected_iff_isPathConnected.1
    K.isConnected).joinedIn x hx y hy)

/-- A curve off the circle bounds after surgery if and only if it did before. -/
theorem Lifts.bounds_iff {ρ' : FundamentalGroup K.base K.base.point →* G}
    {ρ : FundamentalGroup F F.point →* G} (h : K.Lifts ρ' ρ) {γ' : SimpleClosedCurve (𝓡 2) K.base}
    (hd : Disjoint γ.range K.curve.range) (hr : K.cap.toFun '' γ.range = γ'.range) :
    Body.Bounds ρ'.ker γ' ↔ Body.Bounds ρ.ker γ := by
  have hoff : ∀ t, γ t ∉ K.curve.range := fun t => disjoint_left.1 hd ⟨t, rfl⟩
  obtain ⟨u, hu⟩ := K.exists_path K.notMem (hoff 0)
  let l : Path (γ 0) (γ 0) := ⟨⟨fun t => γ t, γ.contMDiff_toFun.continuous.comp
    continuous_subtype_val⟩, by simp, by simpa using γ.periodic 0⟩
  have hl : ∀ t, l t ∉ K.curve.range := fun t => hoff t
  obtain ⟨δ, hδ, hδr⟩ := K.cap.exists_curve_toFun γ (range_subset_iff.2 hoff)
  have hp : ∀ t, ((u.trans l).trans u.symm) t ∉ K.curve.range := fun t => by
    simp only [Path.trans_apply, Path.symm_apply]
    split_ifs
    exacts [hu _, hl _, hu _]
  have h1 : LoopRepresents γ.toFun
      (FundamentalGroup.fromPath (.mk ((u.trans l).trans u.symm))) := ⟨l, u, fun t => rfl, rfl⟩
  have h2 : LoopRepresents δ.toFun
      (FundamentalGroup.fromPath (.mk (K.loop ((u.trans l).trans u.symm) hp)) :
        FundamentalGroup K.base K.base.point) := by
    rw [show δ.toFun = K.cap.toFun ∘ γ.toFun from funext hδ]
    exact loopRepresents_map' u l (fun t => rfl) _
  have h3 := h.apply_eq _ (K.loop _ hp) hp fun t => rfl
  refine ⟨fun H => Body.bounds_iff.2 ⟨_, ?_, h1⟩, fun H => Body.Bounds.of_range_eq
    (Body.bounds_iff.2 ⟨_, ?_, h2⟩) (hδr.trans hr)⟩
  · exact h3.trans ((H.of_range_eq (hδr.trans hr).symm).mem inferInstance h2)
  · exact h3.symm.trans (H.mem inferInstance h1)

end Cut

end FurtherProofs.FloerNaturality

end
