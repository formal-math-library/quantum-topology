/-
Isotopic multicurves of a marked surface: the isotopies of the proofs are official ones.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.FlatMulticurve
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Families of multicurves

An isotopy of multicurves of the proofs is a smooth family of vertically framed curves.  Vertical
bands over them, of a width which changes smoothly in time, are an official isotopy.  The converse
is in `Canon.Lemmas.Links2.Proofs.MarkedSurface.FlatIsotopy`.

## Main results

* `Published2.Links.MarkedSurface.isIsotopic_of_family`
-/

noncomputable section

open Set Function Filter Canon Canon.Skein Skein Skein.MarkedBridge
open Published2.Links.StatedTangle
open scoped Manifold ContDiff Topology

namespace Published2.Links

section Width

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {α β : Tangle F} {r : ℝ}

/-- Vertical bands over one boundary edge do not meet at the same height. -/
theorem StatedTangle.add_lt_heights (hr : 0 < r)
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (fun i => uprightBand r (α.loop i))
      (fun j => uprightBand r (α.arc j))) {P Q : FramedPoint F} (hP : P ∈ α.support)
    (hQ : Q ∈ α.support) (hPb : (𝓡∂ 2).IsBoundaryPoint P.proj.1)
    (hQb : (𝓡∂ 2).IsBoundaryPoint Q.proj.1) (hPQ : P.proj ≠ Q.proj)
    (he : SameBoundaryEdge P.proj.1 Q.proj.1) : r + r < |P.height - Q.height| := by
  rw [← Tangle.range_pointAt] at hP hQ
  obtain ⟨p, rfl⟩ := hP
  obtain ⟨q, rfl⟩ := hQ
  by_contra hle
  rw [not_lt] at hle
  have hle' := abs_le.1 hle
  set z := ((α.pointAt p).height + (α.pointAt q).height) / 2 with hz
  have hx := (mem_bandSystemSet_uprightBand (α := α) hr (x := ((α.pointAt p).proj.1, z))).2
    ⟨p, rfl, abs_le.2 ⟨by dsimp only; linarith, by dsimp only; linarith⟩⟩
  have hy := (mem_bandSystemSet_uprightBand (α := α) hr (x := ((α.pointAt q).proj.1, z))).2
    ⟨q, rfl, abs_le.2 ⟨by dsimp only; linarith, by dsimp only; linarith⟩⟩
  have e := h.2.2.2 _ hx _ hy ?_ ?_ (connectedComponentIn_eq he) rfl
  · exact hPQ (proj_eq_of_abs_height_le hr h (Prod.ext_iff.1 e).1 hle)
  all_goals rw [ModelWithCorners.boundary_of_boundaryless_right]
  exacts [⟨hPb, mem_univ _⟩, ⟨hQb, mem_univ _⟩]

/-- The points of vertical bands depend only on the points of the curves. -/
theorem StatedTangle.bandSystemSet_uprightBand_congr (hr : 0 < r) (h : α.support = β.support) :
    bandSystemSet (fun i => uprightBand r (α.loop i)) (fun j => uprightBand r (α.arc j)) =
      bandSystemSet (fun i => uprightBand r (β.loop i)) fun j => uprightBand r (β.arc j) := by
  ext x
  rw [mem_bandSystemSet_uprightBand hr, mem_bandSystemSet_uprightBand hr,
    ← exists_range_iff (p := fun P : FramedPoint F => P.proj.1 = x.1 ∧ |x.2 - P.height| ≤ r),
    ← exists_range_iff (p := fun P : FramedPoint F => P.proj.1 = x.1 ∧ |x.2 - P.height| ≤ r),
    Tangle.range_pointAt, Tangle.range_pointAt, h]

end Width

namespace MarkedSurface

variable {S : Canon.MarkedSurface}

/-- **Isotopies of the proofs are official isotopies.**  If two multicurves of the proofs are
isotopic, then the official multicurves which represent vertical bands over them are isotopic. -/
theorem isIsotopic_of_family {C C' : S.FlatMulticurve}
    {Y Y' : Published2.FlatMulticurve (puncturedOrientation S)}
    {L L' : StatedSurfaceTangle (𝓡∂ 2) S.punctured} (hL : Y.Represents L) (hL' : Y'.Represents L')
    (h : IsVerticalBandsOf C.link L) (h' : IsVerticalBandsOf C'.link L') (hi : C.IsIsotopic C') :
    Y.IsIsotopic Y' := by
  obtain ⟨Φ, Ψ, hb, hΦ, hΨ, hf, hΦ0, hΨ0, hsupp⟩ := hi
  obtain ⟨r₀, hr₀, hp₀, hY⟩ := h
  obtain ⟨r₁, hr₁, hp₁, hY'⟩ := h'
  let α (u : ℝ) : Canon.Skein.StatedTangle S.punctured := ⟨⟨_, _, _, _, hb u⟩, fun _ => 1⟩
  -- the ends stay on their edges
  have hc (q : Fin C.link.numArcs × Bool) : Continuous fun u => Ψ q.1 (u, endTime q.2) :=
    (hΨ q.1).continuousOn.comp_continuous (by fun_prop) fun u => ⟨mem_univ _, endTime_mem q.2⟩
  have hedge (q : Fin C.link.numArcs × Bool) (u v : ℝ) :
      SameBoundaryEdge (Ψ q.1 (u, endTime q.2)).proj.1 (Ψ q.1 (v, endTime q.2)).proj.1 :=
    (isPreconnected_range (contMDiff_shadow.continuous.comp (hc q))).subset_connectedComponentIn
      (mem_range_self u) (range_subset_iff.2 fun u => (hb u).end_boundary q.1 q.2)
      (mem_range_self v)
  have hmark (u : ℝ) (q : (α u).End) : HasMarkedCircle ((α u).endPoint q).proj.1 := by
    have h0 : Ψ q.1 (0, endTime q.2) = C.link.endPoint q := hΨ0 q.1 _ (endTime_mem q.2)
    exact HasMarkedCircle.of_sameBoundaryEdge (C.isLink.2 q)
      ((congrArg (fun P : FramedPoint S.punctured => P.proj.1) h0) ▸ hedge q 0 u)
  -- the widths which are narrow enough
  let t (u : ℝ) : Set ℝ := {r | 0 < r ∧ ∀ p q : Fin C.link.numArcs × Bool, p ≠ q →
    SameBoundaryEdge (Ψ p.1 (u, endTime p.2)).proj.1 (Ψ q.1 (u, endTime q.2)).proj.1 →
      r + r < |(Ψ p.1 (u, endTime p.2)).height - (Ψ q.1 (u, endTime q.2)).height|}
  have ht {u r : ℝ} (hr : r ∈ t u) : ∀ᶠ v in 𝓝 u, r ∈ t v := by
    refine (Eventually.of_forall fun _ => hr.1).and (eventually_all.2 fun p => eventually_all.2
      fun q => ?_)
    by_cases h : p ≠ q ∧
        SameBoundaryEdge (Ψ p.1 (u, endTime p.2)).proj.1 (Ψ q.1 (u, endTime q.2)).proj.1
    · have hh (q : Fin C.link.numArcs × Bool) : Continuous fun v =>
          (Ψ q.1 (v, endTime q.2)).height := contMDiff_height.continuous.comp (hc q)
      exact (((hh p).sub (hh q)).abs.continuousAt.eventually_const_lt
        (hr.2 p q h.1 h.2)).mono fun v hv _ _ => hv
    · refine Eventually.of_forall fun v hpq he => (h ⟨hpq, ?_⟩).elim
      exact ((connectedComponentIn_eq (hedge p u v)).trans ((connectedComponentIn_eq he).trans
        (connectedComponentIn_eq (hedge q u v)).symm)).ge
          (mem_connectedComponentIn ((hb u).end_boundary q.1 q.2))
  have hmem {β : Tangle S.punctured} {u r : ℝ} (hr : 0 < r)
      (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S.punctured)
        (fun i => uprightBand r (β.loop i)) fun j => uprightBand r (β.arc j))
      (hβ : (α u).support = β.support) : r ∈ t u :=
    ⟨hr, fun p q hpq he => add_lt_heights hr h (hβ.le ((α u).endPoint_mem_support p))
      (hβ.le ((α u).endPoint_mem_support q)) ((hb u).end_boundary p.1 p.2)
      ((hb u).end_boundary q.1 q.2)
      (fun e => (hb u).heights_ne p q hpq he (congrArg Prod.snd e)) he⟩
  have hsupp0 : (α 0).support = C.link.support := by
    exact congrArg₂ (· ∪ ·) (iUnion_congr fun i => congrArg range (funext (hΦ0 i)))
      (iUnion_congr fun i => image_congr (hΨ0 i))
  have h0 : r₀ ∈ t 0 := hmem hr₀ hp₀ hsupp0
  have h1 : r₁ ∈ t 1 := hmem hr₁ hp₁ hsupp
  obtain ⟨r, hr⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ, ℝ) (n := ⊤)
    (t := fun u => {r | r ∈ t u ∧ (u = 0 → r = r₀) ∧ (u = 1 → r = r₁)})
    (fun u => OrdConnected.convex ⟨fun x hx y hy z hz => ⟨⟨hx.1.1.trans_le hz.1, fun p q hpq he =>
      (add_le_add hz.2 hz.2).trans_lt (hy.1.2 p q hpq he)⟩, fun hu =>
        le_antisymm (hz.2.trans (hy.2.1 hu).le) ((hx.2.1 hu).ge.trans hz.1), fun hu =>
        le_antisymm (hz.2.trans (hy.2.2 hu).le) ((hx.2.2 hu).ge.trans hz.1)⟩⟩) fun u => by
    rcases eq_or_ne u 0 with rfl | hu0
    · exact ⟨r₀, ((ht h0).and (eventually_ne_nhds zero_ne_one)).mono fun v hv =>
        ⟨hv.1, fun _ => rfl, fun h => (hv.2 h).elim⟩⟩
    rcases eq_or_ne u 1 with rfl | hu1
    · exact ⟨r₁, ((ht h1).and (eventually_ne_nhds one_ne_zero)).mono fun v hv =>
        ⟨hv.1, fun h => (hv.2 h).elim, fun _ => rfl⟩⟩
    obtain ⟨ρ, hρ, hρ'⟩ := exists_pos_lt_heights (α u).toTangle
    exact ⟨ρ, ((ht ⟨hρ, hρ'⟩).and ((eventually_ne_nhds hu0).and (eventually_ne_nhds hu1))).mono
      fun v hv => ⟨hv.1, fun h => (hv.2.1 h).elim, fun h => (hv.2.2 h).elim⟩⟩
  have hp (u : ℝ) : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S.punctured)
      (fun i => uprightBand (r u) ((α u).loop i)) fun j => uprightBand (r u) ((α u).arc j) :=
    isTangleParam_uprightBand (hf u).1 (hr u).1.1 (hr u).1.2
  let T (u : ℝ) : StatedSurfaceTangle (𝓡∂ 2) S.punctured :=
    ⟨(bandSystemSet (fun i => uprightBand (r u) ((α u).loop i))
      fun j => uprightBand (r u) ((α u).arc j),
      bandEnds (fun j => uprightBand (r u) ((α u).arc j)) fun _ _ => 1),
      _, _, _, _, fun _ _ => 1, hp u, rfl, rfl⟩
  have hT (u : ℝ) : IsVerticalBandsOf (α u) (T u) := ⟨r u, (hr u).1.1, hp u, rfl⟩
  have hZ (u : ℝ) : Export.IsMarkedSurfaceLink (T u) ∧ IsFlat (puncturedOrientation S) (T u) :=
    ⟨(isLink_iff_isMarkedSurfaceLink ((hT u).isBandsOf ⟨(hf u).1.1, (hf u).1.2.1⟩)).1
      ⟨fun _ => rfl, hmark u⟩, ((isFlat_iff_of_isVerticalBandsOf (hT u) (hmark u)).1 (hf u)).2⟩
  let Z (u : ℝ) : Published2.FlatMulticurve (puncturedOrientation S) :=
    ⟨_, T u, (hZ u).1, (hZ u).2, rfl⟩
  have hrs : ContDiff ℝ ∞ r := r.contMDiff.contDiff
  refine ⟨_, _, fun u i => uprightBand (r u) ((α u).loop i),
    fun u j => uprightBand (r u) ((α u).arc j), Z, T, ⟨fun i => ?_, fun j => ?_⟩,
    fun u _ => ⟨hp u, rfl, (hZ u).1, (hZ u).2, rfl⟩,
    FlatMulticurve.ext ((congrArg (Prod.fst '' ·) ?_).trans hL.2.2),
    FlatMulticurve.ext ((congrArg (Prod.fst '' ·) ?_).trans hL'.2.2)⟩
  · exact contMDiff_verticalBand_family (contMDiff_shadow.comp (hΦ i))
      (contMDiff_height.comp (hΦ i)).contDiff hrs
  · have hmaps : MapsTo (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) (univ ×ˢ bandRect)
        (univ ×ˢ Icc (0 : ℝ) 1) := fun p hp => ⟨mem_univ _, hp.2.1⟩
    have hΨ' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel.tangent ∞
        (fun p : ℝ × ℝ × ℝ => Ψ j (p.1, p.2.1)) (univ ×ˢ bandRect) :=
      (hΨ j).comp (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        (p.1, p.2.1)).contMDiff.contMDiffOn hmaps
    exact (contMDiff_shadow.comp_contMDiffOn hΨ').prodMk
      ((contMDiff_height.comp_contMDiffOn hΨ').contDiffOn.add ((hrs.comp contDiff_fst).mul
        contDiff_snd.snd).contDiffOn).contMDiffOn
  · have e : r 0 = r₀ := (hr 0).2.1 rfl
    rw [hY]
    change bandSystemSet _ _ = _
    rw [e]
    exact bandSystemSet_uprightBand_congr hr₀ hsupp0
  · have e : r 1 = r₁ := (hr 1).2.2 rfl
    rw [hY']
    change bandSystemSet _ _ = _
    rw [e]
    exact bandSystemSet_uprightBand_congr hr₁ hsupp

end MarkedSurface

end Published2.Links
