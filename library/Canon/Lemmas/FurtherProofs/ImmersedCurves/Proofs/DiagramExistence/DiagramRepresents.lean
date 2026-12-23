/-
A middle flow with its two bodies gives a diagram of the bordered manifold.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.BetaCircles
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.CoreRims
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.DiagramExistence.BetaBody

/-!
# The diagram of a middle flow

The middle level with the chart at the landed centre, the circles from the saddles below, the
landed cores and the circles from the saddles above in general position form a bordered diagram.
Lifted to the top of the finger it represents the manifold, the part below being the handlebody
of the α-curves and the part above that of the β-circles.

These are lemmas of `Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.DiagramRepresents`, over
fewer files.

## Main results

* `BorderedFloer.IsMiddleFlow.exists_represents_of_lowerBody`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter Metric
open FurtherProofs.ImmersedCurves BorderedFloer

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace BorderedFloer

open _root_.Canon

variable {M N : BordismB.ClosedOrientedManifold 2} {W : BordismB M N} [IsEmpty N.carrier]
  {f : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q} {δ low high c : ℝ}
  {top : W.carrier} {Θ : ℝ → W.carrier → W.carrier} {k m n : ℕ} {Z : PointedMatchedCircle k}
  {ψ : Z.Surface ≃ₜ M.carrier} {e : Fin n → Sutured.SlabPoint → W.carrier}
  {b : Fin n → Circle → W.carrier} {a : Fin m → Circle → W.carrier}

namespace IsMiddleFlow

variable (F : IsMiddleFlow W f v δ low high top c v' Θ) (hs : IsUpperSlabs W f high c Θ e b)

include F hs

/-- The middle level is the frontier of the model of the body above it. -/
theorem nonempty_homeomorph_frontier :
    Nonempty (middleLevel W f c ≃ₜ frontier (Manifold3.handlebody n)) := by
  have := F.compactSpace_middleLevel
  obtain ⟨Φ, hΦ⟩ := F.exists_homeomorph_upperLevel hs
  let g : middleLevel W f c → frontier (Manifold3.handlebody n) := fun z =>
    ⟨Φ ⟨z.1, ge_of_eq z.2.2⟩, (hΦ ⟨z.1, ge_of_eq z.2.2⟩).1 z.2.2⟩
  have hg : Continuous g := (continuous_subtype_val.comp (Φ.continuous.comp
    (continuous_subtype_val.subtype_mk fun z : middleLevel W f c =>
      (show c ≤ f z.1 from ge_of_eq z.2.2)))).subtype_mk _
  refine ⟨hg.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨fun z z' he => ?_, fun y => ?_⟩)⟩
  · have h1 : Φ ⟨z.1, ge_of_eq z.2.2⟩ = Φ ⟨z'.1, ge_of_eq z'.2.2⟩ :=
      Subtype.ext (congrArg Subtype.val he :)
    exact Subtype.ext (congrArg Subtype.val (Φ.injective h1) :)
  · have hy : (y : ℂ × ℝ) ∈ Manifold3.handlebody n :=
      (Manifold3.isClosed_handlebody n).frontier_subset y.2
    set x := Φ.symm ⟨y, hy⟩
    have hx : f x = c := (hΦ x).2 (by rw [Φ.apply_symm_apply]; exact y.2)
    refine ⟨⟨x, F.middle_mem_interior hx, hx⟩, Subtype.ext ?_⟩
    exact (congrArg Subtype.val (Φ.apply_symm_apply ⟨y, hy⟩) :)

/-- **The diagram of a middle flow**: over a landed parametrisation, with the body below as a
handlebody in which the lower circles and the rims of the cores bound discs, some diagram with as
many α-circles as lower circles represents the manifold. -/
theorem exists_represents_of_lowerBody (h : IsLanded W f v δ low high c Θ ψ)
    (hφ : IsBorderedManifold Z W.orientation fun x => column W f δ c Θ 0 (ψ x))
    (hn : n = k + m)
    (ha : ∀ i, ContMDiff (𝓡 1) (𝓡∂ 3) ∞ (a i) ∧ Injective (a i) ∧
      ∀ s, Injective (mfderiv (𝓡 1) (𝓡∂ 3) (a i) s))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hau : (⋃ i, range (a i)) = {q | f q = c ∧ ∃ p, Canon.IsCriticalPoint (𝓡∂ 3) f p ∧
      f p = low ∧ Tendsto (fun t => Θ t q) atBot (𝓝 p)})
    (hbody : ∃ Φ : lowerPart W f δ c Θ ψ ≃ₜ Manifold3.handlebody (m + 2 * k),
      ∀ x : lowerPart W f δ c Θ ψ, (x : W.carrier) ∈ fingerSurface W f δ c Θ ψ ∪
          column W f δ c Θ 0 '' (fingerSet ψ (ball 0 (1 / 2)))ᶜ ↔
        (Φ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody (m + 2 * k)))
    (hdisc : ∀ i, ∃ D : closedBall (0 : ℂ) 1 → W.carrier, Topology.IsEmbedding D ∧
      range D ⊆ lowerPart W f δ c Θ ψ ∧
      (∀ z, D z ∈ fingerSurface W f δ c Θ ψ ∪
        column W f δ c Θ 0 '' (fingerSet ψ (ball 0 (1 / 2)))ᶜ ↔ ‖(z : ℂ)‖ = 1) ∧
      D '' {z | ‖(z : ℂ)‖ = 1} = range (a i))
    (hcore : ∀ i : Fin (2 * k), ∃ D : closedBall (0 : ℂ) 1 → W.carrier, Topology.IsEmbedding D ∧
      range D ⊆ lowerPart W f δ c Θ ψ ∧
      (∀ z, D z ∈ fingerSurface W f δ c Θ ψ ∪
        column W f δ c Θ 0 '' (fingerSet ψ (ball 0 (1 / 2)))ᶜ ↔ ‖(z : ℂ)‖ = 1) ∧
      D '' {z | ‖(z : ℂ)‖ = 1} =
        (fun x => column W f δ c Θ (fingerTop c ψ x) x) ''
            (ψ '' PointedMatchedCircle.Surface.handleCore Z i) ∪
          column W f δ c Θ 0 '' (ψ '' PointedMatchedCircle.Surface.handleCore Z i)) :
    ∃ H : AnalyticBorderedDiagram Z, H.alphaCount = m ∧
      H.Represents W.orientation fun x => column W f δ c Θ 0 (ψ x) := by
  subst hn
  obtain ⟨_, _, E, S⟩ := h.exists_isMiddleSurface F
  have := F.compactSpace_middleLevel
  have hL : middleLevel W f c = {q | f q = c} :=
    Set.ext fun q => ⟨And.right, fun hq => ⟨F.middle_mem_interior hq, hq⟩⟩
  have : ConnectedSpace (middleLevel W f c) :=
    isConnected_iff_connectedSpace.1 (hL ▸ hs.isConnected_middle)
  choose A hAv hA using fun i => S.exists_lift_circle (ha i).1 (ha i).2.1 (ha i).2.2 fun s =>
    have hq : f (a i s) = c := (hau.subset (mem_iUnion.2 ⟨i, mem_range_self s⟩)).1
    ⟨F.middle_mem_interior hq, hq⟩
  have hAlow : ∀ z, z ∈ (⋃ i, range (A i)) ↔ ∃ q, Canon.IsCriticalPoint (𝓡∂ 3) f q ∧
      f q = low ∧ Tendsto (fun t => Θ t (z : W.carrier)) atBot (𝓝 q) := fun z => by
    constructor
    · intro hz
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
      rw [hAv i s]
      exact (hau.subset (mem_iUnion.2 ⟨i, mem_range_self s⟩)).2
    · intro hz
      obtain ⟨i, s, hs'⟩ := mem_iUnion.1
        (hau.superset (show (z : W.carrier) ∈ {q | f q = c ∧ _} from ⟨z.2.2, hz⟩))
      exact mem_iUnion.2 ⟨i, s, Subtype.ext ((hAv i s).trans hs')⟩
  have hAdis : Pairwise fun i j => Disjoint (range (A i)) (range (A j)) := fun i j hij =>
    disjoint_left.2 fun z ⟨s, hs'⟩ ⟨t, ht⟩ => disjoint_left.1 (had hij) (mem_range_self s)
      ⟨t, by rw [← hAv i s, ← hAv j t, hs', ht]⟩
  obtain ⟨B, G, hB, hBdis, htrA, htrR, hBconn, hG, hG0, hGfix, hBrange⟩ :=
    S.exists_betaCircles F h hs A fun i => (hA i).contMDiff
  choose rep hrep using Z.exists_matching_eq
  set R : Fin (2 * k) → Circle → middleLevel W f c := fun i => h.arcCurve F (rep i)
  have hRunion : (⋃ i, range (R i)) = ⋃ p, range (h.arcCurve F p) :=
    Subset.antisymm (iUnion_subset fun i => subset_iUnion (fun p => range (h.arcCurve F p)) (rep i))
      (iUnion_subset fun p => (h.range_arcCurve_congr F (hrep (Z.matching p)).symm).subset.trans
        (subset_iUnion (fun i => range (R i)) (Z.matching p)))
  have h0 : (0 : ℂ) ∈ E.target := S.target ▸ mem_ball_self one_pos
  let H : AnalyticBorderedDiagram Z :=
    { Surface := middleLevel W f c
      alphaCount := m
      genus_spec := F.nonempty_homeomorph_frontier hs
      puncture := E.symm 0
      endChart := E
      endChart_spec := ⟨E.map_target h0, E.right_inv h0, S.target, S.mdifferentiableOn,
        S.mdifferentiableOn_symm⟩
      angle := fun q => -PointedMatchedCircle.midAngle q
      angle_spec := ⟨fun p q hpq => neg_lt_neg (PointedMatchedCircle.strictMono_midAngle hpq),
        fun q => ⟨neg_lt_neg (PointedMatchedCircle.midAngle_mem q).2,
          neg_lt_zero.2 (PointedMatchedCircle.midAngle_mem q).1⟩⟩
      beta := B
      alpha := A
      arc := R
      circle_spec := ⟨hB, fun i => ⟨hA i, disjoint_left.2 fun z hz hzE => by
          obtain ⟨q, -, hq, hlim⟩ := (hAlow z).1 (mem_iUnion.2 ⟨i, hz⟩)
          exact S.not_tendsto_of_mem_source F h hzE hq hlim⟩, hBdis, hAdis⟩
      arc_spec := ⟨fun i => ⟨((S.contMDiff_arcCurve F h (rep i)).continuous.isClosedEmbedding
          (h.injective_arcCurve F (rep i))).isEmbedding, S.arcCurve_one F h (rep i),
          fun s hs1 => ⟨S.contMDiff_arcCurve F h (rep i) s,
            S.velocity_arcCurve_ne_zero F h (rep i) hs1⟩,
          fun i' => disjoint_left.2 fun z hz hz' => by
            obtain ⟨u, rfl⟩ := hz
            obtain ⟨q, -, hq, hlim⟩ := (hAlow _).1 (mem_iUnion.2 ⟨i', hz'⟩)
            exact h.not_tendsto_arcCurve F (rep i) u hq hlim⟩,
        fun i i' hii => S.range_arcCurve_inter F h (by rwa [hrep, hrep])⟩
      arc_rays := fun i z hz => by
        have h1 := S.symm_mem_range_arcCurve_iff F h (rep i) hz
        rwa [hrep] at h1
      transverse := ⟨htrA, fun i => htrR (rep i)⟩
      connected := ⟨by rw [hRunion]; exact S.isConnected_compl_lower F h hAlow, hBconn⟩ }
  have hbd : range (fun x => column W f δ c Θ 0 (ψ x)) = (𝓡∂ 3).boundary W.carrier :=
    hφ.isEmbedding_boundary.2
  refine ⟨H, rfl, hφ, fun z : middleLevel W f c => capMap W f δ c Θ ψ z, lowerPart W f δ c Θ ψ,
    upperPart W f δ c Θ ψ, fun t => -(2 * Real.pi * t), ?_⟩
  intro S' disc outside
  have hS' : S' = fingerSurface W f δ c Θ ψ := S.image_capMap F h
  have hdisc' : disc = column W f δ c Θ 0 '' fingerSet ψ (closedBall 0 (1 / 2)) := image_markedDisc
  have houtside : outside = column W f δ c Θ 0 '' (fingerSet ψ (ball 0 (1 / 2)))ᶜ :=
    image_markedComplement
  rw [hS', hdisc', houtside]
  refine ⟨fun z hz => ⟨(F.height.isInteriorPoint_iff _).2 (S.f_capMap_pos F h hz),
      (S.contMDiffAt_capMap F h hz).1, S.injective_mfderiv_capMap F h hz⟩,
    S.isEmbedding_capMap F h, ?_, S.continuousOn_capMap_polar F h,
    (union_comm _ _).trans F.upperPart_union_lowerPart,
    (inter_comm _ _).trans (F.upperPart_inter_lowerPart h),
    ⟨by rw [hbd]; exact F.lowerPart_inter_boundary h,
      by rw [hbd]; exact F.upperPart_inter_boundary h⟩,
    F.exists_homeomorph_upperPart hs h, ?_, fun j => ?_, fun i => ?_, fun i => ?_, fun z hz => ?_⟩
  · refine ⟨(continuous_const.mul continuous_id).neg.continuousOn, fun s _ t _ hst => ?_, by simp,
      by simp, fun q => ?_⟩
    · exact neg_lt_neg (mul_lt_mul_of_pos_left hst Real.two_pi_pos)
    · show -(2 * Real.pi * (((q : ℝ) + 1 / 2) / ((4 * k : ℕ) : ℝ))) =
        -PointedMatchedCircle.midAngle q
      rw [PointedMatchedCircle.midAngle, ← mul_div_assoc]
      push_cast
      rfl
  · show ∃ Φ : lowerPart W f δ c Θ ψ ≃ₜ Manifold3.handlebody (k + m + k),
      ∀ x : lowerPart W f δ c Θ ψ, (x : W.carrier) ∈ fingerSurface W f δ c Θ ψ ∪
          column W f δ c Θ 0 '' (fingerSet ψ (ball 0 (1 / 2)))ᶜ ↔
        (Φ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody (k + m + k))
    rw [show k + m + k = m + 2 * k by omega]
    exact hbody
  · obtain ⟨D, hD, hDs, hDb, hDr⟩ := F.exists_upperDiscs hs h G hG hG0 hGfix j
    refine ⟨D, hD, hDs, hDb, hDr.trans ?_⟩
    rw [← hBrange j]
    refine image_congr fun z hz => (IsLanded.capMap_eq_self fun hm => ?_).symm
    exact disjoint_left.1 (hB j).2 hz
      (S.mem_source_iff.2 (image_mono (closedBall_subset_ball (by norm_num)) hm))
  · obtain ⟨D, hD, hDs, hDb, hDr⟩ := hdisc i
    refine ⟨D, hD, hDs, hDb, hDr.trans ?_⟩
    have hrange : range (a i) = Subtype.val '' range (A i) := by
      rw [← range_comp]
      exact congrArg range (funext fun s => (hAv i s).symm)
    rw [hrange]
    refine image_congr fun z hz => (IsLanded.capMap_eq_self fun hm => ?_).symm
    obtain ⟨q, -, hq, hlim⟩ := (hAlow z).1 (mem_iUnion.2 ⟨i, hz⟩)
    exact S.not_tendsto_of_mem_source F h
      (S.mem_source_iff.2 (image_mono (closedBall_subset_ball (by norm_num)) hm)) hq hlim
  · obtain ⟨D, hD, hDs, hDb, hDr⟩ := hcore i
    refine ⟨D, hD, hDs, hDb, hDr.trans ?_⟩
    have hrim := S.capMap_rim F h (rep i)
    rw [hrep] at hrim
    exact hrim.symm
  · obtain ⟨γ, hγ0, hγev, hγd, B', hB', hBo⟩ := S.exists_coorientation F h hz
    exact ⟨γ, B', hγ0, hγev, hγd, hB' _, hB' _, hB' _, hBo⟩

end IsMiddleFlow

end BorderedFloer

end FurtherProofs.ImmersedCurves
