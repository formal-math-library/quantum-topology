import Canon.Lemmas.FloerAnalysis.BP.CrossingSigns
import Canon.Lemmas.FloerAnalysis.BP.DiscTheorem
import Canon.Lemmas.FloerAnalysis.Stab.CrossingCharts
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.BP.FingerMeasures
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.INV.NiceStabilisation
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Order.CompletePartialOrder

/-!
# Polygons read in a disc

An open piece of a disc whose closure is a closed disc with the rest on the circles is a region.
It is a polygon with a corner at each crossing in its closure, if near each of them it is the
quarter of two positive signs of functions that describe the circles.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.BP.frequently_signs`: all four pairs of signs near a
  transverse common zero.
* `FurtherProofs.DInvariant.FloerAnalysis.BP.connectedComponentIn_plane`: the piece is a region.
* `FurtherProofs.DInvariant.FloerAnalysis.BP.isPolygonRegion_plane`: the piece is a polygon. -/

open Set Function Metric Topology Filter Manifold3 HeegaardFloer

open scoped Manifold

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.BP

open _root_.FloerAnalysis _root_.FloerAnalysis.BP

/-- Two functions with independent linear terms along the lines through a point take all four
pairs of signs near it. -/
theorem frequently_signs {sa sb : ℂ → ℝ} {v : ℂ} {La Qa Lb Qb : ℂ → ℝ}
    (ha : ∀ d (t : ℝ), sa (v + t • d) = t * La d + t ^ 2 * Qa d)
    (hb : ∀ d (t : ℝ), sb (v + t • d) = t * Lb d + t ^ 2 * Qb d)
    (hind : ∀ x y : ℝ, ∃ d, La d = x ∧ Lb d = y) (j : ZMod 4) :
    ∃ᶠ u in 𝓝 v, 0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * sb u ∧
      0 < (-1 : ℝ) ^ (j.val / 2) * sa u := by
  set σ : ℝ := (-1) ^ (j.val / 2)
  set τ : ℝ := (-1) ^ ((j.val + 1) / 2)
  obtain ⟨d, hσ, hτ⟩ := hind σ τ
  have hσ2 : σ * σ = 1 := by rw [← mul_pow]; norm_num
  have hτ2 : τ * τ = 1 := by rw [← mul_pow]; norm_num
  have hev : ∀ {s : ℂ → ℝ} {L Q : ℂ → ℝ} {ε : ℝ},
      (∀ (t : ℝ), s (v + t • d) = t * L d + t ^ 2 * Q d) → ε * L d = 1 →
      ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < ε * s (v + t • d) := by
    intro s L Q ε hs hε
    have hlim : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < 1 + t * (ε * Q d) :=
      ((by fun_prop : Continuous fun t : ℝ => 1 + t * (ε * Q d)).tendsto' 0 1 (by simp))
        |>.mono_left nhdsWithin_le_nhds |>.eventually (eventually_gt_nhds zero_lt_one)
    filter_upwards [hlim, self_mem_nhdsWithin] with t ht ht0
    rw [hs, show ε * (t * L d + t ^ 2 * Q d) = t * (1 + t * (ε * Q d)) by
      linear_combination t * hε]
    exact mul_pos ht0 ht
  have hlim : Tendsto (fun t : ℝ => v + t • d) (𝓝[>] 0) (𝓝 v) :=
    ((by fun_prop : Continuous fun t : ℝ => v + t • d).tendsto' 0 v (by simp)).mono_left
      nhdsWithin_le_nhds
  exact hlim.frequently (((hev (hb d) (by rw [hτ, hτ2])).and
    (hev (ha d) (by rw [hσ, hσ2]))).frequently)

variable {D : PointedDiagram} {φ : ℂ → D.Surface} {O : Set ℂ} (hφ : IsDisc φ O) {E : ℂ → ℂ}
  {S : Set ℂ} (hEc : ContinuousOn E (closedBall 0 1)) (hop : E '' ball 0 1 = S) (hS : IsOpen S)
  (hKO : E '' closedBall 0 1 ⊆ O)
  (hoff : ∀ z ∈ S, φ z ∉ circleSet D.lower ∪ circleSet D.upper)
  (hbd : ∀ z ∈ E '' closedBall 0 1, z ∉ S → φ z ∈ circleSet D.lower ∪ circleSet D.upper)

include hφ hEc hop hS hKO hoff hbd in
/-- An open piece of a disc bounded by circles is a region. -/
theorem connectedComponentIn_plane {z : ℂ} (hz : z ∈ S) :
    connectedComponentIn (univ \ (circleSet D.lower ∪ circleSet D.upper)) (φ z) = φ '' S := by
  set U := univ \ (circleSet D.lower ∪ circleSet D.upper)
  set K := E '' closedBall (0 : ℂ) 1
  have hSK : S ⊆ K := hop ▸ image_mono ball_subset_closedBall
  have hc : ContinuousOn φ K := hφ.contMDiffOn.continuousOn.mono hKO
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn hEc
  have hconn : IsPreconnected S :=
    hop ▸ (convex_ball (0 : ℂ) 1).isPreconnected.image E (hEc.mono ball_subset_closedBall)
  have hsub : φ '' S ⊆ U := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨mem_univ _, hoff v hv⟩
  refine subset_antisymm ?_ ((hconn.image φ (hc.mono hSK)).subset_connectedComponentIn
    (mem_image_of_mem φ hz) hsub)
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (hφ.isOpen_image hS (hSK.trans hKO)) (hK.image_of_continuousOn hc).isClosed.isOpen_compl
    (disjoint_left.2 fun x hx hx' => hx' (image_mono hSK hx)) (fun x hx => ?_)
    ⟨φ z, mem_connectedComponentIn (hsub (mem_image_of_mem φ hz)), mem_image_of_mem φ hz⟩
  by_cases hxK : x ∈ φ '' K
  · obtain ⟨v, hv, rfl⟩ := hxK
    exact Or.inl (mem_image_of_mem φ (by_contra fun hn =>
      (connectedComponentIn_subset _ _ hx).2 (hbd v hv hn)))
  · exact Or.inr hxK

include hφ hEc hop hS hKO hoff hbd in
/-- **A polygon read in a disc.**  If the crossings in the closed piece are the points of `P` and
near each of them the piece is where two functions are positive, the piece is a polygon with
`P.ncard` corners. -/
theorem isPolygonRegion_plane (hEi : InjOn E (closedBall 0 1)) {P : Set ℂ} (hPf : P.Finite)
    (hPK : P ⊆ E '' closedBall 0 1)
    (hP : ∀ z ∈ E '' closedBall 0 1,
      φ z ∈ circleSet D.lower ∩ circleSet D.upper ↔ z ∈ P)
    (hcorner : ∀ v ∈ P, ∃ (N : Set ℂ) (sa sb : ℂ → ℝ), IsOpen N ∧ v ∈ N ∧ N ⊆ O ∧
      ContinuousOn sa N ∧ ContinuousOn sb N ∧
      (∀ u ∈ N, (φ u ∈ circleSet D.lower ↔ sa u = 0) ∧ (φ u ∈ circleSet D.upper ↔ sb u = 0)) ∧
      (∀ j : ZMod 4, ∃ᶠ u in 𝓝 v, 0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * sb u ∧
        0 < (-1 : ℝ) ^ (j.val / 2) * sa u) ∧
      ∀ u ∈ N, u ∈ S ↔ 0 < sb u ∧ 0 < sa u) :
    IsPolygonRegion univ (circleSet D.lower) (circleSet D.upper) P.ncard (φ '' S) := by
  classical
  set K := E '' closedBall (0 : ℂ) 1
  have hSK : S ⊆ K := hop ▸ image_mono ball_subset_closedBall
  have hinj := hφ.injOn
  -- the charts at the corners
  have hchart : ∀ v ∈ P, ∃ c, IsCrossingChart univ (circleSet D.lower) (circleSet D.upper) (φ v) c ∧
      ∀ j, cornerSet c j ⊆ φ '' S ↔ j = 0 := by
    intro v hv
    obtain ⟨N, sa, sb, hN, hvN, hNO, hca, hcb, hzero, hnear, hSN⟩ := hcorner v hv
    set g := invFunOn φ N
    have hg : ∀ u ∈ N, g (φ u) = u := fun u hu => (hinj.mono hNO).leftInvOn_invFunOn hu
    have hgc : ContinuousOn g (φ '' N) := by
      rw [continuousOn_open_iff (hφ.isOpen_image hN hNO)]
      intro T hT
      have : φ '' N ∩ g ⁻¹' T = φ '' (N ∩ T) := by
        ext x
        constructor
        · rintro ⟨⟨u, hu, rfl⟩, hx⟩
          exact ⟨u, ⟨hu, by simpa [hg u hu] using hx⟩, rfl⟩
        · rintro ⟨u, ⟨hu, huT⟩, rfl⟩
          exact ⟨mem_image_of_mem φ hu, by simpa [hg u hu] using huT⟩
      rw [this]
      exact hφ.isOpen_image (hN.inter hT) (inter_subset_left.trans hNO)
    have hmaps : MapsTo g (φ '' N) N := by
      rintro _ ⟨u, hu, rfl⟩
      rwa [hg u hu]
    obtain ⟨c, hc, hsub⟩ := exists_chart_of_signs D
      ((hP v (hPK hv)).2 hv) ((hφ.isOpen_image hN hNO).mem_nhds (mem_image_of_mem φ hvN))
      (sa := sa ∘ g) (sb := sb ∘ g) (hca.comp hgc hmaps) (hcb.comp hgc hmaps)
      (by rintro _ ⟨u, hu, rfl⟩; rw [comp_apply, hg u hu]; exact (hzero u hu).1)
      (by rintro _ ⟨u, hu, rfl⟩; rw [comp_apply, hg u hu]; exact (hzero u hu).2)
      fun j => (hφ.contMDiffOn.continuousOn.continuousAt
        (hφ.isOpen.mem_nhds (hNO hvN))).tendsto.frequently
        (((hnear j).and_eventually (hN.mem_nhds hvN)).mono fun u hu => by
          simp only [comp_apply, hg u hu.2]
          exact hu.1)
    refine ⟨c, hc, fun j => ⟨fun hj => ?_, ?_⟩⟩
    · have hne : (cornerSet c j).Nonempty := ⟨_, _, CornerChart.middle_mem_sector j, rfl⟩
      obtain ⟨x, hx⟩ := hne
      obtain ⟨⟨u, hu, rfl⟩, h1, h2⟩ := hsub j hx
      obtain ⟨w, hw, he⟩ := hj hx
      obtain rfl := hinj (hKO (hSK hw)) (hNO hu) he
      obtain ⟨hb, ha⟩ := (hSN w hu).1 hw
      simp only [comp_apply, hg w hu] at h1 h2
      have e1 := pos_of_mul_pos_left h1 hb.le
      have e2 := pos_of_mul_pos_left h2 ha.le
      clear * - e1 e2
      revert e1 e2
      fin_cases j <;> simp [ZMod.val]; rfl
    · rintro rfl x hx
      obtain ⟨⟨u, hu, rfl⟩, h1, h2⟩ := hsub 0 hx
      simp only [comp_apply, hg u hu, ZMod.val_zero, zero_add, pow_zero,
        one_mul, show 1 / 2 = 0 from rfl] at h1 h2
      exact mem_image_of_mem φ ((hSN u hu).2 ⟨h1, h2⟩)
  choose cP hcP hcPj using hchart
  set X : Set D.Surface := circleSet D.lower ∩ circleSet D.upper
  have hsel : ∀ p : X, ∃ c, IsCrossingChart univ (circleSet D.lower) (circleSet D.upper) p.1 c ∧
      ∀ v ∈ P, φ v = p.1 → ∀ j, cornerSet c j ⊆ φ '' S ↔ j = 0 := by
    intro p
    by_cases hp : ∃ v ∈ P, φ v = p.1
    · obtain ⟨v, hv, he⟩ := hp
      refine ⟨cP v hv, he ▸ hcP v hv, fun w hw he' => ?_⟩
      obtain rfl := hinj (hKO (hPK hw)) (hKO (hPK hv)) (he'.trans he.symm)
      exact hcPj w hv
    · obtain ⟨c, hc⟩ := D.exists_isCrossingChart p.2
      exact ⟨c, hc, fun v hv he => absurd ⟨v, hv, he⟩ hp⟩
  choose cX hcX hcXj using hsel
  have hKc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn hEc
  have hcl : closure (φ '' S) ⊆ φ '' K := closure_minimal (image_mono hSK)
    (hKc.image_of_continuousOn (hφ.contMDiffOn.continuousOn.mono hKO)).isClosed
  have hz : E 0 ∈ S := hop ▸ mem_image_of_mem E (mem_ball_self one_pos)
  refine ⟨⟨φ (E 0), ⟨mem_univ _, hoff _ hz⟩,
    (connectedComponentIn_plane hφ hEc hop hS hKO hoff hbd hz).symm⟩, ?_, cX, hcX, ?_⟩
  · rw [← hop, ← image_comp]
    exact nonempty_homeomorph_image (isCompact_closedBall (0 : ℂ) 1)
      (hφ.contMDiffOn.continuousOn.comp hEc fun ξ hξ => hKO (mem_image_of_mem E hξ))
      (hinj.comp hEi fun ξ hξ => hKO (mem_image_of_mem E hξ)) ball_subset_closedBall
  let ι : P → X × ZMod 4 := fun v => (⟨φ v, (hP v (hPK v.2)).2 v.2⟩, 0)
  have hset : {d : X × ZMod 4 | cornerSet (cX d.1) d.2 ⊆ φ '' S} = range ι := by
    ext ⟨p, j⟩
    constructor
    · intro hd
      obtain ⟨v, hv, he⟩ := hcl (INV.mem_closure_of_cornerSet_subset (hcX p) hd)
      have hvP : v ∈ P := (hP v hv).1 (he.symm ▸ p.2)
      exact ⟨⟨v, hvP⟩, Prod.ext (Subtype.ext he) ((hcXj p v hvP he j).1 hd).symm⟩
    · rintro ⟨v, hv⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hv
      exact (hcXj _ v v.2 rfl 0).2 rfl
  have hι : Injective ι := fun a b he => Subtype.ext
    (hinj (hKO (hPK a.2)) (hKO (hPK b.2)) (congrArg (fun d => (d.1 : D.Surface)) he))
  rw [hset, ← image_univ, hι.injOn.encard_image, encard_univ, hPf.cast_ncard_eq]
  rfl

end FurtherProofs.DInvariant.FloerAnalysis.BP

end
