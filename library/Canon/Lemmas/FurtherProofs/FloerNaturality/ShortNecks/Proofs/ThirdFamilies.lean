/-
Families of circles move such that the paths of given data of two of them are paths of all.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.MovedGuards
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.FamilyPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.QuietData
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.SURG.TriangleWeights
import Canon.Lemmas.FurtherProofs.LightFloer.Lasagna.SphereSquare.Position.Isotopy
import Canon.Lemmas.FurtherProofs.LightFloer.Lasagna.SphereSquare.Puncture.Homogeneity

/-!
# More families of circles for given data

The data of two families of circles need not serve for more families: their open set can meet the
tori of the others.  But the others can be moved, off the two families and a disc, such that smaller
data serve for all.  The marked points of the new data are pushed to points whose tuples lie in the
given open set, and the circles move along.

## Main results

* `FurtherProofs.FloerNaturality.exists_isFixingIsotopy_mem`: finitely many points are pushed into
  an open set.
* `FurtherProofs.FloerNaturality.exists_thirdFamily`: the moved families.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **Moving finitely many points** of an open set of a surface into another one that meets all its
components. -/
theorem exists_isFixingIsotopy_mem {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {U G : Set S} (hU : IsOpen U) (hG : IsOpen G)
    (hUG : ∀ x ∈ U, (connectedComponentIn U x ∩ G).Nonempty) {P : Set S} (hP : P.Finite)
    (hPU : P ⊆ U) : ∃ ψ : ℝ → S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, Lasagna.IsFixingIsotopy' ψ ∧
      (∀ t, ∀ z ∉ U, ψ t z = z) ∧ ∀ x ∈ P, ψ 1 x ∈ G := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := SmoothEmbedding.isManifold_real S
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  induction P, hP using Set.Finite.induction_on with
  | empty => exact ⟨_, .refl, fun _ _ _ => rfl, fun _ h => h.elim⟩
  | @insert p P hp hP ih =>
    obtain ⟨ψ, hψ, hoff, hψG⟩ := ih ((subset_insert p P).trans hPU)
    have hpU : ψ 1 p ∈ U := by
      by_contra h
      have he : ψ 1 p = p := (ψ 1).injective (hoff 1 _ h)
      exact h (he.symm ▸ hPU (mem_insert p P))
    obtain ⟨q, ⟨hq, hqG⟩, hqP⟩ := (Surgery.infinite_of_isOpen'
      (hU.connectedComponentIn.inter hG) (hUG _ hpU).some_mem).exists_notMem_finite (hP.image (ψ 1))
    have hV : IsOpen (connectedComponentIn U (ψ 1 p) \ ψ 1 '' P) :=
      hU.connectedComponentIn.sdiff (hP.image _).isClosed
    obtain ⟨θ, hθ, hθoff, hθp⟩ := Lasagna.exists_isFixingIsotopy_apply_eq' (I := 𝓘(ℝ, ℂ)) hV
      (SurfaceHomogeneous.isPreconnected_diff_finite hU.connectedComponentIn
        isPreconnected_connectedComponentIn (hP.image _))
      (fun _ _ => BoundarylessManifold.isInteriorPoint)
      ⟨mem_connectedComponentIn hpU, fun ⟨x, hx, h⟩ => hp ((ψ 1).injective h ▸ hx)⟩ ⟨hq, hqP⟩
    refine ⟨fun t => (ψ t).trans (θ t), hψ.trans hθ, fun t z hz => ?_, ?_⟩
    · exact (congrArg (θ t) (hoff t z hz)).trans
        (hθoff t z fun h => hz (connectedComponentIn_subset _ _ h.1))
    · rintro x (rfl | hx)
      · exact hθp.symm ▸ hqG
      · exact (hθoff 1 (ψ 1 x) fun h => h.2 (mem_image_of_mem _ hx)).symm ▸ hψG x hx

/-- The points all of whose tuples are in an open set form an open set. -/
theorem isOpen_setOf_forall_points {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    {d : ℕ} {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V) :
    IsOpen {x | ∀ s, x ∈ SymmetricProductSpace.points s → s ∈ V} := by
  have h : {x | ∀ s, x ∈ SymmetricProductSpace.points s → s ∈ V}ᶜ =
      ⋃ k, (fun p : Fin d → S => p k) '' (SymmetricProductSpace.mk ⁻¹' Vᶜ) := by
    ext x
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall, mem_iUnion, mem_image]
    constructor
    · rintro ⟨s, hx, hs⟩
      obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective s
      obtain ⟨k, hk⟩ := SymmetricProductSpace.mem_points_mk.1 hx
      exact ⟨k, p, hs, hk⟩
    · rintro ⟨k, p, hp, hk⟩
      exact ⟨_, SymmetricProductSpace.mem_points_mk.2 ⟨k, hk⟩, hp⟩
  rw [← isClosed_compl_iff, h]
  exact isClosed_iUnion_of_finite fun k => ((hV.isClosed_compl.preimage
    SymmetricProductSpace.mk.continuous).isCompact.image (continuous_apply k)).isClosed

variable {E : PointedDiagram}

/-- **Marked points off a disc.**  In every region of the surface without the circles, the
basepoints and a closed disc there is a point all of whose tuples are in the open set of given data,
if this contains the tuples with a point in a larger disc. -/
theorem nonempty_inter_of_isQuietSet {M : NeckPlace E} {a b : CircleFamily E}
    (ha : ∀ k, IsClosed (range (a k))) (hb : ∀ k, IsClosed (range (b k))) (ha' : M.Misses a)
    (hb' : M.Misses b) {V : Set (SymmetricProductSpace E.Surface E.d)} (hV : IsOpen V)
    (hM : M.IsQuietSet V) {B : Set E.Surface} (hB : MeetsEveryRegion (range ∘ a) (range ∘ b) B)
    (hBV : SymmetricProductSpace.mk '' {p | ∃ k, p k ∈ B} ⊆ V) {x : E.Surface}
    (hx : x ∈ ((⋃ k, (range ∘ a) k ∪ (range ∘ b) k) ∪ M.closedDisc ∪ range E.w)ᶜ) :
    (connectedComponentIn ((⋃ k, (range ∘ a) k ∪ (range ∘ b) k) ∪ M.closedDisc ∪ range E.w)ᶜ x ∩
      {x | ∀ s, x ∈ SymmetricProductSpace.points s → s ∈ V}).Nonempty := by
  have : LocallyConnectedSpace E.Surface := ChartedSpace.locallyConnectedSpace ℂ E.Surface
  let C := ⋃ k, (range ∘ a) k ∪ (range ∘ b) k
  have hC : IsOpen Cᶜ := (isClosed_iUnion_of_finite fun k => (ha k).union (hb k)).isOpen_compl
  let G : Set E.Surface := {x | ∀ s, x ∈ SymmetricProductSpace.points s → s ∈ V}
  have hG : IsOpen G := isOpen_setOf_forall_points hV
  have hxC : x ∈ Cᶜ := fun h => hx (.inl (.inl h))
  let R := connectedComponentIn Cᶜ x
  have hR : IsOpen R := hC.connectedComponentIn
  have hsrc : IsPreconnected (M.coord.coord 0).source := by
    rw [← (M.coord.coord 0).symm_image_target_eq_source, M.target]
    exact (convex_ball 0 4).isPreconnected.image _
      ((M.coord.coord 0).continuousOn_symm.mono M.target.ge)
  -- the disc is in the region if it meets it
  have hdisc : ∀ z ∈ (M.coord.coord 0).source, z ∈ R → (M.coord.coord 0).source ⊆ R := by
    intro z hz hzR
    have h := hsrc.subset_connectedComponentIn hz (F := Cᶜ) fun y hy hyC => by
      obtain ⟨k, ⟨t, rfl⟩ | ⟨t, rfl⟩⟩ := mem_iUnion.1 hyC
      exacts [ha' k t hy, hb' k t hy]
    rwa [← connectedComponentIn_eq hzR] at h
  -- the region stays connected without the disc and the basepoints
  have hconn : IsPreconnected (R \ M.closedDisc) := by
    by_cases h : ∃ z ∈ (M.coord.coord 0).source, z ∈ R
    · obtain ⟨z, hz, hzR⟩ := h
      exact isPreconnected_sdiff_disc _ M.target (by norm_num) (by norm_num) hR
        isPreconnected_connectedComponentIn (hdisc z hz hzR)
    · rw [sdiff_eq_left.2 (disjoint_left.2 fun z hz hz' => h ⟨z, M.closedDisc_subset hz', hz⟩)]
      exact isPreconnected_connectedComponentIn
  have hR' : IsOpen (R \ M.closedDisc) := hR.sdiff M.isClosed_closedDisc
  have hsub : (R \ M.closedDisc) \ range E.w ⊆
      connectedComponentIn (C ∪ M.closedDisc ∪ range E.w)ᶜ x :=
    (SurfaceHomogeneous.isPreconnected_diff_finite hR' hconn
      (finite_range E.w)).subset_connectedComponentIn
        ⟨⟨mem_connectedComponentIn hxC, fun h => hx (.inl (.inr h))⟩, fun h => hx (.inr h)⟩
        fun y hy h => h.elim (fun h => h.elim (connectedComponentIn_subset _ _ hy.1.1) hy.1.2) hy.2
  obtain ⟨z, hz, hzR⟩ := hB x hxC
  have hne : ((R \ M.closedDisc) ∩ G).Nonempty := by
    by_cases h : z ∈ (M.coord.coord 0).source
    · have h3 : (3 : ℂ) ∈ (M.coord.coord 0).target := by
        rw [M.target, mem_ball_zero_iff]
        norm_num
      have hy := (M.coord.coord 0).map_target h3
      refine ⟨_, ⟨hdisc z h hzR hy, ?_⟩, fun s hs => hM s ⟨_, hs, hy⟩⟩
      rintro ⟨v, hv, he⟩
      have hv3 : v = 3 := (M.coord.coord 0).symm.injOn (show v ∈ (M.coord.coord 0).target from
        M.target ▸ closedBall_subset_ball (by norm_num) hv) h3 he
      rw [hv3, mem_closedBall_zero_iff] at hv
      norm_num at hv
    · refine ⟨z, ⟨hzR, fun hz' => h (M.closedDisc_subset hz')⟩, fun s hs => ?_⟩
      obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective s
      obtain ⟨k, hk⟩ := SymmetricProductSpace.mem_points_mk.1 hs
      exact hBV ⟨p, ⟨k, hk ▸ hz⟩, rfl⟩
  obtain ⟨y, hy, hyw⟩ := (Surgery.infinite_of_isOpen' (hR'.inter hG)
    hne.some_mem).exists_notMem_finite (finite_range E.w)
  exact ⟨y, hsub ⟨hy.1, hyw⟩, hy.2⟩

/-- **A third family for given data**: the other families can be moved, off the families `c i` and
`c j`, such that the paths of given data of these two are paths of data of all families. -/
theorem exists_thirdFamily {M N : NeckPlace E} (hN : IsShrunkCoordinate N.coord M.coord (1 / 2))
    {n : ℕ} {c : Fin n → CircleFamily E} (h : AreFamilies E c) (hM : ∀ i, M.Misses (c i))
    {i j : Fin n} (hij : i ≠ j) {A : AnalyticData (h.pair hij)}
    (hA : M.IsQuietSet A.nearDiagonal) :
    ∃ Φ : ℝ → E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface,
      IsIsotopyOn univ (range E.w ∪ ((⋃ k, range (c i k)) ∪ ⋃ k, range (c j k)) ∪
        (N.coord.coord 0).source) Φ ∧
      ∃ (h' : AreFamilies E fun x k => Φ 1 ∘ c x k) (Δ : MultiAnalyticData h'.multi),
        N.IsQuietSet Δ.nearDiagonal ∧ Δ.nearDiagonal ⊆ A.nearDiagonal ∧ Δ.metric = A.metric ∧
        ∀ (Z : MarkedSurface E.Surface) (J : MarkedPath (M := h.multi) Z),
          (markedData (D := h.pair hij) Z A).IsPath J →
            (markedData (D := h'.pair hij) Z (Δ.pairData i j hij)).IsPath J := by
  have hcl : ∀ i k, IsClosed (range (c i k)) := fun i k =>
    (isCompact_range ((h.multi.isCurveFamily_curve i).continuous k)).isClosed
  let C := ⋃ k, (range ∘ c i) k ∪ (range ∘ c j) k
  have hC : IsClosed C := isClosed_iUnion_of_finite fun k => (hcl i k).union (hcl j k)
  let U := (C ∪ M.closedDisc ∪ range E.w)ᶜ
  have hU : IsOpen U :=
    ((hC.union M.isClosed_closedDisc).union (finite_range E.w).isClosed).isOpen_compl
  obtain ⟨-, -, hAV, hAd, hAB, -, hg⟩ := A.isData
  obtain ⟨Δ₀⟩ := h.multi.nonempty_multiAnalyticData
  obtain ⟨J₀, hJ₀⟩ := Δ₀.exists_isNearlySymmetric
  obtain ⟨hfin, hoff, -⟩ := (hJ₀ i j).1
  obtain ⟨ψ, hψ, hψU, hψG⟩ := exists_isFixingIsotopy_mem hU (isOpen_setOf_forall_points hAV)
    (fun x hx => nonempty_inter_of_isQuietSet (hcl i) (hcl j) (hM i) (hM j) hAV hA
      A.meetsEveryRegion hAB hx) (P := Δ₀.marked ∩ U) (hfin.subset inter_subset_left)
      inter_subset_right
  have hw : ∀ t m, ψ t (E.w m) = E.w m := fun t m => hψU t _ fun h => h (.inr (mem_range_self m))
  have hor := FarFloer.Signs.isOrientationPreservingOn_of_diffeotopy ψ hψ.contMDiff hψ.apply_zero 1
  let X : SurfaceMotion E := ⟨ψ 1, hor, funext fun m => hw 1 m⟩
  have h' : AreFamilies E fun x k => ψ 1 ∘ c x k := X.areFamilies h
  -- the marked points are carried along
  let Δ₁ := markedMultiData ⟨E.Surface, ψ 1, hor⟩ Δ₀
  obtain ⟨J₁, hJ₁⟩ := Δ₁.exists_isNearlySymmetric
  have hfin₁ : (ψ 1 '' Δ₀.marked).Finite := hfin.image _
  have hQ : ∀ q ∈ ψ 1 '' Δ₀.marked ∪ M.closedDisc, ∀ s, q ∈ SymmetricProductSpace.points s →
      s ∈ A.nearDiagonal := by
    rintro q (⟨x, hx, rfl⟩ | hq) s hs
    · by_cases hxU : x ∈ U
      · exact hψG x ⟨hx, hxU⟩ s hs
      · rw [hψU 1 x hxU] at hs
        obtain (hxC | hxM) | ⟨m, rfl⟩ := not_not.1 hxU
        · exact absurd hxC (disjoint_left.1 hoff hx)
        · exact hA s ⟨x, hs, M.closedDisc_subset hxM⟩
        · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective s
          obtain ⟨k, hk⟩ := SymmetricProductSpace.mem_points_mk.1 hs
          exact hAB ⟨p, ⟨k, hk ▸ A.w_mem m⟩, rfl⟩
    · exact hA s ⟨q, hs, M.closedDisc_subset hq⟩
  have hoff₁ : ∀ a k t, ψ 1 (c a k t) ∉ ψ 1 '' Δ₀.marked ∪ M.closedDisc := by
    rintro a k t (hx | hx)
    · exact disjoint_left.1 (hJ₁ a a).1.2.1 hx (mem_iUnion.2 ⟨k, .inl ⟨t, rfl⟩⟩)
    · have he : ψ 1 (c a k t) = c a k t :=
        (ψ 1).injective (hψU 1 _ fun h => h (.inl (.inr hx)))
      exact hM a k t (M.closedDisc_subset (he ▸ hx))
  obtain ⟨Δ, -, hΔg, hΔV, hΔ⟩ := exists_data_between h'.multi (Q := ψ 1 '' Δ₀.marked)
    (K := ψ 1 '' Δ₀.marked ∪ M.closedDisc) hg hfin₁ (fun m => ⟨E.w m, Δ₀.w_mem m, hw 1 m⟩)
    Δ₁.meetsEveryRegion (hfin₁.isClosed.union M.isClosed_closedDisc) subset_union_left hoff₁
    hAV hAd fun x ⟨a, ha, haK⟩ => hQ a haK x ha
  refine ⟨ψ, ⟨hψ.contMDiff, hψ.apply_zero, fun _ _ h => (h (mem_univ _)).elim, ?_⟩, h', Δ,
    fun x ⟨a, ha, haN⟩ => hΔ x ⟨a, ha, .inr (NeckPlace.source_subset_closedDisc hN haN)⟩, hΔV, hΔg,
    fun Z J hJ => ?_⟩
  · rintro t x ((hx | hx) | hx) <;> refine hψU t x fun h => h ?_
    · exact .inr hx
    · refine .inl (.inl (mem_iUnion.2 ?_))
      obtain hx | hx := hx <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      exacts [⟨k, .inl hk⟩, ⟨k, .inr hk⟩]
    · exact .inl (.inr (NeckPlace.source_subset_closedDisc hN hx))
  · have hgZ : (markedData (D := h.pair hij) Z A).metric =
        (markedData (D := h'.pair hij) Z (Δ.pairData i j hij)).metric :=
      eq_metric_markedData (D := h'.pair hij) (Y := Z) (A := Δ.pairData i j hij) fun x v w => by
        rw [MultiAnalyticData.pairData_metric, hΔg]
        exact metric_markedData (D := h.pair hij) Z A x v w
    refine NearlySymmetricData.isPath_of_subset
      (markedData (D := h'.pair hij) Z (Δ.pairData i j hij)).toNearlySymmetricData
      (V := (markedData (D := h.pair hij) Z A).nearDiagonal) ?_ (by rw [← hgZ]; exact hJ)
    rw [nearDiagonal_markedData, nearDiagonal_markedData]
    exact image_mono hΔV

end FurtherProofs.FloerNaturality
