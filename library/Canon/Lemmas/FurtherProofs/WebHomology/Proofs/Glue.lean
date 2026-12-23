/-
A web is visible if it is so when the spheres round two vertices are glued.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CoveredAt
import Canon.Lemmas.FurtherProofs.TightWeb.Assembly
import Canon.Lemmas.FurtherProofs.TightWeb.Complement
import Canon.Lemmas.FurtherProofs.WebHomology.GluedBall
import Canon.Lemmas.FurtherProofs.WebHomology.GluedBundle
import Canon.Lemmas.FurtherProofs.WebHomology.GluedMarks
import Canon.Lemmas.FurtherProofs.WebHomology.GluedOrbifold
import Canon.Lemmas.FurtherProofs.WebHomology.GluedSides
import Canon.Lemmas.FurtherProofs.WebHomology.HopfFunctions
import Canon.Lemmas.FurtherProofs.WebHomology.Irreducible
import Canon.Lemmas.FurtherProofs.WebHomology.Proofs.Crossing
import Canon.Lemmas.FurtherProofs.WebHomology.Slight
import Canon.Lemmas.FurtherProofs.WebHomology.Theta.Exists

/-!
# Vertices are removed

## Main result

* `FurtherProofs.WebHomology.isVisible_of_forall_coneCharts`
-/

open scoped Manifold ContDiff Quaternion
open Set Metric Function

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.OrbifoldSpace TightWeb
open InstantonWeb (hopfLink ThreeSphere)

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {K V : Set N}

/-- **Vertices are removed.**  A web is visible if it is so when the spheres round two vertices are
glued. -/
theorem isVisible_of_forall_coneCharts (hw : IsWeb K V) {v w : N} (hv : v ∈ V) (hw' : w ∈ V)
    (hvw : v ≠ w) (h : ∀ b : Bool → Space → N, (∀ s, IsConeChart K V (b s)) → b false 0 = v →
      b true 0 = w → Disjoint (range (b false)) (range (b true)) →
      (∀ s, ∀ x ≠ 0, (Manifold.Orientation.euclidean 3).PreservesAt o (b s) x) →
      ∃ (N' : Type) (_ : TopologicalSpace N') (_ : ChartedSpace Space N')
        (_ : IsManifold (𝓡 3) ∞ N') (K' V' : Set N') (A : Space ≃ₗᵢ[ℝ] Space) (q : N → N')
        (o' : Manifold.Orientation (𝓡 3) N'), T2Space N' ∧ CompactSpace N' ∧ ConnectedSpace N' ∧
        IsGluing K V K' V' b A q ∧ (∀ x ∈ outside b, o.PreservesAt o' q x) ∧ IsVisible o' K' V') :
    IsVisible o K V := by
  intro φ hφ _ hX
  have hVK := hw.vertices_subset
  -- charts at the vertices, off the ball
  set D := φ.symm '' closedBall (0 : Space) 1
  have hD : IsCompact D := (isCompact_closedBall 0 1).image_of_continuousOn
    (φ.continuousOn_symm.mono hφ.closedBall_subset)
  obtain ⟨O, O', hO, hO', hDO, hvO, hOO'⟩ := SeparatedNhds.of_isCompact_isCompact hD
    (({v, w} : Set N).toFinite.isCompact) (hφ.disjoint.mono_right
      (pair_subset (hVK hv) (hVK hw')))
  obtain ⟨B, B', hB, hB', hvB, hwB, hBB'⟩ := t2_separation hvw
  have h1 (s : Bool) : ∃ (b : Space → N) (f : Space → Cover (𝓡 3) N),
      IsConeChart (K ∪ φ.symm '' hopfLink 1) V b ∧ IsConeLift b f ∧ b 0 = cond s w v ∧
      range b ⊆ O' ∩ cond s B' B ∧
      ∀ x ≠ 0, (Manifold.Orientation.euclidean 3).PreservesAt o b x := by
    cases s
    · exact hX.exists_isConeLift o hv (hO'.inter hB) ⟨hvO (mem_insert _ _), hvB⟩
    · exact hX.exists_isConeLift o hw' (hO'.inter hB') ⟨hvO (mem_insert_of_mem _ rfl), hwB⟩
  choose b f hb hf hb0 hbO hbo using h1
  have hbO' (s : Bool) : Disjoint (range (b s)) O :=
    (hOO'.mono_right fun x hx => (hbO s hx).1).symm
  have hL : hopfLink 1 ⊆ closedBall (0 : Space) 1 := fun x hx => mem_closedBall_zero_iff.2
    ((norm_lt_of_mem_hopfLink hx).le.trans (by norm_num))
  have hH : φ.symm '' hopfLink 1 ⊆ O := (image_mono hL).trans hDO
  have hbH (s : Bool) : Disjoint (range (b s)) (φ.symm '' hopfLink 1) := (hbO' s).mono_right hH
  -- the glued web
  obtain ⟨N', _, _, _, K', V', A, q, o', _, _, _, hq, hqo, hvis⟩ := h b (fun s => {
      isOpenEmbedding := (hb s).isOpenEmbedding
      isLocalDiffeomorphOn := (hb s).isLocalDiffeomorphOn
      preimage_web := by
        rw [← (hb s).preimage_web, preimage_union, preimage_eq_empty (hbH s).symm, union_empty]
      preimage_vertices := (hb s).preimage_vertices }) (hb0 false) (hb0 true)
    (hBB'.mono (fun x hx => (hbO false hx).2) fun x hx => (hbO true hx).2) hbo
  have hqH := hq.union hbH
  obtain ⟨_, hX', hq'⟩ := hX.exists_of_isGluing hqH hf hqo
  obtain ⟨φ', hφ', hφq, hφq'⟩ := hφ.exists_of_isGluing hq hqo hO hDO hbO'
  have hH' : q '' (φ.symm '' hopfLink 1) = φ'.symm '' hopfLink 1 := by
    rw [image_image]
    exact image_congr fun x hx => (hφq x (hL hx)).symm
  have hVK' : V' ⊆ K' := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hq.image_outside.ge (mem_univ y)
    exact (hq.mem_web x hx).2 (hVK ((hq.mem_vertices x hx).1 hy))
  obtain ⟨T', F', hT', htw, hm, hF'⟩ := hvis φ' hφ' (hH' ▸ hX')
  have htw' : ∀ x ∈ (K' ∪ q '' (φ.symm '' hopfLink 1)) \ V', F'.toMetricBundle.IsTwistedAt x := by
    rintro x ⟨hx | hx, hxV⟩
    · exact htw x ⟨hx, hxV⟩
    · exact hm.isTwistedAt hφ' hVK' (hH' ▸ hX') (hH' ▸ hx)
  -- the theta web
  obtain ⟨L, W, c, _, g, S, P, θ, k, hc, hM, hg, hS, hP, hk, hk', hkP, hθ⟩ :=
    exists_isTheta hq.image_tripod (hq.det_eq_neg_one hbo hqo)
  obtain ⟨TS, G, Y, _, _, _, _, T₀, F₀, T, F, u, u', Ψ, i, m, j, n, R, hG, hΨ, hi, hm', hj, hn, hij,
    hu, hu', hT, hF, hR, hFR, ⟨ξ, hξ, hξ1⟩, ρ, hρ, hρc, hρ0, hρ2, hρu, hρu'⟩ :=
    exists_isCrossing_of_isGluing hX hX' hM hqH hbo hqo hq' hf hc hg hT' htw' hS hP
  have hφD {x : N} (hx : x ∈ unitPart φ) : x ∈ D :=
    ⟨φ x, ball_subset_closedBall hx.2, φ.left_inv hx.1⟩
  have hDb {x : N} (hx : x ∈ D) {r : ℝ} : x ∉ ⋃ s, b s '' closedBall 0 r := fun h1 => by
    obtain ⟨s, hs⟩ := mem_iUnion.1 h1
    exact disjoint_left.1 (hbO' s) (image_subset_range _ _ hs) (hDO hx)
  have hmF : IsMarked F φ := hm.of_isCoveredAt hR (fun x hx => hφq' x ⟨hx.1, hDO (hφD hx)⟩)
    (fun x hx => hq.isLocalDiffeomorphOn ⟨x, hDb (hφD hx)⟩) fun x hx => hFR x (hDb (hφD hx))
  refine ⟨T, F, hT, fun x hx => hF x ⟨.inl hx.1, hx.2⟩, hmF, ?_⟩
  have hk0 (x) : x ∈ k.source := hk ▸ mem_univ x
  have hkb : Bijective k := ⟨fun x y => k.injOn (hk0 x) (hk0 y), fun y => ⟨k.symm y,
    k.right_inv (hk' ▸ mem_univ y)⟩⟩
  have hjk : range (j ∘ k) = range j := hkb.2.range_comp j
  have hopen {Z : Type} [TopologicalSpace Z] [OrbifoldSpace (𝓡 3) Z] {TZ : MetricFrame (𝓡 3) Z 3}
      {FZ : QuaternionBundle TZ} {e : Z → Y} {r : Z → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
      (he : ∀ x, FZ.IsCoveredAt F₀.toMetricBundle e r x) : IsOpenMap e :=
    isOpenMap_iff_nhds_le.2 fun x => by
      obtain ⟨a, hxa, ha, -⟩ := he x
      rw [← ha.eq_of_nhds, ← Filter.map_congr ha, a.map_nhds_eq hxa]
  obtain ⟨D', hD', hDc, huD⟩ := exists_isOpen_side hρ (hopen hi) (hopen hj) hij
    (hc.isConeChart false).isOpenEmbedding hρ0 (fun t => one_half_pos.trans (hρ2 t).1) hρu'
  have hpre := isPreconnected_of_isGluing hρ hqH hρc hρ2
  have hii : Injective i := hij.1.comp Sum.inl_injective
  have hball {Z : Type} [TopologicalSpace Z] {χ : OpenPartialHomeomorph Z Space}
      (hχ : closedBall 0 1 ⊆ χ.target) :
      IsPreconnected (unitPart χ : Set Z) ∧ (unitPart χ : Set Z).Nonempty := by
    have h1 : ball 0 1 ⊆ χ.target := ball_subset_closedBall.trans hχ
    rw [show (unitPart χ : Set Z) = χ.symm '' ball 0 1 from
      (χ.symm_image_eq_source_inter_preimage h1).symm]
    exact ⟨(convex_ball _ _).isPreconnected.image _ (χ.continuousOn_symm.mono h1),
      (nonempty_ball.2 one_pos).image _⟩
  have := hX.isNearlyDouble hw.finite_vertices
  have := hX'.isNearlyDouble (hq.isWeb hw).finite_vertices
  refine hF'.of_isCrossing hX'.isSlight hX.isSlight hG hξ hξ1 hΨ hθ hi hm' (z := j ∘ k)
    (n := fun x => (LinearIsometryEquiv.refl ℝ ℍ[ℝ]).trans (n (k x)))
    (fun x => MetricBundle.IsCoveredAt.trans (hj (k x))
      (hkP.isCovered.isCoveredAt hkP.isPositive (hk0 x)) rfl)
    (fun x => hn (k x)) ?_ hu (fun z => hjk ▸ hu' z) ?_ hD' hDc huD
    (unitPart φ').isOpen (hball hφ'.closedBall_subset).1 (hball hφ'.closedBall_subset).2
    (fun x hx => ?_) (fun a ha => hm.isIrreducibleOver hφ'.closedBall_subset ha)
    (unitPart φ).isOpen (hball hφ.closedBall_subset).1 (hball hφ.closedBall_subset).2
    fun a ha => hmF.isIrreducibleOver hφ.closedBall_subset ha
  · have h1 := hij.comp (bijective_id.sumMap hkb)
    rwa [Sum.elim_comp_map, comp_id] at h1
  · convert hpre using 3 with x
    simp only [Prod.forall, hρu, hii.eq_iff]
  · rintro ⟨t, s⟩ e
    rw [hρu] at e
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ ball (0 : Space) 1, φ'.symm z = x :=
      ⟨φ' x, hx.2, φ'.left_inv hx.1⟩
    have hz1 := ball_subset_closedBall hz
    have h1 (s : Bool) : φ.symm z ∉ range (b s) := fun h1 =>
      disjoint_left.1 (hbO' s) h1 (hDO (mem_image_of_mem _ hz1))
    refine h1 false (hq.eq_of_notMem_range h1 ?_ ((hφq z hz1).symm.trans (hii e).symm) ▸
      mem_range_self _)
    rw [hq.mem_outside_iff, norm_smul, s.norm_point, mul_one, Real.norm_of_nonneg
      (one_half_pos.trans (hρ2 t).1).le]
    exact (hρ2 t).1

end FurtherProofs.WebHomology
