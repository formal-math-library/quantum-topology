/-
Resolutions of a crossing over the disc of a window of an interval bundle.
-/
import Canon.Lemmas.Links2.Proofs.IntervalBundle.CrossingWindow
import Canon.Lemmas.Links2.Proofs.Skein.DiscPairing
import Canon.Lemmas.Port.Topology.InverseOn
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.BaseValue.DiscPieces
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.CrossingSmoothing
import Canon.Published2.LinkProjection.SmoothedDisc

/-!
# Resolutions of a crossing over a disc

In an interval bundle over a surface the proofs consider links that are smoothed over the disc of a
window: the link has no crossing and no circle there, and joins two points over the boundary circle
of the disc when the line through them is parallel to a diagonal.  Officially the link consists over
the disc of two strands with disjoint shadows, which end in the four points where a crossing over
the coordinate axes meets the circle, and agrees outside with the link that has the crossing.

## Main results

* `Published2.Links.LinkProjection.isSmoothedOver_iff`: for links that cross the boundary of the
  disc transversally in these four points both notions agree.
* `Published2.Links.LinkProjection.isSmoothedOver_of_isResolution`: the two resolutions of a
  crossing in the proofs are the official ones.
-/

open Set Function Metric Topology Module
open scoped Manifold ContDiff

namespace Published2.Links.LinkProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]

section Window

variable {o : Canon.ManifoldOrientation J M} {p : M → F} {U : Canon.FibreWindow I o p}
  {T : Canon.FramedLink J M} {x : M} {v w : EuclideanSpace ℝ (Fin 2)}

/-- Points of the plane over the same point of a window are equal. -/
theorem eq_of_base_eq (h : U.base (v 0, v 1) = U.base (w 0, w 1)) : v = w := by
  have h := U.isSurfaceWindow.2.1 h
  ext i
  fin_cases i
  exacts [congrArg Prod.fst h, congrArg Prod.snd h]

/-- A point lies over the unit disc of a window when its plane coordinate is in the disc. -/
theorem mem_tube_iff (h : p x = U.base (v 0, v 1)) : x ∈ U.tube 1 ↔ ‖v‖ ≤ 1 := by
  rw [U.tube_eq_preimage, mem_preimage, h, Canon.FibreWindow.closedDisc,
    U.isSurfaceWindow.2.1.mem_set_image, ← sq_le_one_iff₀ (norm_nonneg v),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

/-- A point of a link is on the rim when its coordinates are on the unit circle. -/
theorem mem_rim_iff_sq (hx : x ∈ T.image) {a : ℝ × ℝ} (h : p x = U.base a) :
    x ∈ U.rim T ↔ a.1 ^ 2 + a.2 ^ 2 = 1 := by
  obtain ⟨q, rfl, -⟩ := U.exists_space_eq ⟨_, h.symm⟩
  obtain rfl := U.planeProj_eq h
  exact U.space_mem_rim_iff hx

/-- A point of a link is on the rim when its plane coordinate is on the unit circle. -/
theorem mem_rim_iff (hx : x ∈ T.image) (h : p x = U.base (v 0, v 1)) :
    x ∈ U.rim T ↔ ‖v‖ = 1 := by
  rw [mem_rim_iff_sq hx h, ← pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

/-- A link that agrees outside a smaller disc with one that has a crossing in the window meets the
boundary circle of the disc in the four points on the coordinate axes. -/
theorem image_rim_eq {L : Canon.FramedLink J M} (hU : U.IsCrossingWindow L) {r : ℝ} (hr : r ^ 2 < 1)
    (h : L.image \ p ⁻¹' U.closedDisc r = T.image \ p ⁻¹' U.closedDisc r) :
    p '' U.rim T = U.base '' {(1, 0), (-1, 0), (0, 1), (0, -1)} := by
  have key : ∀ {x : M} {a : ℝ × ℝ}, p x = U.base a → a.1 ^ 2 + a.2 ^ 2 = 1 →
      (x ∈ L.image ↔ x ∈ T.image) := fun {x a} e ha => by
    have hx : x ∉ p ⁻¹' U.closedDisc r := by
      rw [mem_preimage, e, Canon.FibreWindow.closedDisc, U.isSurfaceWindow.2.1.mem_set_image]
      exact not_le.2 (ha ▸ hr)
    exact ⟨fun h' => (h.subset ⟨h', hx⟩).1, fun h' => (h.symm.subset ⟨h', hx⟩).1⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha⟩ := U.proj_mem_range_of_mem_tube (U.rim_subset T hx).2
    have h1 := (mem_rim_iff_sq hx.1 ha.symm).1 hx
    refine ⟨a, ?_, ha⟩
    rcases hU.mem_shadow_iff.1 ⟨x, (key ha.symm h1).2 hx.1, ha.symm⟩ with h0 | h0
    · have h2 : a.2 ^ 2 = 1 := by simpa [h0] using h1
      rcases sq_eq_one_iff.1 h2 with h2 | h2 <;> simp [Prod.ext_iff, h0, h2]
    · have h2 : a.1 ^ 2 = 1 := by simpa [h0] using h1
      rcases sq_eq_one_iff.1 h2 with h2 | h2 <;> simp [Prod.ext_iff, h0, h2]
  · rintro ⟨a, ha, rfl⟩
    have h1 : (a.1 = 0 ∨ a.2 = 0) ∧ a.1 ^ 2 + a.2 ^ 2 = 1 := by
      rcases ha with rfl | rfl | rfl | rfl <;> norm_num
    obtain ⟨x, hx, e⟩ := hU.mem_shadow_iff.2 h1.1
    exact ⟨x, (mem_rim_iff_sq ((key e h1.2).1 hx) e).2 h1.2, e⟩

variable [T2Space F] [T2Space M]

/-- Two points of the rim in which the sums of the coordinates agree are the ends of a strand of the
link, whose shadow is a simple arc in the disc. -/
theorem exists_arc (hp : Continuous p) {ε : ℝ} (h : U.IsSmoothedOver ε T) (hvw : v ≠ w)
    (hl : v 0 + ε * v 1 = w 0 + ε * w 1) (hv : U.base (v 0, v 1) ∈ p '' U.rim T)
    (hw : U.base (w 0, w 1) ∈ p '' U.rim T) :
    ∃ y ∈ U.rim T, p y = U.base (v 0, v 1) ∧ ∃ γ : Path v w, Injective γ ∧
      range γ = {u | U.base (u 0, u 1) ∈ p '' connectedComponentIn (T.image ∩ U.tube 1) y} ∧
      range γ ⊆ ball 0 1 ∪ {v, w} := by
  obtain ⟨y, hy, hyv⟩ := hv
  obtain ⟨z, hz, hzw⟩ := hw
  have hyz : z ≠ y := fun e => hvw (eq_of_base_eq (hyv.symm.trans (e ▸ hzw)))
  have hspec := (U.rimPartner_spec hp h.transverse hy).2.2
  have hz' : z = U.rimPartner T y :=
    ((hspec z hz).1 ((h.joined y hy z hz _ _ hyv hzw).2 hl)).resolve_left hyz
  obtain ⟨γ, hγ, hγr⟩ := DiscPairing.exists_arc hp h.transverse h.simple hy (u := ⟨v 0, v 1⟩)
    (v := ⟨w 0, w 1⟩) hyv (hz' ▸ hzw)
  have hr : range (fun t => (!₂[(γ t).re, (γ t).im] : EuclideanSpace ℝ (Fin 2))) =
      {u | U.base (u 0, u 1) ∈ p '' connectedComponentIn (T.image ∩ U.tube 1) y} := by
    ext u
    constructor
    · rintro ⟨t, rfl⟩
      exact hγr.subset ⟨t, rfl⟩
    · intro hu
      obtain ⟨t, ht⟩ := hγr.symm.subset (show (⟨u 0, u 1⟩ : ℂ) ∈ _ from hu)
      exact ⟨t, by ext i; fin_cases i <;> simp [ht]⟩
  refine ⟨y, hy, hyv, ⟨⟨fun t => !₂[(γ t).re, (γ t).im], by fun_prop⟩, ?_, ?_⟩,
    fun s t hst => hγ ?_, hr, hr.subset.trans fun u hu => ?_⟩
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · exact Complex.ext (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hst)
      (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hst)
  · obtain ⟨x, hx, hxu⟩ := hu
    have hxT := connectedComponentIn_subset _ _ hx
    rcases ((mem_tube_iff hxu).1 hxT.2).lt_or_eq with h1 | h1
    · exact Or.inl (mem_ball_zero_iff.2 h1)
    · refine Or.inr (((hspec x ((mem_rim_iff hxT.1 hxu).2 h1)).1 hx).imp (fun e => ?_) fun e => ?_)
      · exact eq_of_base_eq (hxu.symm.trans (e ▸ hyv))
      · exact eq_of_base_eq (hxu.symm.trans (e ▸ hz' ▸ hzw))

omit [T2Space M] in
/-- The part of a link without crossings over the disc is the graph of a height over its shadow. -/
theorem exists_height (hp : Continuous p) (h : U.IsSimpleOverDisc T) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContinuousOn f {v | U.base (v 0, v 1) ∈ p '' (T.image ∩ U.tube 1)} ∧
      T.image ∩ U.tube 1 = (fun v => U.space !₂[v 0, v 1, f v]) ''
        {v | U.base (v 0, v 1) ∈ p '' (T.image ∩ U.tube 1)} := by
  set K := T.image ∩ U.tube 1
  rcases K.eq_empty_or_nonempty with hK | ⟨x₀, -⟩
  · exact ⟨0, continuousOn_const, by simp [hK]⟩
  have : Nonempty M := ⟨x₀⟩
  have hKc : IsCompact K := T.isCompact_image.inter_right (U.isClosed_tube hp 1)
  have hinj := U.isPositiveEmbedding.1.injective
  set s := invFunOn p K with hs
  have hsK : ∀ x ∈ K, s (p x) = x := fun x hx => h.leftInvOn_invFunOn hx
  have key : ∀ x ∈ K, ∀ v : EuclideanSpace ℝ (Fin 2), p x = U.base (v 0, v 1) →
      U.space !₂[v 0, v 1, invFun U.space (s (U.base (v 0, v 1))) 2] = x := by
    rintro x hx v hv
    obtain ⟨q, rfl, -⟩ := U.exists_space_eq ⟨_, hv.symm⟩
    have hq := U.planeProj_eq hv
    rw [← hv, hsK _ hx, leftInverse_invFun hinj q]
    congr 1
    ext i
    fin_cases i
    exacts [(congrArg Prod.fst hq).symm, (congrArg Prod.snd hq).symm, rfl]
  refine ⟨fun v => invFun U.space (s (U.base (v 0, v 1))) 2, ?_, Subset.antisymm ?_ ?_⟩
  · have h1 : ContinuousOn s (p '' K) := Port.continuousOn_invFunOn hKc hp.continuousOn h
    have h2 : ContinuousOn (invFun U.space) K := fun x hx => by
      obtain ⟨q, -, rfl⟩ := hx.2
      exact (IntervalBundle.contMDiffAt_invFun_space q).continuousAt.continuousWithinAt
    have h3 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => U.base (v 0, v 1) :=
      U.isSurfaceWindow.1.continuous.comp (by fun_prop)
    refine (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_continuousOn ((h2.comp h1
      (surjOn_image p K).mapsTo_invFunOn).comp h3.continuousOn fun v hv => hv)
  · intro x hx
    obtain ⟨a, ha⟩ := U.proj_mem_range_of_mem_tube hx.2
    exact ⟨!₂[a.1, a.2], ⟨x, hx, ha.symm⟩, key x hx _ ha.symm⟩
  · rintro _ ⟨v, ⟨x, hx, hv⟩, rfl⟩
    exact Set.mem_of_eq_of_mem (key x hx v hv) hx

/-- A link that the proofs call smoothed over the disc of a window, with ends over the axes,
consists of two strands there whose shadows are disjoint simple arcs. -/
theorem exists_strands (hp : Continuous p) {c : ℝ} (hc : c * c = 1) (h : U.IsSmoothedOver c T)
    (hr : p '' U.rim T = U.base '' {(1, 0), (-1, 0), (0, 1), (0, -1)}) :
    ∃ (α : Path (X := EuclideanSpace ℝ (Fin 2)) !₂[1, 0] !₂[0, c])
      (β : Path (X := EuclideanSpace ℝ (Fin 2)) !₂[-1, 0] !₂[0, -c]),
      Injective α ∧ Injective β ∧ Disjoint (range α) (range β) ∧
      range α ∪ range β ⊆ ball 0 1 ∪ {!₂[1, 0], !₂[0, c], !₂[-1, 0], !₂[0, -c]} ∧
      range α ∪ range β = {v | U.base (v 0, v 1) ∈ p '' (T.image ∩ U.tube 1)} := by
  have hc' : c = 1 ∨ c = -1 := mul_self_eq_one_iff.1 hc
  obtain ⟨y, hy, hy1, α, hα, hαr, hαb⟩ := exists_arc hp h (v := !₂[1, 0]) (w := !₂[0, c])
    (fun e => one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e)) (by simp [hc])
    (by simp [hr]) (by rw [hr]; rcases hc' with rfl | rfl <;> simp)
  obtain ⟨z, hz, hz1, β, hβ, hβr, hβb⟩ := exists_arc hp h (v := !₂[-1, 0]) (w := !₂[0, -c])
    (fun e => neg_ne_zero.2 one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e))
    (by simp [hc]) (by simp [hr]) (by rw [hr]; rcases hc' with rfl | rfl <;> simp)
  refine ⟨α, β, hα, hβ, disjoint_left.2 fun v hv hv' => ?_, ?_, Subset.antisymm ?_ fun v hv => ?_⟩
  · rw [hαr] at hv
    rw [hβr] at hv'
    obtain ⟨x, hx, hxv⟩ := hv
    obtain ⟨x', hx', hxv'⟩ := hv'
    obtain rfl := h.simple (connectedComponentIn_subset _ _ hx)
      (connectedComponentIn_subset _ _ hx') (hxv.trans hxv'.symm)
    have hj : U.IsJoined T y z := by
      rw [Canon.FibreWindow.IsJoined, (connectedComponentIn_eq hx).trans
        (connectedComponentIn_eq hx').symm]
      exact mem_connectedComponentIn (U.rim_subset T hz)
    have := (h.joined y hy z hz _ _ hy1 hz1).1 hj
    norm_num at this
  · rintro v (hv | hv)
    · exact (hαb hv).imp_right fun h => h.imp_right Or.inl
    · exact (hβb hv).imp_right fun h => Or.inr (Or.inr h)
  · rw [hαr, hβr]
    rintro v (⟨x, hx, hv⟩ | ⟨x, hx, hv⟩) <;> exact ⟨x, connectedComponentIn_subset _ _ hx, hv⟩
  · obtain ⟨x, hx, hxv⟩ := hv
    obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_image_iff.1 hx.1
    have hi : i ∉ {i | range (T.curve i) ⊆ U.openTube 1} := by
      rw [(ncard_eq_zero (toFinite _)).1 h.circles]
      exact notMem_empty i
    obtain ⟨w, hw, hj⟩ := U.exists_isJoined_rim hp hx.2 hi
    obtain ⟨a, ha, haw⟩ := hr.subset ⟨w, hw, rfl⟩
    have key : ∀ y ∈ U.rim T, ∀ b : ℝ × ℝ, p y = U.base b → b.1 + c * b.2 = a.1 + c * a.2 →
        v ∈ {u : EuclideanSpace ℝ (Fin 2) |
          U.base (u 0, u 1) ∈ p '' connectedComponentIn (T.image ∩ U.tube 1) y} :=
      fun y hy b hb e => ⟨_, (connectedComponentIn_eq
        ((h.joined y hy w hw _ _ hb haw.symm).2 e)).symm.subset hj, hxv⟩
    rw [hαr, hβr]
    rcases hc' with rfl | rfl <;> rcases ha with rfl | rfl | rfl | rfl
    exacts [.inl (key y hy _ hy1 (by simp)), .inr (key z hz _ hz1 (by simp)),
      .inl (key y hy _ hy1 (by simp)), .inr (key z hz _ hz1 (by simp)),
      .inl (key y hy _ hy1 (by simp)), .inr (key z hz _ hz1 (by simp)),
      .inr (key z hz _ hz1 (by simp)), .inl (key y hy _ hy1 (by simp))]

/-- A link that consists over the disc of a window of two strands with disjoint shadows and crosses
the boundary of the disc transversally is smoothed in the sense of the proofs. -/
theorem isSmoothedOver_of_strands (hp : Continuous p) {c : ℝ} (hc : c * c = 1)
    (ht : U.IsTransverseToRim T) (hs : U.IsSimpleOverDisc T)
    (α : Path (X := EuclideanSpace ℝ (Fin 2)) !₂[1, 0] !₂[0, c])
    (β : Path (X := EuclideanSpace ℝ (Fin 2)) !₂[-1, 0] !₂[0, -c])
    (hαβ : Disjoint (range α) (range β))
    (hb : range α ∪ range β ⊆ ball 0 1 ∪ {!₂[1, 0], !₂[0, c], !₂[-1, 0], !₂[0, -c]})
    (hS : range α ∪ range β = {v | U.base (v 0, v 1) ∈ p '' (T.image ∩ U.tube 1)}) :
    U.IsSmoothedOver c T ∧ p '' U.rim T = U.base '' {(1, 0), (-1, 0), (0, 1), (0, -1)} := by
  have hc' : c = 1 ∨ c = -1 := mul_self_eq_one_iff.1 hc
  set K := T.image ∩ U.tube 1
  have hbase : Continuous fun v : EuclideanSpace ℝ (Fin 2) => U.base (v 0, v 1) :=
    U.isSurfaceWindow.1.continuous.comp (by fun_prop)
  have hmem : ∀ {v : EuclideanSpace ℝ (Fin 2)}, v ∈ range α ∪ range β ↔
      U.base (v 0, v 1) ∈ p '' K := fun {v} => Set.ext_iff.1 hS v
  -- points over one arc are joined
  have hj : ∀ {a b : EuclideanSpace ℝ (Fin 2)} (γ : Path a b), range γ ⊆ range α ∪ range β →
      ∀ y ∈ K, ∀ z ∈ K, ∀ v ∈ range γ, ∀ w ∈ range γ, p y = U.base (v 0, v 1) →
        p z = U.base (w 0, w 1) → U.IsJoined T y z := fun γ hγ y hy z hz v hv w hw e e' =>
    Canon.FibreWindow.isJoined_of_isPreconnected hp hs hy hz
      ((isPreconnected_range γ.continuous).image _ hbase.continuousOn)
      (image_subset_iff.2 fun v hv => hmem.1 (hγ hv)) ⟨v, hv, e.symm⟩ ⟨w, hw, e'.symm⟩
  -- joined points lie over one arc
  have hj' : ∀ {y z : M}, y ∈ K → U.IsJoined T y z → ∀ v w : EuclideanSpace ℝ (Fin 2),
      p y = U.base (v 0, v 1) → p z = U.base (w 0, w 1) →
        v ∈ range α ∧ w ∈ range α ∨ v ∈ range β ∧ w ∈ range β := by
    intro y z hy hyz v w e e'
    have hcl : ∀ {a b : EuclideanSpace ℝ (Fin 2)} (γ : Path a b),
        IsClosed ((fun v : EuclideanSpace ℝ (Fin 2) => U.base (v 0, v 1)) '' range γ) := fun γ =>
      ((isCompact_range γ.continuous).image hbase).isClosed
    have hsub : p '' connectedComponentIn K y ⊆
        (fun v : EuclideanSpace ℝ (Fin 2) => U.base (v 0, v 1)) '' range α ∪
          (fun v : EuclideanSpace ℝ (Fin 2) => U.base (v 0, v 1)) '' range β := by
      rintro _ ⟨x, hx, rfl⟩
      have hxK := connectedComponentIn_subset _ _ hx
      obtain ⟨a, ha⟩ := U.proj_mem_range_of_mem_tube hxK.2
      rw [← image_union]
      exact ⟨!₂[a.1, a.2], hmem.2 ⟨x, hxK, ha.symm⟩, ha⟩
    have hinj : ∀ {s : Set (EuclideanSpace ℝ (Fin 2))} {v : EuclideanSpace ℝ (Fin 2)},
        U.base (v 0, v 1) ∈ (fun v : EuclideanSpace ℝ (Fin 2) => U.base (v 0, v 1)) '' s →
          v ∈ s := fun {s v} ⟨w, hw, h⟩ => eq_of_base_eq h ▸ hw
    have hy' : U.base (v 0, v 1) ∈ p '' connectedComponentIn K y :=
      ⟨y, mem_connectedComponentIn hy, e⟩
    have hz' : U.base (w 0, w 1) ∈ p '' connectedComponentIn K y := ⟨z, hyz, e'⟩
    refine (isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_connectedComponentIn.image _ hp.continuousOn) _ _ (hcl α) (hcl β) hsub
      ?_).imp (fun h => ⟨hinj (h hy'), hinj (h hz')⟩) fun h => ⟨hinj (h hy'), hinj (h hz')⟩
    rw [disjoint_iff_inter_eq_empty.1 ((disjoint_image_iff fun v w => eq_of_base_eq).2 hαβ),
      inter_empty]
  -- the ends of the arcs
  have hα0 : !₂[1, 0] ∈ range α := ⟨0, α.source⟩
  have hα1 : !₂[0, c] ∈ range α := ⟨1, α.target⟩
  have hβ0 : !₂[-1, 0] ∈ range β := ⟨0, β.source⟩
  have hβ1 : !₂[0, -c] ∈ range β := ⟨1, β.target⟩
  have hlev : ∀ y ∈ U.rim T, ∀ a : ℝ × ℝ, p y = U.base a →
      a ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Set (ℝ × ℝ)) ∧
        (!₂[a.1, a.2] ∈ range α ∧ a.1 + c * a.2 = 1 ∨
          !₂[a.1, a.2] ∈ range β ∧ a.1 + c * a.2 = -1) := by
    intro y hy a ha
    have h1 := (hmem (v := !₂[a.1, a.2])).2 ⟨y, U.rim_subset T hy, ha⟩
    have h2 := (mem_rim_iff hy.1 (v := !₂[a.1, a.2]) ha).1 hy
    have h3 := (hb h1).resolve_left fun h => (mem_ball_zero_iff.1 h).ne h2
    have h4 : ∀ {s t : ℝ}, !₂[a.1, a.2] = !₂[s, t] → a = (s, t) := fun e =>
      Prod.ext (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e)
        (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e)
    rcases h3 with h | h | h | h <;> obtain rfl := h4 h
    · exact ⟨by simp, .inl ⟨hα0, by simp⟩⟩
    · exact ⟨by rcases hc' with rfl | rfl <;> simp, .inl ⟨hα1, by simp [hc]⟩⟩
    · exact ⟨by simp, .inr ⟨hβ0, by simp⟩⟩
    · exact ⟨by rcases hc' with rfl | rfl <;> simp, .inr ⟨hβ1, by simp [hc]⟩⟩
  have hrim : ∀ v ∈ range α ∪ range β, ‖v‖ = 1 → ∃ y ∈ U.rim T, p y = U.base (v 0, v 1) :=
    fun v hv hv' => by
      obtain ⟨y, hy, e⟩ := hmem.1 hv
      exact ⟨y, (mem_rim_iff hy.1 e).2 hv', e⟩
  have hnorm : ∀ {s t : ℝ}, s ^ 2 + t ^ 2 = 1 → ‖(!₂[s, t] : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    fun {s t} h => by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two]
      simpa using h
  refine ⟨⟨hs, ht, ?_, fun y hy z hz a b ha hb' => ⟨fun h => ?_, fun h => ?_⟩⟩,
    Subset.antisymm ?_ ?_⟩
  · rw [Canon.FibreWindow.discCircles, ncard_eq_zero, eq_empty_iff_forall_notMem]
    intro i (hi : range (T.curve i) ⊆ U.openTube 1)
    have hx : T.curve i 0 ∈ K :=
      ⟨T.proj_band_mem_image i 0, U.openTube_subset_tube 1 (hi (mem_range_self 0))⟩
    obtain ⟨a, ha⟩ := U.proj_mem_range_of_mem_tube hx.2
    have key : ∀ {b c : EuclideanSpace ℝ (Fin 2)} (γ : Path b c), range γ ⊆ range α ∪ range β →
        !₂[a.1, a.2] ∈ range γ → ∀ v ∈ range γ, ‖v‖ ≠ 1 := by
      intro b c γ hγ h v hv hv'
      obtain ⟨y, hy, e⟩ := hrim v (hγ hv) hv'
      have h' := hj γ hγ _ hx y (U.rim_subset T hy) _ h _ hv ha.symm e
      exact ((U.rim_eq T).subset hy).2 (hi ((T.connectedComponentIn_image i 0).subset
        (connectedComponentIn_mono _ inter_subset_left h')))
    rcases (hmem (v := !₂[a.1, a.2])).2 ⟨_, hx, ha.symm⟩ with h | h
    · exact key α subset_union_left h _ hα0 (hnorm (by norm_num))
    · exact key β subset_union_right h _ hβ0 (hnorm (by norm_num))
  · have h' := hj' (U.rim_subset T hy) h !₂[a.1, a.2] !₂[b.1, b.2] ha hb'
    rcases (hlev y hy a ha).2 with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
      rcases (hlev z hz b hb').2 with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · rw [ha2, hb2]
    · exact (h'.elim (fun h => disjoint_left.1 hαβ h.2 hb1)
        fun h => disjoint_left.1 hαβ ha1 h.1).elim
    · exact (h'.elim (fun h => disjoint_left.1 hαβ h.1 ha1)
        fun h => disjoint_left.1 hαβ hb1 h.2).elim
    · rw [ha2, hb2]
  · rcases (hlev y hy a ha).2 with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
      rcases (hlev z hz b hb').2 with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · exact hj α subset_union_left y (U.rim_subset T hy) z (U.rim_subset T hz) _ ha1 _ hb1 ha hb'
    · norm_num [ha2, hb2] at h
    · norm_num [ha2, hb2] at h
    · exact hj β subset_union_right y (U.rim_subset T hy) z (U.rim_subset T hz) _ ha1 _ hb1 ha hb'
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha⟩ := U.proj_mem_range_of_mem_tube (U.rim_subset T hy).2
    exact ⟨a, (hlev y hy a ha.symm).1, ha⟩
  · have key : ∀ v ∈ range α ∪ range β, ‖v‖ = 1 → U.base (v 0, v 1) ∈ p '' U.rim T :=
      fun v hv hv' => hrim v hv hv'
    have h0 := key _ (.inl hα0) (hnorm (by norm_num))
    have h1 := key _ (.inl hα1) (hnorm (by simp [sq, hc]))
    have h2 := key _ (.inr hβ0) (hnorm (by norm_num))
    have h3 := key _ (.inr hβ1) (hnorm (by simp [sq, hc]))
    rintro _ ⟨a, ha, rfl⟩
    rcases hc' with rfl | rfl
    · rcases ha with rfl | rfl | rfl | rfl
      exacts [h0, h2, h1, h3]
    · rw [neg_neg] at h3
      rcases ha with rfl | rfl | rfl | rfl
      exacts [h0, h2, h3, h1]

end Window

section Resolution

variable {o : Manifold.Orientation J M} {p : M → F} [FiniteDimensional ℝ E]

/-- The part of the three-manifold over the unit disc of a window. -/
theorem preimage_closedBall (U : Canon.FibreWindow I o.toOther p) (hE : finrank ℝ E = 2) :
    p ⁻¹' ((IntervalBundle.windowChart U hE).symm '' closedBall 0 1) = U.tube 1 := by
  ext x
  constructor
  · rintro ⟨v, hv, h⟩
    exact (mem_tube_iff (v := v) h.symm).2 (mem_closedBall_zero_iff.1 hv)
  · intro hx
    obtain ⟨a, ha⟩ := U.proj_mem_range_of_mem_tube hx
    exact ⟨!₂[a.1, a.2], mem_closedBall_zero_iff.2
      ((mem_tube_iff (v := !₂[a.1, a.2]) ha.symm).1 hx), ha⟩

variable [T2Space F] [T2Space M]

/-- **Resolutions of a crossing agree.**  Let the link `L` have a crossing in a window, and let `T`
be a link that crosses the boundary of the unit disc transversally.  Then `T` is officially a
resolution of the crossing exactly when it agrees with `L` outside the disc and is smoothed over it
in the sense of the proofs, with ends on the coordinate axes.  The sign of the `0`-resolution is
`-1`, that of the `1`-resolution is `1`. -/
theorem isSmoothedOver_iff (hp : Continuous p) (hE : finrank ℝ E = 2)
    (U : Canon.FibreWindow I o.toOther p) (b : Bool) {L T : Canon.FramedLink J M}
    (hL : ∀ i t, L.shadowVelocity I p i t ≠ 0) (hU : U.IsCrossingWindow L) :
    LinkProjection.IsSmoothedOver o p (IntervalBundle.windowChart U hE) U.space b L.image T.image ∧
        U.IsTransverseToRim T ↔
      U.IsSmoothedOver (if b then 1 else -1) T ∧
        p '' U.rim T = U.base '' {(1, 0), (-1, 0), (0, 1), (0, -1)} ∧
        T.image \ p ⁻¹' U.closedDisc 1 = L.image \ p ⁻¹' U.closedDisc 1 := by
  have hc : (if b then 1 else -1 : ℝ) * (if b then 1 else -1) = 1 := by cases b <;> simp
  rw [LinkProjection.IsSmoothedOver, preimage_closedBall, ← U.tube_eq_preimage]
  refine ⟨fun ⟨⟨_, hd, α, β, f, _, _, hαβ, hb, _, hT⟩, ht⟩ => ?_, fun ⟨h, hr, hd⟩ => ?_⟩
  · have hpf : ∀ v : EuclideanSpace ℝ (Fin 2), p (U.space !₂[v 0, v 1, f v]) = U.base (v 0, v 1) :=
      fun v => U.proj_space _
    have hs : U.IsSimpleOverDisc T := by
      rw [Canon.FibreWindow.IsSimpleOverDisc, hT]
      rintro _ ⟨v, -, rfl⟩ _ ⟨w, -, rfl⟩ h
      rw [eq_of_base_eq ((hpf v).symm.trans (h.trans (hpf w)))]
    have h := isSmoothedOver_of_strands hp hc ht hs α β hαβ hb (by
      rw [hT]
      ext v
      refine ⟨fun hv => ⟨_, ⟨v, hv, rfl⟩, hpf v⟩, fun ⟨_, ⟨w, hw, rfl⟩, h⟩ => ?_⟩
      exact eq_of_base_eq ((hpf w).symm.trans h) ▸ hw)
    exact ⟨h.1, h.2, hd⟩
  · obtain ⟨α, β, hα, hβ, hαβ, hb, hS⟩ := exists_strands hp hc h hr
    obtain ⟨f, hf, hT⟩ := exists_height hp h.simple
    rw [← hS] at hf hT
    exact ⟨⟨⟨_, (IntervalBundle.isCrossingWindow_iff U hE hL).1 hU, rfl⟩, hd, α, β, f, hα, hβ, hαβ,
      hb, hf, hT⟩, h.transverse⟩

/-- **The resolutions of a crossing in the proofs are official**: `LA` is the `0`-resolution and
`LB` the `1`-resolution, in every window around the crossing that is wide enough. -/
theorem isSmoothedOver_of_isResolution [IsManifold I ∞ F] (hp : ContMDiff J I ∞ p)
    (hE : finrank ℝ E = 2) {U W : Canon.FibreWindow I o.toOther p}
    {w : Canon.Skein.TurnForms o.toOther} {L LA LB : Canon.FramedLink J M}
    (h : W.IsResolution w L LA LB) (hL : L.IsRegularShadow I p) (hU : U.IsCrossingWindow L)
    (h0 : U.base 0 = W.base 0) {r : ℝ} (hr : r ^ 2 < 1)
    (hsub : W.base '' Canon.coreSquare ⊆ U.closedDisc r) :
    LinkProjection.IsSmoothedOver o p (IntervalBundle.windowChart U hE) U.space false L.image
        LA.image ∧
      LinkProjection.IsSmoothedOver o p (IntervalBundle.windowChart U hE) U.space true L.image
        LB.image := by
  obtain ⟨hA, hB⟩ := h.image_diff_eq
  obtain ⟨hA', hB'⟩ := h.isSmoothedOver hp hL hU h0 hr hsub
  have key : ∀ {T : Canon.FramedLink J M}, L.image \ p ⁻¹' (W.base '' Canon.coreSquare) =
      T.image \ p ⁻¹' (W.base '' Canon.coreSquare) → ∀ {s}, r ^ 2 ≤ s ^ 2 →
        L.image \ p ⁻¹' U.closedDisc s = T.image \ p ⁻¹' U.closedDisc s := fun e s hs => by
    rw [← union_eq_self_of_subset_left (preimage_mono (hsub.trans (U.closedDisc_mono hs))),
      ← Set.sdiff_sdiff, e, Set.sdiff_sdiff]
  have hr' : r ^ 2 ≤ 1 ^ 2 := by linarith
  exact ⟨((isSmoothedOver_iff hp.continuous hE U false hL.immersed hU).2
      ⟨by simpa using hA', image_rim_eq hU hr (key hA le_rfl), (key hA hr').symm⟩).1,
    ((isSmoothedOver_iff hp.continuous hE U true hL.immersed hU).2
      ⟨by simpa using hB', image_rim_eq hU hr (key hB le_rfl), (key hB hr').symm⟩).1⟩

end Resolution

end Published2.Links.LinkProjection
