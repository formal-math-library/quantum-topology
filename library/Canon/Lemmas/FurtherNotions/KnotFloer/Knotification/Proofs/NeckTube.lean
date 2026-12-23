/-
The surface of a side of a three-manifold with a one-handle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Germ
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Proofs.Feet
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.Proofs.NeckSurface

/-!
# The surface of a side with a one-handle

Let a side of a three-manifold be a half-space in both balls of a neck.  Half of the neck completes
it to a side of the manifold with the neck.  The surface of this side is that of the given one with
a tube, which joins the discs in the two balls.

## Main results

* `FurtherNotions.KnotFloer.exists_isTube_isNeckSurface`: the surface with the tube.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KnotFloer

open FurtherProofs.RibbonDiagrams FurtherProofs.InvolutiveCobordism FloerAnalysis
open FloerAnalysis.MOV Bridge.Stable
open Canon hiding planeCoord

/-- A map of an open set into a surface is smooth when its composite with a smooth embedding is. -/
private theorem contMDiffOn_of_comp_isSmoothEmbedding {N : Canon.ClosedOrientedManifold 3}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {j : S → N.carrier}
    (hj : _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ j) {O : Set A} (hO : IsOpen O)
    {f : A → S} (hf : ContMDiffOn I (𝓡 3) ∞ (j ∘ f) O) : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ f O := fun x hx =>
  ((contMDiffAt_subtype_iff (U := (⟨O, hO⟩ : TopologicalSpace.Opens A)) (f := f) (x := ⟨x, hx⟩)).1
    (contMDiff_of_smoothEmbedding_comp hj (fun x : (⟨O, hO⟩ : TopologicalSpace.Opens A) =>
      contMDiffAt_subtype_iff.2 (hf.contMDiffAt (hO.mem_nhds x.2))) ⟨x, hx⟩)).contMDiffWithinAt

/-- The plane goes through the origin. -/
theorem planePoint_zero : planePoint 0 = 0 := by
  ext l
  fin_cases l <;> simp [planePoint]

/-- **The surface of a side with a one-handle.**  The surface of a side completed by half of a neck
is the surface of the side with a tube, if the side is a half-space in both balls of the neck. -/
theorem exists_isTube_isNeckSurface {M N : Canon.ClosedOrientedManifold 3} {U : Set M.carrier}
    (hU : IsFlatSide U) {i : N.carrier → M.carrier}
    {G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N.carrier}
    {b : Bool → EuclideanSpace ℝ (Fin 3) → M.carrier} (h : IsNeck i G b)
    (hi : ∀ x ∉ G '' ({0} ×ˢ univ), (_root_.Manifold.Orientation.ofOther N.orientation).PreservesAt
      (_root_.Manifold.Orientation.ofOther M.orientation) i x)
    (hb : ∀ c, ∀ y ∈ ball 0 1, b c y ∈ U ↔ y 0 < 0)
    {S₀ : Type} [TopologicalSpace S₀] [ChartedSpace ℂ S₀] [RiemannSurface S₀] [CompactSpace S₀]
    [ConnectedSpace S₀] {j : S₀ → M.carrier} (hemb₀ : Topology.IsEmbedding j)
    (hsm₀ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ j)
    (himm₀ : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) j x)) (hr₀ : range j = frontier U)
    (hor₀ : ∀ (x : S₀) (v : EuclideanSpace ℝ (Fin 3)),
      (∃ G : M.carrier → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G (j x) ∧
        (∀ᶠ y in nhds (j x), y ∈ U ↔ G y < 0) ∧
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) G (j x) v) →
      IsPositiveFrame (M.orientation.orient (j x)) fun i =>
        ![differential 𝓘(ℝ, ℂ) (𝓡 3) j x 1, differential 𝓘(ℝ, ℂ) (𝓡 3) j x Complex.I, v]
          (Fin.cast finrank_euclideanSpace_fin i))
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
    [Nonempty S] {j' : S → N.carrier} (hemb : Topology.IsEmbedding j')
    (hsm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ j')
    (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) j' x))
    (hr : range j' = frontier (neckSide i G U))
    (hor : ∀ (x : S) (v : EuclideanSpace ℝ (Fin 3)),
      (∃ F : N.carrier → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) F (j' x) ∧
        (∀ᶠ y in nhds (j' x), y ∈ neckSide i G U ↔ F y < 0) ∧
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) F (j' x) v) →
      IsPositiveFrame (N.orientation.orient (j' x)) fun i =>
        ![differential 𝓘(ℝ, ℂ) (𝓡 3) j' x 1, differential 𝓘(ℝ, ℂ) (𝓡 3) j' x Complex.I, v]
          (Fin.cast finrank_euclideanSpace_fin i)) :
    ∃ (f : OpenPartialHomeomorph S₀ S) (d : Bool → ℂ → S₀) (ν : ℝ × Circle → S), IsTube f d ν ∧
      (∀ c, ∀ z ∈ ball (0 : ℂ) 1, j (d c z) = b c (planePoint z)) ∧
      IsNeckSurface i G f ν U j (neckSide i G U) j' := by
  obtain ⟨k, hk, hik⟩ := h.exists_smoothInverse
  have := hemb.t2Space
  have := hemb₀.t2Space
  have hj : _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ j :=
    _root_.Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hsm₀ hemb₀.injective himm₀
  have hj' : _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ j' :=
    _root_.Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hsm hemb.injective himm
  have hpb : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → planePoint z ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun {z} hz => by rwa [mem_ball_zero_iff, norm_planePoint, ← mem_ball_zero_iff]
  -- the two discs
  choose ψ hψ hsrc htgt hval hsymm using fun c => HandleCalculus.exists_chart_of_injOn isOpen_ball
    (h.contMDiffOn_ball c) (h.injOn_ball c) (h.bijective_mfderiv_ball c)
  have hfU : ∀ c, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1, b c y ∈ frontier U ↔ y 0 = 0 :=
    fun c y hy => by
    have hψU : ∀ x ∈ (ψ c).source, x ∈ U ↔ ψ c x 0 < 0 := fun x hx => by
      obtain ⟨z, hz, rfl⟩ := hsrc c ▸ hx
      rw [hval c z hz, hb c z hz]
    have hm : b c y ∈ (ψ c).source := hsrc c ▸ mem_image_of_mem _ hy
    have h1 : ψ c (b c y) 0 = y 0 := by rw [hval c y hy]
    rw [← h1]
    exact ⟨apply_eq_zero_of_mem_frontier (L := fun p => p 0) (by fun_prop) hψU hm,
      mem_frontier_of_apply_eq_zero hψU hm⟩
  have hd : ∀ (c : Bool) (z : ℂ), ∃ x, z ∈ ball (0 : ℂ) 1 → j x = b c (planePoint z) :=
    fun c z => by
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · obtain ⟨x, hx⟩ := hr₀.ge ((hfU c _ (hpb hz)).2 rfl)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨Classical.arbitrary S₀, fun h' => absurd h' hz⟩
  choose d hd using hd
  -- the tube
  have hν : ∀ q : ℝ × Circle, ∃ x, q.1 ∈ Ioo (-1 : ℝ) 1 → j' x = G (q.1, equator q.2) := fun q => by
    by_cases hq : q.1 ∈ Ioo (-1 : ℝ) 1
    · obtain ⟨x, hx⟩ := hr.ge ((neck_mem_frontier_neckSide_iff h hb hq (equator q.2)).2 rfl)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨Classical.arbitrary S, fun h' => absurd h' hq⟩
  choose ν hν using hν
  have hdc : ∀ c, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (d c) (ball 0 1) := fun c =>
    contMDiffOn_of_comp_embedding hj isOpen_ball (((h.contMDiffOn_ball c).comp
      contDiff_planePoint.contMDiff.contMDiffOn fun z hz => hpb hz).congr fun z hz => hd c z hz)
  have hνc : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ ν (Ioo (-1) 1 ×ˢ univ) :=
    contMDiffOn_of_comp_isSmoothEmbedding hj' (isOpen_Ioo.prod isOpen_univ)
      ((h.contMDiffOn_neck.comp (contMDiff_fst.prodMk
        (contMDiff_equator.comp contMDiff_snd)).contMDiffOn fun q hq => ⟨hq.1, trivial⟩).congr
          fun q hq => hν q hq.1)
  -- the map
  have h0 : ∀ c, j (d c 0) = b c 0 := fun c =>
    (hd c 0 (mem_ball_self one_pos)).trans (by rw [planePoint_zero])
  have hcen : ∀ x ∈ (range fun c => d c 0)ᶜ, j x ∉ range fun c => b c 0 := by
    rintro x hx ⟨c, hc⟩
    exact hx ⟨c, hemb₀.injective ((h0 c).trans hc)⟩
  have hmid : ∀ y ∈ (range fun u => ν (0, u))ᶜ, j' y ∉ G '' ({0} ×ˢ univ) := by
    rintro y hy ⟨⟨_, v⟩, ⟨rfl, -⟩, hv⟩
    obtain ⟨u, rfl⟩ := exists_equator_eq ((neck_mem_frontier_neckSide_iff h hb (by norm_num) v).1
      (hv ▸ hr ▸ mem_range_self y))
    exact hy ⟨u, hemb.injective ((hν (0, u) (by norm_num)).trans hv)⟩
  have hfV {x : N.carrier} (hx : x ∉ G '' ({0} ×ˢ univ)) :=
    mem_frontier_neckSide_iff (U := U) h hx
  have hcl : IsClosed (range fun u => ν (0, u)) :=
    (isCompact_range (hνc.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      fun u => ⟨by norm_num, trivial⟩)).isClosed
  obtain ⟨f, hfs, hft, hf, hf', hfj⟩ := exists_openPartialHomeomorph_of_maps hj hj'
    (finite_range fun c => d c 0).isClosed.isOpen_compl hcl.isOpen_compl (F := k) (G := i)
    (fun x hx => by
      obtain ⟨-, h1, h2⟩ := hk _ (hcen x hx)
      obtain ⟨y, hy⟩ := hr.ge ((hfV h1).2 (by rw [h2, ← hr₀]; exact mem_range_self x))
      refine ⟨h2, y, ?_, hy⟩
      rintro ⟨u, rfl⟩
      exact h1 ⟨(0, equator u), ⟨rfl, trivial⟩, (hν (0, u) (by norm_num)).symm.trans hy⟩)
    (fun y hy => by
      obtain ⟨h1, h2⟩ := hik _ (hmid y hy)
      obtain ⟨x, hx⟩ := hr₀.ge ((hfV (hmid y hy)).1 (hr ▸ mem_range_self y))
      refine ⟨h2, x, ?_, hx⟩
      rintro ⟨c, rfl⟩
      exact h1 ⟨c, (h0 c).symm.trans hx⟩)
    (fun x hx => ((hk _ (hcen x hx)).1.comp x (hsm₀ x)).contMDiffWithinAt)
    (fun y hy => ((h.isLocalDiffeomorphOn ⟨j' y, hmid y hy⟩).contMDiffAt.comp y
      (hsm y)).contMDiffWithinAt)
  have hspec : ∀ x ∈ (range fun c => d c 0)ᶜ, j' (f x) ∉ G '' ({0} ×ˢ univ) ∧ i (j' (f x)) = j x :=
    fun x hx => hfj x hx ▸ (hk _ (hcen x hx)).2
  have hsmul : ∀ t : ℝ, ∀ u : Circle, planePoint (t * u) = t • (equator u).1 := fun t u => by
    ext l
    fin_cases l <;> simp [planePoint, equator]
  have hball : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u : Circle, (t * u : ℂ) ∈ ball (0 : ℂ) 1 := fun t ht u => by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ht.1.le]
    exact ht.2
  have hdinj : ∀ c, InjOn (d c) (ball 0 1) := fun c z hz w hw hzw => by
    have h1 := h.injOn_ball c (hpb hz) (hpb hw) (by rw [← hd c z hz, ← hd c w hw, hzw])
    rw [← planeCoord_planePoint z, h1, planeCoord_planePoint]
  have hddis : Disjoint (d true '' ball 0 1) (d false '' ball 0 1) := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    refine disjoint_left.1 h.disjoint_ball ⟨_, hpb hz, (hd true z hz).symm⟩ ⟨_, hpb hw, ?_⟩
    rw [← hd false w hw, hwz]
  have hdO : ∀ c, ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → d c z ∈ (range fun c => d c 0)ᶜ := by
    rintro c z hz hz0 ⟨c', hc⟩
    have h1 := mem_ball_self (x := (0 : ℂ)) one_pos
    cases c <;> cases c'
    · exact hz0 (hdinj _ h1 hz hc).symm
    · exact disjoint_left.1 hddis ⟨0, h1, rfl⟩ ⟨z, hz, hc.symm⟩
    · exact disjoint_left.1 hddis ⟨z, hz, rfl⟩ ⟨0, h1, hc⟩
    · exact hz0 (hdinj _ h1 hz hc).symm
  refine ⟨f, d, ν, ⟨hfs, hft, hf, hf', ?_, hdc, fun c v hv => ?_, hdinj, hddis, hνc, ?_, ?_⟩, hd,
    ⟨fun x hx => mem_neckSide_iff hx, fun v => neck_mem_neckSide_iff h hb (by norm_num) v,
      fun x hx => hspec x (hfs ▸ hx), fun t ht u v hv => ?_⟩⟩
  · have hz : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by simp; norm_num
    have hx : d true (1 / 2) ∈ f.source := hfs ▸ hdO true _ hz (by norm_num)
    refine isOrientationPreservingOn_of_isPreconnected f hf hf' ?_ hx ?_
    · rw [hfs, compl_eq_univ_sdiff]
      exact Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) (by simp) isOpen_univ
        isPreconnected_univ (fun _ _ => BoundarylessManifold.isInteriorPoint) (finite_range _)
    · obtain ⟨h3, h4, -⟩ := hk _ (hcen _ (hfs ▸ hx))
      refine det_mfderiv_pos_of_preservesAt (U := U) (V := neckSide i G U)
        ((hsm₀ _).mdifferentiableAt (by simp)) hsm
        ((hf.contMDiffAt (f.open_source.mem_nhds hx)).mdifferentiableAt (by simp)) ?_
        (h3.mdifferentiableAt (by simp))
        ((h.isLocalDiffeomorphOn ⟨_, h4⟩).contMDiffAt.mdifferentiableAt (by simp)) ?_ ?_ ?_
        (hi _ h4) (hor₀ _) (hor _) (exists_outward hU (hr₀ ▸ mem_range_self _))
      · filter_upwards [f.open_source.mem_nhds hx] with x hx using hfj x (hfs ▸ hx)
      · filter_upwards [(finite_range _).isClosed.isOpen_compl.mem_nhds (hcen _ (hfs ▸ hx))]
          with y hy using (hk y hy).2.2
      · filter_upwards [h.isClosed_middle.isOpen_compl.mem_nhds h4] with z hz using (hik z hz).2
      · filter_upwards [h.isClosed_middle.isOpen_compl.mem_nhds h4] with z hz
        exact mem_neckSide_iff hz
  · have hdm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (d c) v :=
      ((hdc c).contMDiffAt (isOpen_ball.mem_nhds hv)).mdifferentiableAt (by simp)
    have hm : j (d c v) ∈ (ψ c).source := by
      rw [hd c v hv, hsrc]
      exact mem_image_of_mem _ (hpb hv)
    have hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        (planeCoord ∘ ψ c ∘ j) (d c v) :=
      (contDiff_planeCoord.contMDiff.mdifferentiableAt (by simp)).comp _
        (((contMDiffAt_of_mem_maximalAtlas (hψ c) hm).mdifferentiableAt (by simp)).comp _
          ((hsm₀ _).mdifferentiableAt (by simp)))
    have he : (planeCoord ∘ ψ c ∘ j) ∘ d c =ᶠ[𝓝 v] id := by
      filter_upwards [isOpen_ball.mem_nhds hv] with z hz
      simp only [comp_apply, hd c z hz, hval c _ (hpb hz), planeCoord_planePoint, id_eq]
    have h1 := mfderiv_comp v hg hdm
    rw [he.mfderiv_eq, mfderiv_id] at h1
    have hinj : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (d c) v) :=
      LeftInverse.injective (g := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        (planeCoord ∘ ψ c ∘ j) (d c v)) fun w =>
          (DFunLike.congr_fun h1 w).symm
    exact ⟨hinj, (LinearMap.injective_iff_surjective (K := ℝ) (V := ℂ)).1 hinj⟩
  · rintro ⟨s, u⟩ hs ⟨t, v⟩ ht hst
    have h1 := h.injOn_neck (show (s, equator u) ∈ _ from ⟨hs.1, trivial⟩)
      (show (t, equator v) ∈ _ from ⟨ht.1, trivial⟩) (by
        rw [← hν (s, u) hs.1, ← hν (t, v) ht.1, hst])
    refine Prod.ext (show s = t from congrArg Prod.fst h1) (Subtype.ext ?_)
    exact congrArg (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      planeCoord q.2) h1
  · intro t ht u
    have hz := hball t ht u
    have hz0 : (t * u : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 ht.1.ne') (Circle.coe_ne_zero u)
    have key : ∀ c, ∀ s ∈ Ioo (-1 : ℝ) 1, s ≠ 0 → i (G (s, equator u)) = b c (t • (equator u).1) →
        f (d c (t * u)) = ν (s, u) := fun c s hs hs0 he => hemb.injective (by
      rw [hfj _ (hdO c _ hz hz0), hν (s, u) hs, hd c _ hz, hsmul, ← he,
        (hik _ (h.notMem_middle hs hs0 _)).2])
    exact ⟨key true t ⟨by linarith [ht.1], ht.2⟩ ht.1.ne' (h.apply_neck t ht _).1,
      key false (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (neg_ne_zero.2 ht.1.ne')
        (h.apply_neck t ht _).2⟩
  · rw [show v = equator u from Subtype.ext hv]
    exact hν (t, u) ht

end FurtherNotions.KnotFloer
end
