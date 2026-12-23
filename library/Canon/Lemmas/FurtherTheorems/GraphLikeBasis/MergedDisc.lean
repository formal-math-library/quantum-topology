/-
Discs that meet in an arc.
-/
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PlaneImage
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.SubGraph
import Canon.Lemmas.Skein.StripGraph.Cells
import Canon.Lemmas.Surface.DiscClassification
import Canon.Lemmas.Surface.UnionDisc

/-!
# Discs that meet in an arc

* `FurtherTheorems.GraphLikeBasis.nonempty_homeomorph_union`: two closed discs that meet exactly in an
  arc of their boundary circles form a closed disc.
* `FurtherTheorems.GraphLikeBasis.nonempty_homeomorph_union_strip`: in a surface a closed disc and a
  strip that meets it in one of its ends form a closed disc.
* `FurtherTheorems.GraphLikeBasis.nonempty_homeomorph_disc_strip_disc`: in a banded graph an edge that
  is no loop and its two vertices form a closed disc.
-/

open scoped Manifold ContDiff Topology
open Set Metric Surface

namespace FurtherTheorems.GraphLikeBasis

variable {X : Type*} [TopologicalSpace X]

/-- An arc on the boundary of a disc and the rest of the boundary form a closed chain. -/
theorem exists_isMarked_of_arc {D : Set X} (e : ↥D ≃ₜ closedBall (0 : ℂ) 1)
    {c : C(unitInterval, X)} (hc : Function.Injective c) (hcD : range c ⊆ D)
    (hp : ∀ a : ↥D, (a : X) ∈ range c → ¬ IsPlanarAt a) : ∃ c', IsMarked D [c, c'] 0 0 := by
  have hnorm : ∀ a : ↥D, ¬ IsPlanarAt a ↔ ‖(e a : ℂ)‖ = 1 := fun a => by
    rw [← not_isPlanarAt_closedBall_iff, isPlanarAt_homeomorph_iff]
  let γ : C(unitInterval, ℂ) := ⟨fun s => e ⟨c s, hcD ⟨s, rfl⟩⟩, by fun_prop⟩
  have hγ : Function.Injective γ := fun s s' h => hc (Subtype.ext_iff.1
    (e.injective (Subtype.ext h)))
  have hγJ : range γ ⊆ sphere 0 1 := by
    rintro _ ⟨s, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    exact (hnorm _).1 (hp _ ⟨s, rfl⟩)
  obtain ⟨A', ⟨δ, hδ, hδi, rfl, hδ0, hδ1⟩, hu, hi⟩ :=
    (Jordan.isJordanCurve_sphere one_pos).exists_arc_compl
      (Jordan.IsArc.of_path ⟨γ, rfl, rfl⟩ hγ) hγJ
  have hδJ : ∀ s : unitInterval, ‖δ (unitInterval.symm s)‖ = 1 := fun s =>
    mem_sphere_zero_iff_norm.1 (hu.subset (Or.inr ⟨_, (unitInterval.symm s).2, rfl⟩))
  let δ' : unitInterval → closedBall (0 : ℂ) 1 := fun s =>
    ⟨δ (unitInterval.symm s), mem_closedBall_zero_iff.2 (hδJ s).le⟩
  have hδ' : Continuous δ' := Continuous.subtype_mk (hδ.comp_continuous (by fun_prop)
    fun s => (unitInterval.symm s).2) _
  let c' : C(unitInterval, X) := ⟨fun s => e.symm (δ' s), by fun_prop⟩
  have hend : ∀ s t, c s = c' t → γ s = δ (unitInterval.symm t) := fun s t h => by
    have h1 : (⟨c s, hcD ⟨s, rfl⟩⟩ : D) = e.symm (δ' t) := Subtype.ext h
    show (e ⟨c s, hcD ⟨s, rfl⟩⟩ : ℂ) = _
    rw [h1, e.apply_symm_apply]
  have hend' : ∀ s t, γ s = δ (unitInterval.symm t) → c s = c' t := fun s t h => by
    have h1 : e ⟨c s, hcD ⟨s, rfl⟩⟩ = δ' t := Subtype.ext h
    show _ = (e.symm (δ' t) : X)
    rw [← h1, e.symm_apply_apply]
  refine ⟨c', ⟨isOfType_closedBall_complex.of_homeomorph e.symm, isClosedChain_iff.2
    ⟨le_rfl, fun i hi => ?_, fun i hi => ?_, ?_, fun i j hij hj s t hst => ?_⟩, ?_, ?_⟩⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by simp at hi; omega
    · exact hc
    · intro s s' h
      have h1 : δ' s = δ' s' := e.symm.injective (Subtype.ext h)
      exact unitInterval.symm_bijective.injective (Subtype.ext
        (hδi (unitInterval.symm s).2 (unitInterval.symm s').2 (congrArg Subtype.val h1)))
  · obtain rfl : i = 0 := by simp at hi; omega
    exact hend' 1 0 (by simpa using hδ1.symm)
  · exact (hend' 0 1 (by simpa using hδ0.symm)).symm
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by simp at hj; omega
    have h1 := hend s t hst
    have hinj : ∀ r : unitInterval, δ (unitInterval.symm t) = δ r → unitInterval.symm t = r :=
      fun r h => Subtype.ext (hδi (unitInterval.symm t).2 r.2 h)
    rcases hi.subset ⟨⟨s, rfl⟩, h1 ▸ ⟨_, (unitInterval.symm t).2, rfl⟩⟩ with h | h
    · refine Or.inr ⟨hγ h, ?_, rfl, rfl⟩
      simpa using hinj 0 (h1.symm.trans (h.trans hδ0.symm))
    · refine Or.inl ⟨hγ h, ?_, rfl⟩
      simpa using hinj 1 (h1.symm.trans (h.trans hδ1.symm))
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hcD, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact (e.symm (δ' s)).2
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left] at ha
    rcases ha with ha | ⟨s, hs⟩
    · exact hp a ha
    · rw [hnorm, show a = e.symm (δ' s) from Subtype.ext hs.symm, e.apply_symm_apply]
      exact hδJ s

variable [T2Space X]

/-- **Two discs that meet in an arc.**  If two closed discs meet exactly in an arc that lies on the
boundary circles of both, their union is a closed disc. -/
theorem nonempty_homeomorph_union {A D : Set X}
    (hA : Nonempty (↥A ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hD : Nonempty (↥D ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
    {c : ℝ → X} (hc : ContinuousOn c (Icc (-1) 1)) (hi : InjOn c (Icc (-1) 1))
    (hAD : A ∩ D = c '' Icc (-1) 1) (hpA : ∀ x (hx : x ∈ A), x ∈ D → ¬ IsPlanarAt (⟨x, hx⟩ : ↥A))
    (hpD : ∀ x (hx : x ∈ D), x ∈ A → ¬ IsPlanarAt (⟨x, hx⟩ : ↥D)) :
    Nonempty (↥(A ∪ D) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  obtain ⟨eA⟩ := hA
  obtain ⟨eD⟩ := hD
  have hm : ∀ s : unitInterval, 2 * (s : ℝ) - 1 ∈ Icc (-1 : ℝ) 1 := fun s =>
    ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  let γ : C(unitInterval, X) := ⟨fun s => c (2 * s - 1), hc.comp_continuous (by fun_prop) hm⟩
  have hγ : Function.Injective γ := fun s s' h => by
    have h1 := hi (hm s) (hm s') h
    exact Subtype.ext (by linarith)
  have hr : A ∩ D = range γ := by
    rw [hAD]
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨(t + 1) / 2, by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      show c (2 * ((t + 1) / 2) - 1) = c t
      ring_nf
    · rintro ⟨s, rfl⟩
      exact ⟨_, hm s, rfl⟩
  have hr' : range (reverseArc γ) = range γ := range_reverseArc γ
  obtain ⟨P, hP⟩ := exists_isMarked_of_arc (eA.trans closedBallComplexHomeomorphEuclidean.symm) hγ
    (fun x hx => (hr.superset hx).1) fun a ha => hpA a a.2 (hr.superset ha).2
  obtain ⟨Q, hQ⟩ := exists_isMarked_of_arc (eD.trans closedBallComplexHomeomorphEuclidean.symm)
    (c := reverseArc γ) (hγ.comp unitInterval.symm_bijective.injective)
    (fun x hx => (hr.superset (hr' ▸ hx)).2) fun a ha => hpD a a.2 (hr.superset (hr' ▸ ha)).1
  exact (hP.union_disc hQ hr).isOfType.nonempty_homeomorph_closedBall

/-- In an embedded closed disc the points off the open disc are not planar. -/
theorem not_isPlanarAt_of_notMem_ball {φ : ℂ → X} (hφ : ContinuousOn φ (closedBall 0 1))
    (hi : InjOn φ (closedBall 0 1)) {D : Set X} (hD : φ '' closedBall 0 1 = D) {x : X} (hx : x ∈ D)
    (hx' : x ∉ φ '' ball 0 1) : ¬ IsPlanarAt (⟨x, hx⟩ : ↥D) := by
  subst hD
  obtain ⟨a, ha, rfl⟩ := hx
  rw [BordismPresentation.Markings.isPlanarAt_image_iff (isCompact_closedBall 0 1) hφ hi ha,
    interior_closedBall _ one_ne_zero]
  exact fun h => hx' ⟨a, h, rfl⟩

section Graph

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {nV nE : ℕ} (G : Skein.StripGraph F nV nE)

omit [T2Space F] in
/-- An edge that is no loop meets the disc of one of its vertices in one of its ends. -/
theorem strip_inter_disc_ends {e : Fin nE} {b : Bool} (h : G.ends e b ≠ G.ends e !b) :
    G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ G.disc (G.ends e b) =
      (fun s => G.strip e (if b then 1 else 0, s)) '' Icc (-1) 1 := by
  rw [G.strip_inter_disc]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨b', hb', s, hs, rfl⟩
    obtain rfl : b' = b := by
      rcases Bool.eq_or_eq_not b' b with rfl | rfl
      exacts [rfl, (h hb'.symm).elim]
    exact ⟨s, hs, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨b, rfl, s, hs, rfl⟩

/-- **A disc and a strip.**  In a surface a closed disc and a strip that meets it exactly in one of
its ends form a closed disc. -/
theorem nonempty_homeomorph_union_strip {B : Set F}
    (hB : Nonempty (↥B ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) {φ : ℝ × ℝ → F}
    (hφ : ContinuousOn φ (Icc 0 1 ×ˢ Icc (-1) 1)) (hi : InjOn φ (Icc 0 1 ×ˢ Icc (-1) 1)) {b : Bool}
    (h : B ∩ φ '' (Icc 0 1 ×ˢ Icc (-1) 1) = (fun s => φ (if b then 1 else 0, s)) '' Icc (-1) 1) :
    Nonempty (↥(B ∪ φ '' (Icc 0 1 ×ˢ Icc (-1) 1)) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hmem : ∀ s ∈ Icc (-1 : ℝ) 1,
      ((if b then 1 else 0, s) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun s hs => ⟨by cases b <;> simp, hs⟩
  obtain ⟨e, he⟩ := exists_homeomorph_rectangle_closedBall (zero_lt_one' ℝ)
    (show (-1 : ℝ) < 1 by norm_num)
  have : CompactSpace (Icc 0 1 ×ˢ Icc (-1) 1 : Set (ℝ × ℝ)) :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  let Φ : (Icc 0 1 ×ˢ Icc (-1) 1 : Set (ℝ × ℝ)) ≃ₜ ↥(φ '' (Icc 0 1 ×ˢ Icc (-1) 1)) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn φ _ hi)
      (hφ.domRestrict.subtype_mk _)
  refine nonempty_homeomorph_union hB ⟨(Φ.symm.trans e).trans closedBallComplexHomeomorphEuclidean⟩
    (hφ.comp (by fun_prop) hmem) (fun s hs s' hs' hss => congrArg Prod.snd
      (hi (hmem s hs) (hmem s' hs') hss)) h (fun x hx hx' hp => ?_) fun x hx hx' => ?_
  · obtain ⟨s, hs, rfl⟩ := h.subset ⟨hx, hx'⟩
    have hB' := IsPlanarAt.mem_nhds_of_subtype hx
      ⟨chartAt (EuclideanSpace ℝ (Fin 2)) _, mem_chart_source _ _⟩ hp
    have hne : (𝓝[Ioo (0 : ℝ) 1] (if b then 1 else 0)).NeBot := by
      cases b
      · exact left_nhdsWithin_Ioo_neBot one_pos
      · exact right_nhdsWithin_Ioo_neBot one_pos
    have hlim : Filter.Tendsto (fun t : ℝ => φ (t, s)) (𝓝[Ioo (0 : ℝ) 1] (if b then 1 else 0))
        (𝓝 (φ (if b then 1 else 0, s))) :=
      ((hφ _ (hmem s hs)).comp (f := fun t : ℝ => (t, s)) (by fun_prop)
        fun t ht => ⟨Ioo_subset_Icc_self ht, hs⟩)
    obtain ⟨t, ht, ht'⟩ := ((hlim.eventually hB').and self_mem_nhdsWithin).exists
    have hts : (t, s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨ht'.1.le, ht'.2.le⟩, hs⟩
    obtain ⟨s', hs', hss⟩ := h.subset ⟨ht, _, hts, rfl⟩
    have h1 : (if b then 1 else 0 : ℝ) = t := congrArg Prod.fst (hi (hmem s' hs') hts hss)
    cases b
    exacts [ht'.1.ne h1, ht'.2.ne' h1]
  · obtain ⟨s, hs, rfl⟩ := h.subset ⟨hx', hx⟩
    have h1 : (⟨_, hx⟩ : ↥(φ '' (Icc 0 1 ×ˢ Icc (-1) 1))) = Φ ⟨_, hmem s hs⟩ := rfl
    rw [h1, isPlanarAt_homeomorph_iff, ← isPlanarAt_homeomorph_iff e, not_isPlanarAt_closedBall_iff,
      ← he]
    cases b <;> simp

/-- **An edge and its vertices.**  In a banded graph an edge that is no loop and its two vertices
form a closed disc. -/
theorem nonempty_homeomorph_disc_strip_disc {e : Fin nE} {b : Bool}
    (h : G.ends e b ≠ G.ends e !b) :
    Nonempty (↥(G.disc (G.ends e b) ∪ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪
      G.disc (G.ends e !b)) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hdisc : ∀ v x (hx : x ∈ G.disc v), x ∈ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) →
      ¬ IsPlanarAt (⟨x, hx⟩ : ↥(G.disc v)) := fun v x hx hxe => by
    obtain ⟨φ, hφ, hi, hD, hd⟩ := G.exists_disc_param v
    exact not_isPlanarAt_of_notMem_ball hφ hi hD hx fun h => disjoint_left.1 (hd e) h hxe
  have hstrip : ∀ v x (hx : x ∈ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)), x ∈ G.disc v →
      ¬ IsPlanarAt (⟨x, hx⟩ : ↥(G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1))) := fun v x hx hxv => by
    obtain ⟨φ, hφ, hi, hD, hb⟩ := G.exists_strip_param e
    refine not_isPlanarAt_of_notMem_ball hφ hi hD hx fun h => ?_
    obtain ⟨q, hq, rfl⟩ := hb.subset h
    obtain ⟨b, -, hb⟩ := G.exists_end_of_strip_mem_disc
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hq) hxv
    have := hq.1
    cases b <;> simp at hb <;> linarith [this.1, this.2]
  have hmem : ∀ b' : Bool, ∀ s ∈ Icc (-1 : ℝ) 1,
      ((if b' then 1 else 0, s) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun b' s hs => ⟨by cases b' <;> simp, hs⟩
  have hc : ∀ b' : Bool, ContinuousOn (fun s : ℝ => G.strip e (if b' then 1 else 0, s))
      (Icc (-1) 1) := fun b' =>
    (G.contMDiffOn_strip e).continuousOn.comp (by fun_prop) (hmem b')
  have hi : ∀ b' : Bool, InjOn (fun s : ℝ => G.strip e (if b' then 1 else 0, s))
      (Icc (-1) 1) := fun b' s hs s' hs' hss => congrArg Prod.snd
    (G.strip_injective e e _ (hmem b' s hs) _ (hmem b' s' hs') hss).2
  have hS : Nonempty (↥(G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    obtain ⟨φ, hφ, hφi, hD, -⟩ := G.exists_strip_param e
    obtain ⟨ψ, -⟩ := BordismPresentation.Markings.exists_homeomorph_image (isCompact_closedBall 0 1)
      hφ hφi
    exact hD ▸ ⟨ψ.symm.trans closedBallComplexHomeomorphEuclidean⟩
  have hdd := G.disjoint_disc _ _ h
  refine nonempty_homeomorph_union (nonempty_homeomorph_union (G.disc_homeomorph _) hS (hc b)
    (hi b) (by rw [inter_comm, strip_inter_disc_ends G h]) (hdisc _) (hstrip _))
    (G.disc_homeomorph _) (hc !b) (hi !b) ?_ (fun x hx hx' => ?_) fun x hx hx' => ?_
  · rw [union_inter_distrib_right, hdd.inter_eq, empty_union,
      strip_inter_disc_ends G (by simpa using h.symm)]
  · have hxd := disjoint_right.1 hdd hx'
    rw [isPlanarAt_union_iff_right (isCompact_disc G _).isClosed (hx.resolve_left hxd) hxd]
    exact hstrip _ x _ hx'
  · exact hdisc _ x hx (hx'.resolve_left (disjoint_right.1 hdd hx))

end Graph

end FurtherTheorems.GraphLikeBasis
