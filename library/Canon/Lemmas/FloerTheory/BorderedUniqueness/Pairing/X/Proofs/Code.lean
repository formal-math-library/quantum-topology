/-
The code of the capped diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Proofs.CodeArcs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Proofs.CodePoints
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Proofs.Regions
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Proofs.CodeMarked
import Canon.Lemmas.FloerTheory.DiagonalPiece.Regions

/-!
# The code of the capped diagram

The charts, crossings, arcs and regions of the capped diagram show the reflected code capped by the
diagonal piece, and the regions away from the base point are discs with a corner.

## Main results

* `FloerTheory.BorderedUniqueness.exists_cappedCode`: the code, its transverse crossings and the
  regions.
-/

open scoped Manifold ContDiff Real
open Set Metric Topology Function BorderedFloer BorderedFloer.CodeGluing BorderedFloer.Gluing
  BorderedFloer.PointedMatchedCircle BorderedFloer.CurvePairing HeegaardFloer
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.DiagonalPiece (oldPoint marked IsMarkedCell IsOuterCell)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M} {o : Manifold.Orientation (𝓡∂ 3) M}
  {H : AnalyticBorderedDiagram torusCircle} {γ : Fin 2 → Circle → H.Surface} {m : ℕ} {p₀ : Fin m}
  {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4} {low₀ : Fin m → Fin H.alphaCount ⊕ Fin 2}
  {up₀ : Fin m → Fin (H.alphaCount + 1)} {P₀ : Finset (Fin m × ZMod 4)} {pt₀ : Fin m → H.Surface}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {w₀ : H.Surface}

/-- **A region with a corner of one code has a corner of any other.** -/
theorem exists_cornerSet_subset_region
    (h₀ : IsBorderedCodeAt univ H.alpha (fun j => H.beta (j.cast (add_comm _ _))) γ p₀ edge₀ low₀
      up₀ P₀ pt₀ c w₀) {m' : ℕ} {p₀' : Fin m'} {edge' : Fin m' × ZMod 4 → Fin m' × ZMod 4}
    {low' : Fin m' → Fin H.alphaCount ⊕ Fin 2} {up' : Fin m' → Fin (H.alphaCount + 1)}
    {P' : Finset (Fin m' × ZMod 4)} {pt' : Fin m' → H.Surface}
    {c' : Fin m' → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {w' : H.Surface}
    (h' : IsBorderedCodeAt univ H.alpha (fun j => H.beta (j.cast (add_comm _ _))) γ p₀' edge' low'
      up' P' pt' c' w') {x : H.Surface} {d' : Fin m' × ZMod 4}
    (hd' : cornerSet (c' d'.1) d'.2 ⊆ region univ (((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) ∪
      ⋃ j : Fin (H.alphaCount + 1), range (H.beta (j.cast (add_comm _ _)))) x) :
    ∃ d : Fin m × ZMod 4, cornerSet (c d.1) d.2 ⊆
      region univ (((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) ∪
        ⋃ j : Fin (H.alphaCount + 1), range (H.beta (j.cast (add_comm _ _)))) x := by
  set K₀ : Set H.Surface := ((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) ∪
    ⋃ j : Fin (H.alphaCount + 1), range (H.beta (j.cast (add_comm _ _)))
  obtain ⟨p, hp⟩ : pt' d'.1 ∈ range pt₀ :=
    (h₀.1.2.2.2 _).2 ((h'.1.2.2.2 _).1 (mem_range_self _))
  obtain ⟨ht, hct, hax⟩ := h₀.2.2.1 p
  obtain ⟨ht', hct', -⟩ := h'.2.2.1 d'.1
  have h0' : (0 : ℂ) ∈ (c' d'.1).target := ht' ▸ mem_ball_self one_pos
  have he : (c' d'.1).symm 0 = (c p).symm 0 := Subtype.ext (hct'.trans (hp.symm.trans hct.symm))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
    ((c' d'.1).continuousOn_symm.isOpen_inter_preimage (c' d'.1).open_target (c p).open_source) 0
    ⟨h0', show (c' d'.1).symm 0 ∈ (c p).source from
      he ▸ (c p).map_target (ht ▸ mem_ball_self one_pos)⟩
  obtain ⟨v, hv, hvδ⟩ := Manifold3.exists_mem_sector_inter_ball d'.2 hδ
  obtain ⟨-, hsrc⟩ := hball hvδ
  set q := (c' d'.1).symm v
  have hqx : (q : H.Surface) ∈ region univ K₀ x := hd' ⟨v, hv, rfl⟩
  have hq : (q : H.Surface) ∉ K₀ := (connectedComponentIn_subset _ _ hqx).2
  set u := c p q
  have hu : u ∈ ball (0 : ℂ) 1 := ht ▸ (c p).map_source hsrc
  have hqu : ((c p).symm u : (univ : Set H.Surface)) = q := (c p).left_inv hsrc
  obtain ⟨h1, h2, h3, -⟩ := hax u hu
  rw [hqu] at h1 h2
  have hne : u.re ≠ 0 ∧ u.im ≠ 0 := by
    by_cases h : p = p₀
    · rw [if_pos h] at h1 h2
      exact ⟨fun h' => hq (.inl (.inr (mem_iUnion.2 ⟨1, h2.2 h'⟩))),
        fun h' => hq (.inl (.inr (mem_iUnion.2 ⟨0, h1.2 h'⟩)))⟩
    · rw [if_neg h] at h1 h2
      exact ⟨fun h' => hq (.inr (h2.2 h')), fun h' => hq (.inl (h1.2 h'))⟩
  obtain ⟨j, hj⟩ := Manifold3.exists_mem_sector (mem_ball_zero_iff.1 hu) hne.1 hne.2
  refine ⟨(p, j), ?_⟩
  have hconn : IsPreconnected (cornerSet (c p) j) :=
    (Manifold3.convex_sector j).isPreconnected.image _
      (continuous_subtype_val.comp_continuousOn ((c p).continuousOn_symm.mono
        (ht ▸ Manifold3.sector_subset_ball j)))
  refine (hconn.subset_connectedComponentIn (x := (q : H.Surface)) ⟨u, hj, congrArg Subtype.val hqu⟩
    (F := univ \ K₀) ?_).trans (connectedComponentIn_eq hqx).ge
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨mem_univ _, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hax z (Manifold3.sector_subset_ball j hz)
  have hre := Manifold3.re_ne_zero_of_mem_sector hz
  have him := Manifold3.im_ne_zero_of_mem_sector hz
  by_cases h : p = p₀
  · rintro (hA | hB)
    · exact (h3 h hA).elim him hre
    · exact h4 h hB
  · rw [if_neg h] at h1 h2
    rintro (hA | hB)
    exacts [him (h1.1 hA), hre (h2.1 hB)]

variable {e : H.Surface → M} {Hα Hβ : Set M} {turn : ℝ → ℝ}
  {Κ : torusCircle.Surface × ℝ → M} {push : M → M}
  {a : Fin (H.alphaCount + 1) → Circle → M} {b : Fin (H.alphaCount + 1 + 1) → Circle → M}
  {l : Fin 2 → Circle → M} {cT : OpenPartialHomeomorph ((𝓡∂ 3).boundary M) ℂ}
  {cH : OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {N : Circle × ℝ → M}
  (hK : IsCapping φ o e Hα Hβ turn Κ push a b l (c p₀) cT cH N)
  (hγ : ∀ s, range (γ s) = range (H.arc s))
  (h₀ : IsBorderedCodeAt univ H.alpha (fun j => H.beta (j.cast (add_comm _ _))) γ p₀ edge₀ low₀
    up₀ P₀ pt₀ c w₀)
  (hpc : H.puncture = pt₀ p₀)

include hK hγ h₀ hpc

/-- **The code of the capped diagram, its crossings and its regions.** -/
theorem exists_cappedCode (hedge : (∀ d, edge₀ (edge₀ d) = d) ∧ ∀ d, edge₀ d ≠ d)
    (hdisc : ∀ x ∉ ((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) ∪
        ⋃ j : Fin (H.alphaCount + 1), range (H.beta (j.cast (add_comm _ _))),
      w₀ ∉ region univ (((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) ∪
        ⋃ j : Fin (H.alphaCount + 1), range (H.beta (j.cast (add_comm _ _)))) x →
      Nonempty (region univ (((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) ∪
        ⋃ j : Fin (H.alphaCount + 1), range (H.beta (j.cast (add_comm _ _)))) x ≃ₜ
          ball (0 : ℂ) 1) ∧
      ∃ d : Fin m × ZMod 4, cornerSet (c d.1) d.2 ⊆
        region univ (((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) ∪
          ⋃ j : Fin (H.alphaCount + 1), range (H.beta (j.cast (add_comm _ _)))) x) :
    let S : Set M := push '' (e '' {H.puncture}ᶜ ∪
      torusParametrisation φ '' Surface.markedComplement torusCircle)
    let K : Set M := ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)
    ∃ (pt : Fin (m + 8) → M) (cc : Fin (m + 8) → OpenPartialHomeomorph S ℂ),
      IsBorderedCodeAt S a b l (oldPoint p₀) (DiagonalPiece.edge p₀ edge₀)
        (DiagonalPiece.low up₀) (DiagonalPiece.up low₀) (marked p₀ P₀) pt cc (push (e w₀)) ∧
      (∃ f, Manifold3.IsCrossingChart S (range (l 0)) (range (l 1)) (l 0 1) f) ∧
      (∀ y ∈ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∩ ⋃ j, range (b j), y ≠ l 0 1 ∧
        ∃ f, Manifold3.IsCrossingChart S ((⋃ i, range (a i)) ∪ ⋃ s, range (l s))
          (⋃ j, range (b j)) y f) ∧
      ∀ y ∈ S \ K, push (e w₀) ∉ region S K y →
        Nonempty (region S K y ≃ₜ ball (0 : ℂ) 1) ∧
          ∃ d : Fin (m + 8) × ZMod 4, cornerSet (cc d.1) d.2 ⊆ region S K y := by
  intro S K
  set K₀ : Set H.Surface := ((⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) ∪
    ⋃ j : Fin (H.alphaCount + 1), range (H.beta (j.cast (add_comm _ _))) with hK₀
  suffices key : ∃ cc : Fin (m + 8) → OpenPartialHomeomorph
      (sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N) ℂ,
      IsCappedCharts φ e push p₀ c cT cH N cc by
    obtain ⟨cc, hcc⟩ := key
    obtain ⟨hpts, honc⟩ := cappedPoint_spec hK hγ h₀
    have hax := cappedCharts_axes hK hcc hγ h₀
    have hctr := hcc.centre_eq hK fun p => (h₀.2.2.1 p).2.1
    obtain ⟨hbase, hcells⟩ := cappedBaseRegion hK hγ h₀
    set pt := cappedPoint φ e push p₀ pt₀
    rw [← hK.sewn_eq] at hbase hcells
    have hS : S = sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N :=
      hK.sewn_eq.symm
    rw [hS]
    have hmarked := cappedCharts_marked hK hcc h₀ (fun x hx => (hbase x hx).2)
      fun d x hx => (hcells d x hx).2
    refine ⟨pt, cc, ⟨hpts, honc, fun z => ⟨hcc.target z, hctr z, hax z⟩,
      cappedCharts_rays hK hcc, areCoherentlyOriented_cappedCharts hK hcc h₀.2.2.2.2.1,
      fun d => ⟨DiagonalPiece.edge_edge hedge.1 d, DiagonalPiece.edge_ne hedge.2 d, ?_⟩,
      (hmarked (oldPoint p₀, 0)).1 ((DiagonalPiece.mem_marked_extra 0).2 rfl), hmarked⟩,
      ?_, ?_, ?_⟩
    · obtain ⟨f, hf, h0, h1, hin, hr, hr', hpush⟩ := cappedArc hK hγ h₀ hcc d
      refine ⟨f, hf, h0.trans (hctr _), h1.trans (hctr _), hin, hr, hr', hpush⟩
    · refine ⟨cc (oldPoint p₀), hcc.target _, (hctr _).trans hpts.2.1, fun w hw => ?_⟩
      obtain ⟨h1, h2, -, -⟩ := hax (oldPoint p₀) w hw
      rw [if_pos rfl] at h1 h2
      exact ⟨h1, h2⟩
    · intro y hy
      obtain ⟨z, rfl⟩ := (hpts.2.2.2 y).2 (Or.inr hy)
      have hz : z ≠ oldPoint p₀ := fun h => hpts.2.2.1 (h ▸ hy.2)
      refine ⟨fun h => hz (hpts.1 (h.trans hpts.2.1.symm)), cc z, hcc.target _, hctr _,
        fun w hw => ?_⟩
      obtain ⟨h1, h2, -, -⟩ := hax z w hw
      rw [if_neg hz] at h1 h2
      exact ⟨h1, h2⟩
    · intro y hy hwy
      have hd := cappedRegion_disc hK hγ h₀ fun x hx hw => (hdisc x hx hw).1
      rw [← hK.sewn_eq] at hd
      obtain ⟨hball, hcorner⟩ := hd y hy hwy
      refine ⟨hball, ?_⟩
      -- a corner in the region: its points reach the corner's chart
      have hcorner' : ∀ z j, ∀ v ∈ sector j,
          (((cc z).symm v : sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N)
            : M) ∈ region _ K y → cornerSet (cc z) j ⊆ region _ K y := fun z j v hv hm => by
        have hconn : IsPreconnected (cornerSet (cc z) j) :=
          (Manifold3.convex_sector j).isPreconnected.image _
            (continuous_subtype_val.comp_continuousOn ((cc z).continuousOn_symm.mono
              (hcc.target z ▸ Manifold3.sector_subset_ball j)))
        refine (hconn.subset_connectedComponentIn ⟨v, hv, rfl⟩
          (F := sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N \ K) ?_).trans
            (connectedComponentIn_eq hm).ge
        rintro _ ⟨u, hu, rfl⟩
        refine ⟨Subtype.coe_prop _, ?_⟩
        obtain ⟨h1, h2, h3, h4⟩ := hax z u (Manifold3.sector_subset_ball j hu)
        have hre := Manifold3.re_ne_zero_of_mem_sector hu
        have him := Manifold3.im_ne_zero_of_mem_sector hu
        by_cases h : z = oldPoint p₀
        · rintro (hA | hB)
          · exact (h3 h hA).elim him hre
          · exact h4 h hB
        · rw [if_neg h] at h1 h2
          rintro (hA | hB)
          exacts [him (h1.1 hA), hre (h2.1 hB)]
      rcases hcorner with ⟨d, x, hx, hxy⟩ | ⟨x, hx, hxw, hxy, hno⟩
      · -- the region meets a cell away from the base point
        have hout : ¬IsOuterCell d := fun ho => hwy (by
          have hw' := (hcells d x hx).2.2 (Or.inl ho)
          have he := (connectedComponentIn_eq hxy).trans (connectedComponentIn_eq hw').symm
          show push (e w₀) ∈ connectedComponentIn _ y
          rw [he]
          exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hw'⟩))
        obtain ⟨⟨q, j⟩, hqj⟩ := DiagonalPiece.exists_corner d hout
        obtain ⟨ε, hε, h⟩ := hcc.piece_apply hK (P := Sum.inl q) (by simp)
        obtain ⟨v, hv, -⟩ := Manifold3.exists_mem_sector_inter_ball j one_pos
        obtain ⟨-, he⟩ := h v (Manifold3.sector_subset_ball j hv)
        obtain ⟨x', hx', hxx'⟩ := exists_mem_pictureCell_of_mem_sector (Sum.inl q) j ((ε : ℂ) * v)
          (by simpa [Complex.real_smul] using Manifold3.smul_mem_sector hv hε.1 hε.2)
        rw [show pointCell (Sum.inl q) j = d from hqj] at hx'
        refine ⟨(piecePoint p₀ (Sum.inl q), j), hcorner' _ j v hv ?_⟩
        rw [he, (apply_eq_iff_isTranslate hK.bordered _ _).2 (isTranslate_pushOut hxx')]
        -- a cell is connected off the curves
        have hsub : (fun x => push (φ (pushOut x))) '' pictureCell d ⊆
            sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N \ K :=
          image_subset_iff.2 fun x hx => (hcells d x hx).1
        refine (((isPreconnected_pictureCell d).image _ ?_).subset_connectedComponentIn
          (mem_image_of_mem _ hx) hsub).trans (connectedComponentIn_eq hxy).ge
          (mem_image_of_mem _ hx')
        have hz : ∀ x ∈ pictureCell d, ¬IsTranslate x 0 := fun x hx h =>
          disjoint_left.1 (disjoint_pictureCell d) hx (mem_iUnion.2 ⟨2,
            (h.mem_curveLine_iff 2).2 (mem_curveLine_two.2 ⟨0, by simp⟩)⟩)
        exact hK.isPush.isEmbedding.continuous.comp_continuousOn
          (hK.bordered.continuous.comp_continuousOn (continuousOn_pushOut.mono hz))
      · -- an old region without a corner at the puncture
        obtain ⟨⟨p, k⟩, hpk⟩ := (hdisc x hx fun h => hxw (by
          rw [show region univ K₀ w₀ = region univ K₀ x from (connectedComponentIn_eq h).symm]
          exact mem_connectedComponentIn ⟨mem_univ x, hx⟩)).2
        have hp : p ≠ p₀ := fun h => hno k (h ▸ hpk)
        obtain ⟨ε, hε, h⟩ := hcc.old_apply hK hp
        obtain ⟨v, hv, -⟩ := Manifold3.exists_mem_sector_inter_ball (-k) one_pos
        obtain ⟨-, he⟩ := h v (Manifold3.sector_subset_ball _ hv)
        refine ⟨(oldPoint p, -k), hcorner' _ _ v hv ?_⟩
        rw [he]
        have hin : (((c p).symm (mirror ((ε : ℂ) * v)) : (univ : Set H.Surface)) : H.Surface) ∈
            region univ K₀ x := hpk ⟨_, neg_neg k ▸ mirror_mem_sector
              (by simpa [Complex.real_smul] using Manifold3.smul_mem_sector hv hε.1 hε.2), rfl⟩
        have hne : region univ K₀ x ⊆ univ \ {centre cH} := fun u hu =>
          ⟨mem_univ u, fun e' => (connectedComponentIn_subset _ _ hu).2 (Or.inl (Or.inr
            (mem_iUnion.2 ⟨0, 1, by
              rw [← h₀.1.2.1, ← hpc, ← hK.centre_right]
              exact (mem_singleton_iff.1 e').symm⟩)))⟩
        refine ((isPreconnected_connectedComponentIn.image _
          (hK.seam.continuousOn_right.mono hne)).subset_connectedComponentIn
            (mem_image_of_mem _ (mem_connectedComponentIn ⟨mem_univ x, hx⟩))
            (image_subset_iff.2 fun u hu => ?_)).trans (connectedComponentIn_eq hxy).ge
          (mem_image_of_mem _ hin)
        exact (hbase u (connectedComponentIn_subset _ _ hu).2).1
  have hinj := h₀.1.1
  refine exists_cappedCharts hK (fun p => (h₀.2.2.1 p).1) fun p hp h => hp (hinj ?_)
  exact ((h₀.2.2.1 p).2.1.symm.trans h).trans (h₀.2.2.1 p₀).2.1

end FloerTheory.BorderedUniqueness
