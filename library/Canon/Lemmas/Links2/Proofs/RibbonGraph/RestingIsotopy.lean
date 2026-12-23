/-
Isotopies of ribbon diagrams at rest near the free ends as motions of ribbon graphs.
-/
import Canon.Bridge.Proofs.CGP.Graph.Isotopy
import Canon.Lemmas.Links2.Proofs.RibbonGraph.FreeEnds
import Canon.Lemmas.Links2.Proofs.RibbonGraph.TangleMotion

/-!
# Smooth isotopies at rest near the free ends are motions

A smooth isotopy of coloured ribbon diagrams over the square
(`Published2.RibbonIsotopy.IsSmoothIsotopy`) whose curves are at rest near the free ends is a motion
of ribbon graphs in the cube (`Canon.Skein.RibbonTangle.Motion`).  Its coupons stay upward, and by
`Published2.Links.RibbonGraph.exists_isRestingIsotopy` all motions of this kind come from isotopies.

## Main results

* `Published2.Links.RibbonGraph.IsRestingIsotopy.exists_motion`
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (CouponColour)
open Canon.Skein.RibbonTangle (Tangle Space Motion IsFreeEnd)
open RibbonGraphB (det3 cross3 level unitSquare openCube dirParam outward)
open RibbonGraphB.Diagram (Family)
open RibbonGraphB.Diagram.Realisation (loopIndex edgeIndex)
open RibbonSkein.OtherBridge (slabChart slabInv)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B : RibbonGraphB.Boundary V}

/-- Where the free ends of a family are at rest, so are their framing vectors. -/
theorem framing_free_eq (H : Family A B univ) {x : Fin H.graph.ribbons × Bool}
    (hx : H.graph.IsFree x) {s s' : ℝ}
    (h : H.strand x.1 (s, level x.2) = H.strand x.1 (s', level x.2)) :
    H.framing x.1 (s, level x.2) = H.framing x.1 (s', level x.2) := by
  obtain ⟨top, a, ha, -, -, h1, h2, -⟩ := (H.diagram s (mem_univ s)).free_end x hx
  obtain ⟨top', a', ha', -, -, h1', h2', -⟩ := (H.diagram s' (mem_univ s')).free_end x hx
  have h3 := h1.symm.trans (h.trans h1')
  simp only [Prod.mk.injEq] at h3
  obtain ⟨h4, h5, h6⟩ := h3
  obtain rfl : top = top' := by cases top <;> cases top' <;> simp [level] at h6 ⊢
  obtain rfl : a = a' := RibbonGraphB.Boundary.position_injective _ a ha a' ha' (Prod.ext h4 h5)
  exact h2.trans h2'.symm

/-- Near a free end at rest one vector lies on the band at all times. -/
theorem exists_free_side (H : Family A B univ) {x : Fin H.graph.ribbons × Bool}
    (hx : H.graph.IsFree x)
    (hrest : ∃ δ > 0, ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, |t - level x.2| < δ →
      H.strand x.1 (s, t) = H.strand x.1 (0, t))
    (hclamp : ∀ s, ∃ s' ∈ Icc (0 : ℝ) 1, ∀ t, H.framing x.1 (s, t) = H.framing x.1 (s', t)) :
    ∃ w : ℝ × ℝ × ℝ, ∃ δ > 0, ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, |t - level x.2| < δ →
      0 < det3 (H.framing x.1 (s, t)) ((H.diagram s (mem_univ s)).dirVel x.1 t) w := by
  obtain ⟨δ, hδ, hr⟩ := hrest
  have hlev : level x.2 ∈ Icc (0 : ℝ) 1 := RibbonGraphB.level_mem_Icc _
  have hF : ContDiff ℝ ∞ (H.framing x.1) :=
    contDiffOn_univ.1 (by simpa using H.framing_contDiffOn x.1)
  set D := H.diagram 0 (mem_univ 0)
  have hvel : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, |t - level x.2| < δ →
      (H.diagram s (mem_univ s)).dirVel x.1 t = D.dirVel x.1 t := fun s t ht htk => by
    have hn : {t : ℝ | |t - level x.2| < δ} ∈ 𝓝 t :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds htk
    have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ) t ht
    refine congrArg (outward (H.graph.dir x.1) • ·) ?_
    rw [← (((H.diagram s (mem_univ s)).strand_contDiff x.1).differentiable (by simp)
        t).derivWithin hu, ← ((D.strand_contDiff x.1).differentiable (by simp) t).derivWithin hu]
    refine Filter.EventuallyEq.derivWithin_eq ?_ (hr s t ht htk)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hn] with t' h1 h2 using hr s t' h1 h2
  set w := cross3 (H.framing x.1 (0, level x.2)) (D.dirVel x.1 (level x.2))
  have hpos : ∀ s, 0 < det3 (H.framing x.1 (s, level x.2)) (D.dirVel x.1 (level x.2)) w :=
    fun s => by
    rw [framing_free_eq H hx (s' := 0) (hr s _ hlev (by simpa using hδ))]
    exact RibbonGraphB.det3_cross3_pos
      (LinearIndependent.pair_symm_iff.1 (D.linearIndependent_dirVel x.1 hlev))
  have hcont : Continuous fun z : ℝ × ℝ =>
      det3 (H.framing x.1 (z.2, z.1)) (D.dirVel x.1 z.1) w := by
    have h1 : Continuous fun z : ℝ × ℝ => H.framing x.1 (z.2, z.1) :=
      hF.continuous.comp (by fun_prop)
    have h2 : Continuous fun z : ℝ × ℝ => deriv (D.strand x.1) z.1 :=
      ((D.strand_contDiff x.1).continuous_deriv (by simp)).comp continuous_fst
    have h3 : Continuous fun z : ℝ × ℝ => D.dirVel x.1 z.1 := h2.const_smul (outward _)
    have hdet : Continuous fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => det3 q.1 q.2 w := by
      unfold det3
      fun_prop
    exact hdet.comp (h1.prodMk h3)
  obtain ⟨δ', hδ', h⟩ := Metric.eventually_nhds_iff.1
    (isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun t s => 0 < det3 (H.framing x.1 (s, t)) (D.dirVel x.1 t) w) (x₀ := level x.2)
      fun s _ => (hcont.tendsto (level x.2, s)).eventually (lt_mem_nhds (hpos s)))
  refine ⟨w, min δ δ', lt_min hδ hδ', fun s t ht htk => ?_⟩
  obtain ⟨s', hs', he⟩ := hclamp s
  rw [he, hvel s t ht (htk.trans_le (min_le_left _ _))]
  exact h (htk.trans_le (min_le_right _ _)) s' hs'

/-- Different ends of the unit interval are not near each other. -/
theorem half_le_abs_level_sub {e : Bool} {k : Fin 2} (h : decide (k = 1) ≠ e) :
    1 / 2 ≤ |level e - ((k : ℕ) : ℝ)| := by
  cases e <;> fin_cases k
  · simp at h
  · norm_num [level]
  · norm_num [level]
  · simp at h

/-- **Normal forms along a smooth family at rest near its free ends**, with bands at rest there. -/
theorem exists_restingRealisation (H : Family A B univ)
    (hrest : ∀ x, H.graph.IsFree x → ∃ δ > 0, ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, |t - level x.2| < δ →
      H.strand x.1 (s, t) = H.strand x.1 (0, t))
    (hclamp : ∀ s, ∃ s' ∈ Icc (0 : ℝ) 1, ∀ r t, H.framing r (s, t) = H.framing r (s', t)) :
    ∃ (g : Fin H.graph.coupons → ℝ × ℝ × ℝ → ℝ) (side : Fin H.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ),
      (∀ c, ContDiff ℝ ∞ (g c)) ∧ (∀ r, ContDiff ℝ ∞ (side r)) ∧
      (∀ t, ∃ R : (H.diagram t (mem_univ t)).Realisation, (R.g = fun c q => g c (t, q)) ∧
        R.side = fun r s => side r (t, s)) ∧
      ∀ x, H.graph.IsFree x → ∃ δ > 0, ∀ s s' t, |t - level x.2| ≤ δ →
        side x.1 (s, t) = side x.1 (s', t) := by
  obtain ⟨g, hgs, hg⟩ := H.exists_shearFamily
  obtain ⟨side, hside, hR⟩ := H.exists_sideFamily hgs hg
  choose R hRg hRs using hR
  have hcyc : ∀ a b c : ℝ × ℝ × ℝ, det3 a b c = det3 c a b := fun a b c => by
    simp only [det3]
    ring
  have hlev : ∀ k : Fin 2, level (decide (k = 1)) = ((k : ℕ) : ℝ) :=
    RibbonSkein.OtherBridge.level_decide
  have hw : ∀ r (k : Fin 2), ∃ w : ℝ × ℝ × ℝ, H.graph.IsFree (r, decide (k = 1)) →
      ∃ δ > 0, ∀ s ∈ (univ : Set ℝ), ∀ t ∈ Icc (0 : ℝ) 1, |t - ((k : ℕ) : ℝ)| < δ →
        0 < det3 (H.framing r (s, t)) ((H.diagram s (mem_univ s)).dirVel r t) w := fun r k => by
    by_cases hk : H.graph.IsFree (r, decide (k = 1))
    · obtain ⟨w, δ, hδ, h⟩ := exists_free_side H hk (hrest _ hk)
        fun s => (hclamp s).imp fun s' h => ⟨h.1, h.2 r⟩
      refine ⟨w, fun _ => ⟨δ, hδ, fun s _ t ht htk => h s t ht ?_⟩⟩
      rwa [hlev]
    · exact ⟨0, fun h => absurd h hk⟩
  choose w hw using hw
  have key := fun r => exists_normal_ends (S := univ) (τ := H.framing r)
    (β := fun p => (H.diagram p.1 (mem_univ _)).dirVel r p.2) (n := side r)
    (by simpa using (hside r).contDiffOn (s := univ))
    (fun s _ t ht => by
      have h1 := (R s).side_pos r t ht
      rw [hRs s, hcyc] at h1
      exact h1)
    (P := fun k => H.graph.IsFree (r, decide (k = 1))) (w := w r) (hw r)
  choose n hn hpos hend hoff using key
  have hnR : ∀ r t, (∀ k : Fin 2, H.graph.IsFree (r, decide (k = 1)) →
      1 / 2 ≤ |t - ((k : ℕ) : ℝ)|) → ∀ s, n r (s, t) = (R s).side r t := fun r t ht s => by
    rw [hoff r t ht s, hRs s]
  refine ⟨g, n, hgs, fun r => contDiffOn_univ.1 (by simpa using hn r), fun s => ⟨{ R s with
    side := fun r t => n r (s, t)
    side_contDiff := fun r => (contDiffOn_univ.1 (by simpa using hn r)).comp
      (contDiff_prodMk_right s)
    side_periodic := fun r hr t => ?_
    side_pos := fun r t ht => ?_
    side_leg := fun ℓ => ?_ }, hRg s, rfl⟩, fun x hx => ?_⟩
  · have hnf : ∀ t (k : Fin 2), H.graph.IsFree (r, decide (k = 1)) →
        1 / 2 ≤ |t - ((k : ℕ) : ℝ)| := fun t k hk => absurd (hk.1.symm.trans hr) (by simp)
    exact (hnR r _ (hnf _) s).trans
      (((R s).side_periodic r hr t).trans (hnR r _ (hnf _) s).symm)
  · rw [hcyc]
    exact hpos r s (mem_univ s) t ht
  · obtain ⟨c, hc, h⟩ := (R s).side_leg ℓ
    refine ⟨c, hc, (hnR _ _ (fun k hk => ?_) s).trans h⟩
    exact half_le_abs_level_sub fun he => hk.2 ℓ.coupon ℓ.top (he ▸ H.graph.legEnd_mem ℓ)
  · obtain ⟨k, hk⟩ : ∃ k : Fin 2, decide (k = 1) = x.2 := by
      cases x.2
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    obtain ⟨δ, hδ, h⟩ := hend x.1 k (hk ▸ hx)
    rw [← hlev, hk] at h
    exact ⟨δ, hδ, fun s s' t ht => (h s t ht).trans (h s' t ht).symm⟩

/-- The open cube read between the heights `-1` and `1` is the open cube of the proofs. -/
theorem slabChart_mem_modelBox {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) :
    slabChart (-1) 1 p ∈ Canon.Skein.modelBox := by
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hp
  intro i
  rw [abs_lt]
  fin_cases i <;> constructor <;> simp [RibbonSkein.OtherBridge.slabChart] <;> linarith

/-- Graphs with as many arcs and with coupons of the same labels have as many free ends. -/
theorem numEnds_eq {S T : Tangle V (CouponColour V)} (eE : Fin T.numEdges ≃ Fin S.numEdges)
    (eC : Fin T.numCoupons ≃ Fin S.numCoupons) (h : ∀ c, S.label (eC c) = T.label c) :
    S.numEnds = T.numEnds := by
  have e : (Σ c, (T.label c).Port) ≃ Σ c, (S.label c).Port :=
    eC.sigmaCongr fun c => Equiv.cast (congrArg (·.Port) (h c).symm)
  simpa using Nat.card_congr ((e.sumCongr (Equiv.refl _)).trans
    (S.endpoint.symm.trans ((eE.prodCongr (Equiv.refl _)).symm.trans T.endpoint)))

/-- The graphs of a family in normal form have the same number of free ends. -/
theorem numEnds_slabPieces {a b : ℝ} (h : a < b) (H : Family A B univ) {s s' : ℝ}
    (R : (H.diagram s (mem_univ s)).Realisation) (R' : (H.diagram s' (mem_univ s')).Realisation) :
    (isValid_slabPieces h R).toGraph.numEnds = (isValid_slabPieces h R').toGraph.numEnds :=
  numEnds_eq (S := (isValid_slabPieces h R).toGraph) (T := (isValid_slabPieces h R').toGraph)
    (Equiv.refl _) (Equiv.refl _) fun _ => rfl

/-- Directed parameters have the same distances. -/
theorem abs_dirParam_sub (d : Bool) (t t' : ℝ) :
    |dirParam d t - dirParam d t'| = |t - t'| := by
  cases d <;> simp [dirParam, abs_sub_comm]

/-- **A smooth family of ribbon diagrams at rest near the free ends is a motion of ribbon
graphs.** -/
theorem exists_motion_of_family (H : Family A B univ)
    (hrest : ∀ x, H.graph.IsFree x → ∃ δ > 0, ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, |t - level x.2| < δ →
      H.strand x.1 (s, t) = H.strand x.1 (0, t))
    (hclamp : ∀ s, ∃ s' ∈ Icc (0 : ℝ) 1, ∀ r t, H.framing r (s, t) = H.framing r (s', t)) :
    ∃ (G G' : Tangle V (CouponColour V)) (m : Motion G G'),
      Nonempty (SlabMatch (-1) 1 G (H.diagram 0 (mem_univ 0))) ∧
      Nonempty (SlabMatch (-1) 1 G' (H.diagram 1 (mem_univ 1))) ∧ StaysUpward m := by
  obtain ⟨g, side, hgs, hside, hR, hend⟩ := exists_restingRealisation H hrest hclamp
  choose R hRg hRs using hR
  have h : (-1 : ℝ) < 1 := by norm_num
  have hS : ∀ r, ContDiff ℝ ∞ (H.strand r) := fun r =>
    contDiffOn_univ.1 (by simpa using H.strand_contDiffOn r)
  have hP : ∀ c, ContDiff ℝ ∞ (H.plaque c) := fun c =>
    contDiffOn_univ.1 (by simpa using H.plaque_contDiffOn c)
  have hψ := isEmbeddingOn_slabChart h
  let T : ℝ → Tangle V (CouponColour V) := fun s => (isValid_slabPieces h (R s)).toGraph
  let band : Fin H.graph.ribbons → ℝ × ℝ → TangentBundle (𝓡 3) Space := fun r p =>
    tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (slabChart (-1) 1)
      ⟨H.strand r (p.1, dirParam (H.graph.dir r) p.2), side r (p.1, dirParam (H.graph.dir r) p.2)⟩
  have hband : ∀ r, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ (band r) := fun r => by
    have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, dirParam (H.graph.dir r) p.2) :=
      contDiff_fst.prodMk ((RibbonGraphB.contDiff_dirParam _).comp contDiff_snd)
    have h3 := ((hS r).comp hd).contMDiff.prodMk ((hside r).comp hd).contMDiff
    rw [chartedSpaceSelf_prod] at h3
    exact ((contMDiffOn_univ.1 hψ.smooth).contMDiff_tangentMap (by simp)).comp
      (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp h3)
  have hbandR : ∀ s r t, (R s).band (𝓡 3) (slabChart (-1) 1) r t = band r (s, t) := fun s r t => by
    show tangentMap _ _ _ ⟨H.strand r (s, dirParam _ t), (R s).side r (dirParam _ t)⟩ = _
    rw [hRs s]
    rfl
  let sq : Fin H.graph.coupons → ℝ × ℝ × ℝ → Space := fun c p =>
    slabChart (-1) 1 (H.plaque c (p.1, g c p, p.2.2))
  have hsq : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (sq c) := fun c =>
    (contMDiffOn_univ.1 hψ.smooth).comp ((hP c).comp
      (contDiff_fst.prodMk ((hgs c).prodMk (contDiff_snd.comp contDiff_snd)))).contMDiff
  have hsqR : ∀ s c q, (T s).coupon c q = sq c (s, q) := fun s c q => by
    show slabChart (-1) 1 ((H.diagram s (mem_univ s)).plaque c
      (RibbonGraphB.shear ((R s).g c) q)) = _
    rw [hRg s]
    rfl
  have hends : ∀ s, (T s).numEnds = (T 0).numEnds := fun s => numEnds_slabPieces h H (R s) (R 0)
  have hfix : ∃ η > 0, ∀ i (b : Fin 2), IsFreeEnd (T 0) i b → ∀ s, ∀ t ∈ Icc (0 : ℝ) 1,
      |t - ((b : ℕ) : ℝ)| < η →
        band (edgeIndex (H.diagram 0 (mem_univ 0)) i).1 (s, t) = (T 0).edge i t := by
    have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i (b : Fin 2), IsFreeEnd (T 0) i b →
        ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, |t - ((b : ℕ) : ℝ)| < η →
          band (edgeIndex (H.diagram 0 (mem_univ 0)) i).1 (s, t) = (T 0).edge i t := by
      refine eventually_all.2 fun i => eventually_all.2 fun b => ?_
      by_cases hf : IsFreeEnd (T 0) i b
      · have hx := ((slabMatch h (R 0)).isFree_base_iff h i b).2 hf
        have hb : dirParam (H.graph.dir (edgeIndex (H.diagram 0 (mem_univ 0)) i).1) ((b : ℕ) : ℝ) =
          level ((slabMatch h (R 0)).base i b).2 := (slabMatch h (R 0)).dirParam_base i b
        obtain ⟨δ, hδ, h1⟩ := hrest _ hx
        obtain ⟨δ', hδ', h2⟩ := hend _ hx
        filter_upwards [Ioc_mem_nhdsGT (lt_min hδ hδ')] with η hη _ s t ht htb
        have h3 := (abs_dirParam_sub (H.graph.dir (edgeIndex (H.diagram 0 (mem_univ 0)) i).1) t
          ((b : ℕ) : ℝ)).trans_lt (htb.trans_le hη.2)
        rw [hb] at h3
        have h4 := h1 s _ (RibbonGraphB.dirParam_mem_Icc ht) (h3.trans_le (min_le_left _ _))
        have h5 := h2 s 0 _ (h3.le.trans (min_le_right _ _))
        refine Eq.trans ?_ (hbandR 0 _ t).symm
        exact congrArg (tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (slabChart (-1) 1))
          (Bundle.TotalSpace.ext h4 (heq_of_eq h5))
      · exact Eventually.of_forall fun _ h => absurd h hf
    obtain ⟨η, h1, h2⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨η, h2, h1⟩
  have hpieces : ∀ s, (T s).HasPieces (T 0)
      (fun i t => band (loopIndex (H.diagram 0 (mem_univ 0)) i).1 (s, t))
      (fun i t => band (edgeIndex (H.diagram 0 (mem_univ 0)) i).1 (s, t)) fun c q => sq c (s, q) :=
    fun s => ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun i t => hbandR _ _ t, fun i t _ => hbandR _ _ t, fun c q _ => hsqR s c q⟩
  let m : Motion (T 0) (T 1) :=
    { loop := fun i => band (loopIndex (H.diagram 0 (mem_univ 0)) i).1
      edge := fun i => band (edgeIndex (H.diagram 0 (mem_univ 0)) i).1
      coupon := sq
      smooth_loop := fun i => hband _
      smooth_edge := fun i => (hband _).contMDiffOn
      smooth_coupon := hsq
      exists_tangle := fun s => ⟨T s, hends s, hpieces s⟩
      loop_zero := fun i t => (hbandR 0 _ t).symm
      edge_zero := fun i t _ => (hbandR 0 _ t).symm
      coupon_zero := fun c q _ => (hsqR 0 c q).symm
      numEnds_eq := hends 1
      hasPieces_one := hpieces 1
      loop_mem := fun i s t => slabChart_mem_modelBox (by
        have hr := (loopIndex (H.diagram 0 (mem_univ 0)) i).2
        have h1 := (H.diagram s (mem_univ s)).strand_fract hr
          (dirParam (H.graph.dir (loopIndex (H.diagram 0 (mem_univ 0)) i).1) t)
        refine (show _ = H.strand _ _ from h1) ▸ (H.diagram s (mem_univ s)).strand_mem_openCube _ _
          ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ fun e he => ?_
        exact absurd (he.1.symm.trans hr) (by simp))
      edge_mem := fun i s t ht => slabChart_mem_modelBox
        ((H.diagram s (mem_univ s)).strand_mem_openCube _ _
          (RibbonGraphB.dirParam_mem_Icc (Ioo_subset_Icc_self ht)) fun e _ he => by
            have h1 := RibbonGraphB.dirParam_mem_Ioo (d := H.graph.dir
              (edgeIndex (H.diagram 0 (mem_univ 0)) i).1) ht
            rw [show dirParam _ t = _ from he] at h1
            cases e <;> simp [level] at h1)
      coupon_mem := fun c s q hq => by
        rw [← hsqR s c q]
        exact slabChart_mem_modelBox ((H.diagram s (mem_univ s)).plaque_mem_openCube c _
          (shear_mem_unitSquare (R s) c (RibbonSkein.OtherBridge.unitSquare_eq ▸ hq)))
      fixed_ends := hfix }
  refine ⟨T 0, T 1, m, ⟨slabMatch h (R 0)⟩, ⟨slabMatch h (R 1)⟩, fun c => ⟨H.plaque c,
    (hP c).contDiffOn, fun s _ => ⟨fun q hq => ⟨(H.diagram s (mem_univ s)).plaque_immersion c q hq,
      (H.diagram s (mem_univ s)).plaque_upward c q hq⟩, ?_⟩⟩⟩
  have h1 := (slabMatch h (R s)).isSameCoupon c
  have h2 : (fun q : unitSquare => slabInv (-1) 1 ((T s).coupon c q)) =
      fun q : unitSquare => slabInv (-1) 1 (m.coupon c (s, q)) :=
    funext fun q => congrArg _ (hsqR s c q)
  exact h2 ▸ h1

/-- **A smooth isotopy of ribbon diagrams at rest near the free ends is a motion of ribbon graphs**
whose coupons stay upward. -/
theorem IsRestingIsotopy.exists_motion {D D' : RibbonGraphB.Diagram A B}
    (hD : IsRestingIsotopy D D') :
    ∃ (G G' : Tangle V (CouponColour V)) (m : Motion G G'), Nonempty (SlabMatch (-1) 1 G D) ∧
      Nonempty (SlabMatch (-1) 1 G' D') ∧ StaysUpward m := by
  obtain ⟨F, h0, h1, hrest⟩ := hD
  have hσ : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  obtain rfl : D = F.extend.diagram 0 (mem_univ 0) := F.extend.eq_diagram _ (h0.trans (by
    show F.shapeAt 0 = F.shapeAt (Real.smoothTransition 0)
    rw [Real.smoothTransition.zero]))
  obtain rfl : D' = F.extend.diagram 1 (mem_univ 1) := F.extend.eq_diagram _ (h1.trans (by
    show F.shapeAt 1 = F.shapeAt (Real.smoothTransition 1)
    rw [Real.smoothTransition.one]))
  refine exists_motion_of_family F.extend (fun x hx => ?_) fun s => ?_
  · obtain ⟨δ, hδ, h⟩ := hrest x hx
    exact ⟨δ, hδ, fun s t ht htx => (h _ (hσ s) t ht htx).trans (h _ (hσ 0) t ht htx).symm⟩
  · have key : ∃ s' ∈ Icc (0 : ℝ) 1, Real.smoothTransition s = Real.smoothTransition s' := by
      rcases le_total s 0 with hs | hs
      · exact ⟨0, left_mem_Icc.2 zero_le_one, (Real.smoothTransition.zero_of_nonpos hs).trans
          Real.smoothTransition.zero.symm⟩
      rcases le_total 1 s with hs' | hs'
      · exact ⟨1, right_mem_Icc.2 zero_le_one, (Real.smoothTransition.one_of_one_le hs').trans
          Real.smoothTransition.one.symm⟩
      · exact ⟨s, ⟨hs, hs'⟩, rfl⟩
    obtain ⟨s', hs', he⟩ := key
    exact ⟨s', hs', fun r t => congrArg (fun u => F.framing r (u, t)) he⟩

end Published2.Links.RibbonGraph

end
