/-
Deformations of the framing of a ribbon graph, for graphs by curves and squares and by figures.
-/
import Canon.Lemmas.Links2.Proofs.RibbonGraph.CouponParameter
import Canon.Lemmas.Links2.Proofs.RibbonGraph.DrawnGraph
import Canon.Lemmas.Links2.Proofs.RibbonGraph.Picture
import Canon.Lemmas.Links2.Proofs.RibbonGraph.PictureFraming
import Canon.Lemmas.Links2.Proofs.RibbonGraph.Underlying
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Reframe
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.SplitDeformation

/-!
# Deformations of the framing of a ribbon graph

The identity carries one graph by framed curves and squares onto another when they have the same
curves and squares and their framings differ by a deformation along the curves.  The pictures of
such graphs are the ribbon graphs whose framings are homotopic along the cores.

## Main results

* `Published2.Links.RibbonGraph.isCarriedBy_of_isPictureOf`: two graphs with one picture.
* `Published2.Links.RibbonGraph.isCarriedBy_of_isFramingHomotopic`,
  `Published2.Links.RibbonGraph.isFramingHomotopic_of_isCarriedBy`: graphs whose pictures have
  homotopic framings, and no others, are carried onto each other by the identity.
-/

universe v u

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (ClosedEmbeddedRibbonGraph CouponColour EmbeddedRibbonGraph)
open RibbonGraphB (InManifold)
open RibbonSkein.OtherBridge
open GraphsIn (IsFramingHomotopic)

section Identity

variable {κ : Type u} {Coupon : List (Canon.TangleEnd κ) → List (Canon.TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T T' T'' : EmbeddedRibbonGraph κ Coupon I M}

omit [FiniteDimensional ℝ E] in
/-- If the identity carries one graph onto another, it carries the second onto the first. -/
theorem isCarriedBy_id_symm (h : EmbeddedRibbonGraph.IsCarriedBy id T T') :
    EmbeddedRibbonGraph.IsCarriedBy id T' T :=
  EmbeddedRibbonGraph.IsCarriedBy.symm (φ := Diffeomorph.refl I M ∞) h

omit [FiniteDimensional ℝ E] in
/-- If the identity carries one graph onto a second, and this onto a third, it carries the first
onto the third. -/
theorem isCarriedBy_id_trans (h : EmbeddedRibbonGraph.IsCarriedBy id T T')
    (h' : EmbeddedRibbonGraph.IsCarriedBy id T' T'') : EmbeddedRibbonGraph.IsCarriedBy id T T'' :=
  h.trans contMDiff_id contMDiff_id (fun y => by
    rw [Canon.differential, mfderiv_id]
    exact injective_id) h'

end Identity

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {φ : SpaceChart o}
  {S S' : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
  {A A' : InManifold V o}

/-- **Two graphs with one picture** are carried onto each other by the identity. -/
theorem isCarriedBy_of_isPictureOf [T2Space M] [SigmaCompactSpace M] [Nonempty M]
    (hA : IsPictureOf S A) (hA' : IsPictureOf S' A) :
    EmbeddedRibbonGraph.IsCarriedBy id S.1 S'.1 := by
  have key : ∀ {S : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}, IsPictureOf S A →
      ∃ (P : InManifold.Drawing V o) (R : P.diagram.Realisation), P.graph = A ∧
        EmbeddedRibbonGraph.IsCarriedBy id (normalForm P R).1 S.1 := by
    intro S hA
    obtain ⟨φ, hφ⟩ := exists_isUprightIn_of_isPictureOf hA
    obtain ⟨L, hL⟩ := exists_lift_graph_eq hφ hA
    obtain ⟨R⟩ := (L.drawing hφ).diagram.exists_realisation
    obtain ⟨eL, eE, eC, hL', hE, hC, hρ, hl, he⟩ := L.isCarriedBy_embedded hφ R id sameCoupon
      (L.diagram hφ).colourLabelling (fun _ => rfl) fun c =>
        (colourLabelling_diagram L hφ c).trans (mapColours_sameCoupon _).symm
    exact ⟨L.drawing hφ, R, hL, eL, eE, eC, hL', hE,
      fun c => (mapColours_sameCoupon _).symm.trans (hC c), hρ, hl, he⟩
  obtain ⟨P, R, hP, h⟩ := key hA
  obtain ⟨P', R', hP', h'⟩ := key hA'
  refine isCarriedBy_id_trans (isCarriedBy_id_symm h) (isCarriedBy_id_trans ?_ h')
  exact RibbonGraphB.Diagram.Realisation.isCarriedBy_of_image_eq (D := P'.diagram)
    (D' := P.diagram) id (fun _ => rfl) (fun _ => rfl)
    (fun c c' he ha => colourLabelling_lab_eq P'.diagram P.diagram c c' he ha) R R'
    P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty P.preservesAt_chart
    P'.isEmbeddingOn P'.support_subset_nhd P'.diagram.not_isFree_empty P'.preservesAt_chart
    (P.figure_graph.symm.trans ((congrArg _ (hP.trans hP'.symm)).trans P'.figure_graph))

/-- Positivity of the frames formed by the velocities of a graph and two families of vector fields
along its strands is an open condition on the time. -/
theorem eventually_isPositiveFrame (hS : S.1.image ⊆ φ.image)
    {Ψ Θ : S.1.Strand → ℝ × ℝ → TangentBundle (𝓡 3) M}
    (hΨ : ∀ e, ContinuousOn (Ψ e) (Icc 0 1 ×ˢ S.1.domain e))
    (hΘ : ∀ e, ContinuousOn (Θ e) (Icc 0 1 ×ˢ S.1.domain e))
    (hΨc : ∀ e, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ S.1.domain e, (Ψ e (u, t)).proj = S.1.curve e t)
    (hΘc : ∀ e, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ S.1.domain e, (Θ e (u, t)).proj = S.1.curve e t)
    (hΨp : ∀ i u t, Ψ (Sum.inl i) (u, t + 1) = Ψ (Sum.inl i) (u, t))
    (hΘp : ∀ i u t, Θ (Sum.inl i) (u, t + 1) = Θ (Sum.inl i) (u, t)) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (h : ∀ e, ∀ t ∈ S.1.domain e, Canon.IsPositiveFrame (o.toFun (S.1.curve e t))
      (frame3 (x := S.1.curve e t) (S.1.velocity e t) (Ψ e (u₀, t)).2 (Θ e (u₀, t)).2)) :
    ∀ᶠ u in 𝓝[Icc 0 1] u₀, ∀ e, ∀ t ∈ S.1.domain e,
      Canon.IsPositiveFrame (o.toFun (S.1.curve e t))
        (frame3 (x := S.1.curve e t) (S.1.velocity e t) (Ψ e (u, t)).2 (Θ e (u, t)).2) := by
  obtain ⟨L⟩ := exists_lift hS
  let g : S.1.Strand → ℝ × ℝ → ℝ := fun e p =>
    RibbonGraphB.det3 (deriv (L.strand e) p.2) (φ.read (Ψ e p)).2 (φ.read (Θ e p)).2
  have hg : ∀ e, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ S.1.domain e,
      (Canon.IsPositiveFrame (o.toFun (S.1.curve e t)) (frame3 (x := S.1.curve e t)
        (S.1.velocity e t) (Ψ e (u, t)).2 (Θ e (u, t)).2) ↔ 0 < g e (u, t)) := by
    intro e u hu t ht
    refine (φ.isPositiveFrame_iff (hS (curve_mem_image e ht)) _ _ _).trans (iff_of_eq ?_)
    have hread : ∀ b : TangentBundle (𝓡 3) M, b.proj = S.1.curve e t →
        φ.pull (S.1.curve e t) b.2 = (φ.read b).2 := fun b hb =>
      congrArg (fun x => φ.pull x (b.2 : EuclideanSpace ℝ (Fin 3))) hb.symm
    simp only [g]
    rw [← L.deriv_strand hS e ht, hread _ (hΨc e u hu t ht), hread _ (hΘc e u hu t ht)]
  have hgc : ∀ e, ContinuousOn (g e) (Icc 0 1 ×ˢ S.1.domain e) := by
    intro e
    have hread : ∀ {Φ : S.1.Strand → ℝ × ℝ → TangentBundle (𝓡 3) M},
        (∀ e, ContinuousOn (Φ e) (Icc 0 1 ×ˢ S.1.domain e)) →
        (∀ e, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ S.1.domain e, (Φ e (u, t)).proj = S.1.curve e t) →
        ContinuousOn (fun p => (φ.read (Φ e p)).2) (Icc 0 1 ×ˢ S.1.domain e) := fun hΦ hΦc =>
      continuous_snd.comp_continuousOn (φ.contMDiffOn_read.continuousOn.comp (hΦ e) fun p hp =>
        (congrArg (· ∈ φ.image) (hΦc e p.1 hp.1 p.2 hp.2)).mpr (hS (curve_mem_image e hp.2)))
    have hdet : Continuous fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        RibbonGraphB.det3 p.1 p.2.1 p.2.2 := by
      unfold RibbonGraphB.det3
      fun_prop
    exact hdet.comp_continuousOn
      ((((L.strand_contDiff e).continuous_deriv (by simp)).comp continuous_snd).continuousOn.prodMk
        ((hread hΨ hΨc).prodMk (hread hΘ hΘc)))
  have hI : ∀ e : S.1.Strand, Icc (0 : ℝ) 1 ⊆ S.1.domain e := fun e => Icc_subset_domain e
  have key : ∀ᶠ u in 𝓝[Icc 0 1] u₀, ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, 0 < g e (u, t) := by
    refine Filter.eventually_all.2 fun e => ?_
    have := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := u₀) (K := Icc (0 : ℝ) 1)
      (P := fun u t => u ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → 0 < g e (u, t)) fun t ht => by
        have h1 := ((hgc e).mono (prod_mono subset_rfl (hI e))) (u₀, t) ⟨hu₀, ht⟩
        have h2 := h1.eventually (lt_mem_nhds ((hg e u₀ hu₀ t (hI e ht)).1 (h e t (hI e ht))))
        filter_upwards [eventually_nhdsWithin_iff.1 h2] with z hz h3 h4 using hz ⟨h3, h4⟩
    filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with u hu hu' t ht
      using hu t ht hu' ht
  filter_upwards [key, self_mem_nhdsWithin] with u hu hu' e t ht
  rw [hg e u hu' t ht]
  rcases e with i | i
  · have e1 := periodic_eq_fract (L.periodic_deriv_strand i) t
    have e2 := periodic_eq_fract (f := fun t => Ψ (Sum.inl i) (u, t)) (fun t => hΨp i u t) t
    have e3 := periodic_eq_fract (f := fun t => Θ (Sum.inl i) (u, t)) (fun t => hΘp i u t) t
    simp only [g, e1, e2, e3]
    exact hu _ _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  · exact hu _ t ht

/-- The set of the points of the strands of a graph with colours, framing vectors `β` and rays of
velocities. -/
def covered (S : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M)
    (β : S.1.Strand → ℝ → TangentBundle (𝓡 3) M) :
    Set (V × TangentBundle (𝓡 3) M × Set (EuclideanSpace ℝ (Fin 3))) :=
  {q | ∃ e, ∃ t ∈ S.1.domain e, S.1.curve e t ∈ univ ∧ q = (S.1.strandColour e, β e t,
    (fun a : ℝ => a • (S.1.velocity e t : EuclideanSpace ℝ (Fin 3))) '' Ioi 0)}

/-- The set of points, colours, framing vectors and rays depends on the framing vectors along the
strands only. -/
theorem covered_congr {β β' : S.1.Strand → ℝ → TangentBundle (𝓡 3) M}
    (h : ∀ e, ∀ t ∈ S.1.domain e, β e t = β' e t) : covered S β = covered S β' :=
  Set.ext fun q => exists_congr fun e => exists_congr fun t => and_congr_right fun ht => by
    rw [h e t ht]

/-- The squares of a graph in all their parametrisations, with their colours. -/
def shownCoupons (S : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M) :
    Set ((RibbonGraphB.unitSquare → M) × Arrow V) :=
  {w | ∃ c, w.2 = labelArrow (S.1.label c) ∧
    RibbonGraphB.IsSameCoupon (fun q : RibbonGraphB.unitSquare => S.1.coupon c q) w.1}

/-- The coloured squares of a graph, from the maps of the square into the manifold. -/
theorem shownCoupons_eq_couponsAlong (S : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M) :
    {w : (RibbonGraphB.unitSquare → M) × Arrow V | ∃ c ∈ S.1.couponsAlong id,
      w.2 = labelArrow c.1 ∧
        RibbonGraphB.IsSameCoupon (fun q => c.2 ⟨q, unitSquare_eq ▸ q.2⟩) w.1} = shownCoupons S :=
  Set.ext fun _ => exists_range_iff

/-- If a graph `K` covers the strands of a graph `S`, with other framing vectors, then the cores of
a picture of `K` are the strands of `S` with their velocities. -/
theorem cores_eq_of_covered {K : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
    {β : S.1.Strand → ℝ → TangentBundle (𝓡 3) M}
    (hβ : ∀ e, ∀ t ∈ S.1.domain e, (β e t).proj = S.1.curve e t)
    (hK : K.1.strandsAlong (𝓡 3) id univ = covered S β) (hA : IsPictureOf K A) :
    cores A = {c | ∃ e, ∃ t ∈ S.1.domain e, ∃ r > (0 : ℝ),
      c = ⟨S.1.curve e t, r • S.1.velocity e t, S.1.strandColour e⟩} := by
  have hext : ∀ {x y : M} {a b : EuclideanSpace ℝ (Fin 3)} {X Y : V}, x = y → a = b → X = Y →
      (⟨x, a, X⟩ : Σ x : M, TangentSpace (𝓡 3) x × V) = ⟨y, b, Y⟩ := by
    rintro x _ a _ X _ rfl rfl rfl
    rfl
  rw [cores_eq_of_isPictureOf hA]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨e', t', ht', r', hr', rfl⟩
    obtain ⟨e, t, ht, -, hq⟩ := hK.subset (K.1.mem_strandsAlong_id.2 ⟨e', t', ht', trivial, rfl⟩)
    obtain ⟨hcol, hq⟩ := Prod.mk.inj hq
    obtain ⟨hband, hray⟩ := Prod.mk.inj hq
    obtain ⟨r, hr, hv⟩ := hray.subset ⟨r', hr', rfl⟩
    exact ⟨e, t, ht, r, hr, hext ((congrArg Bundle.TotalSpace.proj hband).trans (hβ e t ht))
      hv.symm hcol⟩
  · rintro _ ⟨e, t, ht, r, hr, rfl⟩
    obtain ⟨e', t', ht', -, hq⟩ := K.1.mem_strandsAlong_id.1 (hK.superset ⟨e, t, ht, trivial, rfl⟩)
    obtain ⟨hcol, hq⟩ := Prod.mk.inj hq
    obtain ⟨hband, hray⟩ := Prod.mk.inj hq
    obtain ⟨r', hr', hv⟩ := hray.subset ⟨r, hr, rfl⟩
    exact ⟨e', t', ht', r', hr', hext ((hβ e t ht).symm.trans
      (congrArg Bundle.TotalSpace.proj hband)) hv.symm hcol⟩

/-- Let a graph `K` cover the strands of a graph `S`, with the framing vectors `β`.  Along these
strands the velocity, the vector `β` and the framing of a picture of `K` form positive frames. -/
theorem isPositiveFrame_of_isPictureOf {K : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
    {β : S.1.Strand → ℝ → TangentBundle (𝓡 3) M}
    (hβ : ∀ e, ∀ t ∈ S.1.domain e, (β e t).proj = S.1.curve e t)
    (hK : K.1.strandsAlong (𝓡 3) id univ = covered S β) (hA : IsPictureOf K A)
    {m : ∀ x : M, TangentSpace (𝓡 3) x} (hm : IsFramedBy A m) (e : S.1.Strand) {t : ℝ}
    (ht : t ∈ S.1.domain e) :
    Canon.IsPositiveFrame (o.toFun (S.1.curve e t))
      (frame3 (x := S.1.curve e t) (S.1.velocity e t) (β e t).2 (m (S.1.curve e t))) := by
  obtain ⟨e', t', ht', -, hq⟩ := K.1.mem_strandsAlong_id.1 (hK.superset ⟨e, t, ht, trivial, rfl⟩)
  obtain ⟨hcol, hq⟩ := Prod.mk.inj hq
  obtain ⟨hband, hray⟩ := Prod.mk.inj hq
  have hcur : S.1.curve e t = K.1.curve e' t' :=
    (hβ e t ht).symm.trans (congrArg Bundle.TotalSpace.proj hband)
  obtain ⟨r, hr, hv⟩ := hray.subset ⟨1, mem_Ioi.2 one_pos, one_smul ℝ _⟩
  obtain ⟨ν, hν⟩ := hA.strand_mem e' t' ht' r hr
  obtain ⟨e'', t'', ht'', -, -, hx, -, -, hpos⟩ := hA.exists_strand _
    (hm ⟨K.1.curve e' t', r • K.1.velocity e' t', K.1.strandColour e'⟩ ⟨ν, hν⟩)
  have hb : ((K.1.band e'' t'').2 : EuclideanSpace ℝ (Fin 3)) = (β e t).2 :=
    congrArg (fun b : TangentBundle (𝓡 3) M => (b.2 : EuclideanSpace ℝ (Fin 3)))
      ((K.1.band_eq_of_curve_eq ht' ht'' hx).symm.trans hband.symm)
  have hmove : ∀ {x y : M}, x = y → ∀ a b : EuclideanSpace ℝ (Fin 3),
      Canon.IsPositiveFrame (o.toFun x) (frame3 (x := x) a b (m x)) →
        Canon.IsPositiveFrame (o.toFun y) (frame3 (x := y) a b (m y)) := by
    rintro x _ rfl a b h
    exact h
  exact hmove hcur.symm _ _ ((congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 3) =>
    Canon.IsPositiveFrame (o.toFun (K.1.curve e' t'))
      (frame3 (x := K.1.curve e' t') a b (m (K.1.curve e' t')))) hv hb).mp hpos)

/-- Let a graph `K` cover the strands of a graph `S`, with the framing vectors `β`.  A ribbon graph
with the cores and the coupons of a picture of `S` is a picture of `K` if the velocity, the vector
`β` and its framing form positive frames along the strands. -/
theorem isPictureOf_of_isPositiveFrame {K : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
    {β : S.1.Strand → ℝ → TangentBundle (𝓡 3) M} (hφ : S.1.image ⊆ φ.image)
    (hβ : ∀ e, ∀ t ∈ S.1.domain e, (β e t).proj = S.1.curve e t)
    (hK : K.1.strandsAlong (𝓡 3) id univ = covered S β)
    (hKc : shownCoupons K = shownCoupons S) (hA : IsPictureOf S A)
    (hc : A'.coupons = A.coupons) (hs : cores A' = cores A)
    {m : ∀ x : M, TangentSpace (𝓡 3) x} (hm : IsFramedBy A' m)
    (h : ∀ e, ∀ t ∈ S.1.domain e, Canon.IsPositiveFrame (o.toFun (S.1.curve e t))
      (frame3 (x := S.1.curve e t) (S.1.velocity e t) (β e t).2 (m (S.1.curve e t)))) :
    IsPictureOf K A' := by
  rw [cores_eq_of_isPictureOf hA] at hs
  refine hasPicture_ofGraph_iff.1 ⟨?_, fun z hz => ?_, fun d hd => ?_⟩
  · refine (hc.trans (hA.coupons_eq.trans hKc.symm)).trans (Eq.symm ?_)
    exact Set.ext fun w => exists_range_iff
  · obtain ⟨hz', a, ha, b, hzm⟩ := hm.mem_strands_iff.1 hz
    obtain ⟨e, t, ht, r, hr, hzc⟩ := hs.subset hz'
    obtain ⟨x, τ, n, X⟩ := z
    obtain rfl : x = S.1.curve e t := congrArg Sigma.fst hzc
    obtain ⟨rfl, rfl⟩ : τ = r • S.1.velocity e t ∧ X = S.1.strandColour e :=
      Prod.mk.inj (eq_of_heq (Sigma.mk.inj hzc).2)
    obtain ⟨e', t', ht', -, hq⟩ := K.1.mem_strandsAlong_id.1 (hK.superset ⟨e, t, ht, trivial, rfl⟩)
    obtain ⟨hcol, hq⟩ := Prod.mk.inj hq
    obtain ⟨hband, hray⟩ := Prod.mk.inj hq
    obtain ⟨r', hr', hv⟩ := hray.subset ⟨r, hr, rfl⟩
    refine ⟨_, ⟨e', t', ht', r', hr', rfl⟩, Bundle.TotalSpace.ext ?_ (heq_of_eq hv), hcol.symm, ?_⟩
    · exact (congrArg Bundle.TotalSpace.proj hband).symm.trans (hβ e t ht)
    · have hb : ((K.1.band e' t').2 : EuclideanSpace ℝ (Fin 3)) = (β e t).2 :=
        congrArg (fun b : TangentBundle (𝓡 3) M => (b.2 : EuclideanSpace ℝ (Fin 3))) hband.symm
      have hx := hφ (curve_mem_image e ht)
      have h1 := (φ.isPositiveFrame_iff hx _ _ _).1 (h e t ht)
      refine (φ.isPositiveFrame_iff hx (r • S.1.velocity e t) ((K.1.band e' t').2) n).2 ?_
      have hn : φ.pull (S.1.curve e t) n = a • φ.pull (S.1.curve e t) (m (S.1.curve e t)) +
          (b * r) • φ.pull (S.1.curve e t) (S.1.velocity e t) := by
        refine (congrArg (φ.pull (S.1.curve e t)) hzm).trans (((φ.pull _).map_add _ _).trans ?_)
        rw [mul_smul, ← map_smul (φ.pull (S.1.curve e t)) r]
        exact congrArg₂ (· + ·) ((φ.pull _).map_smul _ _) ((φ.pull _).map_smul _ _)
      rw [hb, hn, map_smul, det3_smul_left_add]
      exact mul_pos (mul_pos hr ha) h1
  · obtain ⟨e', t', ht', r', hr', rfl⟩ := hd
    obtain ⟨e, t, ht, -, hq⟩ := hK.subset (K.1.mem_strandsAlong_id.2 ⟨e', t', ht', trivial, rfl⟩)
    obtain ⟨hcol, hq⟩ := Prod.mk.inj hq
    obtain ⟨hband, hray⟩ := Prod.mk.inj hq
    obtain ⟨r, hr, hv⟩ := hray.subset ⟨r', hr', rfl⟩
    have hcur : K.1.curve e' t' = S.1.curve e t :=
      (congrArg Bundle.TotalSpace.proj hband).trans (hβ e t ht)
    obtain ⟨ν, hν⟩ := hs.superset ⟨e, t, ht, r, hr, rfl⟩
    refine ⟨ν, Eq.mpr (congrArg (· ∈ A'.strands) ?_) hν⟩
    exact RibbonGraphB.sigma_tangent_ext hcur (Prod.ext hv.symm (Prod.ext rfl hcol))

variable [T2Space M] [SigmaCompactSpace M] [Nonempty M]

/-- **Pictures that differ by a homotopy of the framing** belong to graphs that are carried onto
each other by the identity. -/
theorem isCarriedBy_of_isFramingHomotopic (h : IsFramingHomotopic A A') (hA : IsPictureOf S A)
    (hA' : IsPictureOf S' A') : EmbeddedRibbonGraph.IsCarriedBy id S.1 S'.1 := by
  obtain ⟨hc, hs, n, hn, h0, h1, hG⟩ := isFramingHomotopic_iff.1 h
  let Q : ℝ → InManifold V o → Prop := fun t G =>
    G.coupons = A.coupons ∧ cores G = cores A ∧ IsFramedBy G (n t)
  let P : ℝ → ℝ → Prop := fun t t' => ∀ G G' : InManifold V o,
    ∀ K K' : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M, Q t G → Q t' G' →
      IsPictureOf K G → IsPictureOf K' G' → EmbeddedRibbonGraph.IsCarriedBy id K.1 K'.1
  suffices key : P 0 1 from key A A' S S' ⟨rfl, rfl, h0⟩ ⟨hc, hs, h1⟩ hA hA'
  refine isPreconnected_Icc.induction₂ P (fun t₀ ht₀ => ?_)
    (fun x y z _ hy _ hxy hyz G G' K K' h₁ h₂ hK hK' => ?_)
    (fun x y _ _ hxy G G' K K' h₁ h₂ hK hK' => isCarriedBy_id_symm (hxy G' G K' K h₂ h₁ hK' hK))
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  · obtain ⟨G₀, hG₀⟩ := hG t₀ ht₀
    obtain ⟨K₀, hK₀⟩ := exists_graph_isPictureOf G₀
    obtain ⟨φ, hφ⟩ := exists_isUprightIn_of_isPictureOf hK₀
    have hcov : K₀.1.strandsAlong (𝓡 3) id univ = covered K₀ K₀.1.band :=
      Set.ext fun q => K₀.1.mem_strandsAlong_id
    have hmem : ∀ e, ∀ t ∈ K₀.1.domain e, K₀.1.curve e t ∈ Sigma.fst '' A.strands :=
      fun e t ht => by
        rw [← image_fst_cores, ← hG₀.2.1, cores_eq_of_isPictureOf hK₀]
        exact ⟨_, ⟨e, t, ht, 1, one_pos, rfl⟩, rfl⟩
    have hper : ∀ i t, K₀.1.band (Sum.inl i) (t + 1) = K₀.1.band (Sum.inl i) t :=
      K₀.1.isFramedLinkBand.periodic
    have hev := eventually_isPositiveFrame hφ.subset_image (Ψ := fun e p => K₀.1.band e p.2)
      (Θ := fun e p => ⟨K₀.1.curve e p.2, n p.1 (K₀.1.curve e p.2)⟩)
      (fun e => (contMDiffOn_band e).continuousOn.comp continuousOn_snd fun p hp => hp.2)
      (fun e => hn.comp (f := fun p : ℝ × ℝ => (p.1, K₀.1.curve e p.2))
        (continuousOn_fst.prodMk ((contMDiffOn_curve e).continuousOn.comp continuousOn_snd
          fun p hp => hp.2)) fun p hp => ⟨hp.1, hmem e _ hp.2⟩)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun i u t => hper i t)
      (fun i u t => congrArg (fun x => (⟨x, n u x⟩ : TangentBundle (𝓡 3) M))
        (congrArg Bundle.TotalSpace.proj (hper i t))) ht₀
      fun e t ht => isPositiveFrame_of_isPictureOf (fun _ _ _ => rfl) hcov hK₀ hG₀.2.2 e ht
    filter_upwards [hev] with t ht G G' K K' h₁ h₂ hK hK'
    obtain rfl : G = G₀ := h₁.2.2.ext hG₀.2.2 (h₁.1.trans hG₀.1.symm) (h₁.2.1.trans hG₀.2.1.symm)
    exact isCarriedBy_id_trans (isCarriedBy_of_isPictureOf hK hK₀)
      (isCarriedBy_of_isPictureOf (isPictureOf_of_isPositiveFrame hφ.subset_image
        (fun _ _ _ => rfl) hcov rfl hK₀ (h₂.1.trans h₁.1.symm) (h₂.2.1.trans h₁.2.1.symm) h₂.2.2
        ht) hK')
  · obtain ⟨G₀, hG₀⟩ := hG y hy
    obtain ⟨K₀, hK₀⟩ := exists_graph_isPictureOf G₀
    exact isCarriedBy_id_trans (hxy G G₀ K K₀ h₁ hG₀ hK hK₀) (hyz G₀ G' K₀ K' hG₀ h₂ hK₀ hK')

/-- **Pictures of graphs that are carried onto each other** by the identity differ by a homotopy of
the framing. -/
theorem isFramingHomotopic_of_isCarriedBy (h : EmbeddedRibbonGraph.IsCarriedBy id S.1 S'.1)
    (hA : IsPictureOf S A) (hA' : IsPictureOf S' A') : IsFramingHomotopic A A' := by
  obtain ⟨φ, hφ⟩ := exists_isUprightIn_of_isPictureOf hA
  obtain ⟨Ψ, Ψ', hΨ, -, -, hΨ', hcov⟩ := h.exists_splitDeformation (fun _ _ => 1)
    (fun _ => contDiff_const) (fun _ _ => right_mem_Icc.2 zero_le_one) fun _ _ => rfl
  obtain ⟨R, hR, hRc⟩ := h.exists_couponParameters S.2 S'.2
  have hid : ∀ c, Canon.IsSquareDiffeo (range (S.1.label c).portPoint) id := fun c =>
    { smooth := contDiff_id
      bijOn := bijOn_id _
      injective_fderiv := fun p _ => by rw [fderiv_id]; exact fun v w h => h
      fixed := fun _ _ => rfl
      mem_side := (S.1.label c).mem_side_portPoint
      axis := fun p _ => ⟨1, one_pos, by rw [fderiv_id]; rfl⟩ }
  have hK : ∀ u ∈ Icc (0 : ℝ) 1, ∃ K : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M,
      K.1.image = S.1.image ∧ shownCoupons K = shownCoupons S ∧
        K.1.strandsAlong (𝓡 3) id univ = covered S fun e t => Ψ e (u, t) := by
    intro u hu
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, u * s ∈ Icc (0 : ℝ) 1 := fun s hs =>
      ⟨mul_nonneg hu.1 hs.1, mul_le_one₀ hu.2 hs.1 hs.2⟩
    obtain ⟨K, hK0, hKS, hKs, hKc⟩ := S.1.exists_reframe S.2 (fun e p => Ψ e (u * p.1, p.2))
      (fun e => (hΨ.smooth e).comp (contMDiff_iff_contDiff.2
        ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)).contMDiffOn
          fun p hp => ⟨hmem _ hp.1, hp.2⟩)
      (fun e s hs t ht => hΨ.independent e _ (hmem s hs) t ht)
      (fun e t ht => by simpa using hΨ.zero e t ht) (fun i s t => hΨ.periodic i _ t)
      (fun i b s hs => hΨ.ends i b _ (hmem s hs)) hid
    refine ⟨⟨K, hK0⟩, by simpa using hKS.image_eq, ?_,
      (hKs univ).trans (by simp only [mul_one]; rfl)⟩
    rw [← shownCoupons_eq_couponsAlong, ← shownCoupons_eq_couponsAlong]
    exact congrArg (fun s => {w : (RibbonGraphB.unitSquare → M) × Arrow V | ∃ c ∈ s,
      w.2 = labelArrow c.1 ∧ RibbonGraphB.IsSameCoupon (fun q => c.2 ⟨q, unitSquare_eq ▸ q.2⟩) w.1})
      hKc
  have hSS' : shownCoupons S = shownCoupons S' := by
    rw [← shownCoupons_eq_couponsAlong, hRc]
    refine Set.ext fun w =>
      exists_range_iff.trans (exists_congr fun c => and_congr_right fun _ => ?_)
    have hsame := isSameCoupon_of_isSquareDiffeo (hR c) (S'.1.coupon c)
    exact ⟨hsame.trans, hsame.symm.trans⟩
  have : Nonempty (ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M) := ⟨S⟩
  choose! K hKim hKc hKs using hK
  have hΨc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ e, ∀ t ∈ S.1.domain e, (Ψ e (u, t)).proj = S.1.curve e t :=
    fun u hu e t ht => (hΨ.independent e u hu t ht).1
  have hΨc' : ∀ e, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ S.1.domain e, (Ψ e (u, t)).proj = S.1.curve e t :=
    fun e u hu t ht => hΨc u hu e t ht
  have hone : ∀ {T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M} {G G' : InManifold V o},
      IsPictureOf T G → IsPictureOf T G' → IsFramingHomotopic G G' := fun hG hG' =>
    let ⟨_, hφ⟩ := exists_isUprightIn_of_isPictureOf hG
    isFramingHomotopic_of_isPictureOf hφ hG hG'
  have hex : ∀ u ∈ Icc (0 : ℝ) 1, ∃ G : InManifold V o, IsPictureOf (K u) G := fun u hu =>
    let ⟨_, hφ⟩ := exists_isUprightIn_of_subset φ ((hKim u hu).subset.trans hφ.subset_image)
    exists_isPictureOf hφ
  have hframe : ∀ G : InManifold V o, ∃ m : ∀ x : M, TangentSpace (𝓡 3) x,
      ContinuousOn (fun x => (⟨x, m x⟩ : TangentBundle (𝓡 3) M)) (Sigma.fst '' G.strands) ∧
        IsFramedBy G m := fun G =>
    let ⟨m, hm, hG⟩ := GraphsIn.exists_framing G
    ⟨m, hm, fun c ⟨ν, hν⟩ => hG _ hν⟩
  let P : ℝ → ℝ → Prop := fun u u' => ∀ G G' : InManifold V o, IsPictureOf (K u) G →
    IsPictureOf (K u') G' → IsFramingHomotopic G G'
  have key : P 0 1 := by
    refine isPreconnected_Icc.induction₂' P (fun u₀ hu₀ => ?_)
      (fun x y z _ hy _ hxy hyz G G' hG hG' => ?_)
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    · obtain ⟨G₀, hG₀⟩ := hex u₀ hu₀
      obtain ⟨m, hm, hmf⟩ := hframe G₀
      have hcores := cores_eq_of_covered (hΨc u₀ hu₀) (hKs u₀ hu₀) hG₀
      have hmem : ∀ e, ∀ t ∈ S.1.domain e, S.1.curve e t ∈ Sigma.fst '' G₀.strands :=
        fun e t ht => by
          rw [← image_fst_cores, hcores]
          exact ⟨_, ⟨e, t, ht, 1, one_pos, rfl⟩, rfl⟩
      have hev := eventually_isPositiveFrame hφ.subset_image (Ψ := Ψ)
        (Θ := fun e p => ⟨S.1.curve e p.2, m (S.1.curve e p.2)⟩)
        (fun e => (hΨ.smooth e).continuousOn)
        (fun e => hm.comp (f := fun p : ℝ × ℝ => S.1.curve e p.2)
          ((contMDiffOn_curve e).continuousOn.comp continuousOn_snd fun p hp => hp.2)
          fun p hp => hmem e _ hp.2)
        hΨc' (fun _ _ _ _ _ => rfl) hΨ.periodic
        (fun i u t => congrArg (fun x => (⟨x, m x⟩ : TangentBundle (𝓡 3) M))
          (congrArg Bundle.TotalSpace.proj (S.1.isFramedLinkBand.periodic i t))) hu₀
        fun e t ht => isPositiveFrame_of_isPictureOf (hΨc u₀ hu₀) (hKs u₀ hu₀) hG₀ hmf e ht
      filter_upwards [hev, self_mem_nhdsWithin] with u hu huI
      have hG₀u : IsPictureOf (K u) G₀ := isPictureOf_of_isPositiveFrame hφ.subset_image
        (hΨc u huI) (hKs u huI) (hKc u huI) hA
        (hG₀.coupons_eq.trans ((hKc u₀ hu₀).trans hA.coupons_eq.symm))
        (hcores.trans (cores_eq_of_isPictureOf hA).symm) hmf hu
      exact ⟨fun G G' hG hG' => isFramingHomotopic_trans (hone hG hG₀) (hone hG₀u hG'),
        fun G G' hG hG' => isFramingHomotopic_trans (hone hG hG₀u) (hone hG₀ hG')⟩
    · obtain ⟨G₀, hG₀⟩ := hex y hy
      exact isFramingHomotopic_trans (hxy G G₀ hG hG₀) (hyz G₀ G' hG₀ hG')
  have hself : ∀ {T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M},
      T.1.strandsAlong (𝓡 3) id univ = covered T T.1.band := fun {T} =>
    Set.ext fun q => T.1.mem_strandsAlong_id
  have hend : ∀ {T T' : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M} {G : InManifold V o},
      IsPictureOf T G → T'.1.strandsAlong (𝓡 3) id univ = covered T T.1.band →
        shownCoupons T' = shownCoupons T → IsPictureOf T' G := fun {T T' G} hG hs hc => by
    obtain ⟨φ, hφ⟩ := exists_isUprightIn_of_isPictureOf hG
    obtain ⟨m, -, hmf⟩ := hframe G
    exact isPictureOf_of_isPositiveFrame hφ.subset_image (fun _ _ _ => rfl) hs hc hG rfl rfl hmf
      fun e t ht => isPositiveFrame_of_isPictureOf (fun _ _ _ => rfl) hself hG hmf e ht
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine key A A' (hend hA ((hKs 0 h0).trans (covered_congr hΨ.zero)) (hKc 0 h0))
    (hend hA' ((hKs 1 h1).trans ((hcov univ).trans (covered_congr fun e t ht => ?_)))
      ((hKc 1 h1).trans hSS'))
  exact hΨ' e t ht (fun _ _ _ _ => rfl) 1

end Published2.Links.RibbonGraph

end
