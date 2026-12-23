/-
Bundles over a web and over the web with the spheres round two vertices glued.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MarkAt
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Pasted
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.TimeInterval
import Canon.Lemmas.FurtherProofs.WebHomology.GluedCrossing
import Canon.Lemmas.FurtherProofs.WebHomology.TurnoverBundle

/-!
# Bundles over glued webs

A web in `N` with two vertices gives a web in `N'`, where the spheres round the vertices are glued.
Cut the disjoint union of `N'` and the theta web along such a sphere in each of them, and glue again
crosswise: this is `N`.  So a twisted bundle over `N'` gives one over `N`.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsOver.of_isIdentification`: metrics and orientations.
* `FurtherProofs.WebHomology.exists_isCrossing_of_isGluing`: the crossing.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Metric Function Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V} {x : X'}

/-- Isomorphisms carry twisted fibres to twisted fibres. -/
theorem MetricBundle.IsCovered.isTwistedAt_apply {j : OpenPartialHomeomorph X' X}
    {U : X' → V ≃ₗᵢ[ℝ] V} (h : F'.IsCovered F j U) (hx : x ∈ j.source) (hF : F'.IsTwistedAt x) :
    F.IsTwistedAt (j x) :=
  h.symm.isTwistedAt (j.map_source hx) (by rwa [j.left_inv hx])

theorem MetricBundle.AgreesAt.isTwistedAt {f : X' → X} (h : F'.AgreesAt F f x)
    (hF : F'.IsTwistedAt x) : F.IsTwistedAt (f x) := by
  obtain ⟨j, hj, h1, h2⟩ := h
  exact h1.eq_of_nhds ▸ h2.isCovered.isTwistedAt_apply hj hF

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [OrbifoldSpace I M] {n : ℕ} {T T' : MetricFrame I M n}

/-- The frames at all points over a regular point have the same image. -/
private theorem mfderiv_proj_frame
    (hp : ∀ y ∈ regular, MDifferentiableAt I I (proj : Cover I M → M) y) {y : Cover I M}
    (hy : y ∈ regular) (i : Fin n) :
    (mfderiv I I proj (lift (proj y)) (T.cover.frame i (lift (proj y))) : E) =
      mfderiv I I proj y (T.cover.frame i y) := by
  have hm := isMatched_base y
  have h1 := mfderiv_comp (lift (proj y)) (hp (move (base y) (lift (proj y))) (by rwa [move_base]))
    (((contMDiffOn_move (base y)).contMDiffAt ((move (base y)).open_source.mem_nhds
      hm.1)).mdifferentiableAt (by simp))
  have h2 : proj ∘ move (base y) =ᶠ[𝓝 (lift (proj y))] (proj : Cover I M → M) := by
    filter_upwards [(move (base y)).open_source.mem_nhds hm.1] with z hz using proj_move _ hz
  have h3 := (congrArg (fun L : E →L[ℝ] E => L (T.cover.frame i (lift (proj y))))
    (h2.mfderiv_eq.symm.trans h1)).trans (congrArg (mfderiv I I proj _) (T.mfderiv_frame i hm))
  rwa [move_base] at h3

/-- Identified frames belong to the same orientation. -/
theorem MetricFrame.IsOver.of_isIdentification [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    (hT : T.IsOver o) (h : T'.IsIdentification T (.refl M))
    (hp : ∀ y ∈ regular, MDifferentiableAt I I (proj : Cover I M → M) y) : T'.IsOver o := by
  obtain ⟨rfl, h1⟩ := hT
  refine ⟨rfl, fun y hy => (congrArg _ (funext fun i => ?_)).trans (h1 y hy)⟩
  obtain ⟨e, he⟩ := h (proj y) (mem_univ _)
  have h2 : e (lift (proj y)) = lift (proj y) := he.apply_lift
  have h3 := mfderiv_comp (lift (proj y)) (hp (e (lift (proj y)))
    (by rwa [h2, lift_mem_regular_iff]))
    ((he.contMDiffAt he.lift_mem_source).mdifferentiableAt (by simp))
  have h4 : proj ∘ e =ᶠ[𝓝 (lift (proj y))] (proj : Cover I M → M) := by
    filter_upwards [e.open_source.mem_nhds he.lift_mem_source] with z hz using he.proj_apply hz
  have h5 := (congrArg (fun L : E →L[ℝ] E => L (T'.cover.frame i (lift (proj y))))
    (h4.mfderiv_eq.symm.trans h3)).trans (congrArg (mfderiv I I proj _)
      (he.mfderiv_frame i he.lift_mem_source (mem_insert _ _)))
  rw [h2] at h5
  exact (mfderiv_proj_frame hp hy i).symm.trans (h5.trans (mfderiv_proj_frame hp hy i))

end

end FurtherProofs.Orbifold

namespace FurtherProofs.WebHomology

open Orbifold Orbifold.OrbifoldSpace Orbifold.Join TightWeb

/-- A diffeomorphism from the line onto a bounded interval. -/
private abbrev shrink : OpenPartialHomeomorph ℝ ℝ := .univUnitBall

private theorem shrink_apply (t : ℝ) : shrink t = t / √(1 + t ^ 2) := by
  rw [OpenPartialHomeomorph.univUnitBall_apply]
  simp [div_eq_inv_mul]

private theorem shrink_zero : shrink 0 = 0 := OpenPartialHomeomorph.univUnitBall_apply_zero

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y Y' : Type*} [TopologicalSpace Y] [OrbifoldSpace I Y] [TopologicalSpace Y'] [OrbifoldSpace I Y']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [OrbifoldSpace I' S] {n : ℕ} {TS : MetricFrame I' S n}

/-- Bundles on the product with the line agree with themselves when the time is changed. -/
private theorem agreesAlong_shrink (G : QuaternionBundle TS) :
    G.cylinder.AgreesAlong G.cylinder.toMetricBundle (shrink.prod (.refl S)) :=
  (MetricBundle.AgreesAlong.refl G.toMetricBundle).prod
    OpenPartialHomeomorph.contDiff_univUnitBall.contDiffOn
    OpenPartialHomeomorph.contDiffOn_univUnitBall_symm fun t _ => deriv_univUnitBall_pos t

/-- The collars may be made shorter. -/
private theorem isFrameCrossing_shrink (G : QuaternionBundle TS) {T : MetricFrame I Y (n + 1)}
    {T' : MetricFrame I Y' (n + 1)} {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}
    {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'} {Ψ : Y ≃ Y'}
    (h : IsFrameCrossing TS T T' u v Ψ) :
    IsFrameCrossing TS T T' (fun s => (shrink.prod (.refl S)).trans (u s))
      (fun s => (shrink.prod (.refl S)).trans (v s)) Ψ where
  isPair := ⟨fun s => eq_univ_of_forall fun _ => ⟨⟨mem_univ _, mem_univ _⟩,
    h.isPair.source_eq s ▸ mem_univ _⟩, h.isPair.disjoint.mono inter_subset_left inter_subset_left⟩
  isPair' := ⟨fun s => eq_univ_of_forall fun _ => ⟨⟨mem_univ _, mem_univ _⟩,
    h.isPair'.source_eq s ▸ mem_univ _⟩,
      h.isPair'.disjoint.mono inter_subset_left inter_subset_left⟩
  apply_of_nonpos b x s hx := h.apply_of_nonpos b _ s
    ((shrink_apply x).trans_le (div_nonpos_of_nonpos_of_nonneg hx (Real.sqrt_nonneg _)))
  apply_of_pos b x s hx := h.apply_of_pos b _ s
    ((div_pos hx (Real.sqrt_pos.2 (by positivity))).trans_eq (shrink_apply x).symm)
  isPositive b := (agreesAlong_shrink G).isPositive.trans (h.isPositive b)
  isPositive' b := (agreesAlong_shrink G).isPositive.trans (h.isPositive' b)
  exists_isPositive y hy := h.exists_isPositive y fun b s hs => hy b s
    ((congrArg (fun t => u b (t, s)) shrink_zero).trans hs)

end

/-- **Crossings of glued webs.**  The bundle `F'` over the glued web and the bundle `P` over the
theta web give a bundle `F` over the web. -/
theorem exists_isCrossing_of_isGluing {N N' M : Type} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N] [OrbifoldSpace (𝓡 3) N]
    [TopologicalSpace N'] [T2Space N'] [CompactSpace N'] [ChartedSpace Space N']
    [IsManifold (𝓡 3) ∞ N'] [OrbifoldSpace (𝓡 3) N'] [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] [OrbifoldSpace (𝓡 3) M]
    {o : Manifold.Orientation (𝓡 3) N} {o' : Manifold.Orientation (𝓡 3) N'}
    {p : Manifold.Orientation (𝓡 3) M} {K V : Set N} {K' V' : Set N'} {L W : Set M}
    (hN : IsBifold K V) (hN' : IsBifold K' V') (hM : IsBifold L W) {b : Bool → Space → N}
    {A : Space ≃ₗᵢ[ℝ] Space} {q : N → N'} (hq : IsGluing K V K' V' b A q)
    (hb : ∀ s, ∀ x ≠ 0, (Manifold.Orientation.euclidean 3).PreservesAt o (b s) x)
    (hqo : ∀ x ∈ outside b, o.PreservesAt o' q x)
    (hq' : ∀ x ∈ outside b, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) q x)
    {f : Bool → Space → Cover (𝓡 3) N} (hf : ∀ s, IsConeLift (b s) (f s))
    {c : Bool → Space → M} (hc : IsTheta p L W A c) {g : Bool → Space → Cover (𝓡 3) M}
    (hg : ∀ s, IsConeLift (c s) (g s))
    {T' : MetricFrame (𝓡 3) N' 3} {F' : QuaternionBundle T'} (hT' : T'.IsOver o')
    (hF' : ∀ x ∈ K' \ V', F'.toMetricBundle.IsTwistedAt x)
    {S : MetricFrame (𝓡 3) M 3} {P : QuaternionBundle S} (hS : S.IsOver p)
    (hP : ∀ x ∈ L \ W, P.toMetricBundle.IsTwistedAt x) :
    ∃ (TS : MetricFrame (𝓡 2) Turnover 2) (G : QuaternionBundle TS) (Y : Type)
      (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y) (_ : OrbifoldSpace (𝓡 3) Y)
      (T₀ : MetricFrame (𝓡 3) Y 3) (F₀ : QuaternionBundle T₀) (T : MetricFrame (𝓡 3) N 3)
      (F : QuaternionBundle T) (u : Bool → OpenPartialHomeomorph (ℝ × Turnover) Y)
      (v : Bool → OpenPartialHomeomorph (ℝ × Turnover) N) (Ψ : Y ≃ N) (i : N' → Y)
      (m : N' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (j : M → Y) (n : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (R : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      -- the crossing
      (∀ z : ℝ × Turnover, (lift z.2 : Cover (𝓡 2) Turnover) ∉ regular →
        G.cylinder.IsTwistedAt z) ∧ Join.IsCrossing G F₀ F u v Ψ ∧
      -- the two parts
      (∀ x, F'.IsCoveredAt F₀.toMetricBundle i m x) ∧ (∀ x p q, m x (p * q) = m x p * m x q) ∧
      (∀ x, P.IsCoveredAt F₀.toMetricBundle j n x) ∧ (∀ x p q, n x (p * q) = n x p * n x q) ∧
      Bijective (Sum.elim i j) ∧ (∀ z, u false z ∈ range i) ∧ (∀ z, u true z ∈ range j) ∧
      -- the bundle over the web
      T.IsOver o ∧ (∀ x ∈ K \ V, F.toMetricBundle.IsTwistedAt x) ∧
      (∀ x p q, R x (p * q) = R x p * R x q) ∧
      (∀ x ∉ ⋃ s, b s '' closedBall 0 1, F.IsCoveredAt F'.toMetricBundle q R x) ∧
      -- the axis and the collars
      (∃ ξ : Turnover → ℍ[ℝ], G.IsSmooth ξ ∧ ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0) ∧
      ∃ ρ : ℝ → ℝ, StrictMono ρ ∧ Continuous ρ ∧ ρ 0 = 1 ∧
        (∀ t, ρ t ∈ Ioo (1 / 2 : ℝ) 2) ∧
        (∀ t s, u false (t, s) = i (q (b false (ρ t • s.point)))) ∧
        ∀ t s, u true (t, s) = j (c false (ρ t • s.point)) := by
  obtain ⟨TS, G, Y, _, _, _, _, T₀, F₀, T, u, v, Ψ, i, j, hG, hT, h, hi, hj, hij, hFi, hPj, hu, hu',
    hΨ, hΨ', hξ, ρ, hρ, hρc, hρ0, hρ2, hρu, hρu'⟩ :=
    exists_isFrameCrossing_of_isGluing hN hN' hM hq hb hqo hq' hf hc hg F' hT' P hS
  have hi' (y : N') : y ∈ i.source := hi ▸ mem_univ y
  have hj' (y : M) : y ∈ j.source := hj ▸ mem_univ y
  -- the singular points
  have hri {y : N'} : (lift (i y) : Cover (𝓡 3) Y) ∈ regular ↔ y ∉ K' := by
    rw [hFi.isPositive.lift_mem_regular_iff (hi' y), hN'.mem_regular_iff, proj_lift]
  have hrj {y : M} : (lift (j y) : Cover (𝓡 3) Y) ∈ regular ↔ y ∉ L := by
    rw [hPj.isPositive.lift_mem_regular_iff (hj' y), hM.mem_regular_iff, proj_lift]
  have htw (s : Bool) (z : ℝ × Turnover) (hz : (lift z.2 : Cover (𝓡 2) Turnover) ∉ regular) :
      F₀.toMetricBundle.IsTwistedAt (u s z) := by
    have h1 : (lift (u s z) : Cover (𝓡 3) Y) ∉ regular := fun h1 =>
      hz (((h.isPositive s).lift_mem_regular_iff (h.isPair.source_eq s ▸ mem_univ z)).1 h1).2
    cases s
    · obtain ⟨y, hy, hyu⟩ := hu z
      rw [hyu] at h1 ⊢
      exact hFi.isCovered.isTwistedAt_apply (hi' y) (hF' y ⟨not_not.1 fun h2 => h1 (hri.2 h2), hy⟩)
    · obtain ⟨y, hy, hyu⟩ := hu' z
      rw [hyu] at h1 ⊢
      exact hPj.isCovered.isTwistedAt_apply (hj' y) (hP y ⟨not_not.1 fun h2 => h1 (hrj.2 h2), hy⟩)
  -- the bundle on the collars
  choose m hm hmG using fun s => Turnover.exists_isCovered G.cylinder F₀ (j := u s)
    (h.isPair.source_eq s) (h.isPositive s) (fun p hp => hG p hp) (htw s)
  set w : OpenPartialHomeomorph (ℝ × Turnover) (ℝ × Turnover) := shrink.prod (.refl Turnover)
  have hw (z : ℝ × Turnover) : z ∈ w.source := ⟨mem_univ _, mem_univ _⟩
  have hw' (z : ℝ × Turnover) : w z ∈ Ioo (-1 : ℝ) 1 ×ˢ (univ : Set Turnover) := by
    have h1 : w z ∈ w.target := w.map_source (hw z)
    exact ⟨abs_lt.1 (mem_ball_zero_iff.1 h1.1), mem_univ _⟩
  have hmG' (s : Bool) : G.cylinder.IsCovered F₀.toMetricBundle (w.trans (u s))
      fun z => m s (w z) := .of_forall fun z _ =>
    ⟨_, .rfl, w.trans ((u s).restrOpen (Ioo (-1) 1 ×ˢ univ) (isOpen_Ioo.prod isOpen_univ)),
      ⟨hw z, (h.isPair.source_eq s).ge (mem_univ _), hw' z⟩, .rfl,
      (agreesAlong_shrink G).isCovered.trans (hmG s)⟩
  have : Nonempty Turnover := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨F₁, R, T₁, F, hR, hFR, -, hT₁, hF⟩ :=
    (isFrameCrossing_shrink G h).exists_isCrossing G F₀ (fun s z => hm s (w z)) hmG'
  set u' : Bool → OpenPartialHomeomorph (ℝ × Turnover) Y := fun s => w.trans (u s)
  set v' : Bool → OpenPartialHomeomorph (ℝ × Turnover) N := fun s => w.trans (v s)
  have hu0 (s : Bool) (z : ℝ × Turnover) : u' s z ∈ (u' s).target :=
    (u' s).map_source ((hF.isPair.source_eq s).ge (mem_univ z))
  have hd : Pairwise (Disjoint on fun s => (u' s).target) := fun s s' hs => by
    cases s <;> cases s'
    exacts [absurd rfl hs, hF.isPair.disjoint, hF.isPair.disjoint.symm, absurd rfl hs]
  -- the middles of the collars lie in the balls
  have hball : IsClosed (⋃ s, b s '' closedBall (0 : Space) 1) := isClosed_iUnion_of_finite fun s =>
    ((isCompact_closedBall 0 1).image (hq.isConeChart s).isOpenEmbedding.continuous).isClosed
  have hout {x : N} (hx : x ∉ ⋃ s, b s '' closedBall 0 1) : x ∈ outside b := fun h1 =>
    hx (iUnion_mono (fun s => image_mono (closedBall_subset_closedBall (by norm_num))) h1)
  have hqc {x : N} (hx : x ∉ ⋃ s, b s '' closedBall 0 1) : ContinuousAt (fun x => i (q x)) x :=
    (i.continuousAt (hi' _)).comp (hq.isLocalDiffeomorphOn ⟨x, hout hx⟩).contMDiffAt.continuousAt
  have hmid {x : N} (hx : x ∉ ⋃ s, b s '' closedBall 0 1) (s : Bool) (z : Turnover) :
      u' s (0, z) ≠ i (q x) := fun h1 => by
    have h2 : v' s (0, z) = x :=
      (hF.apply_of_nonpos s 0 z le_rfl).symm.trans ((congrArg Ψ h1).trans (hΨ x hx))
    have h3 : Tendsto (fun t : ℝ => v' s (t, z)) (𝓝[>] 0) (𝓝 x) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      rw [← h2]
      exact ((v' s).continuousAt ((hF.isPair'.source_eq s).ge (mem_univ _))).comp
        (f := fun t : ℝ => (t, z)) (by fun_prop)
    have h4 : i (q x) ∈ (u' s).target := h1 ▸ hu0 s (0, z)
    obtain ⟨t, ⟨h4, h5⟩, ht⟩ := ((h3.eventually ((hball.isOpen_compl.eventually_mem hx).and
      ((hqc hx).eventually ((u' s).open_target.eventually_mem h4)))).and self_mem_nhdsWithin).exists
    have h6 := hF.apply_of_pos (!s) t z ht
    rw [Bool.not_not] at h6
    rw [Ψ.injective ((hΨ _ h4).trans h6.symm)] at h5
    exact disjoint_left.1 (hd s.not_ne_self) (hu0 _ _) h5
  -- the bundles on the parts
  have hF₁ (y : Y) (hy : F₀.toMetricBundle.IsTwistedAt y) : F₁.toMetricBundle.IsTwistedAt y :=
    hFR.symm.isTwistedAt_apply (mem_univ y) hy
  have hT₀ : T₀.IsPositive T₀ (.refl Y) := (MetricBundle.AgreesAlong.refl F₀.toMetricBundle).1
  refine ⟨TS, G, Y, inferInstance, inferInstance, inferInstance, inferInstance, T₀, F₁, T₁, F, u',
    v', Ψ, i, fun x => (R (i x)).symm, j, fun x => (R (j x)).symm, fun x => R (i (q x)), hG, hF,
    fun x => ?_, fun x a d => ?_, fun x => ?_, fun x a d => ?_, ⟨?_, ?_⟩, fun z => ?_, fun z => ?_,
    hT.of_isIdentification hT₁ fun y hy => ?_, fun x hx => ?_, fun x => hR _, fun x hx => ?_, hξ,
    fun t => ρ (shrink t), hρ.comp (strictMono_of_deriv_pos deriv_univUnitBall_pos),
    hρc.comp (OpenPartialHomeomorph.contDiff_univUnitBall (n := 0)).continuous,
    (congrArg ρ shrink_zero).trans hρ0, fun t => hρ2 _, fun t => hρu (shrink t),
    fun t => hρu' (shrink t)⟩
  · exact ⟨i.trans (.refl Y), ⟨hi' x, mem_univ _⟩, .rfl, hFi.isPositive.trans hT₀,
      hFi.isCovered.trans hFR.symm⟩
  · exact (R (i x)).injective (by simp [hR])
  · exact ⟨j.trans (.refl Y), ⟨hj' x, mem_univ _⟩, .rfl, hPj.isPositive.trans hT₀,
      hPj.isCovered.trans hFR.symm⟩
  · exact (R (j x)).injective (by simp [hR])
  · refine Injective.sumElim (fun x y h1 => i.injOn (hi' x) (hi' y) h1)
      (fun x y h1 => j.injOn (hj' x) (hj' y) h1) fun x y h1 => ?_
    exact (hij.le (j.map_source (hj' y))) (h1 ▸ i.map_source (hi' x))
  · intro y
    by_cases hy : y ∈ i.target
    · exact ⟨.inl (i.symm y), i.right_inv hy⟩
    · exact ⟨.inr (j.symm y), j.right_inv (hij.ge hy)⟩
  · obtain ⟨y, -, hy⟩ := hu (w z)
    exact ⟨y, hy.symm⟩
  · obtain ⟨y, -, hy⟩ := hu' (w z)
    exact ⟨y, hy.symm⟩
  · exact (hN.isLocalDiffeomorphAt ((hN.mem_regular_iff y).1 hy)).mdifferentiableAt (by simp)
  · have hxr : (lift x : Cover (𝓡 3) N) ∉ regular := by
      rw [hN.mem_regular_iff, proj_lift, not_not]
      exact hx.1
    obtain ⟨y, rfl⟩ := Ψ.surjective x
    by_cases hy : ∀ s z, u' s (0, z) ≠ y
    · have h1 := hF.agreesAt y hy
      refine h1.isTwistedAt (hF₁ y ?_)
      have hyr : (lift y : Cover (𝓡 3) Y) ∉ regular := fun h2 => hxr (by
        obtain ⟨a, ha, h3, h4⟩ := h1
        rw [← h3.eq_of_nhds]
        exact (h4.isPositive.lift_mem_regular_iff ha).2 h2)
      by_cases hyi : y ∈ i.target
      · obtain ⟨z, rfl⟩ : ∃ z, i z = y := ⟨i.symm y, i.right_inv hyi⟩
        refine hFi.isCovered.isTwistedAt_apply (hi' z)
          (hF' z ⟨not_not.1 fun h2 => hyr (hri.2 h2), fun hz => hx.2 ?_⟩)
        obtain ⟨x, hxb, rfl⟩ := hq.image_outside.ge (mem_univ z)
        have h2 := (hq.mem_vertices x hxb).1 hz
        rw [hΨ x fun h3 => ?_]
        · exact h2
        · obtain ⟨s, c, -, rfl⟩ := mem_iUnion.1 h3
          obtain rfl : c = 0 := (hq.isConeChart s).preimage_vertices.le h2
          exact hxb (mem_iUnion.2 ⟨s, 0, by simp, rfl⟩)
      · obtain ⟨z, rfl⟩ : ∃ z, j z = y := ⟨j.symm y, j.right_inv (hij.ge hyi)⟩
        refine hPj.isCovered.isTwistedAt_apply (hj' z)
          (hP z ⟨not_not.1 fun h2 => hyr (hrj.2 h2), fun hz => hx.2 ?_⟩)
        obtain ⟨s, x, rfl⟩ := hc.exists_eq z
        obtain rfl : x = 0 := (hc.isConeChart s).preimage_vertices.le hz
        rw [hΨ' s 0 (by simp)]
        exact (hq.isConeChart s).preimage_vertices.ge rfl
    · push Not at hy
      obtain ⟨s, z, rfl⟩ := hy
      have hz := (hF.isPair'.source_eq s).ge (mem_univ (0, z))
      rw [hF.apply_of_nonpos s 0 z le_rfl] at hxr ⊢
      exact (hF.agreesAlong' s).isCovered.isTwistedAt_apply hz (hG _ fun h2 => hxr
        (((hF.agreesAlong' s).isPositive.lift_mem_regular_iff hz).2 ⟨mem_univ _, h2⟩))
  · obtain ⟨a, ha, h1, h2⟩ := hF.agreesAt (i (q x)) (hmid hx)
    have h3 : ∀ᶠ z in 𝓝 x, z ∈ a.target ∧ a.symm z = i (q z) := by
      filter_upwards [hball.isOpen_compl.mem_nhds hx, (hqc hx).eventually h1,
        (hqc hx).eventually (a.open_source.eventually_mem ha)] with z hz h4 h5
      have h6 : a (i (q z)) = z := h4.trans (hΨ z hz)
      exact ⟨h6 ▸ a.map_source h5, (congrArg a.symm h6.symm).trans (a.left_inv h5)⟩
    obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 h3
    let k := a.symm.trans ((OpenPartialHomeomorph.refl Y).trans i.symm)
    have hk : a.symm x ∈ i.target := (hO x hxO).2 ▸ i.map_source (hi' (q x))
    refine ⟨k.restrOpen O hOo, ⟨⟨(hO x hxO).1, mem_univ _, hk⟩, hxO⟩, ?_,
      (h2.isPositive.symm.trans (hT₀.trans hFi.isPositive.symm)).restrOpen hOo,
      .of_forall fun z hz => ⟨fun z => R (a.symm z), ?_, k, hz.1, .rfl,
        h2.symm.isCovered.trans (hFR.trans hFi.symm.isCovered)⟩⟩
    · filter_upwards [hOo.mem_nhds hxO] with z hz
      exact (congrArg i.symm (hO z hz).2).trans (i.left_inv (hi' _))
    · filter_upwards [hOo.mem_nhds hz.2] with z hz using congrArg R (hO z hz).2

end FurtherProofs.WebHomology
