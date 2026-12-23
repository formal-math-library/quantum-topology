/-
The limits of sequences of low triangles of longer and longer necks.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.ClassParity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TorusLimit
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TriangleTurns
import Canon.Lemmas.FurtherProofs.NeckTriangles.TriangleLimit

/-!
# The limits of low triangles

A sequence of low triangles over fixed generators, of longer and longer necks, has a subsequence
whose outer parts converge in the open disc, off finitely many points, to a low triangle of the
triple, and whose sums converge to a holomorphic triangle of the torus.  All crossings of the
triangles with a point of the neck are near those of the limit.

## Main results

* `FurtherProofs.NeckTriangles.TripleSetup.exists_limit`: the limits.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

/-- The points of a disc of radius four with norm between two numbers form a nonempty open set. -/
theorem isOpen_and_nonempty_annulus {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {c₀ : BoundaryCoordinates X 1} (hc₀ : (c₀.coord 0).target = ball 0 4)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 4) :
    IsOpen ((c₀.coord 0).source ∩ c₀.coord 0 ⁻¹' {ζ : ℂ | a < ‖ζ‖ ∧ ‖ζ‖ < b}) ∧
      ((c₀.coord 0).source ∩ c₀.coord 0 ⁻¹' {ζ : ℂ | a < ‖ζ‖ ∧ ‖ζ‖ < b}).Nonempty := by
  refine ⟨(c₀.coord 0).isOpen_inter_preimage ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)), ?_⟩
  have hn : ‖(((a + b) / 2 : ℝ) : ℂ)‖ = (a + b) / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hζ : (((a + b) / 2 : ℝ) : ℂ) ∈ (c₀.coord 0).target := by
    rw [hc₀, mem_ball_zero_iff, hn]
    linarith
  refine ⟨_, (c₀.coord 0).map_target hζ, ?_⟩
  rw [mem_preimage, (c₀.coord 0).right_inv hζ, mem_ofPred_eq, hn]
  constructor <;> linarith

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}

/-- **The limits.**  A sequence of bounded low triangles has a subsequence whose outer parts and
sums converge to a low triangle and a triangle of the torus, with all crossings near those of the
limit. -/
theorem TripleSetup.exists_limit (S : TripleSetup Δ J K V T) (hk : D.k = 1)
    (h0 : ∀ x y v, T.triangleIndex x y v ≤ 0) {B : ℝ} {C : ℝ≥0}
    {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℕ → ℝ} {x : D.Generator 0 1}
    {y : D.Generator 1 2} {v : D.Generator 0 2} (hx : x ∈ V 0 1) (hy : y ∈ V 1 2) (hv : v ∈ V 0 2)
    (X : ∀ n, NeckTriangle S B C O (ρ n) (t n) x y v) {k M : ℕ} {δ : ℕ → ℝ}
    (hX : ∀ n, (X n).IsBounded k M (δ n)) (hδ : Tendsto δ atTop (𝓝 0))
    (ht : Tendsto t atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (e₀ : C(closedBall (0 : ℂ) 1, AngleTorus)) (F : Set ℂ), StrictMono φ ∧
      IsLowTriangle K (V 0 1) (V 1 2) (V 0 2) 0 U ∧ T.IsTriangle e₀ ∧ F.Finite ∧
      (∀ z ∈ ball (0 : ℂ) 1 \ F, (∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z, (X (φ p.1)).IsSplitAt p.2) ∧
        Tendsto (fun p : ℕ × ℂ => (X (φ p.1)).outer p.2) (atTop ×ˢ 𝓝 z)
          (𝓝 (diskExtension U z)) ∧
        Tendsto (fun p : ℕ × ℂ => (X (φ p.1)).sum p.2) (atTop ×ˢ 𝓝 z)
          (𝓝 (diskExtension e₀ z))) ∧
      ∀ {P : Set D.Surface}, IsOpen P → P.Nonempty → ∀ {r : ℝ}, 0 < r →
        (∀ q ∈ P, q ∈ (S.coord.coord 0).source ∧ r < ‖S.coord.coord 0 q‖ ∧
          ‖S.coord.coord 0 q‖ < 2) →
        ∃ q ∈ P, ∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) 1,
          oldMap (X (φ n)).c q ∈ points (diskExtension (X (φ n)).u z) →
          ∃ z₀ ∈ ball (0 : ℂ) 1, q ∈ points (diskExtension U z₀) ∧ dist z z₀ < η := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Subsingleton (Fin D.k) := Fin.subsingleton_iff_le_one.2 hk.le
  let m₀ : Fin D.k := ⟨0, hk ▸ one_pos⟩
  have h3 : (2 : ℝ≥0∞) < 3 := by norm_num
  have h3' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hab := S.regular_path 0 1 (by decide)
  have hbc := S.regular_path 1 2 (by decide)
  have hac := S.regular_path 0 2 (by decide)
  obtain ⟨-, τ, -, hfam⟩ := id S.regular_family
  obtain ⟨m, e, he⟩ := Δ.exists_isStripTarget
  have hec := (he 0 1 (by decide)).isClosedEmbedding
  obtain ⟨ε, hε, -, hε1, hεc⟩ := exists_regions_of_core 1 one_pos
  obtain ⟨A, hA⟩ := S.exists_offSquares (he 0 1 (by decide)).contMDiff C M
  choose Z₁ Z₂ h₁ h₂ hoff using fun n => hA (X n) (hX n)
  obtain ⟨h, hh⟩ := S.exists_turns hk
  choose G hG₁ hG hG₂ using fun n => hh (X n) (hX n)
  have hf := fun n => (hoff n (ε := ε) zero_le_one).1
  have hsplit : ∀ n, ∀ z ∈ goodPoints ε 1 (δ n) (Z₁ n) (Z₂ n), (X n).IsSplitAt z := by
    rintro n z ⟨hz, h | h⟩
    · have := h₁ n _ (prod_mono Ioo_subset_Icc_self subset_rfl (discCoord_mem norm_one hz)) h.2
      rwa [discChart_discCoord norm_one hz] at this
    · have hI : ‖-Complex.I‖ = 1 := by simp
      have := h₂ n _ (prod_mono Ioo_subset_Icc_self subset_rfl (discCoord_mem hI hz)) h.2
      rwa [discChart_discCoord hI hz] at this
  -- the crossings off the squares are crossings
  have hcount : ∀ n, ∀ q ∈ (S.coord.coord 0).source, t n ^ 3 < ‖S.coord.coord 0 q‖ →
      ‖S.coord.coord 0 q‖ < 2 →
      {z ∈ ball (0 : ℂ) 1 | oldMap (X n).c q ∈ points (diskExtension (X n).u z)}.Finite ∧
      {z ∈ ball (0 : ℂ) 1 | oldMap (X n).c q ∈ points (diskExtension (X n).u z)}.ncard ≤ k ∧
      {z ∈ goodPoints ε 1 (δ n) (Z₁ n) (Z₂ n) | q ∈ points ((X n).outer z)} ⊆
        {z ∈ ball (0 : ℂ) 1 | oldMap (X n).c q ∈ points (diskExtension (X n).u z)} :=
    fun n q hq hlo hhi => by
      have hC := (X n).isNeckTriple.toIsNeckCoordinate
      have h4 := (pow_lt_pow_right_of_lt_one₀ hC.pos (hC.lt_half.trans (by norm_num))
        (by norm_num : 3 < 4)).trans hlo
      exact ⟨((hX n).ncard_le hq h4 hhi).1, ((hX n).ncard_le hq h4 hhi).2, fun z hz => ⟨hz.1.1,
        ((X n).mem_points_outer_iff (hsplit n z hz.1).split hlo).2 hz.2⟩⟩
  have hP₀ := isOpen_and_nonempty_annulus S.target zero_le_one one_lt_two (by norm_num)
  have hsplit' : ∀ {q : ℂ}, ‖q‖ = 1 → ∀ n, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      (X n).IsSplitAt (discChart q (p.1 + p.2 * Complex.I)) → ∀ a,
        cornerForm q (diskExtension (G n a)) p = h a (cornerForm q (X n).outer p) :=
    fun {q} hq n p hp hs a => hG₁ n a _
      (mem_closedBall_zero_iff.2 (norm_discChart_le hq (by simpa using hp.1))) hs.split
  have h1ab := hab.hasPositiveIndex h3 h3'
  have h1bc := hbc.hasPositiveIndex h3 h3'
  have h1ac := hac.hasPositiveIndex h3 h3'
  obtain ⟨φ, ψ, U, F, hφ, -, hU, hψ, hψk, hF, hlim, hav⟩ := exists_subseq_tendsto_triangle
    (moveData hk S.base_notMem Δ S.base_mem)
    (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) hab.path hbc.path hac.path hfam
    he hδ one_pos hε hε1 hεc (fun n => ⟨⟨(hf n).lower, (hf n).upper, (hf n).corner, (hf n).strip_le,
      (hf n).corner_le⟩, (hf n).first, (hf n).second, (hf n).third⟩) h
    (fun n a p hp => hsplit' norm_one n p hp.2 (h₁ n p hp.2 hp.1.2) a)
    (fun n a p hp => hsplit' (by simp) n p hp.2 (h₂ n p hp.2 hp.1.2) a) hG
    h1ab h1bc h1ac
    (fun x y v ψ μ hne hμ => Δ.index_nonneg_of_mem_regular (by decide) (by decide) (by decide)
      (fun T _ => Δ.hasTriangleFredholmIndex (by decide) (by decide) (by decide) hab.path hbc.path
        hac.path h3 h3' T) S.regular_family hab hbc hac hne hμ) (K := fun _ => k)
    (fun _ => hP₀.1) (fun _ => hP₀.2)
    (fun _ q hq => S.source_subset hq.1)
    (fun _ p hp q ⟨a, ha⟩ => S.mem_nearDiagonal _ ⟨p, mem_points_mk.2 ⟨a, ha⟩, hp.1⟩)
    (fun _ q hq n => by
      have hC := (X n).isNeckTriple.toIsNeckCoordinate
      obtain ⟨h1, h2, h3⟩ := hcount n q hq.1 ((pow_le_one₀ hC.pos.le
        (hC.lt_half.trans (by norm_num)).le).trans_lt hq.2.1) hq.2.2
      exact ⟨h1.subset h3, (ncard_le_ncard h3 h1).trans h2⟩)
    (σ := fun n => T.triangleIndex ((X n).corner 0) ((X n).corner 1) ((X n).corner 2) -
      (X n).index) (fun n => sub_nonneg.2 (X n).index_le)
    (fun n uc huc hturn μ a hμ ha => by
      rw [Fintype.sum_subsingleton _ m₀, Fintype.sum_subsingleton _ m₀]
      exact (hG₂ n uc huc hturn μ _ hμ (ha m₀)).le)
  obtain ⟨θ, x₀, y₀, v₀, e₀, F', hθ, he₀, hhol, hF', hsum⟩ := exists_subseq_tendsto_torusTriangle
    T.isTorusSystem (hδ.comp hφ.tendsto_atTop) ENNReal.ofReal_ne_top one_pos hε hε1 hεc
    fun n => (hoff (φ n) (ε := ε) zero_le_one).2
  have hθt := hθ.tendsto_atTop
  have hlim' : TendstoLocallyUniformlyOn (fun n z => e ((X (φ (θ n))).outer z))
      (fun z => e (diskExtension U z)) atTop (ball 0 1 \ F) := fun W hW z hz =>
    (hlim W hW z hz).imp fun _ h => ⟨h.1, hθt.eventually h.2⟩
  have hav' : ∀ z ∈ ball (0 : ℂ) 1 \ F, ∃ s > 0, ∀ᶠ n in atTop,
      closedBall z s ⊆ goodPoints ε 1 (δ (φ (θ n))) (Z₁ (φ (θ n))) (Z₂ (φ (θ n))) := fun z hz =>
    (hav z hz).imp fun s h => ⟨h.1, hθt.eventually h.2⟩
  refine ⟨fun n => φ (θ n), U, e₀, F ∪ F', hφ.comp hθ, ⟨x, hx, y, hy, v, hv, ψ, 0, hψ, le_rfl, hU⟩,
    ⟨⟨x₀, y₀, v₀, h0 _ _ _, he₀⟩, hhol⟩, hF.union hF', fun z hz => ?_, ?_⟩
  · have hzF : z ∈ ball (0 : ℂ) 1 \ F := ⟨hz.1, fun h => hz.2 (Or.inl h)⟩
    refine ⟨?_, ?_, fun N hN => ?_⟩
    · obtain ⟨s, hs, hev⟩ := hav' z hzF
      exact (hev.prod_mk (closedBall_mem_nhds z hs)).mono fun p hp => hsplit _ _ (hp.1 hp.2)
    · have hO : IsOpen (ball (0 : ℂ) 1 \ F) := isOpen_ball.sdiff hF.isClosed
      have h := tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hlim' z hzF
      rw [hO.nhdsWithin_eq hzF] at h
      exact hec.isInducing.tendsto_nhds_iff.2 (((hec.continuous.tendsto _).comp
        ((hU.2.2.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hz.1)).tendsto.comp
          tendsto_snd)).congr_uniformity h)
    · obtain ⟨s, hs, hev⟩ := hsum z ⟨hz.1, fun h => hz.2 (Or.inr h)⟩ N hN
      exact (hev.prod_mk (closedBall_mem_nhds z hs)).mono fun p hp => hp.1 _ hp.2
  · intro P hPo hPne r hr hP
    have htr : ∀ᶠ n in atTop, t (φ (θ n)) ^ 3 < r :=
      ((ht.comp (hφ.comp hθ).tendsto_atTop).pow 3).eventually_lt_const (by
        rwa [zero_pow three_ne_zero])
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 htr
    obtain ⟨q, hq, hnear⟩ := exists_forall_crossing_near hfam hec.isInducing
      (fun n => hf (φ (θ (n + n₀)))) hU hF (fun W hW z hz => (hlim' W hW z hz).imp fun _ h =>
        ⟨h.1, (tendsto_add_atTop_nat n₀).eventually h.2⟩) (fun z hz => (hav' z hz).imp fun s h =>
        ⟨h.1, (tendsto_add_atTop_nat n₀).eventually h.2⟩) (hψk m₀) hPo hPne
      (fun q hq => S.source_subset (hP q hq).1)
      (fun p hp q ⟨a, ha⟩ => S.mem_nearDiagonal _ ⟨p, mem_points_mk.2 ⟨a, ha⟩, (hP p hp).1⟩)
      fun q hq n => hcount (φ (θ (n + n₀))) q (hP q hq).1
        ((hn₀ _ (Nat.le_add_left _ _)).trans (hP q hq).2.1) (hP q hq).2.2
    refine ⟨q, hq, fun η hη => ?_⟩
    rw [← map_add_atTop_eq_nat n₀]
    exact (hnear η hη).mono fun n hn z hz hzq => by
      obtain ⟨z₀, hz₀, h⟩ := hn z ⟨hz, hzq⟩
      exact ⟨z₀, hz₀.1, h⟩

end FurtherProofs.NeckTriangles

end
