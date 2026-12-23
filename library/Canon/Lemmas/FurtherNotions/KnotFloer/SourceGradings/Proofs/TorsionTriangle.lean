/-
Lemmas only: classes of triangles to the torsion generators of the zero surgery.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.DiagramHomology
import Canon.Lemmas.FloerAnalysis.IND.PeriodicMeasures
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.JumpVectors
import Canon.Lemmas.FloerAnalysis.TRI.CornerClasses
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.ArcFunctional
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.LongitudeRegions

/-!
# Triangles to torsion generators

In a triple of the zero surgery on a knot in a manifold without torsion in its first homology let a
class of triangles lead from a torsion generator `x` to some generator of the zero surgery.  Then a
class leads from `x` to every torsion generator `y` of the zero surgery.  For the arcs between the
two generators of the zero surgery turn no map that is dual to a combination of the first circles
which is orthogonal to the middle ones: such a combination bounds, together with circles of the last
family, a periodic domain on which the first Chern classes vanish.  So the arcs are homologous to a
combination of the circles of the first two families.

## Main results

* `FurtherNotions.KnotFloer.exists_circleSum_eq_last`: circles homologous to those of the last family.
* `FurtherNotions.KnotFloer.IsZeroSurgeryTriple.nonempty_triangleClass`: the class of triangles.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery FloerTheory.AbsoluteGrading Manifold3

noncomputable section

namespace FurtherNotions.KnotFloer

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {w z : S} {i j : Fin d}

/-- **The circles of the middle family other than the meridian** are homologous to circles of the
last family. -/
theorem exists_circleSum_eq_last (hT : IsTwoHandleTriple a b c w 1)
    (hij : (range (b i) ∩ range (c j)).ncard = 1) {n : Fin d → ℤ} (hn : n i = 0) :
    ∃ m : Fin d → ℤ, circleSum b hT.1.2.2.1.isCurveFamily.continuous n =
      circleSum c hT.1.2.2.2.1.isCurveFamily.continuous m := by
  classical
  have hb := hT.1.2.2.1
  have hc := hT.1.2.2.2.1
  obtain ⟨σ, L, hL, hne, -, h2⟩ := hT.2
  obtain rfl : j = σ i := by
    by_contra hj
    rw [disjoint_iff_inter_eq_empty.1 (hne i j hj), ncard_empty] at hij
    exact absurd hij (by norm_num)
  have hi : i ∈ L := by
    by_contra hi
    rw [(h2 i hi).1] at hij
    exact absurd hij (by norm_num)
  obtain ⟨i', rfl⟩ := Finset.card_eq_one.1 hL
  obtain rfl := Finset.mem_singleton.1 hi
  have key : ∀ k, k ≠ i → ∃ ε : ℤ, degree ⟨b k, hb.isCurveFamily.continuous k⟩ =
      ε • degree ⟨c (σ k), hc.isCurveFamily.continuous (σ k)⟩ := fun k hk => by
    obtain ⟨-, F, hF, hF0, hinj, hr, -⟩ := h2 k fun h => hk (Finset.mem_singleton.1 h)
    have := hT.1.1.compactSpace
    have hgc : Continuous fun v => F (1, v) := hF.comp (by fun_prop)
    obtain ⟨ε, hε⟩ := BDC.exists_units_degree_comp ⟨fun v => F (1, v), hgc⟩
      ⟨c (σ k), hc.isCurveFamily.continuous (σ k)⟩ (hgc.isClosedEmbedding hinj).isEmbedding
      (hc.1 (σ k)).isEmbedding hr
    have hhom : (⟨b k, hb.isCurveFamily.continuous k⟩ : C(Circle, S)).Homotopic
        ⟨fun v => F (1, v), hgc⟩ := ⟨⟨⟨F, hF⟩, hF0, fun _ => rfl⟩⟩
    refine ⟨ε, LinearMap.ext fun u => ?_⟩
    rw [degree_eq_of_homotopic hhom u]
    obtain ⟨v, rfl⟩ := cls_surjective u
    rw [degree_cls, hε v, LinearMap.smul_apply, degree_cls, smul_eq_mul]
  choose! ε hε using key
  refine ⟨fun l => n (σ.symm l) * ε (σ.symm l), ?_⟩
  refine Finset.sum_equiv σ (by simp) fun k _ => ?_
  simp only [σ.symm_apply_apply]
  rcases eq_or_ne k i with rfl | hk
  · rw [hn, zero_mul, zero_smul, zero_smul]
  · rw [hε k hk, smul_smul]

/-- The points of a generator are crossings. -/
theorem isCrossing_of_mem_points (hT : IsPointedTriple a b c w) {y : SymmetricProductSpace S d}
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ c)) :
    ∀ p ∈ SymmetricProductSpace.points y, IsCrossing (range ∘ a) (range ∘ c) p := by
  obtain ⟨⟨q, hq, rfl⟩, r, hr, hrq⟩ := hy
  intro p hp
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hrq
  rw [SymmetricProductSpace.points_mk, Multiset.mem_coe, List.mem_ofFn] at hp
  obtain ⟨k, rfl⟩ := hp
  exact MOV.exists_isCrossingChart_of_crosses hT.2.1.isCurveFamily hT.2.2.2.1.isCurveFamily
    hT.2.2.2.2.2.1.crosses ⟨mem_iUnion.2 ⟨k, hq k⟩, mem_iUnion.2 ⟨τ k, congrFun hτ k ▸ hr (τ k)⟩⟩

variable [Nonempty S]

/-- Loops at two generators whose domains differ by a constant see whether the point measures
agree: the indices then differ by twice the constant. -/
theorem pointMeasure_eq_of_loops (hT : IsPointedTriple a b c w) {v y : SymmetricProductSpace S d}
    (hv : v ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    {γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v}
    {δ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) y y} {f g : S → ℤ} {μ ν k : ℤ}
    (hf : IsDomain (range ∘ a) (range ∘ c) γ f) (hg : IsDomain (range ∘ a) (range ∘ c) δ g)
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ c) γ μ)
    (hν : IsMaslovIndex (range ∘ a) (range ∘ c) δ ν)
    (hfg : ∀ p ∈ offCurves (range ∘ a) (range ∘ c), g p = f p + k) (h : ν = μ + 2 * k) :
    pointMeasure (range ∘ a) (range ∘ c) f v = pointMeasure (range ∘ a) (range ∘ c) f y := by
  have := hT.1.compactSpace
  have := hT.1.connectedSpace
  have ha := hT.2.1.isCurveFamily
  have hc := hT.2.2.2.1.isCurveFamily
  have hac := hT.2.2.2.2.2.1.crosses
  have hsm : ∀ {e : Fin d → Circle → S}, IsAttachingFamily e w →
      ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => e k (Circle.exp θ) := fun he k =>
    ((he.1 k).comp_circleExp (by simp)).1
  obtain ⟨σ, Z, sgn, ψ, hσ, hzero, hsgn, hσa, hψ, hσb, hψX, hsum⟩ :=
    RegionIndex.exists_quarticSection ha hc hac (hsm hT.2.1) (hsm hT.2.2.2.1)
  have hψ' : ∀ k, Continuous fun t => ψ (c k t) := fun k => hψ.comp (hc.continuous k)
  have e₁ := IND.index_formula_of_section ha hc hac hσ hzero hsgn hσa hψ' hσb hψX hsum hv hv hμ hf
  have e₂ := IND.index_formula_of_section ha hc hac hσ hzero hsgn hσa hψ' hσb hψX hsum hy hy hν hg
  have h' : EqOn g (fun p => f p + k) (offCurves (range ∘ a) (range ∘ c)) := hfg
  have hreg : ∀ R ∈ regions (range ∘ a) (range ∘ c), ∀ s ∈ R, f s = regionValue f R :=
    fun R hR s hs => hf.eqOn_region
      (fun k => (isCompact_range (ha.continuous k)).isClosed)
      (fun k => (isCompact_range (hc.continuous k)).isClosed) hR hs
  have hcr := isCrossing_of_mem_points hT hy
  rw [eulerMeasure_congr h', pointMeasure_congr h',
    FloerAnalysis.eulerMeasure_add_const ha hc hac (hsm hT.2.1) (hsm hT.2.2.2.1) hreg,
    pointMeasure_add_const f k hcr, hT.1.eulerCharacteristic_eq_of_punctured, h] at e₂
  push_cast at e₂
  linarith

variable {P : S → ℤ}

/-- **A combination of the first circles that is orthogonal to the middle ones** bounds, with
circles of the last family, a periodic domain that has equal point measures at a generator joined
by triangles to torsion generators and at a torsion generator. -/
theorem IsZeroSurgeryTriple.exists_pointMeasure_eq (h : IsZeroSurgeryTriple a b c w z i j P)
    (hd : 0 < d) {x θ v y : SymmetricProductSpace S d}
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (hx0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) γ μ →
      IsClassMultiplicity (range ∘ a) (range ∘ b) w γ n → μ = 2 * n)
    (hy0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) y y) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ c) γ μ →
      IsClassMultiplicity (range ∘ a) (range ∘ c) w γ n → μ = 2 * n)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v)
    {ja : Fin d → ℤ} (hja : ∀ l, ∑ k, ja k * algebraicIntersection (a k) (b l) = 0) :
    ∃ (R : S → ℤ) (jc : Fin d → ℤ), HasPeriodicBoundary a b c w R ja 0 jc ∧
      (∀ p ∈ offCurves (range ∘ a) (range ∘ c),
        ∀ q ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ c)) p, R q = R p) ∧
      pointMeasure (range ∘ a) (range ∘ c) R v = pointMeasure (range ∘ a) (range ∘ c) R y := by
  obtain ⟨hx, hθ, hv⟩ := corners_mem ψ
  have hT₁ := h.isTwoHandleTriple.1
  have hT := hT₁.1
  have := hT.1.compactSpace
  obtain ⟨hS, ha, hb, hc, hab, hac, hbc, htri⟩ := id hT
  have hA := ha.isCurveFamily
  have hB := hb.isCurveFamily
  have hC := hc.isCurveFamily
  obtain ⟨ja₀, jc₀, hP, -, hj⟩ := h.exists_hasPeriodicBoundary
  -- the combination bounds with middle circles
  choose u hu hu0 using fun l => exists_isDualClass (hb.1 l)
  obtain ⟨n, hn⟩ := exists_eq_circleSum hS hb hu hu0 (circleSum a hA.continuous ja) fun l => by
    have htr : ∀ k s t, b l s = a k t → crossingSign (b l) (a k) s t ≠ 0 := fun k s t e h' => by
      rw [Reflection.crossingSign_swap, neg_eq_zero] at h'
      exact hab k l t s e.symm h'
    have hk : ∀ k, degree ⟨a k, hA.continuous k⟩ (u l) = -algebraicIntersection (a k) (b l) :=
      fun k => (hu l _ (ha.1 k) (htr k)).trans (algebraicIntersection_swap _ _)
    simp only [circleSum, LinearMap.sum_apply, LinearMap.smul_apply, hk, smul_eq_mul, mul_neg,
      Finset.sum_neg_distrib, hja, neg_zero]
  obtain ⟨R₁, hR₁⟩ := exists_periodicBoundary hT (ja := ja) (jb := -n) (jc := 0) (by
    rw [hn]
    simp [circleSum])
  have hn0 : n i = 0 := neg_eq_zero.1
    (eq_zero_of_longitude hT₁ h.ncard_eq_one hP (by rw [hj]; exact one_ne_zero) hR₁)
  -- and with last circles
  obtain ⟨m, hm⟩ := exists_circleSum_eq_last hT₁ h.ncard_eq_one hn0
  obtain ⟨R₂, hR₂⟩ := exists_periodicBoundary hT (ja := 0) (jb := n) (jc := -m) (by
    rw [hm]
    simp [circleSum])
  have hR : HasPeriodicBoundary a b c w (R₁ + R₂) ja 0 (-m) := by
    simpa using hR₁.combination 1 1 hR₂
  -- its Chern value is zero
  obtain ⟨L, hadd, hcongr, hL⟩ := (hasQuadraticIndex_of_pos hd hT).exists_pairing ψ
  have h1 : L R₁ = 0 := ((hL R₁ ⟨_, _, _, hR₁⟩ 0).1
    (hasTriangleChernPairing_zero_of_no_third_jump hT hd hx hθ hx0 ψ hR₁)).symm
  have h2 : L R₂ = 0 := ((hL R₂ ⟨_, _, _, hR₂⟩ 0).1
    (hasTriangleChernPairing_zero_of_no_first_jump hT hd hθ (h.isTorsion θ hθ) ψ hR₂)).symm
  have h3 : L (R₁ + R₂) = 0 := by rw [hadd _ _ ⟨_, _, _, hR₁⟩ ⟨_, _, _, hR₂⟩, h1, h2, add_zero]
  -- the loops
  have hT' : IsPointedTriple a c b w := ⟨hS, ha, hc, hb, hac, hab,
    FloerTheory.GradingAgreement.isTransversePair_comm hbc, by rwa [inter_right_comm]⟩
  have hoff : offTriple a c b = offTriple a b c := by simp only [offTriple, union_right_comm]
  have hw : w ∈ offTriple a b c := fun h' =>
    h'.elim (fun h' => h'.elim ha.2.2.2 hb.2.2.2) hc.2.2.2
  have hR' := hasPeriodicBoundary_comm₂₃ hR
  obtain ⟨γ, f, k, hf, hfR⟩ := exists_isDomain_of_no_third_jump hT' hd hv hR'
  obtain ⟨δ, g, l, hg, hgR⟩ := exists_isDomain_of_no_third_jump hT' hd hy hR'
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hA hC hac.crosses γ
  obtain ⟨ν, hν, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hA hC hac.crosses δ
  have hfw : f w = k := by rw [hfR w (hoff ▸ hw), hR.2.1, zero_add]
  have hgw : g w = l := by rw [hgR w (hoff ▸ hw), hR.2.1, zero_add]
  have hwac : w ∈ offCurves (range ∘ a) (range ∘ c) := fun h' => h'.elim ha.2.2.2 hc.2.2.2
  have hν2 : ν = 2 * g w := hy0 δ ν _ hν ((hg w hwac _).2 rfl)
  obtain ⟨ja₁, jc₁, hf₁⟩ := FurtherNotions.ChernSquare.exists_hasPeriodicBoundary_of_loop (b := b)
    (z := w) hA hC hf
  have heq : EqOn (fun p => f p - f w) (R₁ + R₂) (offTriple a b c) := fun p hp => by
    show f p - f w = _
    rw [hfR p (hoff ▸ hp), hfw, add_sub_cancel_right]
  have hμ2 : 0 = μ - 2 * f w := (FurtherNotions.ChernSquare.hasTriangleChernPairing_iff_of_loop hT
    (ψ := ψ) hd hf hμ 0).1 ((hL _ ⟨_, _, _, hf₁⟩ 0).2 (by
      rw [hcongr _ _ ⟨_, _, _, hf₁⟩ ⟨_, _, _, hR⟩ heq, h3]))
  have hregf := fun p (hp : p ∈ offCurves (range ∘ a) (range ∘ c)) q
    (hq : q ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ c)) p) =>
      hf.eq_of_mem_connectedComponentIn (fun k => (isCompact_range (hA.continuous k)).isClosed)
        (fun k => (isCompact_range (hC.continuous k)).isClosed) hp hq
  have hregg := fun p (hp : p ∈ offCurves (range ∘ a) (range ∘ c)) q
    (hq : q ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ c)) p) =>
      hg.eq_of_mem_connectedComponentIn (fun k => (isCompact_range (hA.continuous k)).isClosed)
        (fun k => (isCompact_range (hC.continuous k)).isClosed) hp hq
  have hgf : ∀ p ∈ offCurves (range ∘ a) (range ∘ c), g p = f p + (l - k) := fun p hp => by
    have := ChartedSpace.locallyConnectedSpace ℂ S
    have hopen : IsOpen (offCurves (range ∘ a) (range ∘ c)) := by
      have h1 : ∀ {g : Fin d → Circle → S}, IsCurveFamily g → IsClosed (curveUnion (range ∘ g)) :=
        fun hg => isClosed_iUnion_of_finite fun k => (isCompact_range (hg.continuous k)).isClosed
      exact ((h1 hA).union (h1 hC)).isOpen_compl
    obtain ⟨q, hq, hqb⟩ := (dense_compl_iUnion_range hB).inter_open_nonempty _
      hopen.connectedComponentIn ⟨p, _root_.mem_connectedComponentIn hp⟩
    have hqo := connectedComponentIn_subset _ _ hq
    have hqT : q ∈ offTriple a c b := fun h => h.elim
      (fun h => h.elim (fun h => hqo (.inl h)) fun h => hqo (.inr h)) hqb
    rw [← hregf p hp q hq, ← hregg p hp q hq, hfR q hqT, hgR q hqT]
    ring
  have key := pointMeasure_eq_of_loops hT hv hy hf hg hμ hν hgf (by
    rw [hν2, hgw]
    linarith [hfw ▸ hμ2])
  refine ⟨fun p => f p - f w, jc₁, ?_, fun p hp q hq => congrArg (· - f w) (hregf p hp q hq), ?_⟩
  · rwa [HasPeriodicBoundary.first_eq hT hf₁ hR heq] at hf₁
  · have hcr : ∀ {x : SymmetricProductSpace S d}, x ∈ torus (range ∘ a) ∩ torus (range ∘ c) →
        ∀ p ∈ SymmetricProductSpace.points x, IsCrossing (range ∘ a) (range ∘ c) p :=
      fun hx => isCrossing_of_mem_points hT hx
    simp only [sub_eq_add_neg]
    rw [pointMeasure_add_const f _ (hcr hv), pointMeasure_add_const f _ (hcr hy), key]

/-- **Triangles to torsion generators.**  In a triple of the zero surgery on a knot in a manifold
without torsion in its first homology, a generator that is joined by triangles to some generator of
the zero surgery is joined to all torsion generators of the zero surgery. -/
theorem IsZeroSurgeryTriple.nonempty_triangleClass (h : IsZeroSurgeryTriple a b c w z i j P)
    (hd : 0 < d) [Module.Free ℤ ((Fin d → ℤ) ⧸ Submodule.span ℤ
      (range (Matrix.of fun k l => algebraicIntersection (a k) (b l)).col))]
    {x θ v y : SymmetricProductSpace S d} (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (hx0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) γ μ →
      IsClassMultiplicity (range ∘ a) (range ∘ b) w γ n → μ = 2 * n)
    (hy0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) y y) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ c) γ μ →
      IsClassMultiplicity (range ∘ a) (range ∘ c) w γ n → μ = 2 * n)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v) :
    Nonempty (TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y) := by
  have hT := h.isTwoHandleTriple.1.1
  have := hT.1.compactSpace
  have := hT.1.connectedSpace
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨hS, ha, hb, hc, hab, hac, hbc, htri⟩ := id hT
  have hA := ha.isCurveFamily
  have hB := hb.isCurveFamily
  have hC := hc.isCurveFamily
  obtain ⟨f, sa, ea, sb, eb, sc, ec, -, -, hea, hec, heb, hsum⟩ := exists_triangle_edges hA hB hC ψ
  have hlift : ∀ {e : Fin d → Circle → S}, ∀ w ∈ torus (range ∘ e),
      ∃ ϑ : Fin d → ℝ, SymmetricProductSpace.mk (fun k => e k (Circle.exp (ϑ k))) = w := by
    rintro e w ⟨q, hq, rfl⟩
    choose u hu using hq
    choose ϑ hϑ using fun k => Circle.exp_surjective (u k)
    exact ⟨ϑ, congrArg _ (funext fun k => by rw [hϑ, hu])⟩
  obtain ⟨ta, hta⟩ := hlift y hy.1
  obtain ⟨tc, htc⟩ := hlift y hy.2
  obtain ⟨Φ, hΦ⟩ := exists_functional_of_arcs hA.continuous hC.continuous (sa := ea) (ea := ta)
    (sc := tc) (ec := sc) (hta.trans htc.symm) (hec.start.trans hea.finish.symm)
  -- the functional on the classes dual to the first circles
  choose u hud hu hu' using fun k => exists_isDualClass_cls (ha.1 k)
  have hu0 : ∀ k, degree (circleMap (ha.1 k)) (cls (u k)) = 0 := fun k => by
    rw [degree_cls, show (u k).comp (circleMap (ha.1 k)) = ContinuousMap.const Circle (-1) from
      ContinuousMap.ext fun t => (hu k _).2 (mem_range_self t)]
    exact Circle.degree_const _
  obtain ⟨r, hr⟩ := exists_mulVec_eq (Q := Matrix.of fun k l => algebraicIntersection (a k) (b l))
    (q := fun k => Φ (cls (u k))) fun ja hja => by
      obtain ⟨R, jc, hR, hreg, hpm⟩ := h.exists_pointMeasure_eq hd hy hx0 hy0 ψ hja
      choose Ha hHa using fun k => exists_isCircleLift (∏ i, u i ^ ja i) (hA.continuous k)
      choose Hc hHc using fun k => exists_isCircleLift (∏ i, u i ^ ja i) (hC.continuous k)
      have h1 := sum_turns_eq hT hR hreg hu hu' hud hea.finish hta htc hec.start hHa hHc
      rw [hΦ _ Ha Hc hHa hHc, hpm, sub_self, Rat.cast_zero, mul_zero] at h1
      have h2 := Int.cast_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (by positivity))
      rw [cls_prod_zpow] at h2
      simpa [map_sum, map_zsmul] using h2
  -- it is a combination of circles of the first two families
  obtain ⟨n, hn⟩ := exists_eq_circleSum hS ha hud hu0 (Φ - circleSum b hB.continuous r) fun k => by
    have h1 := congrFun hr k
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at h1
    rw [LinearMap.sub_apply, ← h1, sub_eq_zero]
    simp only [circleSum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ => by
      rw [mul_comm, ← hud k _ (hb.1 l) (hab k l)]
  -- the arcs of the class
  have hshift : ∀ {e : Fin d → Circle → S} {ϑ : Fin d → ℝ} (K : Fin d → ℤ),
      SymmetricProductSpace.mk (fun k => e k (Circle.exp (ϑ k + K k * (2 * π)))) =
        SymmetricProductSpace.mk (fun k => e k (Circle.exp (ϑ k))) := fun K =>
    congrArg _ (funext fun k => congrArg _ (Circle.exp_eq_exp.2 ⟨K k, rfl⟩))
  obtain ⟨χ, -⟩ := exists_triangleClass_of_arcs hS
    ((Nat.lt_or_ge 1 d).imp id fun h1 => ⟨by omega, h1⟩) hA hB hC (sa := sa)
    (ea := fun k => ta k + (-n) k * (2 * π)) (sb := sb) (eb := fun k => eb k + (-r) k * (2 * π))
    (sc := tc) (ec := ec) hea.start ((hshift _).trans hta) htc hec.finish heb.start
    ((hshift _).trans heb.finish) fun g Ha Hb Hc la lb lc => by
      have h1 := hsum g Ha Hb Hc la lb lc
      have h2 := hΦ g Ha Hc la lc
      have h3 := LinearMap.congr_fun hn (cls g)
      rw [LinearMap.sub_apply, circleSum_cls, circleSum_cls, sub_eq_iff_eq_add] at h3
      rw [FloerTheory.GradingAgreement.sum_lift_add_turns hA.continuous la,
        FloerTheory.GradingAgreement.sum_lift_add_turns hB.continuous lb]
      rw [h3] at h2
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib] at h1 h2 ⊢
      push_cast at h2 ⊢
      linarith
  exact ⟨χ⟩

end FurtherNotions.KnotFloer

end
