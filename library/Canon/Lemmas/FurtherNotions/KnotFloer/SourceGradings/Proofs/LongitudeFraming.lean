/-
The longitude of a zero surgery is framed by the Heegaard surface as by a Seifert surface.
-/
import Canon.Lemmas.FloerTheory.CobordismDegree.ClosedDomain
import Canon.Lemmas.FloerAnalysis.TwoHandleLink.PushedDisc
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusCurves
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.LongitudeRegions

/-!
# The framing of the longitude

The circles of a zero surgery on a marked Heegaard diagram contain a longitude of the knot.  The
framing of the longitude by the Heegaard surface is the one of a Seifert surface.

## Main results

* `FurtherNotions.KnotFloer.IsZeroSurgeryTriple.isZeroFramed`: the framing of the longitude.
-/

open scoped Manifold ContDiff
open Set Function Metric HeegaardFloer FloerAnalysis FloerTheory.AbsoluteGrading FundamentalGroup
open FloerAnalysis.TwoHandleLink (lift continuous_lift lift_zero lift_of_notMem four_le_norm_lift)
open FloerLinks.Greene (IsSurfaceTube)
open LowDimensionalTopology.Tower (nullhomotopic_of_disc)

noncomputable section

namespace FurtherNotions.KnotFloer

/-- The disc coordinate of a tube is raised, and the rest of the manifold stays. -/
theorem exists_raisedTube {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1} (U : Knot.Tube K) :
    ∃ F : C(ℝ × M, M), (∀ τ t w, F (τ, U 0 (t, w)) = U 0 (t, lift τ w)) ∧
      ∀ τ, ∀ x ∉ range (U 0), F (τ, x) = x := by
  have he := U.isOpenEmbedding_apply_arg
  refine ⟨⟨_, AdditionalLemmas.Lego.continuous_extend he
    (K := (univ : Set Circle) ×ˢ closedBall (0 : ℂ) 4) (isCompact_univ.prod
      (isCompact_closedBall 0 4)) (k := fun τ q => (q.1, lift τ q.2)) ?_ ?_⟩, fun τ t w => ?_,
    fun τ x hx => ?_⟩
  · exact (continuous_fst.comp continuous_snd).prodMk
      (continuous_lift.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  · exact fun t q h => Prod.ext rfl (lift_of_notMem fun hw => h ⟨mem_univ _, hw⟩)
  · have h := he.injective.extend_apply ((fun p : Circle × ℂ => U 0 (Complex.arg (p.1 : ℂ), p.2)) ∘
      fun q => (q.1, lift τ q.2)) id (Circle.exp t, w)
    simp only [U.apply_arg_exp, comp_apply] at h
    exact h
  · refine extend_apply' _ _ _ ?_
    rintro ⟨q, rfl⟩
    exact hx ⟨_, rfl⟩

/-- **The boundary of a triply periodic domain is null-homologous**, for elements of the fundamental
group that represent the circles. -/
theorem sum_smul_of_eq_zero {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {d : ℕ} {a b c : Fin d → Circle → S} {z : S} (hT : IsPointedTriple a b c z) {P : S → ℤ}
    {ja jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja 0 jc) {x : S}
    {p q : Fin d → FundamentalGroup S x}
    (hp : ∀ k, RepresentsLoop (p k) ⟨a k, (hT.2.1.1 k).isEmbedding.continuous⟩)
    (hq : ∀ k, RepresentsLoop (q k) ⟨c k, (hT.2.2.2.1.1 k).isEmbedding.continuous⟩) :
    ∑ k, ja k • Additive.ofMul (Abelianization.of (p k)) +
      ∑ k, jc k • Additive.ofMul (Abelianization.of (q k)) = 0 := by
  obtain ⟨E, u, hu, -⟩ := FloerTheory.CobordismDegree.exists_coordinates hT.1 x
  refine E.injective (funext fun i => ?_)
  have h := LinearMap.congr_fun (sum_smul_degree_eq_zero hT hP) (u i)
  simp only [circleSum, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at h
  rw [← hu, map_zero, Pi.zero_apply, map_add, map_sum, map_sum, ← h]
  simp only [map_zsmul, FloerTheory.CobordismDegree.loopPairing_eq_degree (hp _),
    FloerTheory.CobordismDegree.loopPairing_eq_degree (hq _)]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}
  {z : D.Surface} {c : Fin (D.genus + 1 - 1) → Circle → D.Surface} {i j : Fin (D.genus + 1 - 1)}
  {P : D.Surface → ℤ}

/-- **The framing of the longitude.**  The parallel of the longitude on the Heegaard surface is
null-homologous in the complement of the longitude. -/
theorem IsZeroSurgeryTriple.isZeroFramed
    (h : IsZeroSurgeryTriple D.lower D.upper c D.basepoint z i j P) {K : Knot.Link (𝓡 3) Y 1}
    (hK : ∀ t, K 0 t = D.inclusion (c j (Circle.exp t))) {U : Knot.Tube K}
    (hU : IsSurfaceTube D.lowerBody D.upperBody U) : U.IsZeroFramed := by
  have hT := h.isTwoHandleTriple.1.1
  obtain ⟨ja, jc, hP, -, hj⟩ := h.exists_hasPeriodicBoundary
  obtain ⟨hS, ha, -, hc, -⟩ := id hT
  have hC := D.isDiagram.complexStructure
  have hι := hC.isEmbedding.continuous
  have hmem : ∀ p, D.inclusion p ∈ D.lowerBody ∩ D.upperBody := fun p =>
    hC.range_eq ▸ mem_range_self p
  -- the tube with the lower body above
  rw [← Knot.Tube.isZeroFramed_conj_iff]
  have hV : ∀ t w, (U.conj 0 (t, w) ∈ D.lowerBody ↔ 0 ≤ w.im) ∧
      (U.conj 0 (t, w) ∈ D.upperBody ↔ w.im ≤ 0) := fun t w => by
    rw [Knot.Tube.conj_apply]
    simpa using hU t (starRingEnd ℂ w)
  generalize U.conj = V at hV ⊢
  obtain ⟨F, hF, hF'⟩ := exists_raisedTube V
  have hF0 : ∀ x, F (0, x) = x := fun x => by
    by_cases hx : x ∈ range (V 0)
    · obtain ⟨⟨t, w⟩, rfl⟩ := hx
      rw [hF, lift_zero]
    · exact hF' 0 x hx
  -- points that are moved off the knot or stay off it
  have hlow : ∀ x ∈ D.lowerBody, F (1, x) ∈ (range (K 0))ᶜ := by
    rintro x hx ⟨s, hs⟩
    rw [← V.core] at hs
    by_cases hxV : x ∈ range (V 0)
    · obtain ⟨⟨t, w⟩, rfl⟩ := hxV
      rw [hF] at hs
      have h4 := four_le_norm_lift ((hV t w).1.1 hx)
      rw [← (V.injective hs).2.1, norm_zero] at h4
      linarith
    · rw [hF' _ _ hxV] at hs
      exact hxV ⟨_, hs⟩
  have hoff : ∀ τ p, D.inclusion p ∉ range (K 0) → F (τ, D.inclusion p) ∈ (range (K 0))ᶜ := by
    rintro τ p hp ⟨s, hs⟩
    rw [← V.core] at hs
    by_cases hxV : D.inclusion p ∈ range (V 0)
    · obtain ⟨⟨t, w⟩, hw⟩ := hxV
      rw [← hw, hF] at hs
      have h1 : w.re = 0 := by simpa [lift] using (congrArg Complex.re (V.injective hs).2.1).symm
      have h2 := hmem p
      rw [← hw] at h2
      refine hp ⟨t, ?_⟩
      rw [← V.core, ← hw, show w = 0 from Complex.ext h1
        (le_antisymm ((hV t w).2.1 h2.2) ((hV t w).1.1 h2.1))]
    · rw [hF' _ _ hxV] at hs
      exact hxV ⟨_, hs⟩
  have hcj : ∀ p, p ∉ range (c j) → D.inclusion p ∈ (range (K 0))ᶜ := by
    rintro p hp ⟨s, hs⟩
    exact hp ⟨_, hC.isEmbedding.injective ((hK s).symm.trans hs)⟩
  let A : ∀ k, C(Circle, D.Surface) := fun k => ⟨D.lower k, (ha.1 k).isEmbedding.continuous⟩
  let C : ∀ k, C(Circle, D.Surface) := fun k => ⟨c k, (hc.1 k).isEmbedding.continuous⟩
  let f : C(D.Surface, ↥(range (K 0))ᶜ) := ⟨fun p => ⟨F (1, D.inclusion p), hlow _ (hmem p).1⟩,
    (F.continuous.comp (continuous_const.prodMk hι)).subtype_mk _⟩
  -- the lower circles bound discs off the knot
  have hfA : ∀ k, (f.comp (A k)).Nullhomotopic := fun k => by
    obtain ⟨E, h1, h2, -, h3⟩ := D.isDiagram.isPointed.lower_bounds k
    exact nullhomotopic_of_disc ⟨fun w => ⟨F (1, E w), hlow _ (h2 (mem_range_self w))⟩,
      (F.continuous.comp (continuous_const.prodMk h1.continuous)).subtype_mk _⟩
      fun u => Subtype.ext (congrArg (fun x => F (1, x)) (h3 _ u rfl))
  -- the circles but the longitude are homotopic to upper circles, which bound discs off the knot
  have hfC : ∀ l, l ≠ j → (f.comp (C l)).Nullhomotopic := fun l hl => by
    obtain ⟨σ, L, hL, hne, -, hL2⟩ := h.isTwoHandleTriple.1.2
    obtain ⟨k, rfl⟩ := σ.surjective l
    have h1 := h.ncard_eq_one
    obtain rfl : j = σ i := by
      by_contra hij
      rw [disjoint_iff_inter_eq_empty.1 (hne i j hij), ncard_empty] at h1
      exact zero_ne_one h1
    have hk : k ∉ L := fun hk => by
      refine hl (congrArg σ (Finset.card_le_one.1 hL.le k hk i ?_))
      by_contra hi
      rw [(hL2 i hi).1] at h1
      norm_num at h1
    obtain ⟨-, G, hG, hG0, hG1, hGr, hGj⟩ := hL2 k hk
    have hGj : ∀ p, G p ∉ range (c (σ i)) := fun p hp =>
      hGj p (Or.inr (Or.inr (Or.inr (mem_iUnion₂.2 ⟨_, hl.symm, hp⟩))))
    let γ : unitInterval → C(Circle, ↥(range (K 0))ᶜ) := fun τ =>
      ⟨fun u => ⟨D.inclusion (G (τ, u)), hcj _ (hGj _)⟩,
        (hι.comp (hG.comp (by fun_prop))).subtype_mk _⟩
    have hγ : (γ 0).Nullhomotopic := by
      obtain ⟨E, h1, -, h3, h4⟩ := D.isDiagram.isPointed.upper_bounds k
      have hE : ∀ w, E w ∈ (range (K 0))ᶜ := by
        rintro w ⟨t, ht⟩
        have hw := (h3 w).1 (ht ▸ hK t ▸ (hmem _).1)
        exact hcj _ (hG0 ⟨w, mem_sphere_zero_iff_norm.2 hw⟩ ▸ hGj _) ⟨t, ht.trans (h4 w _ rfl)⟩
      exact nullhomotopic_of_disc ⟨fun w => ⟨E w, hE w⟩, h1.continuous.subtype_mk _⟩ fun u =>
        Subtype.ext ((h4 _ u rfl).trans (congrArg D.inclusion (hG0 u).symm))
    let δ : C(Circle, ↥(range (K 0))ᶜ) := ⟨fun u => ⟨D.inclusion (c (σ k) u), hcj _ fun hu =>
      disjoint_left.1 (hc.2.1 hl) ⟨u, rfl⟩ hu⟩, (hι.comp (C (σ k)).continuous).subtype_mk _⟩
    have hγ' : (γ 1).Nullhomotopic := by
      obtain ⟨y, hy⟩ := hγ
      exact ⟨y, .trans (.symm ⟨⟨⟨fun p => γ p.1 p.2, (hι.comp hG).subtype_mk _⟩, fun _ => rfl,
        fun _ => rfl⟩⟩) hy⟩
    have hδ : δ.Nullhomotopic := by
      -- the circle is a reparametrisation of the end of the homotopy
      have he := (γ 1).continuous.isClosedEmbedding fun u v huv =>
        hG1 (hC.isEmbedding.injective (congrArg Subtype.val huv))
      have hex : ∀ u, ∃ v, γ 1 v = δ u := fun u => by
        have hu : c (σ k) u ∈ range fun v => G (1, v) := by
          first
            | exact hGr.ge ⟨u, rfl⟩
            | exact hGr.le ⟨u, rfl⟩
        obtain ⟨v, hv⟩ := hu
        exact ⟨v, Subtype.ext (congrArg D.inclusion hv)⟩
      choose φ hφ using hex
      have hφc : Continuous φ :=
        he.isEmbedding.continuous_iff.2 (δ.continuous.congr fun u => (hφ u).symm)
      obtain ⟨y, ⟨H⟩⟩ := hγ'
      exact ⟨y, ⟨⟨⟨fun p => H (p.1, φ p.2), (map_continuous H).comp
        (continuous_fst.prodMk (hφc.comp continuous_snd))⟩,
        fun u => (H.apply_zero (φ u)).trans (hφ u), fun u => H.apply_one (φ u)⟩⟩⟩
    obtain ⟨y, hy⟩ := hδ
    refine ⟨y, .trans (.symm ⟨⟨⟨fun p => ⟨F (p.1, D.inclusion (c (σ k) p.2)),
      hoff _ _ (δ p.2).2⟩, (F.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (hι.comp ((C _).continuous.comp continuous_snd)))).subtype_mk _⟩,
      fun u => Subtype.ext (hF0 _), fun _ => rfl⟩⟩) hy⟩
  -- the longitude is moved to its parallel
  let κ : C(Circle, ↥(range (K 0))ᶜ) := ⟨fun u => ⟨V 0 (Complex.arg (u : ℂ), 1),
    V.apply_notMem_range 0 _ one_ne_zero⟩, (V.isOpenEmbedding_apply_arg.continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  have hne : ∀ s : unitInterval, ((1 - s : ℝ) : ℂ) * lift 1 0 + (s : ℝ) ≠ 0 := fun s hs => by
    have h0 : (s : ℝ) = 0 := by simpa [lift] using congrArg Complex.re hs
    have h4 := four_le_norm_lift (w := 0) le_rfl
    rw [h0, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, add_zero] at hs
    rw [hs, norm_zero] at h4
    linarith
  have hκ : (f.comp (C j)).Homotopic κ := by
    refine ⟨⟨⟨fun p => ⟨V 0 (Complex.arg (p.2 : ℂ), ((1 - p.1 : ℝ) : ℂ) * lift 1 0 + (p.1 : ℝ)),
      V.apply_notMem_range 0 _ (hne _)⟩, (V.isOpenEmbedding_apply_arg.continuous.comp
        (continuous_snd.prodMk (by fun_prop))).subtype_mk _⟩, fun u => Subtype.ext ?_,
      fun u => Subtype.ext ?_⟩⟩
    · show V 0 (_, ((1 - (0 : ℝ) : ℝ) : ℂ) * lift 1 0 + ((0 : ℝ) : ℂ)) = F (1, D.inclusion (c j u))
      rw [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, add_zero, ← hF, V.core, hK,
        Circle.exp_arg]
    · show V 0 (_, ((1 - (1 : ℝ) : ℝ) : ℂ) * lift 1 0 + ((1 : ℝ) : ℂ)) = V 0 (_, 1)
      rw [sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one]
  -- the relation in the first homology of the surface
  have := hS.pathConnectedSpace
  obtain ⟨x⟩ := (inferInstance : Nonempty D.Surface)
  choose p hp using fun k => exists_representsLoop x (A k)
  choose q hq using fun k => exists_representsLoop x (C k)
  have hpq := congrArg (Abelianization.map (FundamentalGroup.map f x)).toAdditive
    (sum_smul_of_eq_zero hT hP hp hq)
  simp only [map_add, map_sum, map_zsmul, map_zero, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
    Abelianization.map_of, ((hp _).map f).eq_one_iff_nullhomotopic.2 (hfA _), map_one, ofMul_one,
    smul_zero, Finset.sum_const_zero, zero_add] at hpq
  rw [Finset.sum_eq_single j (fun l _ hl => by
    rw [((hq l).map f).eq_one_iff_nullhomotopic.2 (hfC l hl), map_one, ofMul_one, smul_zero])
    (fun hj => (hj (Finset.mem_univ j)).elim), hj, one_smul] at hpq
  obtain ⟨r, hr⟩ := ((hq j).map f).of_homotopic hκ
  intro l
  obtain rfl := Subsingleton.elim l 0
  refine (V.parallelHomology_eq_one_iff 0 rfl (circleLoop κ) fun s => V.apply_arg_exp 0 _ 1).2 ?_
  rw [← hr]
  exact (Abelianization.map_of (fundamentalGroupMulEquivOfPath r).toMonoidHom _).symm.trans
    ((congrArg _ (Additive.ofMul.injective hpq)).trans (map_one _))

end FurtherNotions.KnotFloer

end
