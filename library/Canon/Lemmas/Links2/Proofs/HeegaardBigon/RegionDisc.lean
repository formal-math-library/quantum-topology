/-
Regions of Euler characteristic one are open discs.
-/
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.IND.RegionCount
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.FaceGroup
import Canon.Lemmas.FurtherNotions.AnnularCobordism.SurfaceEuler
import Canon.Lemmas.Port.Manifold.CompactDomain.FreeGroup
import Canon.Lemmas.Port.Manifold.Surface.DiscNeighbourhood
import Canon.Lemmas.Topology.HomotopyEquivPathConnected

/-!
# Regions of Euler characteristic one

An open connected part of a surface that is not compact, and that ends in a collar, has a free
fundamental group.  When its Euler characteristic is one this group is trivial, so by uniformization
the part is an open disc.  This applies to the regions of two families of circles.

## Main results

* `Published2.Links.HeegaardBigon.nonempty_homeomorph_ball_of_height`: the criterion.
* `Published2.Links.HeegaardBigon.nonempty_homeomorph_ball_of_eulerCharacteristic`: the regions of
  two crossing families of circles.
-/

open Set Filter Function Topology TopologicalSpace AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.HeegaardBigon

open FloerAnalysis FloerAnalysis.MorseCount

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S]
  [SecondCountableTopology S]

/-- An open surface that deforms into a compact part of itself and has Euler characteristic one is
simply connected. -/
theorem simplyConnectedSpace_of_push [PathConnectedSpace S] [NoncompactSpace S]
    {C : Set S} (hC : IsCompact C) {r : C(S, S)} (hr : (ContinuousMap.id S).Homotopic r)
    (hrC : ∀ x, r x ∈ C) (hχ : eulerCharacteristic S = 1) : SimplyConnectedSpace S := by
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S :=
    Port.rechartedSpace (I := 𝓘(ℝ, ℂ)) (Homeomorph.refl S)
      (fun _ => BoundarylessManifold.isInteriorPoint) L
  have : IsManifold (𝓡 2) ∞ S :=
    Port.isManifold_rechartedSpace (I := 𝓘(ℝ, ℂ)) (Homeomorph.refl S)
      (fun _ => BoundarylessManifold.isInteriorPoint) L
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_homotopic (n := 2) hC hr hrC
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun x γ => ?_⟩
  have hfree : IsFreeGroup (FundamentalGroup S x) :=
    Port.isFreeGroup_of_homotopic_isCompact hC (range_subset_iff.2 hrC) hr x
  have hone := Surface.hom_eq_one_of_eulerCharacteristic_eq_one hN hχ x
  exact Path.Homotopic.Quotient.exact (IsFreeGroup.map_eq_one_of_hom_eq_one hone (MonoidHom.id _)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))

/-- **Regions of Euler characteristic one.** Let `R` be an open connected part of a surface that is
not compact, and let `f` be a smooth function, positive on `R`, whose superlevel sets in `R` are
compact and which has no small critical values there.  If the Euler characteristic of `R` is one,
then `R` is an open disc. -/
theorem nonempty_homeomorph_ball_of_height {R : Set S} (hR : IsOpen R) (hc : IsConnected R)
    (hn : ¬ IsCompact R) {f : S → ℝ} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f)
    (hpos : ∀ x ∈ R, 0 < f x) (hK : ∀ a, 0 < a → IsCompact {x | x ∈ R ∧ a ≤ f x}) {e : ℝ}
    (he : 0 < e) (hreg : ∀ x ∈ R, f x ≤ 2 * e → mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f x ≠ 0)
    (hχ : eulerCharacteristic R = 1) : Nonempty (R ≃ₜ Metric.ball (0 : ℂ) 1) := by
  have := ChartedSpace.locallyPathConnectedSpace ℂ S
  have := ChartedSpace.locallyCompactSpace ℂ S
  have : PathConnectedSpace R := isPathConnected_iff_pathConnectedSpace.1
    ((hR.isConnected_iff_isPathConnected).1 hc)
  obtain ⟨φ⟩ := nonempty_homotopyEquiv_region hR hf hpos hK he hreg
  -- a low superlevel set
  let A : Opens S := ⟨above R f e, isOpen_above hR hf.continuous e⟩
  have hA : PathConnectedSpace A := φ.pathConnectedSpace
  have hAR : (A : Set S) ⊆ R := inter_subset_left
  have hAn : NoncompactSpace A := not_compactSpace_iff.1 fun h => by
    have hAc : IsCompact (A : Set S) := isCompact_iff_compactSpace.2 h
    obtain ⟨x⟩ : Nonempty A := inferInstance
    have h' := hc.isPreconnected.subset_isClopen ⟨hAc.isClosed, A.isOpen⟩ ⟨x, hAR x.2, x.2⟩
    exact hn (h'.antisymm hAR ▸ hAc)
  obtain ⟨Φ, hΦ, h0, hΦR, hle, -, hpush⟩ := exists_push hR hf (half_lt_self he)
    (show e ≤ 3 * e / 2 by linarith) (show 3 * e / 2 < 2 * e by linarith)
    (isCompact_band hf.continuous (hK _ (half_pos he))) fun x hx h => hreg x hx h.2
  -- it is pushed into a compact part of itself
  have hmem : ∀ (s : unitInterval) (x : A), Φ s x ∈ A := fun s x =>
    ⟨hΦR s x x.2.1, x.2.2.trans_le (hle s s.2.1 x x.2.1)⟩
  let r : C(A, A) := ⟨fun x => ⟨Φ (1 : unitInterval) x, hmem 1 x⟩, by fun_prop⟩
  have hr : (ContinuousMap.id A).Homotopic r := ⟨{
    toFun := fun p => ⟨Φ p.1 p.2, hmem p.1 p.2⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun x => Subtype.ext (h0 x)
    map_one_left := fun x => rfl }⟩
  have hC : IsCompact (Subtype.val ⁻¹' {x | x ∈ R ∧ 3 * e / 2 ≤ f x} : Set A) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset fun x hx =>
      ⟨⟨x, hx.1, (show e < 3 * e / 2 by linarith).trans_le hx.2⟩, rfl⟩]
    exact hK _ (by positivity)
  have hsc : SimplyConnectedSpace A := simplyConnectedSpace_of_push hC hr
    (fun x => ⟨hΦR _ _ x.2.1, (hpush x x.2.1 x.2.2).le⟩)
    ((eulerCharacteristic_eq_of_homotopyEquiv φ).trans hχ)
  have : SimplyConnectedSpace R := φ.simplyConnectedSpace_iff.1 hsc
  -- simply connected open surfaces are planes
  have hP : Port.HasPlaneCharts R := Port.HasPlaneCharts.subtype
    (fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩) hR
  have := hR.locallyCompactSpace
  obtain ⟨ψ⟩ := hP.nonempty_homeomorph_complex fun h => hn (isCompact_iff_compactSpace.2 h)
  exact ⟨ψ.symm.trans Homeomorph.unitBall⟩

section Curves

open FloerAnalysis.RegionIndex HeegaardFloer HeegaardFloer.CurveFamily

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {d : ℕ} {a b : Fin d → Circle → X}

/-- Two crossing families of smooth circles are the zeros of a smooth non-negative function that has
no other critical points near them. -/
theorem exists_regular_height (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ)) :
    ∃ g : X → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x, g x = 0 ↔ x ∈ (⋃ k, range (a k)) ∪ ⋃ k, range (b k)) ∧
      ∀ p ∈ (⋃ k, range (a k)) ∪ ⋃ k, range (b k),
        ∀ᶠ q in 𝓝 p, g q ≠ 0 → chartGradient g q ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_conformalFactor (S := X)
  obtain ⟨Ua, Ta, Ha, hUa, haU, hTa, hzTa, hgTa, hvTa, hHa, hHa0, hzHa, hHTa⟩ :=
    exists_defining ha hsa
  obtain ⟨Ub, Tb, Hb, hUb, hbU, hTb, hzTb, hgTb, hvTb, hHb, hHb0, hzHb, hHTb⟩ :=
    exists_defining hb hsb
  obtain ⟨Z, w, _, hZ, -, hw, -⟩ := exists_crossingCharts ha hb hab hUa hUb haU hbU
    hTa hTb hzTa hzTb hgTa hgTb hvTa hvTb
  refine ⟨fun x => Ha x * Hb x, hHa.mul hHb, fun x => mul_nonneg (hHa0 x) (hHb0 x), fun x => by
    simp only [mul_eq_zero, hzHa, hzHb, mem_union], fun p hp => ?_⟩
  -- near a circle of one family off the other
  have key : ∀ {U : Set X} {T H H' : X → ℝ}, IsOpen U → ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ T U →
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ H' → (∀ x ∈ U, H x = T x ^ 2) → p ∈ U → T p = 0 → H' p ≠ 0 →
      chartGradient T p ≠ 0 → ∀ᶠ q in 𝓝 p, H q * H' q ≠ 0 →
        chartGradient (fun x => H x * H' x) q ≠ 0 := by
    intro U T H H' hU hT hH' hHT hpU hp0 hp' hg
    filter_upwards [eventually_gradient_edge (h := fun x => H x * H' x) hk hU
      (hT.of_le (by simp)) (hH'.of_le (by simp)).contMDiffOn (fun q hq => by simp only [hHT q hq])
      hpU hp0 hp' hg, hU.mem_nhds hpU] with q hq hqU hne
    exact hq fun h0 => hne (by simp [hHT q hqU, h0])
  by_cases hpa : p ∈ ⋃ k, range (a k) <;> by_cases hpb : p ∈ ⋃ k, range (b k)
  · obtain ⟨hwm, hps, -, hsub, heq, -⟩ := hw p ((hZ p).2 ⟨hpa, hpb⟩)
    filter_upwards [(w p).open_source.mem_nhds hps] with q hq hne
    refine (gradient_crossing hk hwm (fun x hx => ?_) hq (h := fun x => Ha x * Hb x) (T := Tb)
      (T' := Ta) ?_).2.2 (fun h0 => hne ?_) fun h0 => hne ?_
    · rw [heq x hx]
      simp
    · filter_upwards [(w p).open_source.mem_nhds hq] with x hx
      rw [hHTa x (hsub hx).1, hHTb x (hsub hx).2, mul_comm]
    · simp [hHTb q (hsub hq).2, h0]
    · simp [hHTa q (hsub hq).1, h0]
  · exact key hUa hTa hHb hHTa (haU hpa) ((hzTa p (haU hpa)).2 hpa) (fun h => hpb ((hzHb p).1 h))
      (hgTa p (haU hpa))
  · simp only [mul_comm (Ha _)]
    exact key hUb hTb hHa hHTb (hbU hpb) ((hzTb p (hbU hpb)).2 hpb) (fun h => hpa ((hzHa p).1 h))
      (hgTb p (hbU hpb))
  · exact absurd hp fun h => h.elim hpa hpb

/-- **Regions of Euler characteristic one are discs.**  This holds for the regions of two crossing
families of smooth circles on a closed connected Riemann surface. -/
theorem nonempty_homeomorph_ball_of_eulerCharacteristic [ConnectedSpace X] (hd : 0 < d)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ)) {R : Set X}
    (hR : R ∈ regions (range ∘ a) (range ∘ b)) (hχ : eulerCharacteristic R = 1) :
    Nonempty (R ≃ₜ Metric.ball (0 : ℂ) 1) := by
  have := ChartedSpace.locallyConnectedSpace ℂ X
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ X
  obtain ⟨g, hg, hg0, hgz, hcrit⟩ := exists_regular_height ha hb hab hsa hsb
  obtain ⟨y, hy, rfl⟩ := hR
  have hoff : offCurves (range ∘ a) (range ∘ b) = {x | 0 < g x} := by
    ext x
    rw [offCurves, mem_compl_iff, mem_ofPred_eq, (hg0 x).lt_iff_ne', ne_eq, hgz]
    rfl
  rw [hoff] at hy hχ ⊢
  have hO : IsOpen {x | 0 < g x} := isOpen_lt continuous_const hg.continuous
  set R := connectedComponentIn {x | 0 < g x} y
  have hRo : IsOpen R := hO.connectedComponentIn
  have hRc : IsConnected R := isConnected_connectedComponentIn_iff.2 hy
  have hRsub : R ⊆ {x | 0 < g x} := connectedComponentIn_subset _ _
  -- no small critical values
  set N : Set X := {x | ∀ᶠ q in 𝓝 x, g q ≠ 0 → chartGradient g q ≠ 0}
  have hN : IsOpen N := isOpen_setOfPred_eventually_nhds
  obtain ⟨m, hm, hmN⟩ : ∃ m > 0, ∀ x ∉ N, m ≤ g x := by
    rcases (Nᶜ).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => absurd (h ▸ hx : x ∈ (∅ : Set X)) (notMem_empty x)⟩
    · obtain ⟨x, hx, hmin⟩ :=
        hN.isClosed_compl.isCompact.exists_isMinOn h hg.continuous.continuousOn
      exact ⟨g x, (hg0 x).lt_of_ne' fun h0 => hx (hcrit x ((hgz x).1 h0)), fun z hz => hmin hz⟩
  refine nonempty_homeomorph_ball_of_height hRo hRc (fun hc => ?_) hg (fun x hx => hRsub hx)
    (fun c hc => ?_) (show 0 < m / 4 by positivity) (fun x hx hle h0 => ?_) hχ
  · have h := IsClopen.eq_univ ⟨hc.isClosed, hRo⟩ hRc.nonempty
    have h1 : 0 < g (a ⟨0, hd⟩ 1) := hRsub (h ▸ mem_univ _)
    exact h1.ne' ((hgz _).2 (Or.inl (mem_iUnion.2 ⟨_, 1, rfl⟩)))
  · have heq : {x | x ∈ R ∧ c ≤ g x} = closure R ∩ g ⁻¹' Ici c := by
      refine Subset.antisymm (fun x hx => ⟨subset_closure hx.1, hx.2⟩) fun x hx => ⟨?_, hx.2⟩
      have hxO : x ∈ {x | 0 < g x} := hc.trans_le hx.2
      obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hx.1 _ hO.connectedComponentIn
        (mem_connectedComponentIn hxO)
      have h := connectedComponentIn_eq hz2
      rw [← connectedComponentIn_eq hz1] at h
      exact h.symm.subset (mem_connectedComponentIn hxO)
    rw [heq]
    exact (isClosed_closure.inter (isClosed_Ici.preimage hg.continuous)).isCompact
  · have hxN : x ∈ N := by_contra fun h => by linarith [hmN x h]
    exact hxN.self_of_nhds (hRsub hx).ne'
      ((chartGradient_eq_zero_iff ((hg x).mdifferentiableAt (by simp))).2 h0)

end Curves

end Published2.Links.HeegaardBigon
