/-
Frames followed by the curves of a page and by those of thin strips about near arcs.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.ThinFrame
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.ShrinkingSet
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.TetherShrinks

/-!
# Frames for a page and for thin strips

On a page the upper curves are replaced by the middles of strips about arcs that only differ from
them near their ends, and the lower curves by arcs that climb through these strips.  When the strips
are thin, there are windows about the middles of the old strips and a connected set such that the
old and the new curves follow the same frame.  The connected set shrinks to the basepoint and meets
the squares of the windows in their corners only.

## Main results

* `FurtherProofs.ContactClass.IsPage.exists_shrinksTo`: the connected set in the page.
* `FurtherProofs.ContactClass.IsNearArcs.exists_thinFrame`: the common frame.
-/

open Set Function Filter Metric FloerAnalysis FloerAnalysis.Contact HeegaardFloer
  HeegaardFloer.CurveFamily
open Complex (I)
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b : Fin d → Circle → S} {z : S} {Q C : Set S} {G E : Fin d → ℂ → S}

/-- **The connected set in a page.**  Finitely many points of the room of a page lie on a compact
connected set that reaches the edge of the page, misses the curves and shrinks to the basepoint. -/
theorem IsPage.exists_shrinksTo (hP : IsPage (range ∘ a) (range ∘ b) z univ Q G)
    (ha : ∀ k, Continuous (a k)) (hb : ∀ k, Continuous (b k)) {i₀ : Fin d}
    (hq : G i₀ ⟨0, 3 / 4⟩ ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k)) (hC : IsClosed C) (hQC : Q ⊆ C)
    (hqC : G i₀ ⟨0, 3 / 4⟩ ∈ C ∩ closure Cᶜ) {F : Set S} (hF : F.Finite)
    (hFO : F ⊆ pageRoom (range ∘ a) (range ∘ b) z Q G) :
    ∃ Z, IsCompact Z ∧ IsPathConnected Z ∧ z ∈ Z ∧ F ⊆ Z ∧
      Z ⊆ C \ ((⋃ k, range (a k)) ∪ (⋃ k, range (b k)) ∪ ⋃ k, G k '' endBox) ∧
      (Z ∩ closure Cᶜ).Nonempty ∧ ShrinksTo Z {z} := by
  have := ChartedSpace.locallyPathConnectedSpace ℂ S
  have hbox : IsCompact endBox := isCompact_closedStrip.inter_right
    ((isClosed_le (Complex.continuous_im.abs) continuous_const).inter
      ((isClosed_le Complex.continuous_re continuous_const).union
        (isClosed_le continuous_const Complex.continuous_re)))
  have hE : IsClosed ((⋃ k, range (a k)) ∪ (⋃ k, range (b k)) ∪ ⋃ k, G k '' endBox) :=
    ((isClosed_iUnion_of_finite fun k => (isCompact_range (ha k)).isClosed).union
      (isClosed_iUnion_of_finite fun k => (isCompact_range (hb k)).isClosed)).union
        (isClosed_iUnion_of_finite fun k => (hbox.image_of_continuousOn
          ((hP.continuousOn k (mem_univ k)).mono fun w hw => hw.1)).isClosed)
  set O := pageRoom (range ∘ a) (range ∘ b) z Q G with hO
  have hwide : ∀ t ∈ Ioc (0 : ℝ) (1 / 4), z ∈ O ∧ G i₀ ⟨t, 3 / 4⟩ ∈ O := fun t ht =>
    hP.mem_pageRoom i₀ (w := ⟨t, 3 / 4⟩) ⟨⟨ht.1.le, ht.2.trans (by norm_num)⟩, by norm_num⟩
      ⟨ht.1, ht.2.trans_lt (by norm_num)⟩ (fun h => by
        have := h.2.1
        norm_num [abs_of_pos] at this) (Or.inl ⟨by norm_num, by
          show 2 * t - 1 < 3 / 4
          linarith [ht.2]⟩)
  have hzO : z ∈ O := (hwide (1 / 4) (by norm_num)).1
  have hOo : IsOpen O := (hP.isOpen.sdiff hE).connectedComponentIn
  have hOp : IsPathConnected O := (hOo.isConnected_iff_isPathConnected).1
    ⟨⟨z, hzO⟩, isPreconnected_connectedComponentIn⟩
  have hOsub : O ⊆ interior C \ ((⋃ k, range (a k)) ∪ (⋃ k, range (b k)) ∪ ⋃ k, G k '' endBox) :=
    pageRoom_subset.trans (sdiff_subset_sdiff_left (interior_maximal hQC hP.isOpen))
  -- the way to the edge
  set γ : ℝ → S := fun t => G i₀ ⟨t, 3 / 4⟩
  have hγ : ContinuousOn γ (Icc 0 (1 / 4)) := by
    refine (hP.continuousOn i₀ (mem_univ i₀)).comp (f := fun t : ℝ => (⟨t, 3 / 4⟩ : ℂ))
      (Continuous.continuousOn ?_) fun t ht => ⟨⟨ht.1, ht.2.trans (by norm_num)⟩, by norm_num⟩
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun t : ℝ =>
      (t, (3 / 4 : ℝ)))
  have hγp : IsPathConnected (γ '' Icc 0 (1 / 4)) :=
    ((convex_Icc (0 : ℝ) (1 / 4)).isPathConnected ⟨0, by norm_num⟩).image' hγ
  have hγC : γ '' Icc 0 (1 / 4) ⊆
      C \ ((⋃ k, range (a k)) ∪ (⋃ k, range (b k)) ∪ ⋃ k, G k '' endBox) := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h0
    · refine ⟨hqC.1, fun h => ?_⟩
      obtain ⟨k, v, hv, hvq⟩ := mem_iUnion.1 (h.resolve_left hq)
      have h5 : (⟨0, 3 / 4⟩ : ℂ) ∈ closedStrip := ⟨by norm_num, by norm_num⟩
      obtain rfl : k = i₀ := hP.disjoint.elim_set (mem_univ k) (mem_univ i₀) _ ⟨v, hv.1, rfl⟩
        ⟨_, h5, hvq.symm⟩
      have h6 := hv.2.1
      rw [hP.injOn k (mem_univ k) hv.1 h5 hvq] at h6
      norm_num [abs_of_pos] at h6
    · exact sdiff_subset_sdiff_left interior_subset (hOsub (hwide t ⟨h0, ht.2⟩).2)
  exact exists_isCompact_shrinksTo hC hE (hOsub hzO) hF
    (fun x hx => (hOp.joinedIn z hzO x (hFO hx)).mono hOsub) ⟨_, hqC.2,
      ((hOp.joinedIn z hzO _ (hwide (1 / 4) (by norm_num)).2).mono (hOsub.trans
        (sdiff_subset_sdiff_left interior_subset))).trans ((hγp.joinedIn _
          ⟨1 / 4, by norm_num, rfl⟩ _ ⟨0, by norm_num, rfl⟩).mono hγC)⟩

/-- **A frame for the page and for thin strips.**  The page lies in the closed set `C`, and the
point `G i₀ (3 i / 4)` is on the edge of `C`.  On `C`, the sets `A` consist of the arcs that climb
through the strips `E`, made thinner by the factor `τ`, and the sets `B` of the arcs at the height
`c`. -/
theorem IsNearArcs.exists_thinFrame (hE : IsNearArcs b G E)
    (hP : IsPage (range ∘ a) (range ∘ b) z univ Q G) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ)) (hab : Crosses a b)
    {i₀ : Fin d} (hq : G i₀ ⟨0, 3 / 4⟩ ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k)) (hC : IsClosed C)
    (hQC : Q ⊆ C) (hqC : G i₀ ⟨0, 3 / 4⟩ ∈ C ∩ closure Cᶜ) :
    ∃ τ ∈ Ioc (0 : ℝ) 1, ∃ (Z : Set S) (Ψ : Fin d → OpenPartialHomeomorph S ℂ) (η : ℝ), 0 < η ∧
      IsFrame Z Ψ ∧ (∀ i, BP.IsDisc (Ψ i).symm (ball 0 1)) ∧ z ∈ Z ∧ ShrinksTo Z {z} ∧ Z ⊆ C ∧
      (Z ∩ closure Cᶜ).Nonempty ∧
      (∀ i, Z ∩ square (Ψ i) ⊆ {corner (Ψ i) 1, corner (Ψ i) (-1)}) ∧
      (Pairwise fun i k => Disjoint (square (Ψ i)) (square (Ψ k))) ∧
      (∀ i, (Ψ i).source ⊆ G i '' openStrip ∩ E i '' openStrip) ∧
      Follows Z Ψ 1 (⋃ k, range (a k)) ∧ Follows Z Ψ I (⋃ k, range (b k)) ∧
      ∀ c : ℝ, |c| < η → ∀ A B : Set S,
        (∀ x ∈ C, x ∈ A ↔ ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, E i ⟨s, τ * climb s⟩ = x) →
        (∀ x ∈ C, x ∈ B ↔ ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, E i ⟨s, τ * stripHeight c⟩ = x) →
        Follows Z Ψ 1 A ∧ Follows Z Ψ I B := by
  choose σ K κ₀ hK hK4 hκ₀ hκ₀2 hσ hwin using hE.exists_window hP ha has hbs hab
  have hEeq : ∀ {i k v w}, v ∈ closedStrip → w ∈ closedStrip → E k v = E i w → k = i ∧ v = w :=
    fun {i k v w} hv hw he => by
      obtain rfl : k = i := by
        by_contra hne
        exact Set.disjoint_left.1 (hE.disjoint hne) ⟨v, hv, rfl⟩ ⟨w, hw, he.symm⟩
      exact ⟨rfl, hE.injOn k hv hw he⟩
  -- a set that shrinks, with the corners of the wide windows
  choose Ψ₀ hΨ₀w hΨ₀d hΨ₀s hΨ₀G hΨ₀a hΨ₀1 hΨ₀2 using fun i => hwin i (κ₀ i) ⟨hκ₀ i, le_rfl⟩
  obtain ⟨Z₂, hZ₂c, hZ₂p, hzZ₂, hZ₂F, hZ₂C, hZ₂e, hZ₂s⟩ := hP.exists_shrinksTo ha.continuous
    hb.continuous hq hC hQC hqC (F := (range fun i => corner (Ψ₀ i) 1) ∪
      range fun i => corner (Ψ₀ i) (-1)) ((finite_range _).union (finite_range _)) (by
      rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
      exacts [hΨ₀1 i, hΨ₀2 i])
  have hZ₂off : ∀ x ∈ Z₂, x ∉ (⋃ k, range (a k)) ∧ x ∉ (⋃ k, range (b k)) ∧
      x ∉ ⋃ k, G k '' endBox := fun x hx => by
    have h1 := (hZ₂C hx).2
    simp only [mem_union, not_or] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  -- thin strips miss it
  have hthin : ∀ i, ∃ τ > 0, ∀ w ∈ closedStrip, E i w ∈ Z₂ → τ ≤ |w.im| := fun i => by
    have h1 : IsCompact (closedStrip ∩ E i ⁻¹' Z₂) := isCompact_closedStrip.of_isClosed_subset
      ((hE.continuousOn i).preimage_isClosed_of_isClosed isCompact_closedStrip.isClosed
        hZ₂c.isClosed) inter_subset_left
    obtain ⟨τ, hτ, h2⟩ := h1.exists_forall_le' (f := fun w : ℂ => |w.im|) (a := 0)
      Complex.continuous_im.abs.continuousOn fun w hw => abs_pos.2 fun h0 => by
        obtain ⟨-, h3, h4⟩ := hZ₂off _ hw.2
        exact (hE.midLine_subset i ⟨w, ⟨hw.1, h0⟩, rfl⟩).elim
          (fun h => h3 (mem_iUnion.2 ⟨i, h⟩)) fun h => h4 (mem_iUnion.2 ⟨i, h⟩)
    exact ⟨τ, hτ, fun w hw hwZ => h2 w ⟨hw, hwZ⟩⟩
  choose τ₁ hτ₁ hτ₁Z using hthin
  obtain ⟨τ, ⟨hτ0, hτ1⟩, hτ⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT one_pos)
    (Filter.eventually_all.2 fun i => Ioo_mem_nhdsGT (hτ₁ i))).exists
  -- narrow windows
  choose m u₀ hu₀ hm using fun i => exists_climbInverse (ε := K i / 8) (by linarith [hK i])
  set κ : Fin d → ℝ := fun i => min (κ₀ i) (min (τ * u₀ i) (τ₁ i)) with hκdef
  have hκ : ∀ i, 0 < κ i := fun i => lt_min (hκ₀ i) (lt_min (mul_pos hτ0 (hu₀ i)) (hτ₁ i))
  have hκκ₀ : ∀ i, κ i ≤ κ₀ i := fun i => min_le_left _ _
  have hκu : ∀ i, κ i ≤ τ * u₀ i := fun i => (min_le_right _ _).trans (min_le_left _ _)
  have hκτ : ∀ i, κ i ≤ τ₁ i := fun i => (min_le_right _ _).trans (min_le_right _ _)
  choose Ψ hΨw hΨd hΨs hΨG hΨa _ _ using fun i => hwin i (κ i) ⟨hκ i, hκκ₀ i⟩
  obtain ⟨η, hη, hηκ⟩ : ∃ η > 0, ∀ c : ℝ, |c| < η → ∀ i, |τ * stripHeight c| < κ i / 4 := by
    have h1 : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ i, |τ * stripHeight c| < κ i / 4 :=
      eventually_all.2 fun i => ((continuous_const.mul
        contDiff_stripHeight.continuous).abs.continuousAt).eventually_lt continuousAt_const (by
          simpa [stripHeight] using hκ i)
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨η, hη, fun c hc => h2 (by rwa [Real.dist_0_eq_abs])⟩
  have hclimb : ∀ s ∈ Icc (0 : ℝ) 1, (s < 1 / 2 → climb s < 0) ∧ (1 / 2 < s → 0 < climb s) := by
    have h0 : climb (1 / 2) = 0 := by
      rw [climb, mul_one_div, Real.cos_pi_div_two]
      simp [stripHeight]
    exact fun s hs => ⟨fun h => h0 ▸ strictMonoOn_climb hs (by norm_num) h,
      fun h => h0 ▸ strictMonoOn_climb (by norm_num) hs h⟩
  have hbox : ∀ i, ∀ w ∈ ball (0 : ℂ) 1, ∀ κ' ∈ Ioc 0 (κ₀ i), |σ i (κ' * w.re)| < K i / 8 ∧
      (⟨1 / 2 + σ i (κ' * w.re) - K i * w.im, κ' * w.re⟩ : ℂ) ∈ openStrip := by
    intro i w hw κ' hκ'
    rw [mem_ball_zero_iff] at hw
    have h1 : |κ' * w.re| < κ' := by
      rw [abs_mul, abs_of_pos hκ'.1]
      exact mul_lt_of_lt_one_right hκ'.1 ((Complex.abs_re_le_norm w).trans_lt hw)
    have h2 := (hσ i _ (h1.trans_le hκ'.2)).2
    have h3 : |K i * w.im| ≤ K i := by
      rw [abs_mul, abs_of_pos (hK i)]
      exact mul_le_of_le_one_right (hK i).le ((Complex.abs_im_le_norm w).trans hw.le)
    refine ⟨h2, ⟨?_, ?_⟩, abs_lt.1 (h1.trans_le (hκ'.2.trans ((hκ₀2 i).trans (by norm_num))))⟩
    · show 0 < 1 / 2 + σ i (κ' * w.re) - K i * w.im
      linarith [(abs_lt.1 h2).1, (abs_le.1 h3).2, hK4 i]
    · show 1 / 2 + σ i (κ' * w.re) - K i * w.im < 1
      linarith [(abs_lt.1 h2).2, (abs_le.1 h3).1, hK4 i]
  -- the ways from the corners of the narrow windows towards those of the wide ones
  set s : Bool → ℝ := fun e => cond e (1 / 2) (-(1 / 2)) with hs
  have hs2 : ∀ e, |s e| = 1 / 2 := by rintro (_ | _) <;> norm_num [hs]
  set u : Bool → ℝ → ℂ := fun e t => ⟨t * s e, s e⟩ with hu
  have hball : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, u e t ∈ ball (0 : ℂ) 1 := fun e t ht => by
    have h1 : s e * s e = 1 / 2 * (1 / 2) := by rw [← abs_mul_abs_self, hs2]
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    show t * s e * (t * s e) + s e * s e < 1
    rw [mul_mul_mul_comm, h1]
    nlinarith [ht.1, ht.2]
  have hcorner : ∀ (Φ : OpenPartialHomeomorph S ℂ) e,
      corner Φ (cond e 1 (-1)) = Φ.symm (u e 1) := by
    rintro Φ (_ | _) <;> rw [corner] <;> congr 1 <;> apply Complex.ext <;> norm_num [hu, hs]
  set r : Fin d → ℝ := fun i => κ i / κ₀ i with hr
  have hr0 : ∀ i, 0 < r i := fun i => div_pos (hκ i) (hκ₀ i)
  have hr1 : ∀ i, r i ≤ 1 := fun i => (div_le_one (hκ₀ i)).2 (hκκ₀ i)
  have hseg : ∀ i e, ∀ w ∈ segment ℝ (u e (r i)) (u e 1), ∃ t ∈ Icc (r i) 1, w = u e t := by
    rintro i e _ ⟨x, y, hx, hy, hxy, rfl⟩
    refine ⟨x * r i + y, ⟨by nlinarith [hr1 i],
        (add_le_add (mul_le_of_le_one_right hx (hr1 i)) le_rfl).trans_eq hxy⟩, Complex.ext ?_ ?_⟩
    · simp only [hu, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
      ring
    · simp only [hu, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
      rw [← add_mul, hxy, one_mul]
  have hsegb : ∀ i e, segment ℝ (u e (r i)) (u e 1) ⊆ ball 0 1 := fun i e w hw => by
    obtain ⟨t, ht, rfl⟩ := hseg i e w hw
    exact hball e t ⟨(hr0 i).le.trans ht.1, ht.2⟩
  choose c hc hcL hcf using fun j : Fin d × Bool => exists_segment_first
    ((hΨ₀d j.1).contMDiffOn.continuousOn.mono (hsegb j.1 j.2)) hZ₂c.isClosed (by
      rw [← hcorner]
      rcases j with ⟨i, _ | _⟩
      exacts [hZ₂F (Or.inr ⟨i, rfl⟩), hZ₂F (Or.inl ⟨i, rfl⟩)])
  have hcs : ∀ j : Fin d × Bool, segment ℝ (c j) (u j.2 (r j.1)) ⊆
      segment ℝ (u j.2 (r j.1)) (u j.2 1) := fun j =>
    (convex_segment _ _).segment_subset (hc j) (left_mem_segment ℝ _ _)
  set Γ : Fin d × Bool → Set S := fun j => (Ψ₀ j.1).symm '' segment ℝ (c j) (u j.2 (r j.1)) with hΓ
  have hΓE : ∀ j, ∀ y ∈ Γ j, (y ∈ Q ∧ y ∉ (⋃ k, range (a k)) ∧ y ∉ ⋃ k, range (b k)) ∧
      ∃ t ∈ Icc (r j.1) 1, y = (Ψ₀ j.1).symm (u j.2 t) ∧ ∃ w ∈ closedStrip, E j.1 w = y ∧
        w.im = κ₀ j.1 * (t * s j.2) ∧ (s j.2 < 0 ∧ 1 / 2 < w.re ∨ 0 < s j.2 ∧ w.re < 1 / 2) := by
    rintro ⟨i, e⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hseg i e v (hcs ⟨i, e⟩ hv)
    have ht0 : 0 < t := (hr0 i).trans_le ht.1
    have hs0 : s e ≠ 0 := fun h => by simpa [h] using hs2 e
    have hw := hball e t ⟨ht0.le, ht.2⟩
    obtain ⟨h1, h2⟩ := hbox i _ hw (κ₀ i) ⟨hκ₀ i, le_rfl⟩
    obtain ⟨h3, h4⟩ := abs_lt.1 h1
    refine ⟨⟨(hP.image_middle_subset i (hΨ₀G i ((Ψ₀ i).map_target (by
      rw [(hΨ₀w i).target_eq]
      exact hw)))).1, fun h => hs0 ((hΨ₀a i _ hw).1.1 h), fun h => mul_ne_zero ht0.ne' hs0
        ((hΨ₀a i _ hw).2.1 h)⟩, t, ht, rfl, _, openStrip_subset_closedStrip h2,
      (hΨ₀s i _ hw).symm, rfl, ?_⟩
    rcases e with _ | _
    · refine Or.inl ⟨by norm_num [hs], ?_⟩
      show 1 / 2 < 1 / 2 + σ i (κ₀ i * (u false t).re) - K i * -(1 / 2)
      linarith [hK i]
    · refine Or.inr ⟨by norm_num [hs], ?_⟩
      show 1 / 2 + σ i (κ₀ i * (u true t).re) - K i * (1 / 2) < 1 / 2
      linarith [hK i]
  -- the narrow squares
  have hsq : ∀ i, ∀ p ∈ square (Ψ i), ∃ w ∈ closedStrip, E i w = p ∧ |w.im| ≤ κ i / 2 := by
    rintro i _ ⟨w, ⟨hw, hw'⟩, rfl⟩
    have h1 : w ∈ ball (0 : ℂ) 1 := by
      simpa using mem_ball_of_abs_le norm_one (hw.trans (by norm_num)) (hw'.trans (by norm_num))
    refine ⟨_, openStrip_subset_closedStrip (hbox i w h1 (κ i) ⟨hκ i, hκκ₀ i⟩).2,
      (hΨs i w h1).symm, ?_⟩
    show |κ i * w.re| ≤ κ i / 2
    rw [abs_mul, abs_of_pos (hκ i)]
    linarith [mul_le_mul_of_nonneg_left hw (hκ i).le]
  have hnarrow : ∀ i e, corner (Ψ i) (cond e 1 (-1)) = (Ψ₀ i).symm (u e (r i)) := fun i e => by
    rw [hcorner, hΨs i _ (hball e 1 (by norm_num)), hΨ₀s i _ (hball e _ ⟨(hr0 i).le, hr1 i⟩)]
    have h1 : κ i * (u e 1).re = κ₀ i * (u e (r i)).re := by
      show κ i * (1 * s e) = κ₀ i * (κ i / κ₀ i * s e)
      rw [one_mul, ← mul_assoc, mul_div_cancel₀ _ (hκ₀ i).ne']
    rw [h1]
  have hcont : ∀ j, ContinuousOn (Ψ₀ j.1).symm (segment ℝ (c j) (u j.2 (r j.1))) := fun j =>
    (hΨ₀d j.1).contMDiffOn.continuousOn.mono ((hcs j).trans (hsegb j.1 j.2))
  have hΓc : ∀ j, IsCompact (Γ j) := fun j => by
    refine IsCompact.image_of_continuousOn ?_ (hcont j)
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hΓp : ∀ j, IsPathConnected (Γ j) := fun j =>
    ((convex_segment _ _).isPathConnected ⟨_, left_mem_segment ℝ _ _⟩).image' (hcont j)
  have hcΓ : ∀ j, (Ψ₀ j.1).symm (c j) ∈ Γ j := fun j => mem_image_of_mem _ (left_mem_segment ℝ _ _)
  have hrΓ : ∀ i e, corner (Ψ i) (cond e 1 (-1)) ∈ Γ (i, e) := fun i e => by
    rw [hnarrow]
    exact mem_image_of_mem _ (right_mem_segment ℝ _ _)
  have hΓd : Pairwise fun j k => Disjoint (Γ j) (Γ k) := by
    rintro ⟨i, e⟩ ⟨k, e'⟩ hne
    refine Set.disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨-, t, ht, -, w, hw, hwp, him, -⟩ := hΓE _ p hp
    obtain ⟨-, t', ht', -, w', hw', hwp', him', -⟩ := hΓE _ p hp'
    obtain ⟨rfl, rfl⟩ := hEeq hw hw' (hwp.trans hwp'.symm)
    have h1 := mul_left_cancel₀ (hκ₀ i).ne' (him.symm.trans him')
    have h2 : 0 < t := (hr0 i).trans_le ht.1
    have h3 : 0 < t' := (hr0 i).trans_le ht'.1
    rcases e with _ | _ <;> rcases e' with _ | _
    · exact hne rfl
    · simp only [hs, cond_true, cond_false] at h1
      linarith
    · simp only [hs, cond_true, cond_false] at h1
      linarith
    · exact hne rfl
  set Z := Z₂ ∪ ⋃ j, Γ j with hZ
  have hZs : ShrinksTo Z {z} := by
    refine ShrinksTo.trans (shrinksTo_union_segments (ψ := fun j : Fin d × Bool => (Ψ₀ j.1).symm)
      (O := fun _ => ball (0 : ℂ) 1) (p := c) (q := fun j => u j.2 (r j.1)) hZ₂c.isClosed
      (fun j => hΨ₀d j.1) (fun j => (hcs j).trans (hsegb j.1 j.2)) (fun j => ?_) hΓd) hZ₂s
      subset_union_left
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨hcL j, hcΓ j⟩)
    rintro _ ⟨hp, w, hw, rfl⟩
    rw [hcf j w (segment_symm ℝ (c j) _ ▸ hw) hp, mem_singleton_iff]
  have hZC : Z ⊆ C := union_subset (fun x hx => (hZ₂C hx).1) (iUnion_subset fun j x hx =>
    hQC (hΓE j x hx).1.1)
  have hxy : ∀ {ζ : ℂ}, ‖ζ‖ = 1 →
      ∀ x ∈ Icc (-(3 / 5) : ℝ) (3 / 5), ∀ y ∈ Icc (-(3 / 5) : ℝ) (3 / 5), ζ * ((x : ℂ) + y * I) ∈
        ball (0 : ℂ) 1 := fun hζ x hx y hy =>
    mem_ball_of_abs_le hζ ((abs_le.2 hx).trans (by norm_num)) ((abs_le.2 hy).trans (by norm_num))
  refine ⟨τ, ⟨hτ0, hτ1.le⟩, Z, Ψ, η, hη, ⟨hZ₂c.isClosed.union (isClosed_iUnion_of_finite fun j =>
    (hΓc j).isClosed), isPathConnected_union_iUnion hZ₂p hΓp fun j => ⟨_, hcL j, hcΓ j⟩, hΨw,
      fun i => ⟨Or.inr (mem_iUnion.2 ⟨_, hrΓ i true⟩), Or.inr (mem_iUnion.2 ⟨_, hrΓ i false⟩)⟩⟩,
    hΨd, Or.inl hzZ₂, hZs, hZC, hZ₂e.mono (inter_subset_inter_left _ subset_union_left),
    fun i => ?_, fun i k hik => ?_, fun i x hx => ?_, ⟨?_, fun i => ?_⟩, ⟨?_, fun i => ?_⟩,
    fun c hc A B hA hB => ?_⟩
  · -- the squares meet the set in their corners
    rintro p ⟨hp | hp, hps⟩
    · obtain ⟨w, hw, rfl, h1⟩ := hsq i p hps
      linarith [hτ₁Z i w hw hp, hκτ i, hκ i]
    · obtain ⟨⟨k, e⟩, hj⟩ := mem_iUnion.1 hp
      obtain ⟨v, hv, hvp, h1⟩ := hsq i p hps
      obtain ⟨-, t, ht, rfl, w, hw, hwp, him, -⟩ := hΓE _ p hj
      obtain ⟨rfl, rfl⟩ := hEeq hv hw (hvp.trans hwp.symm)
      rw [him, abs_mul, abs_mul, hs2, abs_of_pos (hκ₀ i), abs_of_pos ((hr0 i).trans_le ht.1)] at h1
      obtain rfl : t = r i := le_antisymm ((le_div_iff₀ (hκ₀ i)).2 (by linarith)) ht.1
      rw [← hnarrow]
      rcases e with _ | _
      exacts [Or.inr rfl, Or.inl rfl]
  · refine Set.disjoint_left.2 fun p hp hp' => hik ?_
    obtain ⟨v, hv, hvp, -⟩ := hsq i p hp
    obtain ⟨w, hw, hwp, -⟩ := hsq k p hp'
    exact (hEeq hv hw (hvp.trans hwp.symm)).1
  · refine ⟨image_mono (fun w hw => hw.1) (hΨG i hx), ?_⟩
    have hw : Ψ i x ∈ ball (0 : ℂ) 1 := (hΨw i).target_eq ▸ (Ψ i).map_source hx
    rw [← (Ψ i).left_inv hx, hΨs i _ hw]
    exact ⟨_, (hbox i _ hw (κ i) ⟨hκ i, hκκ₀ i⟩).2, rfl⟩
  · exact Disjoint.union_left (Set.disjoint_left.2 fun x hx => (hZ₂off x hx).1)
      (disjoint_iUnion_left.2 fun j => Set.disjoint_left.2 fun x hx => (hΓE j x hx).1.2.1)
  · refine ⟨3 / 5, fun _ => 0, by norm_num, by norm_num, fun _ _ => contDiffAt_const,
      fun _ _ => by norm_num, fun x hx y hy => ?_⟩
    rw [(hΨa i _ (hxy norm_one x hx y hy)).1]
    simp
  · exact Disjoint.union_left (Set.disjoint_left.2 fun x hx => (hZ₂off x hx).2.1)
      (disjoint_iUnion_left.2 fun j => Set.disjoint_left.2 fun x hx => (hΓE j x hx).1.2.2)
  · refine ⟨3 / 5, fun _ => 0, by norm_num, by norm_num, fun _ _ => contDiffAt_const,
      fun _ _ => by norm_num, fun x hx y hy => ?_⟩
    rw [(hΨa i _ (hxy Complex.norm_I x hx y hy)).2]
    simp
  · -- the new curves in the strips
    have hgraph : ∀ h : ℝ → ℝ, (∀ s ∈ Icc (0 : ℝ) 1, |h s| < τ) → ∀ N : Set S,
        (∀ x ∈ C, x ∈ N ↔ ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, E i ⟨s, h s⟩ = x) →
        (∀ i, ∀ w ∈ closedStrip, E i w ∈ Q → (E i w ∈ N ↔ w.im = h w.re)) ∧ Disjoint Z₂ N := by
      intro h hh N hN
      have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (⟨s, h s⟩ : ℂ) ∈ closedStrip := fun s hs =>
        ⟨hs, abs_le.1 ((hh s hs).le.trans hτ1.le)⟩
      refine ⟨fun i w hw hwQ => ?_, Set.disjoint_left.2 fun x hx hxN => ?_⟩
      · rw [hN _ (hQC hwQ)]
        refine ⟨fun ⟨k, s, hs, he⟩ => ?_, fun he => ⟨i, w.re, hw.1, by rw [← he]⟩⟩
        obtain ⟨-, rfl⟩ := hEeq (hmem s hs) hw he
        rfl
      · obtain ⟨i, s, hs, rfl⟩ := (hN x (hZC (Or.inl hx))).1 hxN
        exact ((hτ₁Z i _ (hmem s hs) hx).trans_lt (hh s hs)).not_gt (hτ i).2
    obtain ⟨hA1, hA2⟩ := hgraph (fun s => τ * climb s) (fun s _ => by
      rw [abs_mul, abs_of_pos hτ0]
      exact mul_lt_of_lt_one_right hτ0 ((abs_climb_lt s).trans (by norm_num))) A hA
    obtain ⟨hB1, hB2⟩ := hgraph (fun _ => τ * stripHeight c) (fun s _ => by
      rw [abs_mul, abs_of_pos hτ0]
      exact mul_lt_of_lt_one_right hτ0 (abs_stripHeight_lt c)) B hB
    have hpt : ∀ i, ∀ w ∈ ball (0 : ℂ) 1,
        (⟨1 / 2 + σ i (κ i * w.re) - K i * w.im, κ i * w.re⟩ : ℂ) ∈ closedStrip ∧
          E i ⟨1 / 2 + σ i (κ i * w.re) - K i * w.im, κ i * w.re⟩ ∈ Q := fun i w hw => by
      refine ⟨openStrip_subset_closedStrip (hbox i w hw (κ i) ⟨hκ i, hκκ₀ i⟩).2, ?_⟩
      rw [← hΨs i w hw]
      exact (hP.image_middle_subset i (hΨG i ((Ψ i).map_target (by
        rw [(hΨw i).target_eq]
        exact hw)))).1
    refine ⟨⟨?_, fun i => ?_⟩, ⟨?_, fun i => ?_⟩⟩
    · refine Disjoint.union_left hA2 (disjoint_iUnion_left.2 fun j =>
        Set.disjoint_left.2 fun x hx hxA => ?_)
      obtain ⟨⟨hxQ, -⟩, t, ht, -, w, hw, rfl, him, hw'⟩ := hΓE j x hx
      have h1 := him.symm.trans ((hA1 j.1 w hw hxQ).1 hxA)
      have h2 : 0 < κ₀ j.1 * t := mul_pos (hκ₀ _) ((hr0 _).trans_le ht.1)
      rw [← mul_assoc] at h1
      rcases hw' with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · linarith [mul_neg_of_pos_of_neg h2 h3, mul_pos hτ0 ((hclimb _ hw.1).2 h4)]
      · linarith [mul_pos h2 h3, mul_neg_of_pos_of_neg hτ0 ((hclimb _ hw.1).1 h4)]
    · have hu : ∀ x ∈ Icc (-(3 / 5) : ℝ) (3 / 5), |κ i * x| < κ₀ i ∧ |κ i * x / τ| ≤ u₀ i := by
        intro x hx
        have h1 : |x| ≤ 3 / 5 := abs_le.2 hx
        have h2 : |κ i * x| ≤ κ i * (3 / 5) := by
          rw [abs_mul, abs_of_pos (hκ i)]
          exact mul_le_mul_of_nonneg_left h1 (hκ i).le
        refine ⟨by linarith [hκ i, hκκ₀ i], ?_⟩
        rw [abs_div, abs_of_pos hτ0, div_le_iff₀ hτ0]
        linarith [hκ i, hκu i]
      refine ⟨3 / 5, fun x => (1 / 2 + σ i (κ i * x) - m i (κ i * x / τ)) / K i, by norm_num,
        by norm_num, fun x hx => ?_, fun x hx => ?_, fun x hx y hy => ?_⟩
      · have hκx : ContDiffAt ℝ 1 (fun x => κ i * x) x := contDiffAt_const.mul contDiffAt_id
        exact ((contDiffAt_const.add ((hσ i _ (hu x hx).1).1.comp x hκx)).sub
          ((hm i _ (hu x hx).2).1.comp x (hκx.div_const τ))).div_const _
      · have h1 := abs_lt.1 (hσ i _ (hu x hx).1).2
        have h2 := abs_lt.1 (hm i _ (hu x hx).2).2.1
        rw [abs_div, abs_of_pos (hK i), div_lt_iff₀ (hK i), abs_lt]
        exact ⟨by linarith, by linarith⟩
      · have hw := hxy norm_one x hx y hy
        have h1 : (1 * ((x : ℂ) + y * I)).re = x := by simp
        have h2 : (1 * ((x : ℂ) + y * I)).im = y := by simp
        have h3 := hpt i _ hw
        rw [hΨs i _ hw, hA1 i _ h3.1 h3.2]
        have h4 := h3.1.1
        simp only [h1, h2] at h4 ⊢
        rw [eq_comm, mul_comm τ, ← eq_div_iff hτ0.ne', (hm i _ (hu x hx).2).2.2.2 _ h4,
          eq_div_iff (hK i).ne']
        constructor <;> intro h5 <;> linarith
    · refine Disjoint.union_left hB2 (disjoint_iUnion_left.2 fun j =>
        Set.disjoint_left.2 fun x hx hxB => ?_)
      obtain ⟨⟨hxQ, -⟩, t, ht, -, w, hw, rfl, him, -⟩ := hΓE j x hx
      have h1 := hηκ c hc j.1
      rw [← (hB1 j.1 w hw hxQ).1 hxB, him, abs_mul, abs_mul, hs2, abs_of_pos (hκ₀ _),
        abs_of_pos ((hr0 _).trans_le ht.1)] at h1
      linarith [(div_le_iff₀ (hκ₀ j.1)).1 ht.1, hκ j.1]
    · refine ⟨3 / 5, fun _ => -(τ * stripHeight c) / κ i, by norm_num, by norm_num,
        fun _ _ => contDiffAt_const, fun _ _ => ?_, fun x hx y hy => ?_⟩
      · rw [abs_div, abs_neg, abs_of_pos (hκ i), div_lt_iff₀ (hκ i)]
        linarith [hηκ c hc i]
      · have hw := hxy Complex.norm_I x hx y hy
        have h1 : (I * ((x : ℂ) + y * I)).re = -y := by simp
        have h3 := hpt i _ hw
        rw [hΨs i _ hw, hB1 i _ h3.1 h3.2]
        simp only [h1]
        rw [eq_div_iff (hκ i).ne']
        constructor <;> intro h5 <;> linarith

end FurtherProofs.ContactClass
