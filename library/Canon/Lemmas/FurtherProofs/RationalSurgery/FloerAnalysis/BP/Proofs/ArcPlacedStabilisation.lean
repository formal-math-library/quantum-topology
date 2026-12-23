/-
Arc placed diagrams stay arc placed when they are stabilised.
-/
import Canon.Lemmas.FloerAnalysis.BP.PathPush
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlaced
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.BendStabilises

/-!
# Stabilisations of arc placed diagrams

A stabilisation is, up to a diffeomorphism, the one made by a bend at any point of its region.
The shadows of the knot are first moved off one point of the region, inside a small disc of it.
The chart of a bend about that point misses the knot, the circles and the new shadows, so the
closed sides pushed off its core carry the homotopies to the bend, and the diagram on the bend is
arc placed.

## Main results

* `FloerAnalysis.BP.IsArcPlaced.of_isBendChart`: the diagram on a bend off the shadows.
* `FloerAnalysis.BP.IsArcPlaced.of_isStabilisation`: stabilisations keep arc placed diagrams.
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP

open _root_.FloerAnalysis _root_.FloerAnalysis.BP
open FurtherProofs.RationalSurgery
open Canon Canon.BirthModel MOV

variable {M : Canon.ClosedOrientedManifold 3}

/-- A homotopy of paths on the surface off the knot followed by a shadow gives a shadow. -/
theorem hasShadow_of_homotopy {S : Type*} [TopologicalSpace S] {K : Circle → M.carrier}
    {A : Set M.carrier} {e : S → M.carrier} (he : Continuous e) {avoid : Set S} {θ θ' : ℝ}
    {G : ℝ × ℝ → M.carrier} (hG : ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1))
    (hGK : ∀ s ∈ Icc (0 : ℝ) 1, G (s, 1) = K (Circle.exp ((1 - s) * θ + s * θ')))
    (hGend : ∀ t ∈ Icc (0 : ℝ) 1, G (0, t) = K (Circle.exp θ) ∧ G (1, t) = K (Circle.exp θ'))
    (hGA : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, G p ∈ A)
    (hGoff : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, G (s, t) ∉ range K)
    {H : ℝ × ℝ → S} (hH : Continuous H) (hH1 : ∀ s ∈ Icc (0 : ℝ) 1, e (H (s, 1)) = G (s, 0))
    (hHend : ∀ t ∈ Icc (0 : ℝ) 1,
      e (H (0, t)) = K (Circle.exp θ) ∧ e (H (1, t)) = K (Circle.exp θ'))
    (hHA : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, e (H p) ∈ A)
    (hHoff : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, e (H (s, t)) ∉ range K)
    (hav : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) ∉ avoid) :
    HasShadow K A e avoid θ θ' := by
  refine ⟨fun s => H (s, 0),
    fun p => if p.2 ≤ 1 / 2 then e (H (p.1, 2 * p.2)) else G (p.1, 2 * p.2 - 1),
    (hH.comp (by fun_prop : Continuous fun s : ℝ => (s, (0 : ℝ)))).continuousOn, ?_,
    hav, fun s hs => ⟨?_, ?_⟩, fun t ht => ?_, fun p hp => ?_, fun s hs t ht => ?_⟩
  · refine ContinuousOn.if ?_ ((he.comp hH).comp (by fun_prop :
        Continuous fun p : ℝ × ℝ => (p.1, 2 * p.2))).continuousOn ?_
    · rintro ⟨s, t⟩ ⟨⟨hs, -⟩, hf⟩
      obtain rfl : t = 1 / 2 := frontier_le_subset_eq continuous_snd continuous_const hf
      norm_num
      exact hH1 s hs
    · refine hG.comp (by fun_prop) ?_
      rintro ⟨s, t⟩ ⟨⟨hs, ht⟩, hc⟩
      have h12 : 1 / 2 ≤ t := closure_minimal (fun q hq => (not_le.1 hq).le)
        (isClosed_le continuous_const continuous_snd) hc
      exact ⟨hs, ⟨by linarith, by linarith [ht.2]⟩⟩
  · norm_num
  · simp only [show ¬(1 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte,
      show (2 * 1 - 1 : ℝ) = 1 by norm_num]
    exact hGK s hs
  · by_cases h : t ≤ 1 / 2
    · simpa only [if_pos h] using hHend (2 * t) ⟨by linarith [ht.1], by linarith⟩
    · simpa only [if_neg h] using hGend (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
  · by_cases h : p.2 ≤ 1 / 2
    · simp only [if_pos h]
      exact hHA _ ⟨hp.1, ⟨by linarith [hp.2.1], by linarith⟩⟩
    · simp only [if_neg h]
      exact hGA _ ⟨hp.1, ⟨by linarith, by linarith [hp.2.2]⟩⟩
  · by_cases h : t ≤ 1 / 2
    · simp only [if_pos h]
      exact hHoff s hs _ ⟨by linarith [ht.1], by linarith⟩
    · simp only [if_neg h]
      exact hGoff s hs _ ⟨by linarith, by linarith [ht.2]⟩

/-- A shadow has a compact one: some compact set of the surface misses what it avoids and it
avoids the complement of that set. -/
theorem exists_isCompact_hasShadow {S : Type*} [TopologicalSpace S] {K : Circle → M.carrier}
    {A : Set M.carrier} {e : S → M.carrier} {avoid : Set S} {θ θ' : ℝ}
    (h : HasShadow K A e avoid θ θ') :
    ∃ C, IsCompact C ∧ Disjoint C avoid ∧ HasShadow K A e Cᶜ θ θ' := by
  obtain ⟨σ, G, hσ, hG, hav, h⟩ := h
  refine ⟨σ '' Icc 0 1, isCompact_Icc.image_of_continuousOn hσ, ?_,
    σ, G, hσ, hG, fun s hs hm => hm ⟨s, hs, rfl⟩, h⟩
  rw [disjoint_left]
  rintro _ ⟨s, hs, rfl⟩
  exact hav s hs

/-- A chart onto more than the unit disc about any point of an open set, inside that set. -/
theorem exists_chart_within {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {O : Set S}
    (hO : IsOpen O) {p : S} (hp : p ∈ O) :
    ∃ ψ : OpenPartialHomeomorph S ℂ, closedBall (0 : ℂ) 1 ⊆ ψ.target ∧ ψ.source ⊆ O := by
  set ψ₀ := (chartAt ℂ p).restrOpen O hO
  have hc : ψ₀ p ∈ ψ₀.target := ψ₀.map_source ⟨mem_chart_source ℂ p, hp⟩
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 (ψ₀.open_target.mem_nhds hc)
  set T : ℂ ≃ₜ ℂ := (Homeomorph.addRight (-ψ₀ p)).trans
    (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
  refine ⟨ψ₀.transHomeomorph T, fun y hy => ?_, fun x hx => hx.2⟩
  have : T.symm y ∈ closedBall (ψ₀ p) r := by
    rw [mem_closedBall, dist_eq_norm]
    have e : T.symm y - ψ₀ p = r • y := by
      have hT : T.symm y = r • y + ψ₀ p := T.symm_apply_eq.2 <| by
        simp [T, hr.ne']
      rw [hT, add_sub_cancel_right]
    rw [e, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hy)
  exact hball this

namespace IsArcPlaced

open _root_.FloerAnalysis.BP.IsArcPlaced

variable {D : PointedDiagram} {z : Set D.Surface} {K : Circle → M.carrier} {U : Set M.carrier}
  {e : D.Surface → M.carrier}

/-- In a disc of one region there is a point which new shadows of all arcs avoid. -/
theorem exists_point_hasShadow (h : IsArcPlaced D z K U e)
    {ψ : OpenPartialHomeomorph D.Surface ℂ} (hball : closedBall (0 : ℂ) 1 ⊆ ψ.target)
    (hmiss : Disjoint ψ.source
      ((⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪ z)) :
    ∃ q ∈ ψ.source,
      (∀ i, ∃ θ θ' : ℝ, θ < θ' ∧ K (Circle.exp θ) ∈ e '' z ∧
        K (Circle.exp θ') = e (D.w i) ∧ (∀ s ∈ Ioo θ θ', K (Circle.exp s) ∈ U) ∧
        HasShadow K (closure U) e (insert q (⋃ j, range (D.lower j))) θ θ') ∧
      ∀ i, ∃ θ θ' : ℝ, θ < θ' ∧ K (Circle.exp θ') ∈ e '' z ∧
        K (Circle.exp θ) = e (D.w i) ∧ (∀ s ∈ Ioo θ θ', K (Circle.exp s) ∉ closure U) ∧
        HasShadow K Uᶜ e (insert q (⋃ j, range (D.upper j))) θ θ' := by
  choose θl θl' hl0 hlz hlw hlU hls using h.lower_arc
  choose θu θu' hu0 huz huw huU hus using h.upper_arc
  choose σl Gl hσl hGl havl hGl1 hGlend hGlA hGloff using hls
  choose σu Gu hσu hGu havu hGu1 hGuend hGuA hGuoff using hus
  set σ : Fin D.k ⊕ Fin D.k → ℝ → D.Surface := fun i s =>
    Sum.elim σl σu i (projIcc 0 1 zero_le_one s) with hσ
  have hσc : ∀ i, Continuous (σ i) := fun i => by
    have hc : ContinuousOn (Sum.elim σl σu i) (Icc 0 1) := by
      cases i with
      | inl i => exact hσl i
      | inr i => exact hσu i
    exact (continuousOn_iff_continuous_domRestrict.1 hc).comp continuous_projIcc
  have hσeq : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, σ i s = Sum.elim σl σu i s := fun i s hs => by
    simp only [hσ, projIcc_of_mem zero_le_one hs]
  have hmark : ∀ x, e x ∈ range K → x ∉ ψ.source := fun x hx hxs => by
    refine disjoint_left.1 hmiss hxs ?_
    rcases h.mark_of_mem_range hx with hx | hx
    exacts [Or.inl (Or.inr hx), Or.inr hx]
  have hend : ∀ i, ∀ s ∈ ({0, 1} : Set ℝ), σ i s ∉ ψ.source := by
    intro i s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> simp
    refine hmark _ ?_
    rw [hσeq i s hs']
    rcases hs with rfl | rfl <;> cases i with
    | inl i =>
      rw [Sum.elim_inl, ← (hGl1 i _ hs').1]
      first
        | exact (hGlend i 0 (by simp)).1 ▸ mem_range_self _
        | exact (hGlend i 0 (by simp)).2 ▸ mem_range_self _
    | inr i =>
      rw [Sum.elim_inr, ← (hGu1 i _ hs').1]
      first
        | exact (hGuend i 0 (by simp)).1 ▸ mem_range_self _
        | exact (hGuend i 0 (by simp)).2 ▸ mem_range_self _
  obtain ⟨q, hq, hHs⟩ := exists_point_forall_homotopic ψ hball σ hσc
    (fun i => hend i 0 (by simp)) fun i => hend i 1 (by simp)
  have hfr : ∀ x, e x ∈ frontier U := fun x => h.range_eq.le (mem_range_self x)
  -- one arc
  have key : ∀ (i : Fin D.k ⊕ Fin D.k) (A : Set M.carrier) (avoid : Set D.Surface) (θ θ' : ℝ)
      (G : ℝ × ℝ → M.carrier), ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, σ i s ∉ avoid) →
      (∀ s ∈ Icc (0 : ℝ) 1,
        G (s, 0) = e (σ i s) ∧ G (s, 1) = K (Circle.exp ((1 - s) * θ + s * θ'))) →
      (∀ t ∈ Icc (0 : ℝ) 1, G (0, t) = K (Circle.exp θ) ∧ G (1, t) = K (Circle.exp θ')) →
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, G p ∈ A) →
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, G (s, t) ∉ range K) →
      (∀ x, e x ∈ A) → Disjoint ψ.source avoid →
      HasShadow K A e (insert q avoid) θ θ' := by
    intro i A avoid θ θ' G hG hav hG1 hGend hGA hGoff hA hdis
    obtain ⟨H, hHc, hH1, hH0', hH1', hHcase, hHq⟩ := hHs i
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    refine hasShadow_of_homotopy h.isEmbedding.continuous hG (fun s hs => (hG1 s hs).2) hGend
      hGA hGoff hHc (fun s hs => by rw [hH1, (hG1 s hs).1]) (fun t _ => ⟨?_, ?_⟩)
      (fun p _ => hA _) (fun s hs t _ hK => ?_) fun s hs hmem => ?_
    · rw [hH0', ← (hG1 0 h0).1]
      exact (hGend 0 h0).1
    · rw [hH1', ← (hG1 1 h1).1]
      exact (hGend 0 h0).2
    · rcases hHcase (s, t) with hc | hc
      · rw [hc, ← (hG1 s (Ioo_subset_Icc_self hs)).1] at hK
        exact hGoff s hs 0 (by simp) hK
      · exact hmark _ hK hc
    · rcases hmem with hm | hm
      · exact hHq s hm
      · rcases hHcase (s, 0) with hc | hc
        · exact hav s hs (hc ▸ hm)
        · exact disjoint_left.1 hdis hc hm
  have hUo := isOpen_of_isSide h.isSide
  refine ⟨q, hq, fun i => ⟨θl i, θl' i, hl0 i, hlz i, hlw i, hlU i, ?_⟩,
    fun i => ⟨θu i, θu' i, hu0 i, huz i, huw i, huU i, ?_⟩⟩
  · refine key (Sum.inl i) _ _ _ _ (Gl i) (hGl i) (fun s hs => by
      rw [hσeq _ s hs]; exact havl i s hs) (fun s hs => by rw [hσeq _ s hs]; exact hGl1 i s hs)
      (hGlend i) (hGlA i) (hGloff i) (fun x => frontier_subset_closure (hfr x))
      (hmiss.mono_right fun x hx => Or.inl (Or.inl (Or.inl hx)))
  · refine key (Sum.inr i) _ _ _ _ (Gu i) (hGu i) (fun s hs => by
      rw [hσeq _ s hs]; exact havu i s hs) (fun s hs => by rw [hσeq _ s hs]; exact hGu1 i s hs)
      (hGuend i) (hGuA i) (hGuoff i) (fun x hx => ?_)
      (hmiss.mono_right fun x hx => Or.inl (Or.inl (Or.inr hx)))
    exact disjoint_left.1 (disjoint_frontier_iff_isOpen.2 hUo) (hfr x) hx

/-- The diagram of the stabilisation made by a bend whose chart misses the knot and shadows is
arc placed at the bend. -/
theorem of_isBendChart (h : IsArcPlaced D z K U e) {V : Set M.carrier}
    {ψ : OpenPartialHomeomorph M.carrier Space} (hb : IsBendChart (range K) U V ψ)
    (hV : IsSide V) {Q : PointedDiagram} {e₂ : Q.Surface → M.carrier}
    (hQ : IsPlaced Q (range K) V e₂)
    {f : OpenPartialHomeomorph D.Surface Q.Surface}
    {a b : Fin Q.d}
    (hft : f.target = (range (Q.lower a) ∪ range (Q.upper b))ᶜ)
    (hlo : range (range ∘ Q.lower) =
      insert (range (Q.lower a)) (range fun i => range (f ∘ D.lower i)))
    (hup : range (range ∘ Q.upper) =
      insert (range (Q.upper b)) (range fun i => range (f ∘ D.upper i)))
    (hw : f '' range D.w = range Q.w)
    (hfe : ∀ x, e x ∉ ψ.source → x ∈ f.source ∧ e₂ (f x) = e x)
    (hcirc : ∀ x ∈ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j), e x ∉ ψ.source)
    (hl : ∀ i, ∃ θ θ' : ℝ, θ < θ' ∧ K (Circle.exp θ) ∈ e '' z ∧
      K (Circle.exp θ') = e (D.w i) ∧ (∀ s ∈ Ioo θ θ', K (Circle.exp s) ∈ U) ∧
      HasShadow K (closure U) e ((⋃ j, range (D.lower j)) ∪ e ⁻¹' ψ.source) θ θ')
    (hu : ∀ i, ∃ θ θ' : ℝ, θ < θ' ∧ K (Circle.exp θ') ∈ e '' z ∧
      K (Circle.exp θ) = e (D.w i) ∧ (∀ s ∈ Ioo θ θ', K (Circle.exp s) ∉ closure U) ∧
      HasShadow K Uᶜ e ((⋃ j, range (D.upper j)) ∪ e ⁻¹' ψ.source) θ θ') :
    IsArcPlaced Q (f '' z) K V e₂ := by
  obtain ⟨-, -, -, hout, hdis⟩ := id hb
  have hKout : ∀ t, K t ∉ ψ.source := fun t ht =>
    disjoint_left.1 hdis ht (mem_range_self t)
  have hKV : ∀ t, (K t ∈ V ↔ K t ∈ U) ∧ (K t ∈ closure V ↔ K t ∈ closure U) := fun t =>
    ⟨hout _ (hKout t), hb.mem_closure_iff_out (hKout t)⟩
  have hfix : ∀ x ∈ range D.w ∪ z, x ∈ f.source ∧ e₂ (f x) = e x := fun x hx => by
    obtain ⟨t, ht⟩ := h.mark_mem_range hx
    exact hfe x (ht ▸ hKout t)
  have hwj : ∀ i, ∃ j, Q.w i = f (D.w j) ∧ e₂ (Q.w i) = e (D.w j) := fun i => by
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hw.ge (mem_range_self i)
    exact ⟨j, hj.symm, hj ▸ (hfix _ (Or.inl (mem_range_self j))).2⟩
  have himg : e₂ '' (f '' z) = e '' z := by
    rw [image_image]
    exact image_congr fun x hx => (hfix x (Or.inr hx)).2
  -- a shadow carried to the bend
  have hshadow : ∀ {A B : Set M.carrier} {r : M.carrier → M.carrier}
      {n : ℕ} {c : Fin n → Circle → D.Surface} {c' : Fin Q.d → Circle → Q.Surface}
      {a' : Fin Q.d} {θ θ' : ℝ} {σ : ℝ → D.Surface} {G : ℝ × ℝ → M.carrier},
      ContinuousOn r A → MapsTo r A B → (∀ x ∉ ψ.source, r x = x) →
      (∀ x ∈ A, r x ∈ range K → x ∈ range K) →
      range (range ∘ c') = insert (range (c' a')) (range fun i => range (f ∘ c i)) →
      range (c' a') ⊆ f.targetᶜ → (∀ i, range (c i) ⊆ f.source) →
      ContinuousOn σ (Icc 0 1) → ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, σ s ∉ ⋃ j, range (c j)) →
      (∀ s ∈ Icc (0 : ℝ) 1, e (σ s) ∉ ψ.source) →
      (∀ s ∈ Icc (0 : ℝ) 1,
        G (s, 0) = e (σ s) ∧ G (s, 1) = K (Circle.exp ((1 - s) * θ + s * θ'))) →
      (∀ t ∈ Icc (0 : ℝ) 1, G (0, t) = K (Circle.exp θ) ∧ G (1, t) = K (Circle.exp θ')) →
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, G p ∈ A) →
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, G (s, t) ∉ range K) →
      HasShadow K B e₂ (⋃ j, range (c' j)) θ θ' := by
    intro A B r n c c' a' θ θ' σ G hrc hrm hrid hrK hc' hca hcs hσ hG hav hoff hG1 hGend hGA
      hGoff
    have hsrc : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ f.source := fun s hs => (hfe _ (hoff s hs)).1
    have hrk : ∀ t, r (K t) = K t := fun t => hrid _ (hKout t)
    refine ⟨f ∘ σ, r ∘ G, f.continuousOn.comp hσ hsrc, hrc.comp hG hGA, fun s hs hm => ?_,
      fun s hs => ⟨?_, ?_⟩, fun t ht => ⟨?_, ?_⟩, fun p hp => hrm (hGA p hp),
      fun s hs t ht hK => hGoff s hs t ht (hrK _ (hGA _ ⟨Ioo_subset_Icc_self hs,
        Ico_subset_Icc_self ht⟩) hK)⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      rcases hc'.le (mem_range_self j) with hjj | ⟨i, hi⟩
      · simp only [Function.comp_apply] at hjj
        exact hca (hjj ▸ hj) (f.map_source (hsrc s hs))
      · simp only [Function.comp_apply] at hi
        obtain ⟨u, hu⟩ := hi ▸ hj
        refine hav s hs (mem_iUnion.2 ⟨i, u, ?_⟩)
        exact f.injOn (hcs i (mem_range_self u)) (hsrc s hs) hu
    · rw [Function.comp_apply, (hG1 s hs).1, hrid _ (hoff s hs)]
      exact ((hfe _ (hoff s hs)).2).symm
    · rw [Function.comp_apply, (hG1 s hs).2, hrk]
    · rw [Function.comp_apply, (hGend t ht).1, hrk]
    · rw [Function.comp_apply, (hGend t ht).2, hrk]
  have hdl : ∀ i, range (D.lower i) ⊆ f.source := fun i x hx =>
    (hfe x (hcirc x (Or.inl (mem_iUnion.2 ⟨i, hx⟩)))).1
  have hdu : ∀ i, range (D.upper i) ⊆ f.source := fun i x hx =>
    (hfe x (hcirc x (Or.inr (mem_iUnion.2 ⟨i, hx⟩)))).1
  obtain ⟨r, hrc, hrm, hrid, hrK⟩ := hb.exists_pushDown
  obtain ⟨r', hrc', hrm', hrid', hrK'⟩ := hb.exists_pushUp
  refine { toIsPlaced := hQ
           isSide := hV
           crossesOut := fun i => ?_
           crossesIn := fun x hx => ?_
           inter_eq := ?_
           lower_arc := fun i => ?_
           upper_arc := fun i => ?_ }
  · obtain ⟨j, -, hj⟩ := hwj i
    obtain ⟨θ, hθ, hev⟩ := h.crossesOut j
    exact ⟨θ, hθ.trans hj.symm, hev.mono fun u hu =>
      ⟨fun hc => hu.1 ((hKV _).2.1 hc), (hKV _).1.2 hu.2⟩⟩
  · obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨θ, hθ, hev⟩ := h.crossesIn y hy
    exact ⟨θ, hθ.trans (hfix y (Or.inr hy)).2.symm, hev.mono fun u hu =>
      ⟨(hKV _).1.2 hu.1, fun hc => hu.2 ((hKV _).2.1 hc)⟩⟩
  · rw [← hw, ← image_union, image_image,
      image_congr (g := e) fun x hx => (hfix x hx).2, ← h.inter_eq]
    ext x
    refine and_congr_right fun hx => ?_
    obtain ⟨t, rfl⟩ := hx
    exact hb.mem_frontier_iff_out (hKout t)
  · obtain ⟨j, -, hj⟩ := hwj i
    obtain ⟨θ, θ', hlt, hz, hwθ, hopen, σ, G, hσ, hG, hav, hG1, hGend, hGA, hGoff⟩ := hl j
    exact ⟨θ, θ', hlt, himg.ge hz, hwθ.trans hj.symm, fun s hs => (hKV _).1.2 (hopen s hs),
      hshadow hrc hrm hrid hrK hlo (by rw [hft, compl_compl]; exact subset_union_left) hdl hσ hG
        (fun s hs hm => hav s hs (Or.inl hm)) (fun s hs hm => hav s hs (Or.inr hm)) hG1 hGend hGA
        hGoff⟩
  · obtain ⟨j, -, hj⟩ := hwj i
    obtain ⟨θ, θ', hlt, hz, hwθ, hopen, σ, G, hσ, hG, hav, hG1, hGend, hGA, hGoff⟩ := hu j
    exact ⟨θ, θ', hlt, himg.ge hz, hwθ.trans hj.symm,
      fun s hs hc => hopen s hs ((hKV _).2.1 hc),
      hshadow hrc' hrm' hrid' hrK' hup (by rw [hft, compl_compl]; exact subset_union_right) hdu
        hσ hG (fun s hs hm => hav s hs (Or.inl hm)) (fun s hs hm => hav s hs (Or.inr hm)) hG1 hGend
        hGA hGoff⟩

/-- **Stabilisations keep arc placed diagrams.** -/
theorem of_isStabilisation
    [ConnectedSpace M.carrier] (hK : Continuous K) (h : IsArcPlaced D z K U e) (hz : z.Finite)
    {D₂ : PointedDiagram} {z₂ : Set D₂.Surface} (hs : D.IsStabilisation z D₂ z₂) :
    ∃ V e₂, IsArcPlaced D₂ z₂ K V e₂ := by
  obtain ⟨N, hN⟩ := h.isSide
  obtain ⟨p, hp⟩ := (PointedDiagram.isStabilisation_iff D z D₂ z₂).1 hs
  set X := (⋃ i, range (D.lower i)) ∪ (⋃ j, range (D.upper j)) ∪ range D.w ∪ z with hX
  have hpX : p ∉ X := by
    obtain ⟨_, _, _, _, hpX, -⟩ := hp
    exact hpX
  have hXc : IsClosed X := by
    refine ((IsClosed.union ?_ ?_).union (finite_range D.w).isClosed).union hz.isClosed
    · exact isClosed_iUnion_of_finite fun i =>
        (isCompact_range (D.lower_isSmoothEmbedding i).isEmbedding.continuous).isClosed
    · exact isClosed_iUnion_of_finite fun i =>
        (isCompact_range (D.upper_isSmoothEmbedding i).isEmbedding.continuous).isClosed
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hO : IsOpen (connectedComponentIn Xᶜ p) := hXc.isOpen_compl.connectedComponentIn
  obtain ⟨η, hη, hηO⟩ := exists_chart_within hO (mem_connectedComponentIn hpX)
  have hηX : Disjoint η.source X := disjoint_left.2 fun x hx =>
    connectedComponentIn_subset _ _ (hηO hx)
  obtain ⟨q, hq, hl, hu⟩ := h.exists_point_hasShadow hη hηX
  choose θl θl' hl0 hlz hlw hlU hls using hl
  choose θu θu' hu0 huz huw huU hus using hu
  choose Cl hCl hdCl hsCl using fun i => exists_isCompact_hasShadow (hls i)
  choose Cu hCu hdCu hsCu using fun i => exists_isCompact_hasShadow (hus i)
  -- the chart of the bend
  set Y : Set D.Surface :=
    (⋃ i, Cl i) ∪ (⋃ i, Cu i) ∪ (connectedComponentIn Xᶜ p)ᶜ with hY
  have hYc : IsClosed Y := ((isClosed_iUnion_of_finite fun i => (hCl i).isClosed).union
    (isClosed_iUnion_of_finite fun i => (hCu i).isClosed)).union hO.isClosed_compl
  have hO' : IsOpen (range K ∪ e '' Y)ᶜ :=
    ((isCompact_range hK).isClosed.union
      ((hYc.isCompact.image h.isEmbedding.continuous).isClosed)).isOpen_compl
  have hqO : e q ∈ (range K ∪ e '' Y)ᶜ := by
    rintro (hqK | ⟨y, hy, hyq⟩)
    · refine disjoint_left.1 hηX hq ?_
      rcases h.mark_of_mem_range hqK with hm | hm
      exacts [Or.inl (Or.inr hm), Or.inr hm]
    · obtain rfl := h.isEmbedding.injective hyq
      rcases hy with (hy | hy) | hy
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        exact disjoint_left.1 (hdCl i) hi (mem_insert _ _)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        exact disjoint_left.1 (hdCu i) hi (mem_insert _ _)
      · exact hy (hηO hq)
  have hflat : Bridge.Stable.IsFlatSide U :=
    (Bridge.Stable.isFlatSide_lowSide N).of_isFlowMovable hN
  obtain ⟨V, ψ, hψ, hψO⟩ := exists_isBendChart_within hflat
    (h.range_eq.le (mem_range_self q)) hO' hqO
    (disjoint_compl_left.mono_right (subset_union_left))
  obtain ⟨hψa, hball, hin, -, -⟩ := id hψ
  have h0t : (0 : Space) ∈ ψ.target := hball (mem_closedBall_self (by norm_num))
  have hoff : ∀ x ∈ Y, e x ∉ ψ.source := fun x hx hxs => hψO hxs (Or.inr ⟨x, hx, rfl⟩)
  have hXY : X ⊆ Y := fun x hx => Or.inr fun hc => connectedComponentIn_subset _ _ hc hx
  obtain ⟨Q, e₂, q', f, hq', -, hQ, hst, ⟨a, b, -, -, -, -, hft, -, -, -, hlo, hup⟩, hw, hfe, -⟩ :=
    MOV.exists_stabilisation hN hψ h.toIsPlaced (z := z)
      (fun i => disjoint_right.2 fun _ ⟨u, hu⟩ => hu ▸
        hoff _ (hXY (Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨i, mem_range_self u⟩))))))
      (fun i => disjoint_right.2 fun _ ⟨u, hu⟩ => hu ▸
        hoff _ (hXY (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨i, mem_range_self u⟩))))))
      (disjoint_right.2 fun _ ⟨x, hx, hxy⟩ => hxy ▸ hoff x (hXY (hx.elim
        (fun hx => Or.inl (Or.inr hx)) Or.inr)))
  obtain ⟨N', -, hV⟩ := Bridge.Stable.IsBend.exists_node hN
    (IsBendOff.isBend (isBendOff_iff_exists_isBendChart.2 ⟨ψ, hψ⟩))
  have hQarc := h.of_isBendChart hψ ⟨N', hV.symm⟩ hQ hft hlo hup hw.symm
    (fun x hx => hfe x fun hs => absurd hs hx)
    (fun x hx => hoff x (hXY (Or.inl (Or.inl hx))))
    (fun i => ⟨θl i, θl' i, hl0 i, hlz i, hlw i, hlU i, (hsCl i).mono fun x hx hC => ?_⟩)
    (fun i => ⟨θu i, θu' i, hu0 i, huz i, huw i, huU i, (hsCu i).mono fun x hx hC => ?_⟩)
  · have hq'O : q' ∈ connectedComponentIn Xᶜ p := by
      by_contra hc
      exact hoff q' (Or.inr hc) (hq' ▸ ψ.map_target h0t)
    obtain ⟨e', he'⟩ := hQarc.of_areDiffeomorphic
      (PointedDiagram.IsStabilisationAt.areDiffeomorphic_of_mem hz.isClosed hst hp
        (by rw [← connectedComponentIn_eq hq'O]; exact mem_connectedComponentIn hpX))
    exact ⟨V, e', he'⟩
  · rcases hx with hx | hx
    · exact disjoint_left.1 (hdCl i) hC (mem_insert_of_mem _ hx)
    · exact hoff x (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hC⟩))) hx
  · rcases hx with hx | hx
    · exact disjoint_left.1 (hdCu i) hC (mem_insert_of_mem _ hx)
    · exact hoff x (Or.inl (Or.inr (mem_iUnion.2 ⟨i, hC⟩))) hx

end IsArcPlaced

end FurtherProofs.RationalSurgery.FloerAnalysis.BP

end
