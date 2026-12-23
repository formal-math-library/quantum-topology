/-
The scalar of a framed diagram in which a circle is slid over another one.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BasePoint.Circles
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.Fan
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.RingPlace
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.SlidScalar
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.SlidStrand
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Shrink

/-!
# The scalar after a slide in a ring

One upper circle of a framed diagram is slid over another one in a ring of the surface. The circles
are read from base points off the ring, and the ball around the singular point is made so small that
it misses the ring. Then the framing keeps its fan and the scalar stays.

## Main results

* `IsLooseElement.exists_slide_of_isRingPlace`: the new circles with the old scalar.
-/

open Set Filter Metric Function CategoryTheory MonoidalCategory Kuperberg Manifold
open scoped Manifold ContDiff Topology Real

universe v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L} {g : ℕ}
  {z : End (𝟙_ C)}

/-- The base points of the circles are no crossings. -/
theorem IsReadingElement.ne_base {S : Type*} {α β : Fin g → Circle → S} {θl θu : Fin g → ℝ}
    {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ} (hv : IsReadingElement P α β θl ϑl ψl θu ϑu ψu z)
    (hα : ∀ i z i' z', α i z = α i' z' → i = i' ∧ z = z')
    (hβ : ∀ j z j' z', β j z = β j' z' → j = j' ∧ z = z') (i j : Fin g) (w : Circle) :
    α i 1 ≠ β j w ∧ β j 1 ≠ α i w := by
  obtain ⟨_, lower, upper, n, t, ⟨i', j', s, u, h1, -, h3, -⟩, -⟩ := hv
  have hexp : ∀ {τ : ℝ}, τ ∈ Ioo 0 (2 * π) → Circle.exp τ ≠ 1 := fun {τ} hτ h0 => by
    rw [← Circle.exp_zero] at h0
    exact hτ.1.ne' (Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by linarith [hτ.1, hτ.2])
      (Ioo_subset_Ico_self hτ) ⟨le_rfl, by linarith [hτ.1, hτ.2]⟩ h0)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx⟩ := h3 i j 1 w h
    exact hexp (h1 x).1 (hα _ _ _ _ hx).2
  · obtain ⟨x, hx⟩ := h3 i j w 1 h.symm
    exact hexp (h1 x).2.1 (hβ _ _ _ _ ((h1 x).2.2.1.symm.trans (hx.trans h.symm))).2

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ}
  {α β a b : Fin g → Circle → M} {N : Set M} {χ : EuclideanSpace ℝ (Fin 3) → M} {c : ℂ → M}
  {m j : Fin g}

/-- **The scalar stays in a slide.** The circles `a` and `b` are the lower and the upper circles of
the diagram, and in a ring off the singular point the circle `b j` is slid over `b m` and becomes
`N`. A homotopic framing has the same scalar for the new circles. -/
theorem IsLooseElement.exists_slide_of_isRingPlace (hz : IsLooseElement P o F h α β χ z)
    (ha : ∀ i u, IsBasedCircle (𝓡 3) fun z => a i (u * z))
    (hb : ∀ i u, IsBasedCircle (𝓡 3) fun z => b i (u * z))
    (hα : (range fun i => range (a i)) = range fun i => range (α i))
    (hβ : (range fun i => range (b i)) = range fun i => range (β i)) (hmj : m ≠ j)
    (hc : IsRingPlace h (fun i => range (a i)) (fun i => range (b i)) N m j c)
    (hpos : ∀ G, IsFraming o G → ∀ w : ℂ, w.im ∈ Ioo (-Real.log 5) (Real.log (3 / 2)) →
      0 < normalDet G h (polarMap c) w)
    (hχ : χ 0 ∉ closure (c '' slideRing))
    (hconn : IsConnected ({p | h p = 0} \ ⋃ l, update (fun l => range (b l)) j N l)) :
    ∃ (F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
      (α' β' : Fin g → Circle → M) (r : ℝ), FramingHomotopic o F F' ∧
      (∀ i, range (α' i) = range (a i)) ∧
      (∀ l, range (β' l) = update (fun l => range (b l)) j N l) ∧
      IsLooseElement P o F' h α' β' (fun v => χ (r • v)) z := by
  obtain ⟨hL, θl, ϑl, ψl, θu, ϑu, ψu, hC, hv⟩ := id hz
  have hinj : ∀ {γ : Fin g → Circle → M}, (∀ i, Topology.IsEmbedding (γ i)) →
      (Pairwise fun i i' => Disjoint (range (γ i)) (range (γ i'))) →
      ∀ i z i' z', γ i z = γ i' z' → i = i' ∧ z = z' := fun {γ} he hd i z i' z' h => by
    obtain rfl : i = i' := by_contra fun hi =>
      disjoint_left.1 (hd hi) (mem_range_self z) (h ▸ mem_range_self z')
    exact ⟨rfl, (he i).injective h⟩
  have hbase := hv.ne_base (hinj hC.isHeegaardDiagram.lower_isEmbedding
    hC.isHeegaardDiagram.lower_disjoint) (hinj hC.isHeegaardDiagram.upper_isEmbedding
    hC.isHeegaardDiagram.upper_disjoint)
  -- a small ball off the ring
  obtain ⟨r, hr, hr1, hrc⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ≤ 1 →
      χ (r • v) ∉ closure (c '' slideRing) := by
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1
      (hL.chart.1.continuous.continuousAt.preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds hχ))
    refine ⟨min 1 (δ / 2), by positivity, min_le_left _ _, fun v hv => hsub ?_⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc min 1 (δ / 2) * ‖v‖ ≤ δ / 2 * 1 :=
          mul_le_mul (min_le_right _ _) hv (norm_nonneg _) (by positivity)
      _ < δ := by linarith
  obtain ⟨F₁, hF₁, hz₁⟩ := hz.exists_shrink hr hr1
  -- base points of the lower circles
  have hannulus : ∀ v : ℂ, 2 / 3 < ‖v‖ → ‖v‖ < 5 → v ∈ slideRing := fun v h1 h2 =>
    ⟨by linarith, by linarith⟩
  have hsphere : sphere (0 : ℂ) 1 ⊆ slideRing := fun v hv => by
    rw [mem_sphere_zero_iff_norm] at hv
    exact hannulus v (by rw [hv]; norm_num) (by rw [hv]; norm_num)
  have hcinj : ∀ {v w}, v ∈ slideRing → w ∈ slideRing → c v = c w → v = w := fun hv hw e =>
    hc.1.injOn hv hw e
  have hboff : ∀ l, ∀ v ∈ slideRing, v.re < 0 → ‖v‖ ≠ 1 → c v ∉ range (b l) := by
    intro l v hv hre h1 hl
    by_cases hm : l = m
    · subst hm
      obtain ⟨w, hw, e⟩ := hc.circle.subset hl
      rw [hcinj (hsphere hw) hv e, mem_sphere_zero_iff_norm] at hw
      exact h1 hw
    by_cases hj : l = j
    · subst hj
      obtain ⟨w, hw, e⟩ := hc.line.subset ⟨hl, mem_image_of_mem c hv⟩
      rw [hcinj hw.1 hv e] at hw
      linarith [hw.2]
    · exact disjoint_left.1 (hc.disjoint l hm hj) hl (mem_image_of_mem c hv)
  have hpa : ∀ i, ∃ u : Circle, (∀ l, a i u ∉ range (b l)) ∧
      ∀ v, 2 / 3 < ‖v‖ → ‖v‖ < 5 → c v ≠ a i u := fun i => by
    obtain ⟨i₀, hi₀⟩ := hα.le (mem_range_self i)
    obtain ⟨u₁, hu₁⟩ : α i₀ 1 ∈ range (a i) := hi₀ ▸ mem_range_self 1
    have hu₁b : ∀ l, a i u₁ ∉ range (b l) := fun l hl => by
      obtain ⟨l₀, hl₀⟩ := hβ.le (mem_range_self l)
      obtain ⟨w, hw⟩ : a i u₁ ∈ range (β l₀) := by rwa [show range (β l₀) = range (b l) from hl₀]
      exact (hbase i₀ l₀ w).1 (hu₁.symm.trans hw.symm)
    by_cases hring : ∃ v, 2 / 3 < ‖v‖ ∧ ‖v‖ < 5 ∧ c v = a i u₁
    · obtain ⟨v, hv, hv5, hva⟩ := hring
      have hv0 : 0 < ‖v‖ := by linarith
      obtain ⟨h1, h2⟩ := hc.rays i v (hannulus v hv hv5) ⟨u₁, hva.symm⟩
      have hn : ‖(9 / ‖v‖) • v‖ = 9 := by
        rw [norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ hv0.ne']
        norm_num
      have hmem : (9 / ‖v‖) • v ∈ slideRing := by
        rw [slideRing, mem_ofPred_eq, hn]
        norm_num
      obtain ⟨u₂, hu₂⟩ := h2 (9 / ‖v‖) (by positivity) hmem
      refine ⟨u₂, fun l => hu₂ ▸ hboff l _ hmem ?_ (by rw [hn]; norm_num), fun w hw hw5 e => ?_⟩
      · rw [Complex.real_smul, Complex.re_ofReal_mul]
        exact mul_neg_of_pos_of_neg (by positivity) (by linarith [abs_nonneg v.im])
      · rw [hcinj (hannulus w hw hw5) hmem (e.trans hu₂), hn] at hw5
        norm_num at hw5
    · exact ⟨u₁, hu₁b, fun v h1 h2 e => hring ⟨v, h1, h2, e⟩⟩
  choose ua hua hua' using hpa
  -- base points of the upper circles
  have hpb : ∀ l, ∃ u : Circle, ∀ i, b l u ∉ range (a i) := fun l => by
    obtain ⟨l₀, hl₀⟩ := hβ.le (mem_range_self l)
    obtain ⟨u, hu⟩ : β l₀ 1 ∈ range (b l) := hl₀ ▸ mem_range_self 1
    refine ⟨u, fun i hi => ?_⟩
    obtain ⟨i₀, hi₀⟩ := hα.le (mem_range_self i)
    obtain ⟨w, hw⟩ : b l u ∈ range (α i₀) := by rwa [show range (α i₀) = range (a i) from hi₀]
    exact (hbase i₀ l₀ w).2 (hu.symm.trans hw.symm)
  choose ub hub using hpb
  have h25 : (⟨2, 5⟩ : ℂ) ∈ slideRing ∧ 5 < ‖(⟨2, 5⟩ : ℂ)‖ := by
    have h1 : ‖(⟨2, 5⟩ : ℂ)‖ ^ 2 = 29 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      norm_num
    have h2 := norm_nonneg (⟨2, 5⟩ : ℂ)
    have h3 : 5 < ‖(⟨2, 5⟩ : ℂ)‖ := by nlinarith
    exact ⟨⟨by linarith, by nlinarith⟩, h3⟩
  have hκ : ∀ v ∈ slideRing, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ c v ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) c v) := fun v hv =>
    ⟨hc.1.contMDiffOn.contMDiffAt (hc.1.isOpen.mem_nhds hv), hc.1.injective_mfderiv v hv⟩
  obtain ⟨u₅, hu₅⟩ : c ⟨2, 5⟩ ∈ range (b j) := (hc.line.ge ⟨_, ⟨h25.1, rfl⟩, rfl⟩).1
  have hrot : ∀ (γ : Circle → M) (u : Circle), (range fun z => γ (u * z)) = range γ := fun γ u =>
    (Equiv.mulLeft u).surjective.range_comp γ
  obtain ⟨b₀, γ, y, τ₀, τ₁, hb₀, hγ, hb₀r, hb₀1, hγr, h₀, h₀₁, h₁, hy₀, hy₁, hy, hyb, hout⟩ :=
    exists_slidStrand hκ hc.1.injOn (hb j u₅) (by rw [hrot]; exact hc.line)
      (by rw [mul_one, hu₅])
  rw [hrot] at hb₀r hγr
  rw [mul_one, hu₅] at hb₀1
  have hγN : range γ = N := hγr.trans hc.graph.symm
  have hγ1 : γ 1 = b₀ 1 := by
    have h2 := (hout 0 ⟨le_rfl, by positivity⟩ fun h => absurd h.1 (not_lt.2 h₀.le)).eq_of_nhds
    simpa using h2
  -- the circles with these base points
  set α' : Fin g → Circle → M := fun i z => a i (ua i * z) with hα'
  set β' : Fin g → Circle → M := fun l =>
    if l = m then fun z => c z else if l = j then b₀ else fun z => b l (ub l * z) with hβ'
  have hβm : β' m = fun z : Circle => c z := if_pos rfl
  have hβj : β' j = b₀ := by rw [hβ']; simp only [if_neg hmj.symm, if_true]
  have hβl : ∀ l, l ≠ m → l ≠ j → β' l = fun z => b l (ub l * z) := fun l h1 h2 => by
    rw [hβ']; simp only [if_neg h1, if_neg h2]
  have hα'r : ∀ i, range (α' i) = range (a i) := fun i => hrot _ _
  have hβ'r : ∀ l, range (β' l) = range (b l) := fun l => by
    by_cases h1 : l = m
    · rw [h1, hβm]
      refine Eq.trans ?_ hc.circle.symm
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨z, mem_sphere_zero_iff_norm.2 z.norm_coe, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, hv⟩, rfl⟩
    by_cases h2 : l = j
    · rw [h2, hβj, hb₀r]
    · rw [hβl l h1 h2, hrot]
  have hβ'b : ∀ l, IsBasedCircle (𝓡 3) (β' l) := fun l => by
    by_cases h1 : l = m
    · rw [h1, hβm]
      exact isBasedCircle_of_isLevelPlane hc.1
    by_cases h2 : l = j
    · rwa [h2, hβj]
    · rw [hβl l h1 h2]
      exact hb l (ub l)
  have hβ'1 : ∀ l i, β' l 1 ∉ range (a i) := fun l i hi => by
    by_cases h1 : l = m
    · rw [h1, hβm] at hi
      have h2 := (hc.rays i _ (hsphere (mem_sphere_zero_iff_norm.2 (1 : Circle).norm_coe)) hi).1
      norm_num at h2
    by_cases h2 : l = j
    · rw [h2, hβj, hb₀1] at hi
      have h3 : |(5 : ℝ)| < -2 := (hc.rays i _ h25.1 hi).1
      norm_num at h3
    · rw [hβl l h1 h2] at hi
      exact hub l i (by simpa only [mul_one] using hi)
  obtain ⟨F₂, hF₂, hz₂⟩ := hz₁.exists_of_range_range_eq (α' := α') (β' := β') (fun i => ha i _) hβ'b
    (by simp only [hα'r]; exact hα) (by simp only [hβ'r]; exact hβ)
    (fun i l w e => hua i l (hβ'r l ▸ ⟨w, e.symm.trans (congrArg (a i) (mul_one _))⟩))
    fun i l w e => hβ'1 l i (hα'r i ▸ ⟨w, e.symm⟩)
  obtain ⟨hL₂, θl₂, ϑl₂, ψl₂, θu₂, ϑu₂, ψu₂, hC₂, -⟩ := id hz₂
  set γ' : Fin g → Circle → M := update β' j γ with hγ'
  have hγ'j : γ' j = γ := update_self _ _ _
  have hγ'l : ∀ l ≠ j, γ' l = β' l := fun l hl => update_of_ne hl _ _
  have hγ'r : ∀ l, range (γ' l) = update (fun l => range (b l)) j N l := fun l => by
    by_cases hl : l = j
    · rw [hl, hγ'j, update_self, hγN]
    · rw [hγ'l l hl, update_of_ne hl, hβ'r]
  have hγ'b : ∀ l, IsBasedCircle (𝓡 3) (γ' l) := fun l => by
    by_cases hl : l = j
    · rwa [hl, hγ'j]
    · rw [hγ'l l hl]
      exact hβ'b l
  have hball : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ≤ 1 → ∀ w ∈ slideRing, χ (r • v) ≠ c w :=
    fun v hv w hw e => hrc v hv (subset_closure ⟨w, hw, e.symm⟩)
  have hsurf : {p | h p ≤ 0} ∩ {p | 0 ≤ h p} = {p | h p = 0} := by
    ext p
    exact (le_antisymm_iff (a := h p) (b := 0)).symm
  have hfan : HasLooseFan o h 1 γ' (fun v => χ (r • v)) F₂ := by
    refine hL₂.upper.slide (.inl rfl) hC₂.contMDiff (fun p hp h0 => ?_) hL₂.chart hβ'b hγ'b hmj hc.1
      ((hβ'r m).trans hc.circle) (by rw [hβ'r]; exact hc.line)
      (fun l h1 h2 => by rw [hβ'r]; exact hc.disjoint l h1 h2) (fun l hl => by rw [hγ'l l hl])
      (by rw [hγ'j, hβ'r, hγr]) (fun l => ?_) ?_ ?_ (fun v hv l w => (hL₂.off v hv l w).2) ?_
    · obtain ⟨i, hi⟩ := hC₂.regular p hp
      exact hi (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L _) h0)
    · by_cases hl : l = j
      · rw [hl, hγ'j, hβj, hγ1]
      · rw [hγ'l l hl]
    · rw [hβj, hb₀1]
      rintro ⟨v, ⟨hv, hv5⟩, e⟩
      rw [hcinj hv h25.1 e] at hv5
      exact absurd hv5 (not_le.2 h25.2)
    · rw [disjoint_left]
      rintro _ ⟨v, hv, rfl⟩ ⟨w, ⟨hw, -⟩, e⟩
      exact hball v (mem_closedBall_zero_iff.1 hv) w hw e.symm
    · simp only [hγ'r]
      exact hconn.isPreconnected
  have hNsub : N ⊆ range (b j) ∪ c '' {v ∈ slideRing | v.re = slideProfile v.im} := by
    rw [hc.graph]
    exact union_subset_union_left _ sdiff_subset
  have hD₂ := hC₂.isHeegaardDiagram
  have hNl : ∀ l, l ≠ j → Disjoint N (range (b l)) := fun l hl => disjoint_left.2 fun p hp hpl => by
    rcases hNsub hp with h1 | ⟨v, ⟨hv, hvr⟩, rfl⟩
    · exact disjoint_left.1 (hβ'r j ▸ hβ'r l ▸ hD₂.upper_disjoint hl.symm) h1 hpl
    · by_cases hm : l = m
      · subst hm
        obtain ⟨w, hw, e⟩ := hc.circle.subset hpl
        rw [hcinj (hsphere hw) hv e, mem_sphere_zero_iff_norm] at hw
        have h2 := two_le_norm_slideProfile v.im
        rw [← hvr, Complex.eta, hw] at h2
        norm_num at h2
      · exact disjoint_left.1 (hc.disjoint l hm hl) hpl (mem_image_of_mem c hv)
  have hD : Manifold3.IsHeegaardDiagram g {p | h p ≤ 0} {p | 0 ≤ h p} α' γ' := by
    refine ⟨hD₂.isHeegaardSplitting, hD₂.lower_isEmbedding, fun l => (hγ'b l).isEmbedding,
      hD₂.lower_subset, fun l => ?_, hD₂.lower_disjoint, fun l l' hl => ?_, hD₂.lower_bounds,
      fun l => ?_, hD₂.lower_connected, ?_⟩
    · by_cases hl : l = j
      · rw [hl, hγ'j, hγN, hsurf]
        refine hNsub.trans (union_subset ?_ ?_)
        · exact hsurf ▸ hβ'r j ▸ hD₂.upper_subset j
        · rintro _ ⟨v, hv, rfl⟩
          exact hc.1.apply_eq_zero v hv.1
      · rw [hγ'l l hl]
        exact hD₂.upper_subset l
    · change Disjoint (range (γ' l)) (range (γ' l'))
      by_cases h1 : l = j
      · rw [h1, hγ'j, hγN, hγ'l l' (h1 ▸ hl.symm), hβ'r]
        exact hNl l' (h1 ▸ hl.symm)
      by_cases h2 : l' = j
      · rw [h2, hγ'j, hγN, hγ'l l h1, hβ'r]
        exact (hNl l h1).symm
      · rw [hγ'l l h1, hγ'l l' h2]
        exact hD₂.upper_disjoint hl
    · obtain ⟨G, Θ, -, hΘ⟩ := hfan
      obtain ⟨d, hd, -⟩ := hΘ.2.2.2.2.1
      simp only [one_mul] at hd
      exact ⟨d l, (hd l).1, (hd l).2.1, (hd l).2.2.1, (hd l).2.2.2.1⟩
    · rw [hsurf]
      simp only [hγ'r]
      exact hconn
  refine ⟨F₂, α', γ', r, hF₁.trans hF₂, hα'r, hγ'r, hz₂.slide (κ := c) (m := m) ?_ hmj hγ
    (fun v hv => ⟨(hκ v hv).1, (hκ v hv).2, hc.1.apply_eq_zero v hv⟩) (hpos F₂ hC₂.isFraming)
    (fun v hv hv5 => ⟨fun i e => ?_, fun e => ?_,
      fun x hx e => hball x hx v (hannulus v hv hv5) e.symm⟩)
    h₀ h₀₁ h₁ hy₀ hy₁ (fun τ hτ => ⟨(hy τ hτ).1.differentiableAt (by simp), (hy τ hτ).2⟩)
    ?_ ?_ ?_ hD hfan⟩
  · refine ⟨hc.1.injOn, fun t => ?_, fun v hv h1 => ?_, fun l hlm hlj v hv h1 => ?_, fun w => ?_,
      fun i v hv h1 => ?_⟩
    · rw [hβm, polarMap, mul_comm]
      exact congrArg c (Circle.coe_exp t)
    · rw [hβ'r] at h1
      obtain ⟨w, hw, e⟩ := hc.line.subset ⟨h1, mem_image_of_mem c hv⟩
      rw [← hcinj hw.1 hv e, hw.2]
    · exact disjoint_left.1 (hc.disjoint l hlm hlj) (hβ'r l ▸ h1) (mem_image_of_mem c hv)
    · rcases hγr.subset (mem_range_self w) with h1 | ⟨v, hv, e⟩
      · refine .inl ⟨hβ'r j ▸ h1.1, fun h2 => h1.2 (hc.line.subset ⟨h1.1, h2⟩)⟩
      · exact .inr ⟨v, hv.1, hv.2, e.symm⟩
    · simp only [hα'r] at h1 ⊢
      exact hc.rays i v hv h1
  · exact hua' i v hv hv5 (e.trans (congrArg (a i) (mul_one _)))
  · rw [hβj, hb₀1] at e
    rw [hcinj (hannulus v hv hv5) h25.1 e] at hv5
    exact absurd hv5 (not_lt.2 h25.2.le)
  · simpa only [hβj] using hyb
  · simpa only [hβj] using hout
  · intro x hx w e
    rcases hNsub (hγN.subset (mem_range_self w)) with h1 | ⟨v, hv, h2⟩
    · obtain ⟨u, hu⟩ := (hβ'r j).ge h1
      exact (hL₂.off x hx j u).2 (e.trans hu.symm)
    · exact hball x hx v hv.1 (e.trans h2.symm)

end FurtherProofs.KuperbergFramed
