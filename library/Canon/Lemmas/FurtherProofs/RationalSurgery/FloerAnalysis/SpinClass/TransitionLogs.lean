/-
Logarithms off either family of circles of a function on the surface given off small discs.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LiftTransport
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.SurfaceTurn

/-!
# Logarithms off the two families

Let a Riemann surface be the common level of a lower and an upper flow.  A function without zeros
off small discs about the crossings of the circles and about a base point, which turns zero times
along the edges of bands about the lower circles and, multiplied by an exponential, about the
upper ones, is drawn to the crossings.  It then has logarithms off the lower and off the upper
circles, and turns round each crossing as round the disc there.

## Main results

* `FloerAnalysis.SpinClass.exists_logs_of_transition`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function PoleDegree HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

/-- A point in each of two axes of a straightening chart is its centre. -/
theorem eq_of_mem_axes {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : ℕ∞} {p q : S}
    {Ψ : OpenPartialHomeomorph S ℂ} (hΨ : IsStraightening n p Ψ) (hq : q ∈ Ψ.source)
    (him : (Ψ q).im = 0) (hre : (Ψ q).re = 0) : q = p :=
  Ψ.injOn hq hΨ.mem_source ((Complex.ext hre him : Ψ q = 0).trans hΨ.map_self.symm)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w w₂ : ∀ q : M, TangentSpace (𝓡 3) q}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : S → M}

/-- **Logarithms off either family.** -/
theorem exists_logs_of_transition (F : LowerFlow w g) (G : LowerFlow w₂ g)
    (hemb : Topology.IsEmbedding ι) (hrange : range ι = F.level) (hlev : G.level = F.level)
    {a b : Fin g → Circle → S} (ha : ∀ i, Continuous (a i)) (hb : ∀ i, Continuous (b i))
    (hFc : ∀ i, F.circle i = range (ι ∘ a i)) (hGc : ∀ i, G.circle i = range (ι ∘ b i))
    {z : S} (hza : ∀ i, z ∉ range (a i)) (hzb : ∀ i, z ∉ range (b i))
    {R ε : Fin g → ℝ} (hR : ∀ i, F.IsRadius i (R i)) (hε0 : ∀ i, 0 < ε i)
    (hε : ∀ i, ε i ≤ R i / 2) (hcr : ∀ i δ θ, |δ| ≤ ε i → F.cyl i (R i) (δ, θ) ∈ F.crossing)
    (hinj : ∀ i δ θ δ' θ', |δ| ≤ ε i → |δ'| ≤ ε i →
      F.annulus i (R i) (δ, θ) = F.annulus i (R i) (δ', θ') →
        cylPoint (R i) δ θ = cylPoint (R i) δ' θ')
    (hbd : Pairwise fun i j => Disjoint (F.band i (R i) (ε i)) (F.band j (R j) (ε j)))
    {R₂ ε₂ : Fin g → ℝ} (hR₂ : ∀ i, G.IsRadius i (R₂ i)) (hε₂0 : ∀ i, 0 < ε₂ i)
    (hε₂ : ∀ i, ε₂ i ≤ R₂ i / 2)
    (hcr₂ : ∀ i δ θ, |δ| ≤ ε₂ i → G.cyl i (R₂ i) (δ, θ) ∈ G.crossing)
    (hinj₂ : ∀ i δ θ δ' θ', |δ| ≤ ε₂ i → |δ'| ≤ ε₂ i →
      G.annulus i (R₂ i) (δ, θ) = G.annulus i (R₂ i) (δ', θ') →
        cylPoint (R₂ i) δ θ = cylPoint (R₂ i) δ' θ')
    (hbd₂ : Pairwise fun i j => Disjoint (G.band i (R₂ i) (ε₂ i)) (G.band j (R₂ j) (ε₂ j)))
    {O D : Set M} (hOD : O ⊆ D) (hD : IsClosed D)
    (hDb : ∀ i, Disjoint D (F.band i (R i) (ε i)))
    (hext : ∀ (q : M → ℂ) (W : Set M), IsOpen W → (∀ i, F.circle i ⊆ W) →
      ContinuousOn q (F.level \ O) → (∀ p ∈ F.level \ O, q p ≠ 0) →
      (∀ p ∈ (F.level \ O) ∩ W, q p = 1) →
      ∃ A : M → ℂ, ContinuousOn A F.below ∧ (∀ p ∈ F.below, A p ≠ 0) ∧
        ∀ p ∈ F.level \ O, A p = q p)
    {K : Type*} [Finite K] {p : K → S} (hrp : range p = (⋃ i, range (a i)) ∩ ⋃ i, range (b i))
    {ρ ρ₁ : K → ℝ} (hρ : ∀ k, 0 < ρ k)
    (hρρ : ∀ k, ρ k < ρ₁ k)
    (hρt : ∀ k, closedBall (chartAt ℂ (p k) (p k)) (ρ₁ k) ⊆ (chartAt ℂ (p k)).target)
    (hd : Pairwise fun k l =>
      Disjoint ((chartAt ℂ (p k)).symm '' closedBall (chartAt ℂ (p k) (p k)) (ρ₁ k))
        ((chartAt ℂ (p l)).symm '' closedBall (chartAt ℂ (p l) (p l)) (ρ₁ l)))
    (hDd : ∀ k, Disjoint D
      (ι '' ((chartAt ℂ (p k)).symm '' closedBall (chartAt ℂ (p k) (p k)) (ρ₁ k))))
    {P : Set M} (hP : P = F.level \
      (O ∪ ⋃ k, ι '' ((chartAt ℂ (p k)).symm '' ball (chartAt ℂ (p k) (p k)) (ρ k))))
    (hPb : ∀ i δ, |δ| = ε i → ∀ θ, F.annulus i (R i) (δ, θ) ∈ P)
    (hPb₂ : ∀ i δ, |δ| = ε₂ i → ∀ θ, G.annulus i (R₂ i) (δ, θ) ∈ P)
    {μ ℓ : M → ℂ} (hμ : ContinuousOn μ P) (hμ0 : ∀ q ∈ P, μ q ≠ 0) (hℓ : ContinuousOn ℓ F.level)
    (hw : ∀ i δ, |δ| = ε i → Winds (fun θ => μ (F.annulus i (R i) (δ, θ))) 0)
    (hw₂ : ∀ i δ, |δ| = ε₂ i → Winds (fun θ =>
      μ (G.annulus i (R₂ i) (δ, θ)) * Complex.exp (-ℓ (G.annulus i (R₂ i) (δ, θ)))) 0)
    {n : K → ℤ}
    (hn : ∀ k, Winds (fun θ =>
      μ (ι ((chartAt ℂ (p k)).symm (chartAt ℂ (p k) (p k) + ρ₁ k * rim θ)))) (n k)) :
    ∃ h lA lB : S → ℂ, ContinuousOn lA (⋃ i, range (a i))ᶜ ∧
      (∀ q ∉ ⋃ i, range (a i), Complex.exp (lA q) = h q) ∧
      ContinuousOn lB (⋃ i, range (b i))ᶜ ∧
      (∀ q ∉ ⋃ i, range (b i), Complex.exp (lB q) = h q) ∧
      ∀ k, ∀ Ψ : OpenPartialHomeomorph S ℂ, IsStraightening 1 (p k) Ψ →
        (∀ q ∈ Ψ.source, (q ∈ ⋃ i, range (a i)) ↔ (Ψ q).im = 0) →
        (∀ q ∈ Ψ.source, (q ∈ ⋃ i, range (b i)) ↔ (Ψ q).re = 0) →
        Winds (fun θ => h (Ψ.symm ((1 + Complex.I) / 2 * rim θ))) (n k) := by
  classical
  have := hemb.t2Space
  have : Nonempty S := ⟨z⟩
  set X : Set S := (⋃ i, range (a i)) ∩ ⋃ i, range (b i)
  have hleft : ∀ q, invFun ι (ι q) = q := leftInverse_invFun hemb.injective
  have hinv : ContinuousOn (invFun ι) F.level := hemb.isInducing.continuousOn_iff.2
    (continuousOn_id.congr fun q hq => invFun_eq (hrange.ge hq))
  have hlevel : ∀ q, ι q ∈ F.level := fun q => hrange.le (mem_range_self q)
  have hCa : ∀ i q, ι q ∈ F.circle i ↔ q ∈ range (a i) := fun i q => by
    rw [hFc i, range_comp, hemb.injective.mem_set_image]
  have hCb : ∀ i q, ι q ∈ G.circle i ↔ q ∈ range (b i) := fun i q => by
    rw [hGc i, range_comp, hemb.injective.mem_set_image]
  have hCF : ∀ i, IsCompact (F.circle i) := fun i =>
    hFc i ▸ isCompact_range (hemb.continuous.comp (ha i))
  have hCG : ∀ i, IsCompact (G.circle i) := fun i =>
    hGc i ▸ isCompact_range (hemb.continuous.comp (hb i))
  -- drawn to the crossings
  set B := fun k => (chartAt ℂ (p k)).symm '' ball (chartAt ℂ (p k) (p k)) (ρ k)
  have hsub : ∀ k, (chartAt ℂ (p k)).symm '' closedBall (chartAt ℂ (p k) (p k)) (ρ k) ⊆
      (chartAt ℂ (p k)).symm '' closedBall (chartAt ℂ (p k) (p k)) (ρ₁ k) := fun k =>
    image_mono (closedBall_subset_closedBall (hρρ k).le)
  have hιP : ∀ q ∈ (ι ⁻¹' O ∪ ⋃ k, B k)ᶜ, ι q ∈ P := fun q hq => by
    rw [hP]
    refine ⟨hlevel q, fun h => hq (h.imp id fun h => ?_)⟩
    obtain ⟨k, q', hq', e⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨k, hemb.injective e ▸ hq'⟩
  obtain ⟨h, hh, hh0, hheq⟩ := exists_punctured_extension (p := p) hρ
    (fun k => (closedBall_subset_closedBall (hρρ k).le).trans (hρt k))
    (fun k l hkl => (hd hkl).mono (hsub k) (hsub l)) (O := ι ⁻¹' O)
    (fun k => disjoint_left.2 fun q hq hq' =>
      disjoint_left.1 (hDd k) (hOD hq) (mem_image_of_mem _ (hsub k hq')))
    (μ := μ ∘ ι) (hμ.comp hemb.continuous.continuousOn hιP) fun q hq => hμ0 _ (hιP q hq)
  set hM : M → ℂ := h ∘ invFun ι
  have hmem : ∀ q ∈ F.level, q ∉ O → q ∉ ι '' X → invFun ι q ∈ (ι ⁻¹' O ∪ range p)ᶜ :=
    fun q hq hqO hqX h' => by
      have e : ι (invFun ι q) = q := invFun_eq (hrange.ge hq)
      rcases h' with h' | h'
      · exact hqO (e ▸ h')
      · exact hqX ⟨_, hrp ▸ h', e⟩
  have hμh : ∀ q ∈ P, hM q = μ q := fun q hq => by
    rw [hP] at hq
    obtain ⟨q', rfl⟩ := hrange.ge hq.1
    show h (invFun ι (ι q')) = _
    rw [hleft]
    refine hheq fun h' => hq.2 (h'.imp id fun h' => ?_)
    obtain ⟨k, hk⟩ := mem_iUnion.1 h'
    exact mem_iUnion.2 ⟨k, mem_image_of_mem _ hk⟩
  have hXcirc : ι '' X ⊆ (⋃ i, F.circle i) ∧ ι '' X ⊆ ⋃ i, G.circle i := by
    constructor <;> rintro _ ⟨q, ⟨hqa, hqb⟩, rfl⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hqa
      exact mem_iUnion.2 ⟨i, (hCa i q).2 hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hqb
      exact mem_iUnion.2 ⟨i, (hCb i q).2 hi⟩
  obtain ⟨l, hl, hle⟩ := F.exists_log_beside hCF
    (fun i => hFc i ▸ range_nonempty _) hR hε0 hε hcr hinj hbd (hlevel z)
    (fun i => mt (hCa i z).1 (hza i)) hOD hD hDb hext (h := hM)
    (hh.comp (hinv.mono fun q hq => hq.1) fun q hq =>
      hmem q hq.1 (fun h' => hq.2 (Or.inl h')) fun h' => hq.2 (Or.inr (hXcirc.1 h')))
    (fun q hq => hh0 _ (hmem q hq.1 (fun h' => hq.2 (Or.inl h')) fun h' =>
      hq.2 (Or.inr (hXcirc.1 h'))))
    fun i δ hδ => (congrArg (Winds · 0) (funext fun θ => (hμh _ (hPb i δ hδ θ)).symm)).mp
      (hw i δ hδ)
  -- filled in about the base point
  let f : M → ℂ := fun q => if q ∈ ⋃ i, F.circle i then hM q else Complex.exp (l q)
  have hfeq : ∀ q ∈ F.level, q ∉ O → f q = hM q := fun q hq hqO => by
    simp only [f]
    split_ifs with hc
    · rfl
    · exact hle q ⟨hq, fun h' => h'.elim hqO hc⟩
  have hclC : IsClosed (⋃ i, F.circle i) := isClosed_iUnion_of_finite fun i => (hCF i).isClosed
  have hcircD : ∀ q ∈ ⋃ i, F.circle i, q ∉ D := fun q hq hqD => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    obtain ⟨θ, rfl⟩ := (LowerFlow.mem_circle_iff (hR i) (hCF i) (hFc i ▸ range_nonempty _)).1 hi
    exact disjoint_left.1 (hDb i) hqD
      ⟨(0, θ), ⟨⟨by linarith [hε0 i], (hε0 i).le⟩, mem_univ _⟩, rfl⟩
  have hfc : ContinuousOn f (F.level \ ι '' X) := fun q hq => by
    by_cases hc : q ∈ ⋃ i, F.circle i
    · have hn : Dᶜ ∈ 𝓝[F.level \ ι '' X] q :=
        mem_nhdsWithin_of_mem_nhds (hD.isOpen_compl.mem_nhds (hcircD q hc))
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ (f := hM) ?_
        (hfeq q hq.1 fun h' => hcircD q hc (hOD h'))
      · refine ((hh.comp (s := (F.level \ ι '' X) ∩ Dᶜ) (hinv.mono fun r hr => hr.1.1) fun r hr =>
          hmem r hr.1.1 (fun h' => hr.2 (hOD h')) hr.1.2) q
            ⟨hq, hcircD q hc⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hn)
      · filter_upwards [hn, self_mem_nhdsWithin] with r hr hr'
        exact hfeq r hr'.1 fun h' => hr (hOD h')
    · have hn : (⋃ i, F.circle i)ᶜ ∈ 𝓝[F.level \ ι '' X] q :=
        mem_nhdsWithin_of_mem_nhds (hclC.isOpen_compl.mem_nhds hc)
      refine ContinuousWithinAt.congr_of_eventuallyEq
        (((Complex.continuous_exp.comp_continuousOn hl) q ⟨hq.1, hc⟩).mono_of_mem_nhdsWithin
          (inter_mem (mem_of_superset self_mem_nhdsWithin fun r hr => hr.1) hn))
        (eventually_of_mem hn fun r hr => if_neg hr) (if_neg hc)
  have hf0 : ∀ q ∈ F.level \ ι '' X, f q ≠ 0 := fun q hq => by
    simp only [f]
    split_ifs with hc
    · exact hh0 _ (hmem q hq.1 (fun h' => hcircD q hc (hOD h')) hq.2)
    · exact Complex.exp_ne_zero _
  have hμf : ∀ q ∈ P, f q = μ q := fun q hq =>
    (hfeq q (hP ▸ hq).1 fun h' => (hP ▸ hq).2 (Or.inl h')).trans (hμh q hq)
  -- the other side
  have hzG : ι z ∈ G.level := hlev.ge (hlevel z)
  have hzGc : ∀ i, ι z ∉ G.circle i := fun i => mt (hCb i z).1 (hzb i)
  obtain ⟨κ, hκ, -⟩ := G.exists_sourceFrame hzG
    ((G.tendsto_atBot_of_level hzG).resolve_right fun ⟨i, hi⟩ => hzGc i hi)
  have hsub₂ : G.level \ (∅ ∪ ⋃ i, G.circle i) ⊆ F.level \ ι '' X := fun q hq =>
    ⟨hlev.le hq.1, fun h' => hq.2 (Or.inr (hXcirc.2 h'))⟩
  obtain ⟨l₂, hl₂, hle₂⟩ := G.exists_log_beside hCG (fun i => hGc i ▸ range_nonempty _) hR₂ hε₂0
    hε₂ hcr₂ hinj₂ hbd₂ hzG hzGc (O := ∅) (D := ∅) subset_rfl isClosed_empty
    (fun i => empty_disjoint _) (fun q W hW hWc hq hq0 hq1 => by
      rw [sdiff_empty] at hq hq0 hq1 ⊢
      exact LowerFlow.exists_extension hκ hq hq0 hW hWc hq1)
    (h := fun q => f q * Complex.exp (-ℓ q))
    ((hfc.mono hsub₂).mul (Complex.continuous_exp.comp_continuousOn
      (hℓ.mono fun q hq => hlev.le hq.1).neg))
    (fun q hq => mul_ne_zero (hf0 q (hsub₂ hq)) (Complex.exp_ne_zero _))
    fun i δ hδ => (congrArg (Winds · 0) (funext fun θ => by
      rw [hμf _ (hPb₂ i δ hδ θ)])).mp (hw₂ i δ hδ)
  refine ⟨f ∘ ι, l ∘ ι, fun q => l₂ (ι q) + ℓ (ι q),
    hl.comp hemb.continuous.continuousOn fun q hq => ⟨hlevel q, fun h' => ?_⟩, fun q hq => ?_,
    ?_, fun q hq => ?_, fun k Ψ hΨ hΨa hΨb => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    exact hq (mem_iUnion.2 ⟨i, (hCa i q).1 hi⟩)
  · refine (if_neg fun h' => ?_).symm
    obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    exact hq (mem_iUnion.2 ⟨i, (hCa i q).1 hi⟩)
  · refine (hl₂.comp hemb.continuous.continuousOn fun q hq =>
      ⟨hlev.ge (hlevel q), fun h' => ?_⟩).add
      (hℓ.comp hemb.continuous.continuousOn fun q _ => hlevel q)
    obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    exact hq (mem_iUnion.2 ⟨i, (hCb i q).1 hi⟩)
  · rw [Complex.exp_add, hle₂ (ι q) ⟨hlev.ge (hlevel q), fun h' => h'.elim id fun h' => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h'
      exact hq (mem_iUnion.2 ⟨i, (hCb i q).1 hi⟩)⟩]
    show f (ι q) * _ * _ = f (ι q)
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  · set D₁ := (chartAt ℂ (p k)).symm '' closedBall (chartAt ℂ (p k) (p k)) (ρ₁ k)
    have honly : ∀ q ∈ (D₁ ∪ Ψ.source) \ {p k}, ι q ∈ F.level \ ι '' X := fun q hq =>
      ⟨hlevel q, fun h' => hq.2 (by
        have hqX : q ∈ X := (hemb.injective.mem_set_image).1 h'
        rcases hq.1 with hqD | hqΨ
        · by_contra hne
          obtain ⟨k', rfl⟩ : q ∈ range p := hrp ▸ hqX
          have hk : k ≠ k' := fun e => hne (e ▸ rfl)
          refine disjoint_left.1 (hd hk) hqD
            ⟨chartAt ℂ (p k') (p k'), mem_closedBall_self ((hρ k').trans (hρρ k')).le, ?_⟩
          exact (chartAt ℂ (p k')).left_inv (mem_chart_source ℂ _)
        · exact eq_of_mem_axes hΨ hqΨ ((hΨa q hqΨ).1 hqX.1) ((hΨb q hqΨ).1 hqX.2))⟩
    have hρ₁ := (hρ k).trans (hρρ k)
    refine winds_straightening one_ne_zero hΨ hρ₁ (hρt k)
      (hfc.comp hemb.continuous.continuousOn honly) (fun q hq => hf0 _ (honly q hq)) ?_
    refine (congrArg (Winds · (n k)) (funext fun θ => (hμf _ ?_).symm)).mp (hn k)
    set u := chartAt ℂ (p k) (p k) + (ρ₁ k : ℂ) * rim θ
    have hu : dist u (chartAt ℂ (p k) (p k)) = ρ₁ k := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul_rim hρ₁.le]
    have hu' : u ∈ closedBall (chartAt ℂ (p k) (p k)) (ρ₁ k) := hu.le
    rw [hP]
    refine ⟨hlevel _, fun h' => h'.elim
      (fun h' => disjoint_left.1 (hDd k) (hOD h') (mem_image_of_mem _ (mem_image_of_mem _ hu')))
      fun h' => ?_⟩
    obtain ⟨k', hk'⟩ := mem_iUnion.1 h'
    rw [hemb.injective.mem_set_image] at hk'
    obtain ⟨u', hu'', e⟩ := hk'
    by_cases ek : k = k'
    · subst ek
      have e' := congrArg (chartAt ℂ (p k)) e
      rw [(chartAt ℂ (p k)).right_inv (hρt k (closedBall_subset_closedBall (hρρ k).le
        (ball_subset_closedBall hu''))), (chartAt ℂ (p k)).right_inv (hρt k hu')] at e'
      rw [e', mem_ball, hu] at hu''
      exact (hρρ k).not_gt hu''
    · exact disjoint_left.1 (hd ek) (mem_image_of_mem _ hu')
        (hsub k' ⟨u', ball_subset_closedBall hu'', e⟩)

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
