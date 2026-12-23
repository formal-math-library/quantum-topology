/-
A functional carried by one sheet that kills the motions of this sheet kills all maps near a point.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.CarriedSheet

/-!
# Functionals carried by two sheets

A functional carried by a sheet kills the motions of the other points.  If it kills the motions of
the sheet too, then it kills all maps near the point.  This is the case if another sheet carries it.

## Main results

* `FurtherProofs.FloerNaturality.IsSheetReading.killsBlock_id`: the sum of the two blocks.
* `FurtherProofs.FloerNaturality.IsSheetReading.killsBlock_of_isCarried`: two sheets.
-/

open MeasureTheory Set Filter Topology SymmetricProductSpace HeegaardFloer Metric
open FloerAnalysis FloerAnalysis.GLUB FloerAnalysis.TR
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The frame of the motions of one sheet. -/
def lineFrame {d : ℕ} {E₁ X : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (Ψ : (ℝ × ℝ) × X → Fin d → ℂ) (θ : E₁ × ℂ → X) (w : ℝ × ℝ → E₁ × ℂ) (q : ℝ × ℝ) :
    ℂ →L[ℝ] (Fin d → ℂ) :=
  (readingFrame Ψ θ w q).comp (ContinuousLinearMap.inr ℝ E₁ ℂ)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {m : ℕ}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Two points are added in any order. -/
theorem appendPoint_appendPoint {k : ℕ} (y : SymmetricProductSpace S k) (a b : S) :
    appendPoint (appendPoint (y, a), b) = appendPoint (appendPoint (y, b), a) := by
  refine SymmetricProductSpace.ext ?_
  rw [points_appendPoint, points_appendPoint, points_appendPoint, points_appendPoint]
  exact Multiset.cons_swap _ _ _

/-- The motions of one point fix the others. -/
theorem fixesPoint_appendDeriv {x : SymmetricProductSpace S m} {b e : S} (he : e ∈ points x)
    (τ : ℂ) :
    FixesPoint e (appendPoint (x, b)) (appendDeriv (x, b) (0, τ)) := by
  obtain _ | k := m
  · obtain ⟨q, rfl⟩ := mk_surjective x
    obtain ⟨i, -⟩ := mem_points_mk.1 he
    exact i.elim0
  obtain ⟨y, rfl⟩ := exists_appendPoint_eq he
  refine ⟨appendPoint (y, b), appendPoint_appendPoint y b e,
    appendDeriv (y, b) (0, τ), ?_⟩
  have hd : ∀ {n : ℕ} (z : SymmetricProductSpace S n × S),
      HasMFDerivAt ((𝓘(ℝ, Fin n → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (n + 1) → ℂ) appendPoint z
        (appendDeriv z) := fun z =>
    ((contMDiffAt_appendPoint_real z).mdifferentiableAt (by simp)).hasMFDerivAt
  have hc : ∀ {n : ℕ} (z : SymmetricProductSpace S n), HasMFDerivAt 𝓘(ℝ, ℂ)
      ((𝓘(ℝ, Fin n → ℂ)).prod 𝓘(ℝ, ℂ)) (fun b' : S => (z, b')) b
      ((0 : ℂ →L[ℝ] (Fin n → ℂ)).prod (ContinuousLinearMap.id ℝ ℂ)) := fun z =>
    (hasMFDerivAt_const z b).prodMk (hasMFDerivAt_id b)
  have h1 := (hd (appendPoint (y, e), b)).comp b (hc _)
  have h2 := (hd (appendPoint (y, b), e)).comp b
    (((hd (y, b)).comp b (hc y)).prodMk (hasMFDerivAt_const e b))
  have h3 : appendPoint ∘ (fun b' : S => (appendPoint (y, e), b')) =
      appendPoint ∘ fun b' => ((appendPoint ∘ fun b' : S => (y, b')) b', e) :=
    funext fun b' => appendPoint_appendPoint y e b'
  rw [h3] at h1
  exact ContinuousLinearMap.ext_iff.1 (hasMFDerivAt_unique h2 h1) τ

variable {J : EndomorphismPath 𝓘(ℝ, Fin (m + 1) → ℂ) (SymmetricProductSpace S (m + 1))}
  {φ : OpenPartialHomeomorph (SymmetricProductSpace S m) (Fin m → ℂ)}
  {ψ : OpenPartialHomeomorph S ℂ}
  {K : ℝ × (Fin m → ℂ) × ℂ → (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)} {p : ℝ≥0∞}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (m + 1))}
  {v : ℝ × ℝ → SymmetricProductSpace S m} {b : ℝ × ℝ → S} {O : Set (ℝ × ℝ)} [Fact (1 ≤ p)]
  {Tα Tβ : Set (SymmetricProductSpace S (m + 1))} {x y : SymmetricProductSpace S (m + 1)}
  {Φ : (ℝ × ℝ) × (Fin (m + 1) → ℂ) → SymmetricProductSpace S (m + 1)}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S (m + 1) → Fin (m + 1) → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin (m + 1) → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S (m + 1))} {ρ R : ℝ} {ξ : StripSections (m + 1) p}
  {l : Lp (Fin (m + 1) → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}

/-- The frame of the motions of a sheet moves it along the coordinate of the point. -/
theorem IsSheetReading.fibreDeriv_lineFrame (h : IsSheetReading J (stripForm u) φ ψ K v b O)
    (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hsec : IsSectionOf Φ ρ ξ u) {q : ℝ × ℝ} (hq : q ∈ O)
    (τ : ℂ) : fibreDeriv Φ (q, CR.rep ξ q)
        (lineFrame Ψ (tupleOf φ ψ) (fun q => (φ (v q), ψ (b q))) q τ) =
      appendDeriv (v q, b q) (0, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm (ψ (b q)) τ : ℂ)) := by
  obtain ⟨h1, h2, -⟩ := h.mem q hq
  have h3 := (h.isReading.fibreDeriv_readingFrame hΦ hsec hq (0, τ)).trans
    (h.isBlockChart.flatDeriv_tupleOf ⟨φ.map_source h1, ψ.map_source h2⟩ 0 τ)
  rw [φ.left_inv h1, ψ.left_inv h2] at h3
  exact h3.trans (congrArg (appendDeriv (v q, b q)) (Prod.ext (map_zero _) rfl))

/-- **The sum of the two blocks.**  A functional that is carried by a sheet and kills its motions
kills all maps near the point. -/
theorem IsSheetReading.killsBlock_id (h : IsSheetReading J (stripForm u) φ ψ K v b O)
    (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hsec : IsSectionOf Φ ρ ξ u) {q : ℝ × ℝ} (hq : q ∈ O)
    (h₁ : KillsBlock l (blockFrame Ψ (tupleOf φ ψ) fun q => (φ (v q), ψ (b q))) q)
    (h₂ : KillsBlock l (lineFrame Ψ (tupleOf φ ψ) fun q => (φ (v q), ψ (b q))) q) :
    KillsBlock l (fun _ => ContinuousLinearMap.id ℝ (Fin (m + 1) → ℂ)) q := by
  obtain ⟨N₁, hN₁, hl₁⟩ := h₁
  obtain ⟨N₂, hN₂, hl₂⟩ := h₂
  have hO := h.isReading.isOpen
  set F := readingFrame Ψ (tupleOf φ ψ) fun q => (φ (v q), ψ (b q)) with hFdef
  have hF : ContinuousOn F O := (h.isReading.contDiffOn_readingFrame hΦ hsec).continuousOn
  refine ⟨N₁ ∩ N₂ ∩ O, inter_mem (inter_mem hN₁ hN₂) (hO.mem_nhds hq), fun f hf hc hs hm => ?_⟩
  have hfO : tsupport f ⊆ O := fun q' hq' => (hs hq').2
  have hinv : ContinuousOn (fun q => (F q).inverse) O := fun q' hq' =>
    (ContinuousAt.comp (g := ContinuousLinearMap.inverse)
      ((h.isInvertible hΦ hsec hq').contDiffAt_map_inverse (n := (0 : WithTop ℕ∞))).continuousAt
      (hF.continuousAt (hO.mem_nhds hq'))).continuousWithinAt
  obtain ⟨hg, hgs⟩ := continuous_apply_of_tsupport hO hinv hf hfO
  set g : ℝ × ℝ → (Fin m → ℂ) × ℂ := fun q => (F q).inverse (f q) with hgdef
  have hgc : HasCompactSupport g := hc.of_isClosed_subset (isClosed_tsupport _) hgs
  have hs₁ : tsupport (fun q => (g q).1) ⊆ tsupport f := (tsupport_comp_subset rfl g).trans hgs
  have hs₂ : tsupport (fun q => (g q).2) ⊆ tsupport f := (tsupport_comp_subset rfl g).trans hgs
  have hm₁ : ∀ (E₁ : Type) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] (L : E₁ →L[ℝ] (Fin m → ℂ) × ℂ)
      (a : ℝ × ℝ → E₁), Continuous a → HasCompactSupport a → tsupport a ⊆ O →
      MemLp (fun q => (F q).comp L (a q)) p (volume.restrict strip) :=
      fun E₁ _ _ L a ha hac hao => by
    obtain ⟨h1, h2⟩ := continuous_apply_of_tsupport hO (hF.clm_comp (continuousOn_const (c := L)))
      ha hao
    exact (h1.memLp_of_hasCompactSupport
      (hac.of_isClosed_subset (isClosed_tsupport _) h2)).restrict _
  have hmA := hm₁ _ (ContinuousLinearMap.inl ℝ (Fin m → ℂ) ℂ) _ hg.fst
    (hgc.comp_left rfl) (hs₁.trans hfO)
  have hmB := hm₁ _ (ContinuousLinearMap.inr ℝ (Fin m → ℂ) ℂ) _ hg.snd
    (hgc.comp_left rfl) (hs₂.trans hfO)
  have hsum : (fun q => ContinuousLinearMap.id ℝ (Fin (m + 1) → ℂ) (f q)) =
      (fun q => (F q).comp (ContinuousLinearMap.inl ℝ (Fin m → ℂ) ℂ) (g q).1) +
        fun q => (F q).comp (ContinuousLinearMap.inr ℝ (Fin m → ℂ) ℂ) (g q).2 := by
    funext q'
    have h1 : F q' (g q') = f q' := by
      by_cases hq' : q' ∈ tsupport f
      · exact (h.isInvertible hΦ hsec (hfO hq')).self_apply_inverse (f q')
      · rw [hgdef]
        simp only [image_eq_zero_of_notMem_tsupport hq', map_zero]
    simp only [Pi.add_apply, ContinuousLinearMap.comp_apply, ← map_add]
    simp [h1]
  rw [MemLp.toLp_congr hm (hmA.add hmB) (.of_forall fun q => congrFun hsum q),
    MemLp.toLp_add hmA hmB, map_add]
  exact (congrArg₂ (· + ·)
    (hl₁ _ hg.fst (hgc.comp_left rfl) (hs₁.trans fun q' hq' => (hs hq').1.1) hmA)
    (hl₂ _ hg.snd (hgc.comp_left rfl) (hs₂.trans fun q' hq' => (hs hq').1.2) hmB)).trans
      (add_zero 0)

/-- **A functional carried by two sheets** kills all maps near the point. -/
theorem IsSheetReading.killsBlock_of_isCarried (h : IsSheetReading J (stripForm u) φ ψ K v b O)
    (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hsec : IsSectionOf Φ ρ ξ u) {q : ℝ × ℝ} (hq : q ∈ O)
    (h₁ : IsCarried Φ (CR.rep ξ) (stripForm u) l q (b q)) {e : S} (he : e ∈ points (v q))
    (h₂ : IsCarried Φ (CR.rep ξ) (stripForm u) l q e) :
    KillsBlock l (fun _ => ContinuousLinearMap.id ℝ (Fin (m + 1) → ℂ)) q := by
  have hO := h.isReading.isOpen
  have hne : b q ≠ e := fun h0 =>
    h.isBlockChart.notMem _ (h.mem q hq).1 _ (h.mem q hq).2.1 (h0 ▸ he)
  obtain ⟨U, M, hU, hM, hbU, heM, hUM⟩ := t2_separation hne
  obtain ⟨N, hN, hl⟩ := h₂ M (hM.mem_nhds heM)
  have hbn : b ⁻¹' U ∈ 𝓝 q :=
    (h.continuousOn.2.continuousAt (hO.mem_nhds hq)).preimage_mem_nhds (hU.mem_nhds hbU)
  refine h.killsBlock_id hΦ hsec hq ((h.isCarried_iff hΦ hsec hq).1 h₁)
    ⟨N ∩ O ∩ b ⁻¹' U, inter_mem (inter_mem hN (hO.mem_nhds hq)) hbn, fun f hf hc hs hm => ?_⟩
  obtain ⟨h1, h2⟩ := continuous_apply_of_tsupport hO
    ((h.isReading.contDiffOn_readingFrame hΦ hsec).continuousOn.clm_comp
      (continuousOn_const (c := ContinuousLinearMap.inr ℝ (Fin m → ℂ) ℂ))) hf
      fun q' hq' => (hs hq').1.2
  refine hl _ h1 (hc.of_isClosed_subset (isClosed_tsupport _) h2)
    (h2.trans fun q' hq' => (hs hq').1.1) (fun q' hq' e' he' hp' => ?_) hm
  by_cases hqf : q' ∈ tsupport f
  · have hqO := (hs hqf).1.2
    obtain ⟨h3, h4, h5⟩ := h.mem q' hqO
    rw [← h5, points_appendPoint, Multiset.mem_cons] at hp'
    have h6 := hp'.resolve_left fun h0 => disjoint_left.1 hUM (hs hqf).2
      ((show e' = b q' from h0) ▸ he')
    have h7 := fixesPoint_appendDeriv (b := b q') h6
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm (ψ (b q')) (f q') : ℂ)
    rw [h5, ← h.fibreDeriv_lineFrame hΦ hsec hqO] at h7
    exact h7
  · have h3 : f q' = 0 := image_eq_zero_of_notMem_tsupport hqf
    simp only [h3, map_zero]
    exact fixesPoint_zero hp'

end FurtherProofs.FloerNaturality

end
