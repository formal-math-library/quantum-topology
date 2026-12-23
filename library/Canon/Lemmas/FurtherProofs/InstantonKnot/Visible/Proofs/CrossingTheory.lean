/-
Instanton homology of three-manifolds glued crosswise.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.CrossGluingExcision
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ReglueExcision
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.AddedCircle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.CrossingLaws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.CrossedCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.CurveClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.DualGenus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.LoopCurve

/-!
# Instanton homology of three-manifolds glued crosswise

By excision the weights of instanton homology obey the laws for manifolds that are glued crosswise.

## Main results

* `FurtherProofs.InstantonKnot.Laws.isCrossingTheory`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP InstantonFloer.Admissible

/-- A curve that crosses a surface once can be directed in either way. -/
private theorem hasDirection_one {S N : Type} [TopologicalSpace S] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {u : S × ℝ → N} {w : Set N}
    {θ : N → ℂ} {g : ℕ} (hd : IsDual θ u) (h : IsOddSurface w θ g) {r : S}
    (hw : u ⁻¹' w = {r} ×ˢ univ) : HasDirection w θ fun _ => 1 := by
  have h1 : ∀ y ∈ w, θ y = 1 → y = u (r, 0) := fun y hy h1 => by
    obtain ⟨p, rfl⟩ := (hd.eq_one_iff y).1 h1
    obtain rfl : p = r := (hw.subset hy).1
    rfl
  exact hasDirection_of_forall_eq h.contMDiff h.isTransverseCurve (fun c hc hcw x y hx hy =>
    hc.injective ((h1 _ (hcw ⟨x, rfl⟩) hx).trans (h1 _ (hcw ⟨y, rfl⟩) hy).symm))
    fun _ _ _ => one_ne_zero

variable {S N N' Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N] [TopologicalSpace N']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N'] [T2Space N']
  [CompactSpace N'] [ConnectedSpace N'] [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z]
  [ConnectedSpace Z] {o : Manifold.Orientation (𝓡 3) N} {o' : Manifold.Orientation (𝓡 3) N'}
  {oZ : Manifold.Orientation (𝓡 3) Z} {u : S × ℝ → N} {u' : S × ℝ → N'} {v v' : S × ℝ → Z}
  {Ψ : N ⊕ N' ≃ Z} {w : Set N} {w' : Set N'} {E : N → ℂ} {E' : N' → ℂ} {g : ℕ}

omit [T2Space S] [ConnectedSpace S] in
/-- Excision for closed curves that cross the surfaces once, along the same straight line. -/
theorem IsCrossGluing.exists_excision_isDual (X : IsCrossGluing o o' oZ u u' v v' Ψ)
    (hg : Surface.IsOfType S g 0 0) {n n' : ℕ} {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯}
    {c' : Fin n' → C^∞⟮𝓡 1, Circle; 𝓡 3, N'⟯} (hc : IsCircles w c) (hc' : IsCircles w' c') {r : S}
    (hw : u ⁻¹' w = {r} ×ˢ univ) (hw' : u' ⁻¹' w' = {r} ×ˢ univ) :
    ∃ (θ : N → ℂ) (ζ : Z → ℂ) (h₁ : IsOddSurface w θ g) (θ' : N' → ℂ) (h₂ : IsOddSurface w' θ' g)
      (h : IsOddSurface (Ψ '' (Sum.inl '' w ∪ Sum.inr '' w')) ζ g)
      (Y : Excision (h₁.marked o) (h₂.marked o') (h.marked oZ)), IsDual θ u ∧ IsDual ζ v ∧
        Y.genus = g ∧ Y.dualLeft = θ ∧ Y.dual = ζ := by
  obtain ⟨i₁, i₂, i₃⟩ := X.injective
  have i₄ := i₃.comp Sum.inl_injective
  obtain ⟨θ, d₁, c₁, k₁, -⟩ := exists_isDual
    (X.isLocalDiffeomorph_left.isLocalHomeomorph.isOpenEmbedding_of_injective i₁)
    X.isLocalDiffeomorph_left one_pos
  obtain ⟨θ', d₂, c₂, k₂, -⟩ := exists_isDual
    (X.isLocalDiffeomorph_right.isLocalHomeomorph.isOpenEmbedding_of_injective i₂)
    X.isLocalDiffeomorph_right one_pos
  obtain ⟨ζ, d, c, k, -⟩ := exists_isDual
    (X.isLocalDiffeomorph_fst.isLocalHomeomorph.isOpenEmbedding_of_injective i₄)
    X.isLocalDiffeomorph_fst one_pos
  have h₁ := d₁.isOddSurface hg i₁ X.isLocalDiffeomorph_left c₁ k₁ hc.isTransverseCurve_neg_one hw
  have h₂ := d₂.isOddSurface hg i₂ X.isLocalDiffeomorph_right c₂ k₂ hc'.isTransverseCurve_neg_one
    hw'
  have h := d.isOddSurface hg i₄ X.isLocalDiffeomorph_fst c k (X.isTransverseCurve
    (fun _ => .of_forall fun _ => rfl) hc.isTransverseCurve_neg_one hc'.isTransverseCurve_neg_one hw
    hw') (r := r) (by
      ext ⟨p, t⟩
      rcases le_or_gt t 0 with ht | ht
      · rw [← hw, mem_preimage, mem_preimage, show v (p, t) = Ψ (.inl (u (p, t))) from
          (X.isReglued.apply_of_nonpos (.inl p) t ht).symm, Ψ.injective.mem_set_image]
        simp
      · rw [← hw', mem_preimage, mem_preimage, show v (p, t) = Ψ (.inr (u' (p, t))) from
          (X.isReglued.apply_of_pos (.inr p) t ht).symm, Ψ.injective.mem_set_image]
        simp)
  exact ⟨θ, ζ, h₁, θ', h₂, h, {
    S := S
    genus := g
    left := u
    right := u'
    fst := v
    snd := v'
    glue := Ψ
    isCrossGluing := X
    dualLeft := θ
    dualRight := θ'
    dual := ζ
    isDual_left := d₁
    isDual_right := d₂
    isDual := d
    isOddSurface_left := h₁
    isOddSurface_right := h₂
    isOddSurface := h
    exists_preimage_eq_prod := ⟨{r}, hw, hw'⟩
    exists_hasDirection := ⟨_, _, hasDirection_one d₁ h₁ hw, hasDirection_one d₂ h₂ hw',
      fun _ => rfl⟩
    curve_eq := rfl }, d₁, d, rfl, rfl, rfl⟩

/-- **The crossing law for odd closed curves** in manifolds that are glued crosswise. -/
theorem Laws.exists_crossed_curve (L : Laws) (X : IsCrossGluing o o' oZ u u' v v' Ψ)
    (hE : IsConnectedFibre E) (hd : IsDual E u) (hw : IsOdd w E) (hE' : IsCircleMap E')
    (hd' : IsDual E' u') (hw' : IsOdd w' E') : ∃ κ : Set Z,
      (∀ {η : N' → ℂ} {z : ℂ}, IsCircleMap η → (∀ s, ∀ᶠ x in 𝓝 (s, (0 : ℝ)), η (u' x) = z) →
        IsOdd w' η → IsOdd κ (Sum.elim (fun _ => z) η ∘ Ψ.symm)) ∧
      ∀ {K : (Z → ℂ) → ℂ} {θ : Z → ℂ}, IsWeight Z oZ κ K → IsCircleMap θ → IsDual θ v →
        ∃ n : ℤ, K θ = n ∧ n ≤ complexity E ∧
          (n = complexity E → ∃ K', IsWeight N o w K' ∧ K' E = complexity E) := by
  obtain ⟨i₁, i₂, i₃⟩ := X.injective
  let r : S := Classical.arbitrary S
  obtain ⟨w₁, n, c, hc, hw₁, -, hs₁⟩ :=
    hw.exists_single_crossing o hE.toIsCircleMap hd X.isLocalDiffeomorph_left i₁ r
  obtain ⟨w₂, n', c', hc', hw₂, -, hs₂⟩ :=
    hw'.exists_single_crossing o' hE' hd' X.isLocalDiffeomorph_right i₂ r
  obtain ⟨δ, hδ, hδw⟩ := Metric.eventually_nhds_iff.1 (hw₁.and hw₂)
  obtain ⟨a, ha, had, ha0, ha1⟩ := exists_short
  have hb : ContDiff ℝ ∞ fun t => δ * a t := contDiff_const.mul ha
  have hbd (t : ℝ) : 0 < deriv (fun t => δ * a t) t := by
    rw [deriv_const_mul _ (ha.differentiable (by simp) t)]
    exact mul_pos hδ (had t)
  have hb0 : δ * a 0 = 0 := by rw [ha0, mul_zero]
  have hbt (t : ℝ) : dist (δ * a t) 0 < δ := by
    rw [dist_zero_right, norm_mul, Real.norm_of_nonneg hδ.le, Real.norm_eq_abs]
    nlinarith [ha1 t]
  have X' := X.stretch hb hbd hb0
  have hm := strictMono_of_deriv_pos hbd
  have h₁ : (fun p : S × ℝ => u (p.1, δ * a p.2)) ⁻¹' w₁ = {r} ×ˢ univ := by
    ext ⟨s, t⟩
    simpa using (hδw (hbt t)).1 s
  have h₂ : (fun p : S × ℝ => u' (p.1, δ * a p.2)) ⁻¹' w₂ = {r} ×ˢ univ := by
    ext ⟨s, t⟩
    simpa using (hδw (hbt t)).2 s
  have hu := X.isLocalDiffeomorph_left.isLocalHomeomorph.isOpenEmbedding_of_injective i₁
  obtain ⟨g, hg, -, hEg⟩ := hE.exists_genus_of_isDual o hu hd
  obtain ⟨θ₁, ζ, k₁, θ₂, k₂, k, Y, hθ, hζ, hYg, hYl, hYd⟩ :=
    X'.exists_excision_isDual hg hc hc' h₁ h₂
  refine ⟨_, fun {η z} hη hz h => X'.isOdd hc h₁ h₂ hη (fun s => ?_) ?_, fun {K ϑ} hK hϑ hϑd => ?_⟩
  · have h1 : Tendsto (fun p : S × ℝ => (p.1, δ * a p.2)) (𝓝 (s, 0)) (𝓝 (s, 0)) := by
      have h2 := (continuous_fst.prodMk (hb.continuous.comp continuous_snd)).tendsto (s, (0 : ℝ))
      simpa only [hb0, Function.comp_apply] using h2
    exact h1.eventually (hz s)
  · obtain ⟨ρ, -, hρ⟩ := exists_isOdd_iff hη
    obtain ⟨_, _, _, hb', -⟩ := id h
    exact (hρ hc').2 (hs₂ _ _ ((hρ hb').1 h))
  · have hv := X'.isLocalDiffeomorph_fst.isLocalHomeomorph.isOpenEmbedding_of_injective
      (X'.injective.2.2.comp Sum.inl_injective)
    obtain ⟨m, hm', hle, htop⟩ := L.exists_int_of_isWeight k hK
    refine ⟨m, ?_, hEg ▸ hle, fun h => ?_⟩
    · rw [← hm']
      exact (hK.isAdditive L).eq_of_sameClassOn k.toIsCircleMap hϑ
        (hζ.sameClassOn hv (hϑd.stretch hb.continuous hm hb0))
    obtain ⟨b, d, h3⟩ := htop (h.trans hEg)
    obtain ⟨b', d', h4⟩ := L.exists_topEigenspace_ne_bot Y (b := b) d hYg hYl hYd h3
    obtain ⟨α, hα⟩ := hw.exists_isOddSurface_of_isOfType hE.toIsCircleMap hE.mfderiv_ne_zero
      (hg.of_homeomorph (hd.nonempty_homeomorph hu).some)
    have h5 : SameClassOn univ E fun y => Complex.exp (-α * Complex.I) * E y :=
      .const_mul (by simpa using Complex.norm_exp_ofReal_mul_I (-α)) univ E
    obtain ⟨K', hK', h6⟩ := L.exists_isWeight_of_hasSign k₁ hα ((hθ.sameClassOn
      (X'.isLocalDiffeomorph_left.isLocalHomeomorph.isOpenEmbedding_of_injective X'.injective.1)
      (hd.stretch hb.continuous hm hb0)).trans h5) hs₁ (a := b') d' h4
    refine ⟨K', hK', ?_⟩
    rw [← (hK'.isAdditive L).eq_of_sameClassOn hE.toIsCircleMap hα.toIsCircleMap h5, h6, hEg]
    push_cast
    rfl

/-- **Instanton homology obeys the laws for manifolds that are glued crosswise.** -/
theorem Laws.isCrossingTheory (L : Laws) : IsCrossingTheory IsWeight fun _ _ _ => IsOdd where
  exists_odd hc := exists_forall_isOdd hc
  exists_curve X hE hd hw hE' hd' hw' := L.exists_crossed_curve X hE hd hw hE' hd' hw'

end FurtherProofs.InstantonKnot

end
