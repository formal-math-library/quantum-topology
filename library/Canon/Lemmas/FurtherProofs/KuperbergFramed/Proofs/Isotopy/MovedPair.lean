/-
The scalar of two families of circles of which the second moves in stable blocks.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BasePoint.Circles
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Isotopy.PlaneCurve
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.PairValue
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Shrink

/-!
# Moving one family in stable blocks

Let the second of two families of circles on the surface of a stage move near one position, off the
marked point and with points that stay. If the common points with the first family stay in stable
blocks, the pair keeps its scalar: the circles may be read from the points that stay, and the ball
around the singular point may be made smaller.

## Main results

* `HasPairValue.of_stableBlocks`: the scalar stays.
-/

open Set Function Module Filter Topology CategoryTheory MonoidalCategory Canon FloerAnalysis.MOV
open scoped Manifold ContDiff Real

universe v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : Kuperberg.TypedIntegrals H L}
  {X : Canon.ClosedOrientedManifold 3}
  {F : (p : X.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {A : Stage X}
  {z : End (𝟙_ C)} {H₁ H₂ : Set X.carrier} {T : Type*} [TopologicalSpace T] [T2Space T]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) T] [IsManifold (𝓡 2) ∞ T] {n : ℕ} {K : Type} [Finite K]
  {f : Fin n → ℝ × ℝ → T}
  {b : ℝ → Fin n → SimpleClosedCurve (𝓡 2) T} {U : Set ℝ} {c u : Fin n → ℝ} {t t' ε : ℝ}
  {O O' : Set A.diagram.Surface}

/-- **The scalar stays when the second family moves in stable blocks.** The circles of `b` are read
over the real plane by the diffeomorphism `d`, and the first family are the cores of the bands `f`.
All circles are off the neighbourhood `O` of the marked point, and the diffeotopy `Φ`, which carries
the circles of the member `t` to those of the member `t'`, rests on `O'`, which contains `O` and the
starting points. -/
theorem HasPairValue.of_stableBlocks (d : A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ T)
    (hf : ∀ j, IsAnnularBand (𝓡 2) (f j))
    (hz : HasPairValue P F A H₁ H₂ (fun j => d ⁻¹' ((hf j).parallel 0).range)
      (fun i => d ⁻¹' (b t i).range) z) (hside : IsSide A.side)
    (oT : ManifoldOrientation (𝓡 2) T) (S : StableBlocks f b U c u K)
    (hfd : Pairwise fun j j' => Disjoint (range (f j)) (range (f j')))
    (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun z : ℝ × ℝ => b z.1 i z.2) (hU : Convex ℝ U)
    (hUo : IsOpen U) (hd : ∀ q ∈ U, Pairwise fun i j => Disjoint (b q i).range (b q j).range)
    (ht : t ∈ U) (ht' : t' ∈ U) (hfu : ∀ i j, b t i (u i) ∉ range (f j)) (hO : IsOpen O)
    (hOw : range A.diagram.w ⊆ O) (hOf : ∀ j x, d.symm (f j x) ∉ O)
    (hOb : ∀ q ∈ U, ∀ i s, d.symm (b q i s) ∉ O) (hε : 0 < ε)
    (hfix : ∀ q ∈ U, ∀ i τ, |τ| < ε → b q i (u i + τ) = b t i (u i + τ))
    (htr : ∀ i j, ((hf j).parallel 0).IsTransverse (b t i))
    (htr' : ∀ i j, ((hf j).parallel 0).IsTransverse (b t' i))
    {Φ : ℝ → A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × A.diagram.Surface => Φ p.1 p.2)
    (hΦ' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × A.diagram.Surface => (Φ p.1).symm p.2)
    (hΦ0 : ∀ x, Φ 0 x = x) (hO' : IsOpen O') (hOO : O ⊆ O') (hOu : ∀ i, d.symm (b t i (u i)) ∈ O')
    (hΦfix : ∀ s, ∀ x ∈ O', Φ s x = x)
    (hΦ1 : ∀ i s, Φ 1 (d.symm (b t i s)) = d.symm (b t' i s)) :
    HasPairValue P F A H₁ H₂ (fun j => d ⁻¹' ((hf j).parallel 0).range)
      (fun i => d ⁻¹' (b t' i).range) z := by
  obtain ⟨hH, F', h, α, β, χ, hF', hneg, hpos, hα, hβ, hw, hL⟩ := hz
  obtain ⟨Ψ, hΨ, hΨ0, hΨs, hΨA, W, hW, hOW, hWfix⟩ :=
    exists_sideDiffeotopy hside hΦ hΦ' hΦ0 hO' hΦfix
  have hinj : Injective A.map := A.placed.isEmbedding.injective
  set ι : T → X.carrier := fun x => A.map (d.symm x)
  have hι : ContMDiff (𝓡 2) (𝓡 3) ∞ ι := A.placed.contMDiff.comp d.symm.contMDiff
  have hιj : Injective ι := hinj.comp d.symm.injective
  have hιi : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3) ι x) := fun x => by
    rw [show ι = A.map ∘ d.symm from rfl, mfderiv_comp x
      (A.placed.contMDiff.mdifferentiableAt (by simp))
      (d.symm.contMDiff.mdifferentiableAt (by simp))]
    exact (A.placed.injective_mfderiv _).comp
      (d.symm.mfderivToContinuousLinearEquiv (by simp) x).injective
  have h0 : ∀ x, h (ι x) = 0 := fun x =>
    le_antisymm (hneg.le (hH.map_mem _).1) (hpos.le (hH.map_mem _).2)
  have himage : ∀ B : Set T, A.map '' (d ⁻¹' B) = ι '' B := fun B => by
    rw [show ι = A.map ∘ d.symm from rfl, image_comp,
      image_eq_preimage_of_inverse d.apply_symm_apply d.symm_apply_apply]
  -- the ball around the singular point, in the part that rests and off the circles
  obtain ⟨x₀, hx₀, hχ₀⟩ : ∃ x₀ ∈ range A.diagram.w, A.map x₀ = χ 0 := by
    have h1 : χ 0 ∈ A.map '' range A.diagram.w := hw ▸ mem_singleton _
    exact h1
  have : CompactSpace A.diagram.Surface :=
    (⟨A.placed.isEmbedding, A.placed.range_eq ▸ isClosed_frontier⟩ :
      IsClosedEmbedding A.map).compactSpace
  have hV : IsOpen (W ∩ (A.map '' Oᶜ)ᶜ) := hW.inter (hO.isClosed_compl.isCompact.image
    A.placed.isEmbedding.continuous).isClosed.isOpen_compl
  have hχV : χ 0 ∈ W ∩ (A.map '' Oᶜ)ᶜ := by
    rw [← hχ₀]
    exact ⟨hOW ⟨x₀, hOO (hOw hx₀), rfl⟩, fun ⟨y, hy, hyx⟩ => hy (hinj hyx ▸ hOw hx₀)⟩
  obtain ⟨r, hr, hr1, hrV⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ≤ 1 → χ (r • v) ∈ W ∩ (A.map '' Oᶜ)ᶜ := by
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1
      (hL.1.chart.1.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds hχV))
    refine ⟨min 1 (δ / 2), by positivity, min_le_left _ _, fun v hv => hsub ?_⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc min 1 (δ / 2) * ‖v‖ ≤ δ / 2 * 1 :=
          mul_le_mul (min_le_right _ _) hv (norm_nonneg _) (by positivity)
      _ < δ := by linarith
  obtain ⟨F₁, hF₁, hL₁⟩ := hL.exists_shrink hr hr1
  -- the circles read from the starting points
  obtain ⟨F₂, hF₂, hL₂⟩ := hL₁.exists_of_range_range_eq
    (α' := fun j => surfaceCircle ι ((hf j).parallel 0) (c j))
    (β' := fun i => surfaceCircle ι (b t i) (u i))
    (fun j => isBasedCircle_surfaceCircle hι hιj hιi)
    (fun i => isBasedCircle_surfaceCircle hι hιj hιi)
    (by simp only [range_surfaceCircle, hα, himage])
    (by simp only [range_surfaceCircle, hβ, himage])
    (fun j i w hjw => by
      obtain ⟨τ, rfl⟩ := Circle.exp_surjective w
      rw [← Circle.exp_zero, surfaceCircle_exp, surfaceCircle_exp, zero_div, add_zero] at hjw
      exact S.ne_cut hf ht i j _ (hιj hjw).symm) fun i j w hiw => by
      obtain ⟨τ, rfl⟩ := Circle.exp_surjective w
      rw [← Circle.exp_zero, surfaceCircle_exp, surfaceCircle_exp, zero_div, add_zero] at hiw
      exact hfu j i ⟨_, (hιj hiw).symm⟩
  have hoff : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ≤ 1 → ∀ x, d.symm x ∉ O → χ (r • v) ≠ ι x :=
    fun v hv x hx hvx => (hrV v hv).2 ⟨_, hx, hvx.symm⟩
  have hΨ1 : ∀ i w, Ψ 1 (surfaceCircle ι (b t i) (u i) w) = surfaceCircle ι (b t' i) (u i) w :=
    fun i w => by
      obtain ⟨τ, rfl⟩ := Circle.exp_surjective w
      rw [surfaceCircle_exp, surfaceCircle_exp]
      exact (hΨA 1 _).trans (congrArg A.map (hΦ1 i _))
  have hside' : ∀ s x, (h (Ψ s x) ≤ 0 ↔ h x ≤ 0) ∧ (0 ≤ h (Ψ s x) ↔ 0 ≤ h x) := fun s x => by
    have h1 := hH.apply_mem_iff (Ψ := (Ψ s).toHomeomorph) (hΨs s) x
    rwa [hneg, hpos] at h1
  refine ⟨hH, F₂, h, _, fun i => surfaceCircle ι (b t' i) (u i), _, hF'.trans (hF₁.trans hF₂), hneg,
    hpos, by simp only [range_surfaceCircle, himage], by simp only [range_surfaceCircle, himage],
    by simpa using hw, hL₂.of_stableBlocks (β := fun q i => surfaceCircle ι (b q i) (u i)) S oT hι
      hιj hιi h0 hf hfd hb hU hUo (fun j τ => surfaceCircle_exp τ)
      (fun q i τ => surfaceCircle_exp τ) hd ht ht' hfu (fun v hv j x => hoff v hv _ (hOf j x))
      (fun v hv q hq i s => hoff v hv _ (hOb q hq i s)) hε hfix htr htr' hΨ hΨ0 hside' ?_ hΨ1⟩
  refine Filter.mem_of_superset ((hW.mem_nhdsSet).2 ?_) fun x hx s => hWfix s x hx
  rintro _ (⟨i, rfl⟩ | ⟨v, hv, rfl⟩)
  · refine hOW ⟨_, hOu i, ?_⟩
    simpa using (surfaceCircle_exp (ι := ι) (γ := b t i) (s := u i) 0).symm
  · exact (hrV v (norm_le_one_of_mem_startBall (.inl rfl) hv)).1

end FurtherProofs.KuperbergFramed
