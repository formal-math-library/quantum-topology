/-
Closures of a sutured manifold are made from one manifold by smooth regluings.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.BandLoop
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.OddSurface
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.MultipleClosure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SmoothDual
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.TorusDual

/-!
# Closures and regluing

Two closures of one genus of a balanced sutured manifold differ by a smooth regluing along their
surfaces.  Two closures of different genus, one of which is a multiple of the other, are made in
this way from one manifold, in which the surfaces differ by a torus.

## Main results

* `InstantonKnot.exists_areReglued_of_genus_eq`: closures of one genus.
* `InstantonKnot.exists_areReglued_multiple`: closures of different genus.
-/

open scoped Manifold ContDiff
open Set Topology Filter Function Sutured
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A connected space that is cut along a connected surface and glued again stays connected. -/
theorem IsReglued.preconnectedSpace {S Y Z : Type*} [TopologicalSpace S] [TopologicalSpace Y]
    [TopologicalSpace Z] [PreconnectedSpace S] [PreconnectedSpace Y] {u : S × ℝ → Y} {v : S × ℝ → Z}
    {φ : S ≃ₜ S} {Ψ : Y ≃ Z} (h : IsReglued u v φ Ψ) : PreconnectedSpace Z := by
  refine preconnectedSpace_iff_clopen.2 fun A hA => ?_
  have hv : ∀ z ∈ range v, ∀ z' ∈ range v, z ∈ A → z' ∈ A := fun z hz z' hz' hzA =>
    (isPreconnected_range h.isOpenEmbedding_target.continuous).subset_isClopen hA ⟨z, hz, hzA⟩ hz'
  have hl : IsLocallyConstant fun y => Ψ y ∈ A := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
    by_cases hy : y ∈ range fun p => u (p, 0)
    · obtain ⟨p, rfl⟩ := hy
      filter_upwards [h.isOpenEmbedding_source.isOpen_range.mem_nhds ⟨(p, 0), rfl⟩] with y' hy'
      have h1 := (h.apply_mem_range_iff y').2 hy'
      have h2 := (h.apply_mem_range_iff (u (p, 0))).2 ⟨(p, 0), rfl⟩
      exact propext ⟨hv _ h1 _ h2, hv _ h2 _ h1⟩
    · by_cases hyA : Ψ y ∈ A
      · filter_upwards [(h.continuousAt y hy).eventually (hA.isOpen.mem_nhds hyA)] with y' hy'
        exact propext ⟨fun _ => hyA, fun _ => hy'⟩
      · filter_upwards [(h.continuousAt y hy).eventually (hA.compl.isOpen.mem_nhds hyA)] with y' hy'
        exact propext ⟨fun h => absurd h hy', fun h => absurd h hyA⟩
  rcases A.eq_empty_or_nonempty with h1 | ⟨z, hz⟩
  · exact .inl h1
  · refine .inr (eq_univ_of_forall fun z' => ?_)
    have h2 := hl.apply_eq_of_preconnectedSpace (Ψ.symm z) (Ψ.symm z')
    simp only [Equiv.apply_symm_apply] at h2
    exact h2 ▸ hz

variable {M Y Z : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Y] [CompactSpace Y] {oY : Manifold.Orientation (𝓡 3) Y}
  [T2Space Z] [CompactSpace Z] [ConnectedSpace Z] {oZ : Manifold.Orientation (𝓡 3) Z}

/-- **Closures of one genus differ by regluing.** -/
theorem exists_areReglued_of_genus_eq (hγ : γ.IsBalanced) (i : Fin γ.numAnnuli) (C : γ.Closure oY)
    (D : γ.Closure oZ) (h : C.genus = D.genus) :
    ∃ (g : ℕ) (η : Z → ℂ) (Ψ : Y ≃ Z), (g : ℤ) = C.genus ∧ IsCircleMap η ∧
      SameClassOn univ D.dual η ∧ AreReglued oY oZ g C.dual η Ψ := by
  have hb := hγ.2.2
  obtain ⟨S, _, _, _, _, _, _, g, s, u, hg, hs, hu, hd, ho⟩ := exists_closureCollar hb C
  obtain ⟨τ, hτ⟩ := exists_homeomorph_auxiliary hγ C D (by
    have := C.genus_eq
    have := D.genus_eq
    omega)
  obtain ⟨v, φ, Ψ, h1, hφ, hvd, hΨ, -⟩ :=
    exists_oriented_isReglued_closure hb i (.refl γ) C D (τ := τ) hτ s.orientation hu hd
  replace hΨ : ∀ x ∉ γ.rMinus, Ψ (C.inclM x) = D.inclM x := hΨ
  have hcl : IsClosed (u '' (univ ×ˢ Icc 0 1)) :=
    ((isCompact_univ.prod isCompact_Icc).image hu.continuous).isClosed
  obtain ⟨⟨p, t, ht, x, hx, hxu⟩, -⟩ := exists_interior_sides
    (GaugeAnalysis.Closure.tori_eq_empty_of_meets_annuli hb) i C hu hd
  obtain ⟨v', f, Ψ', -, η, h2, h3, -, -, -, h4, -, h5, h6⟩ :=
    h1.exists_isSmoothlyReglued_isDual s hs ho hφ
    ((isOpen_image_interior C).sdiff hcl) ⟨C.inclM x, ⟨x, hx, rfl⟩, fun ⟨q, hq, h⟩ => by
      have := congrArg Prod.snd (hu.injective (h.trans hxu))
      have := hq.2.1
      grind⟩ disjoint_sdiff_left
    (by
      rintro _ ⟨⟨x, hx, rfl⟩, -⟩
      exact contMDiffAt_and_preservesAt C D hx hΨ) isClosed_empty (empty_subset _) hvd
  exact ⟨g, η, Ψ', hg, h4, h6, S, inferInstance, inferInstance, inferInstance, s, u, v', f, ho, h2,
    h3, hd, h5⟩

/-- **Closures of different genus are made from one manifold**, in which the second surface has the
class of some copies of the first one and a torus.  The regluings agree on a compact part of the
interior of the sutured manifold, and a loop of the first surface crosses the torus once. -/
theorem exists_areReglued_multiple {Y' : Type} [TopologicalSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y'] [T2Space Y']
    [CompactSpace Y'] {oY' : Manifold.Orientation (𝓡 3) Y'} [ConnectedSpace Y] (hγ : γ.IsBalanced)
    (i : Fin γ.numAnnuli) (C : γ.Closure oY) (hC : C.HasNonseparatingCurve) {m : ℕ} (hm : 0 < m)
    (C' : γ.Closure oY') (hC' : (C'.genusT : ℤ) = C.genusT + m * (C.genus - 1)) {K : Set M}
    (hK : IsCompact K) (hKM : K ⊆ (𝓡∂ 3).interior M) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z)
      (_ : IsManifold (𝓡 3) ∞ Z) (oZ : Manifold.Orientation (𝓡 3) Z) (g g' : ℕ) (η η' τ : Z → ℂ)
      (Ψ : Y ≃ Z) (Ψ' : Y' ≃ Z) (c : C(Circle, Z)) (b : ℝ → ℝ),
      T2Space Z ∧ CompactSpace Z ∧ ConnectedSpace Z ∧ (g : ℤ) = C.genus ∧ (g' : ℤ) = C'.genus ∧
        AreReglued oY oZ g C.dual η Ψ ∧ AreReglued oY' oZ g' C'.dual η' Ψ' ∧
        (∀ x ∈ K, Ψ' (C'.inclM x) = Ψ (C.inclM x)) ∧ IsCircleMap η ∧ IsCircleMap η' ∧
        (∀ z, η' z = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) η' z ≠ 0) ∧ IsCircleMap τ ∧
        Surface.IsOfType {z | τ z = 1} 1 0 0 ∧
        (∀ z, τ z = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) τ z ≠ 0) ∧
        SameClassOn univ (fun z => η z ^ (m + 1) * τ z) η' ∧ (∀ z, η (c z) = 1) ∧
        Continuous b ∧ b 1 = b 0 + 1 ∧ ∀ t : unitInterval,
          τ (c (Circle.exp (2 * Real.pi * t))) = Complex.exp (2 * Real.pi * b t * .I) := by
  have hb := hγ.2.2
  have hint : IsOpen ((𝓡∂ 3).interior M) := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
  have : Nonempty M := ⟨γ.collar i (1, 2)⟩
  obtain ⟨x₀, hx₀⟩ := ((𝓡∂ 3).dense_interior (M := M)).nonempty
  obtain ⟨K₁, hK₁, hKK₁, hK₁M⟩ := exists_compact_between (hK.insert x₀) hint
    (insert_subset hx₀ hKM)
  obtain ⟨f, k, h, hk, hf⟩ :=
    exists_isHeight_eq (GaugeAnalysis.Closure.tori_eq_empty_of_meets_annuli hb)
  obtain ⟨S, _, _, _, _, _, _, g, s, u, hg, hs, hu, hd, ho, huK⟩ :=
    exists_splitCollar hb h i C (.refl C.T) (hK₁.image C.inclM.continuous).isClosed (by
      rintro _ ⟨x, hx, rfl⟩
      exact dual_inclM_ne_one C (hK₁M hx))
  obtain ⟨S', _, _, _, _, _, _, g', s', u', hg', hs', hu', hd', ho', hu'K⟩ :=
    exists_splitCollar hb h i C' (.refl C'.T) (hK₁.image C'.inclM.continuous).isClosed (by
      rintro _ ⟨x, hx, rfl⟩
      exact dual_inclM_ne_one C' (hK₁M hx))
  obtain ⟨Z, _, _, _, oZ, v, φ, Ψ, v', φ', Ψ', a, w, θ, θ', _, _, hr, hφ, hΨ, hr', hφ', hagree, hw,
    hθ, hθ', hθθ', ha, hac, hwa⟩ := exists_reglued_multiple hγ i h hk hf C hC s hg hs hu hd ho hm C'
      hC' s'.orientation hs' hu' hd' ho'
  have := hr.preconnectedSpace
  have : ConnectedSpace Z := { toNonempty := Ψ.symm.nonempty }
  have hcl : IsClosed (u '' (univ ×ˢ Icc 0 1)) :=
    ((isCompact_univ.prod isCompact_Icc).image hu.isOpenEmbedding.continuous).isClosed
  have hKu : ∀ x ∈ K₁, C.inclM x ∉ range u := fun x hx h =>
    disjoint_left.1 huK h (mem_image_of_mem _ hx)
  have hagree' : ∀ x ∈ interior K₁, Ψ' ∘ C'.inclM =ᶠ[𝓝 x] Ψ ∘ C.inclM := fun x hx =>
    hagree x (hK₁M (interior_subset hx)) (.inr (by
      filter_upwards [isOpen_interior.mem_nhds hx] with x' hx' using hKu x' (interior_subset hx')))
  obtain ⟨v₁, f₁, Ψ₁, G, η, h1, h2, hG, hvG, hΨK, h3, -, h4, ⟨a₁, ha₁, ha₁'⟩⟩ :=
    hr.exists_isSmoothlyReglued_isDual s hs ho hφ hcl.isOpen_compl
      ⟨C.inclM x₀, fun h => hKu x₀ (interior_subset (hKK₁ (mem_insert _ _)))
        (image_subset_range _ _ h)⟩ disjoint_compl_left
      (fun y hy => ⟨(hΨ y hy).1.contMDiffAt, (hΨ y hy).2⟩) (K := C.inclM '' K)
      (hK.image C.inclM.continuous).isClosed (by
        rintro _ ⟨x, hx, rfl⟩ h
        exact hKu x (interior_subset (hKK₁ (mem_insert_of_mem _ hx))) (image_subset_range _ _ h)) hθ
  obtain ⟨v₂, f₂, Ψ₂, -, η', h1', h2', -, -, hΨK', h3', h3r, h4', ⟨a₂, ha₂, ha₂'⟩⟩ :=
    hr'.exists_isSmoothlyReglued_isDual s' hs' ho' hφ'
      (isOpen_image_inclM C' isOpen_interior (interior_subset.trans hK₁M))
      ⟨_, x₀, hKK₁ (mem_insert _ _), rfl⟩ (disjoint_left.2 (by
        rintro _ ⟨x, hx, rfl⟩ h
        exact disjoint_left.1 hu'K (image_subset_range _ _ h)
          (mem_image_of_mem _ (interior_subset hx)))) (by
        rintro _ ⟨x, hx, rfl⟩
        have := hΨ (C.inclM x) fun h => hKu x (interior_subset hx) (image_subset_range _ _ h)
        exact contMDiffAt_and_preservesAt_of_eventuallyEq C C' (hK₁M (interior_subset hx))
          (hagree' x hx) this.1.contMDiffAt this.2) (K := C'.inclM '' K)
      (hK.image C'.inclM.continuous).isClosed
      (image_mono ((subset_insert _ _).trans hKK₁)) hθ'
  obtain ⟨τ, F, hτ, hτ1, hτ2, hτ3, hτ4⟩ := exists_smooth_torusDual hw
  have hwind : ∀ z, (wind w z : ℂ) * τ z = Complex.exp ((F z : ℝ) * .I) := fun z => by
    by_cases hz : z ∈ range w
    · obtain ⟨p, rfl⟩ := hz
      rw [hτ3, wind, hw.injective.extend_apply, Circle.coe_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · rw [wind_of_notMem hz, Circle.coe_one, one_mul, hτ4 z hz]
  -- a loop of the surface crosses the torus
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨p, ψ, hp⟩ := exists_loop_wind ha hac
  obtain ⟨c, hc⟩ := FundamentalGroup.exists_circleMap p
  obtain ⟨e, he, he'⟩ := SameClassOn.comp_symm_of_homotopic (G := G) hτ.contMDiff.continuous
    hτ.norm_eq_one hG
  refine ⟨Z, inferInstance, inferInstance, inferInstance, oZ, g, g', η, η', τ, Ψ₁, Ψ₂,
    ⟨fun z => v₁ (c z, 0), h2.isOpenEmbedding_target.continuous.comp
      (c.continuous.prodMk continuous_const)⟩,
    fun t => ψ.extend t + (2 * Real.pi)⁻¹ * (F (v (p.extend t, 0)) - e (v₁ (p.extend t, 0))),
    inferInstance, inferInstance, inferInstance, hg, hg',
    ⟨S, inferInstance, inferInstance, inferInstance, s, u, v₁, f₁, ho, h1, h2, hd, h4⟩,
    ⟨S', inferInstance, inferInstance, inferInstance, s', u', v₂, f₂, ho', h1', h2', hd', h4'⟩,
    fun x hx => ?_, h3, h3', h3r, hτ, hτ1, hτ2, ⟨fun z => a₂ z - (m + 1) * a₁ z - F z,
    (ha₂.sub (continuousOn_const.mul ha₁)).sub F.continuous.continuousOn, fun z hz => ?_⟩,
    fun z => (h4.eq_one_iff _).2 ⟨c z, rfl⟩, ?_, ?_, fun t => ?_⟩
  · rw [hΨK' (mem_image_of_mem _ hx), hΨK (mem_image_of_mem _ hx)]
    exact (hagree' x (hKK₁ (mem_insert_of_mem _ hx))).self_of_nhds
  · have h6 : (θ z : ℂ) ^ (m + 1) = wind w z * θ' z := by
      exact_mod_cast congrArg Subtype.val (hθθ' z)
    rw [ha₂' z hz]
    beta_reduce
    rw [ha₁' z hz, mul_pow, h6, ← Complex.exp_nat_mul]
    have h7 : (wind w z : ℂ) * θ' z * Complex.exp (((m + 1 : ℕ) : ℂ) * (a₁ z * .I)) * τ z *
        Complex.exp ((a₂ z - (m + 1) * a₁ z - F z : ℝ) * .I) = θ' z * ((wind w z : ℂ) * τ z) *
          (Complex.exp (((m + 1 : ℕ) : ℂ) * (a₁ z * .I)) *
            Complex.exp ((a₂ z - (m + 1) * a₁ z - F z : ℝ) * .I)) := by ring
    rw [h7, hwind, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · exact ψ.continuous_extend.add (continuous_const.mul
      ((F.continuous.comp (hr.isOpenEmbedding_target.continuous.comp
        (p.continuous_extend.prodMk continuous_const))).sub
          ((continuousOn_univ.1 he).comp (h2.isOpenEmbedding_target.continuous.comp
            (p.continuous_extend.prodMk continuous_const)))))
  · simp only [Path.extend_one, Path.extend_zero]
    ring
  · have h5 := he' (v₁ (p t, 0)) trivial
    have h6 := hwind (v (p t, 0))
    rw [hwa, hp, Circle.coe_exp] at h6
    rw [comp_apply, hvG, G.symm_apply_apply, ← hvG] at h5
    rw [h5] at h6
    change τ (v₁ (c _, 0)) = _
    simp only [hc, Path.extend_extends']
    refine mul_right_cancel₀ (Complex.exp_ne_zero (e (v₁ (p t, 0)) * .I))
      (mul_left_cancel₀ (Complex.exp_ne_zero ((-(2 * Real.pi * ψ t) : ℝ) * .I)) (h6.trans ?_))
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring

end FurtherProofs.InstantonKnot
