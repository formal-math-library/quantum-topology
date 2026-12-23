/-
Families of connections without concentration are Cauchy modulo gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Patches
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.PointPatch

/-!
# Families of connections without concentration

A family of connections on a framed four-manifold with a finite group of symmetries is considered
along an ultrafilter. If the energy does not concentrate at points, the self-dual curvature is
locally bounded off a finite set and the ends carry patches, then the connections are close to each
other in `L²` and in `L⁴` modulo gauge transformations.

The manifold is covered by patches at the exceptional points, by the ends, and by finitely many
patches at other points. The latter work for every precision, so that their number may depend on
the others.

## Main results

* `FurtherProofs.PropertyP.exists_gauge_of_isolated`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Metric MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [Fintype G] [MulAction G M] {q : G → ℍ[ℝ]}
  {κ : Type*} {A : κ → Fin 4 → M → ℍ[ℝ]}

/-- **Families of connections without concentration are Cauchy** along ultrafilters, modulo gauge
transformations, if their self-dual curvatures are locally bounded off a finite set. -/
theorem exists_gauge_of_isolated {l : Ultrafilter κ} (ht : IsTwist e q)
    (hA : ∀ n, IsConnection I q (A n))
    (hE : ∀ (x : M) (ε : ℝ), 0 < ε → ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ENNReal.ofReal ε)
    {S : Set M} (hS : S.Finite) (hF : ∀ x ∉ S, ∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V,
      ∀ i, ‖selfDualCurvature he (A n) i y‖ ≤ Λ)
    (hend : ∀ ε : ℝ≥0∞, 0 < ε → ∃ (F : κ → M → ℍ[ℝ]) (U : Set M), IsCompact Uᶜ ∧
      S ⊆ interior Uᶜ ∧ IsPatch he q l A F U ∅ ε) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K, IsCompact K ∧ ∃ s ∈ l, ∀ m ∈ s, ∀ n ∈ s, ∃ g ∈ gaugeGroup I q,
      IsClose e K (gaugeTransform e g (A m)) (A n) ε := by
  classical
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : ContinuousConstSMul G M := ⟨fun g => (ht.contMDiff_smul g).continuous⟩
  have : T2Space (Quotient (MulAction.orbitRel G M)) :=
    t2Space_of_properlyDiscontinuousSMul_of_t2Space
  set π : M → Quotient (MulAction.orbitRel G M) := Quotient.mk _ with hπ
  have hπc : Continuous π := continuous_quotient_mk'
  have hπg : ∀ (g : G) x, π (g • x) = π x := fun g x =>
    Quotient.sound ⟨g, rfl⟩
  have hπe : ∀ x y, π x = π y → ∃ g : G, g • y = x := fun x y h => Quotient.exact h
  -- the ends
  have hδ : (0 : ℝ≥0∞) < ε / 16 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨F₀, U₀, hU₀, hSU, hF₀⟩ := hend (ε / 16) hδ
  -- the isolated points
  obtain ⟨V, hV, hVd⟩ := (hS.image π).t2_separation
  choose ρ hρS hρ using fun s : π '' S => s.2
  have : Fintype (π '' S) := (hS.image π).fintype
  set δ₁ : ℝ≥0∞ := ε / 16 / Fintype.card (π '' S)
  have hδ₁ : 0 < δ₁ := ENNReal.div_pos hδ.ne' (by simp)
  choose K₁ hK₁ hK₁' using fun s : π '' S => exists_compact_mem_nhds (ρ s)
  set N : π '' S → Set M := fun s =>
    π ⁻¹' (V s) ∩ ((S \ {ρ s})ᶜ ∩ (interior U₀ᶜ ∩ K₁ s)) with hN
  have hNρ : ∀ s, N s ∈ 𝓝 (ρ s) := fun s =>
    inter_mem (((hV s).2.preimage hπc).mem_nhds (by rw [mem_preimage, hρ]; exact (hV s).1))
      (inter_mem ((hS.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
        (inter_mem (isOpen_interior.mem_nhds (hSU (hρS s))) (hK₁' s)))
  choose F₁ U₁ Z₁ hρU hUN hZc hZU hF₁ using fun s : π '' S =>
    exists_isPatch_of_isolated (l := (l : Filter κ)) ht hA (hE (ρ s)) (hNρ s)
      (fun y hy hyρ => hF y fun hyS => hy.2.1 ⟨hyS, hyρ⟩) hδ₁
  -- the other points
  have hD : IsCompact (U₀ᶜ \ ⋃ s, U₁ s) := hU₀.diff (isOpen_iUnion fun s => (hF₁ s).isOpen)
  set δ₂ : ℝ≥0∞ := ε / 16
  have h2 : ∀ x ∈ U₀ᶜ \ ⋃ s, U₁ s, ∃ (F : κ → M → ℍ[ℝ]) (U K : Set M), x ∈ U ∧ IsCompact K ∧
      U ⊆ K ∧ (∀ s, Disjoint U (Z₁ s)) ∧ ∀ ε : ℝ≥0∞, 0 < ε → IsPatch he q l A F U ∅ ε := by
    rintro x ⟨-, hx⟩
    have hxs : ∀ s, x ∉ U₁ s := fun s h => hx (mem_iUnion.2 ⟨s, h⟩)
    have hxS : x ∉ S := fun hxS => by
      have h1 := hρ ⟨π x, mem_image_of_mem π hxS⟩
      obtain ⟨g, hg⟩ := hπe _ _ h1.symm
      exact hxs _ (hg ▸ (hF₁ ⟨π x, mem_image_of_mem π hxS⟩).smul_mem g _ (hρU _))
    obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
    have hN : {y | ∀ (g : G) s, g • y ∉ Z₁ s} ∩ K ∈ 𝓝 x := by
      refine inter_mem ?_ hxK
      refine eventually_all.2 fun g => eventually_all.2 fun s => ?_
      refine (continuous_const_smul g).continuousAt.eventually
        ((hZc s).isOpen_compl.mem_nhds fun h => hxs s ?_)
      rw [← inv_smul_smul g x]
      exact (hF₁ s).smul_mem g⁻¹ _ (hZU s h)
    obtain ⟨F, U, hxU, hUN, hFU⟩ := exists_isPatch_of_bounded ht hA (hE x) (hF x hxS) hN
    refine ⟨F, U, ⋃ g : G, (fun y => g • y) '' K, hxU,
      isCompact_iUnion fun g => hK.image (continuous_const_smul g),
      hUN.trans (iUnion_mono fun g => image_mono inter_subset_right), fun s => ?_, hFU⟩
    refine disjoint_left.2 fun z hz hzZ => ?_
    obtain ⟨g, y, hy, rfl⟩ := mem_iUnion.1 (hUN hz)
    exact hy.1 g s hzZ
  choose! F₂ U₂ K₂ hxU₂ hK₂ hUK₂ hUZ₂ hF₂ using h2
  obtain ⟨t, htD, hDt⟩ := hD.elim_nhds_subcover U₂ fun x hx =>
    (hF₂ x hx 1 one_pos).isOpen.mem_nhds (hxU₂ x hx)
  set δ₂ : ℝ≥0∞ := ε / 16 / Fintype.card t
  have hδ₂ : 0 < δ₂ := ENNReal.div_pos hδ.ne' (by simp)
  -- the cover
  have hU₁π : ∀ s, U₁ s ⊆ π ⁻¹' (V s) := fun s z hz => by
    obtain ⟨g, y, hy, rfl⟩ := mem_iUnion.1 (hUN s hz)
    rw [mem_preimage, hπg]
    exact hy.1
  have hU₁U₀ : ∀ s, Disjoint (U₁ s) U₀ := fun s => disjoint_left.2 fun z hz hz₀ => by
    obtain ⟨g, y, hy, rfl⟩ := mem_iUnion.1 (hUN s hz)
    refine interior_subset hy.2.2.1 ?_
    rw [← inv_smul_smul g y]
    exact hF₀.smul_mem g⁻¹ _ hz₀
  set U : π '' S ⊕ t → Set M := Sum.elim U₁ fun x => U₂ x.1 with hU
  set Z : π '' S ⊕ t → Set M := Sum.elim Z₁ fun _ => ∅ with hZ
  have hK : ∀ k, ∃ K, IsCompact K ∧ U k ⊆ K := by
    rintro (s | x)
    · exact ⟨⋃ g : G, (fun y => g • y) '' K₁ s, isCompact_iUnion fun g =>
        (hK₁ s).image (continuous_const_smul g), (hUN s).trans (iUnion_mono fun g =>
          image_mono fun y hy => hy.2.2.2)⟩
    · exact ⟨K₂ x, hK₂ x (htD x x.2), hUK₂ x (htD x x.2)⟩
  have key := exists_gauge_of_isPatch (he := he) (l := l) ht hA (ν := Option (π '' S ⊕ t))
    (u := fun k => k.elim F₀ (Sum.elim F₁ fun x => F₂ x.1)) (U := fun k => k.elim U₀ U)
    (Z := fun k => k.elim ∅ Z)
    (ε := fun k => k.elim (ε / 16) (Sum.elim (fun _ => δ₁) fun _ => δ₂)) ?_ ?_ ?_ ?_
    (η := 4 * (ε / 16)) (pos_iff_ne_zero.2 (mul_ne_zero four_ne_zero hδ.ne'))
  · obtain ⟨K, hK, s, hs, hs'⟩ := key
    refine ⟨K, hK, s, hs, fun m hm n hn => ?_⟩
    obtain ⟨g, hg, hgle⟩ := hs' m hm n hn
    refine ⟨g, hg, hgle.mono subset_rfl ?_⟩
    simp only [Fintype.sum_option, Fintype.sum_sum_type, Option.elim_none, Option.elim_some,
      Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc _ ≤ 4 * (ε / 16 + (ε / 16 + ε / 16)) + 4 * (ε / 16) := by
          gcongr <;> exact ENNReal.mul_div_le
      _ = 16 * (ε / 16) := by ring
      _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  · rintro (_ | s | x)
    · exact hF₀
    · exact hF₁ s
    · exact hF₂ x (htD x x.2) _ hδ₂
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    by_cases h0 : x ∈ U₀
    · exact ⟨none, h0⟩
    by_cases h1 : x ∈ ⋃ s, U₁ s
    · obtain ⟨s, hs⟩ := mem_iUnion.1 h1
      exact ⟨some (.inl s), hs⟩
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hDt ⟨h0, h1⟩)
      exact ⟨some (.inr ⟨y, hy⟩), hxy⟩
  · rintro (_ | s | x) m hm
    · exact disjoint_empty _
    · rcases m with _ | s' | y
      · exact (disjoint_left.2 fun z hz _ => disjoint_left.1 (hU₁U₀ s) hz.1 hz.2)
      · have h1 : (s : Quotient (MulAction.orbitRel G M)) ≠ s' := fun h =>
          hm (by rw [Subtype.ext h])
        exact disjoint_left.2 fun z hz _ =>
          disjoint_left.1 (hVd s.2 s'.2 h1) (hU₁π s hz.1) (hU₁π s' hz.2)
      · exact disjoint_left.2 fun z hz hzZ => disjoint_left.1 (hUZ₂ y (htD y y.2) s) hz.2 hzZ
    · exact disjoint_empty _
  · rintro (_ | k) (_ | m) hkm
    · exact absurd rfl hkm
    · exact (hK m).imp fun K h => ⟨h.1, inter_subset_right.trans h.2⟩
    · exact (hK k).imp fun K h => ⟨h.1, inter_subset_left.trans h.2⟩
    · exact (hK k).imp fun K h => ⟨h.1, inter_subset_left.trans h.2⟩

end FurtherProofs.PropertyP
