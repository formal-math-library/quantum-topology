/-
Families of connections without concentration are Cauchy modulo gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.PointPatch

/-!
# Families of connections without concentration

A family of connections on a four-manifold is considered along an ultrafilter.  If the energy does
not concentrate at points, the self-dual curvature is locally bounded off a finite set and the ends
carry patches, then the connections are close to each other in `L²` and in `L⁴` modulo gauge
transformations.

The manifold is covered by patches at the exceptional points, by the ends, and by finitely many
patches at other points.  The latter work for every precision, so that their number may depend on
the others.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_gauge_of_isolated`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {A : κ → M → FormSpace}

/-- **Families of connections without concentration are Cauchy** along ultrafilters, modulo gauge
transformations, if their self-dual curvatures are locally bounded off a finite set. -/
theorem exists_gauge_of_isolated {l : Ultrafilter κ} (hA : ∀ n, F.IsConnection (A n))
    (hE : ∀ (x : M) (ε : ℝ), 0 < ε → ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε)
    {S : Set M} (hS : S.Finite) (hF : ∀ x ∉ S, ∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V,
      ∀ i, ‖F.selfDualCurvature (A n) i y‖ ≤ Λ)
    (hend : ∀ ε : ℝ≥0∞, 0 < ε → ∃ (u : κ → M → ℍ[ℝ]) (U : Set M), IsCompact Uᶜ ∧
      S ⊆ interior Uᶜ ∧ F.IsPatch l A u U ∅ ε) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K, IsCompact K ∧ ∃ s ∈ l, ∀ m ∈ s, ∀ n ∈ s, ∃ g ∈ F.gaugeGroup,
      T.IsClose K (F.gaugeTransform g (A m)) (A n) ε := by
  classical
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  -- the ends
  have hδ : (0 : ℝ≥0∞) < ε / 8 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨u₀, U₀, hU₀, hSU, hu₀⟩ := hend (ε / 8) hδ
  -- the isolated points
  obtain ⟨V, hV, hVd⟩ := hS.t2_separation
  have : Fintype S := hS.fintype
  set δ₁ : ℝ≥0∞ := ε / 8 / Fintype.card S
  have hδ₁ : 0 < δ₁ := ENNReal.div_pos hδ.ne' (by simp)
  choose K₁ hK₁ hK₁' using fun s : S => exists_compact_mem_nhds (s : M)
  set N : S → Set M := fun s => V s ∩ ((S \ {(s : M)})ᶜ ∩ (interior U₀ᶜ ∩ K₁ s)) with hN
  have hNρ (s : S) : N s ∈ 𝓝 (s : M) := inter_mem ((hV s).2.mem_nhds (hV s).1)
    (inter_mem ((hS.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
      (inter_mem (isOpen_interior.mem_nhds (hSU s.2)) (hK₁' s)))
  choose u₁ U₁ Z₁ hρU hUN hZc hZU hu₁ using fun s : S =>
    exists_isPatch_of_isolated (l := (l : Filter κ)) hA (hE s) (hNρ s)
      (fun y hy hyρ => hF y fun hyS => hy.2.1 ⟨hyS, hyρ⟩) hδ₁
  -- the other points
  have hD : IsCompact (U₀ᶜ \ ⋃ s, U₁ s) := hU₀.diff (isOpen_iUnion fun s => (hu₁ s).isOpen)
  have h2 : ∀ x ∈ U₀ᶜ \ ⋃ s, U₁ s, ∃ (u : κ → M → ℍ[ℝ]) (U K : Set M), x ∈ U ∧ IsCompact K ∧
      U ⊆ K ∧ (∀ s, Disjoint U (Z₁ s)) ∧ ∀ ε : ℝ≥0∞, 0 < ε → F.IsPatch l A u U ∅ ε := by
    rintro x ⟨-, hx⟩
    have hxs (s : S) : x ∉ U₁ s := fun h => hx (mem_iUnion.2 ⟨s, h⟩)
    have hxS : x ∉ S := fun hxS => hxs ⟨x, hxS⟩ (hρU ⟨x, hxS⟩)
    obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
    have hN : {y | ∀ s, y ∉ Z₁ s} ∩ K ∈ 𝓝 x := inter_mem (eventually_all.2 fun s =>
      (hZc s).isOpen_compl.mem_nhds fun h => hxs s (hZU s h)) hxK
    obtain ⟨u, U, hxU, hUN, hu⟩ := exists_isPatch_of_bounded hA (hE x) (hF x hxS) hN
    exact ⟨u, U, K, hxU, hK, hUN.trans inter_subset_right, fun s =>
      disjoint_left.2 fun z hz => (hUN hz).1 s, hu⟩
  choose! u₂ U₂ K₂ hxU₂ hK₂ hUK₂ hUZ₂ hu₂ using h2
  obtain ⟨t, htD, hDt⟩ := hD.elim_nhds_subcover U₂ fun x hx =>
    (hu₂ x hx 1 one_pos).isOpen.mem_nhds (hxU₂ x hx)
  set δ₂ : ℝ≥0∞ := ε / 8 / Fintype.card t
  have hδ₂ : 0 < δ₂ := ENNReal.div_pos hδ.ne' (by simp)
  -- the cover
  have hU₁U₀ (s : S) : Disjoint (U₁ s) U₀ := disjoint_left.2 fun z hz hz₀ =>
    interior_subset (hUN s hz).2.2.1 hz₀
  set U : S ⊕ t → Set M := Sum.elim U₁ fun x => U₂ x.1 with hU
  set Z : S ⊕ t → Set M := Sum.elim Z₁ fun _ => ∅ with hZ
  have hK : ∀ k, ∃ K, IsCompact K ∧ U k ⊆ K := by
    rintro (s | x)
    · exact ⟨K₁ s, hK₁ s, fun y hy => (hUN s hy).2.2.2⟩
    · exact ⟨K₂ x, hK₂ x (htD x x.2), hUK₂ x (htD x x.2)⟩
  have key := exists_gauge_of_isPatch (F := F) (l := l) hA (ν := Option (S ⊕ t))
    (u := fun k => k.elim u₀ (Sum.elim u₁ fun x => u₂ x.1)) (U := fun k => k.elim U₀ U)
    (Z := fun k => k.elim ∅ Z)
    (ε := fun k => k.elim (ε / 8) (Sum.elim (fun _ => δ₁) fun _ => δ₂)) ?_ ?_ ?_ ?_
    (η := 2 * (ε / 8)) (pos_iff_ne_zero.2 (mul_ne_zero two_ne_zero hδ.ne'))
  · obtain ⟨K, hK, s, hs, hs'⟩ := key
    refine ⟨K, hK, s, hs, fun m hm n hn => ?_⟩
    obtain ⟨g, hg, hgle⟩ := hs' m hm n hn
    refine ⟨g, hg, hgle.mono subset_rfl ?_⟩
    simp only [Fintype.sum_option, Fintype.sum_sum_type, Option.elim_none, Option.elim_some,
      Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc _ ≤ 2 * (ε / 8 + (ε / 8 + ε / 8)) + 2 * (ε / 8) := by
          gcongr <;> exact ENNReal.mul_div_le
      _ = 8 * (ε / 8) := by ring
      _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  · rintro (_ | s | x)
    · exact hu₀
    · exact hu₁ s
    · exact hu₂ x (htD x x.2) _ hδ₂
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
      · have h1 : (s : M) ≠ s' := fun h => hm (by rw [Subtype.ext h])
        exact disjoint_left.2 fun z hz _ =>
          disjoint_left.1 (hVd s.2 s'.2 h1) (hUN s hz.1).1 (hUN s' hz.2).1
      · exact disjoint_left.2 fun z hz hzZ => disjoint_left.1 (hUZ₂ y (htD y y.2) s) hz.2 hzZ
    · exact disjoint_empty _
  · rintro (_ | k) (_ | m) hkm
    · exact absurd rfl hkm
    · exact (hK m).imp fun K h => ⟨h.1, inter_subset_right.trans h.2⟩
    · exact (hK k).imp fun K h => ⟨h.1, inter_subset_left.trans h.2⟩
    · exact (hK k).imp fun K h => ⟨h.1, inter_subset_left.trans h.2⟩

end FurtherProofs.InstantonKnot.QuaternionBundle
