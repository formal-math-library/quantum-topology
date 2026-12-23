/-
A bicollar of an open surface made smooth near the surface.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.InteriorSmoothing

/-!
# Smoothing a bicollar of an open surface

An open embedding of the product of an open smooth surface with the line into the interior of a
compact smooth three-manifold is straightened by a homeomorphism of the manifold supported in the
middle of the collar.  The surface is exhausted by shells; those of one parity are straightened
together by motions which tend to the identity towards the end of the surface.

## Main results

* `FloerTheory.BorderedUniqueness.exists_homeomorph_smooth_open_collar`
-/

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness

open Canon.Smoothing BordismPresentation BorderedFloer

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]

/-- **Smoothing of a bicollar of an open surface**, whose end is measured by `u`. -/
theorem exists_homeomorph_smooth_open_collar (hE : Module.finrank ℝ E = 2) {u : N → ℝ}
    (hu : Continuous u) (hu0 : ∀ x, u x ∈ Ioc (0 : ℝ) 1)
    (huc : ∀ r, 0 < r → IsCompact {x | r ≤ u x}) {c : N × ℝ → M} (hc : IsOpenEmbedding c)
    (hi : range c ⊆ (𝓡∂ 3).interior M) :
    ∃ T : M ≃ₜ M, (∀ y, y ∉ c '' (univ ×ˢ Ioo (-1) 1) → T y = y) ∧
      ∀ x : N, IsLocalDiffeomorphAt (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓡∂ 3) ∞ (T ∘ c) (x, 0) := by
  classical
  obtain ⟨L₀⟩ : Nonempty ((E × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [hE])⟩
  set J : ModelWithCorners ℝ (E × ℝ) (ModelProd E ℝ) := 𝓘(ℝ, E).prod 𝓘(ℝ)
  let := interiorCharts (M := N × ℝ) (I := J) L₀
  let := interiorCharts (M := M) (I := 𝓡∂ 3) (ContinuousLinearEquiv.refl ℝ _)
  have : IsManifold (𝓡 3) ∞ (InteriorSpace J (N × ℝ)) :=
    Canon.isManifold_rechartedSpace (I := J) _ _ L₀
  have : IsManifold (𝓡 3) ∞ (InteriorSpace (𝓡∂ 3) M) :=
    Canon.isManifold_rechartedSpace (I := 𝓡∂ 3) _ _ (ContinuousLinearEquiv.refl ℝ _)
  have hι := isOpenEmbedding_interiorIncl (I := J) (M := N × ℝ)
  have hκ := isOpenEmbedding_interiorIncl (I := 𝓡∂ 3) (M := M)
  have : T2Space (InteriorSpace J (N × ℝ)) := hι.isEmbedding.t2Space
  have : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  let := TopologicalSpace.metrizableSpaceMetric M
  set ι : InteriorSpace J (N × ℝ) → N × ℝ := interiorIncl J (N × ℝ)
  have hιd := isLocalDiffeomorph_interiorIncl (M := N × ℝ) (I := J) L₀
  have hsurj : Surjective ι := fun p => ⟨⟨⟨p, BoundarylessManifold.isInteriorPoint⟩⟩, rfl⟩
  let e : InteriorSpace J (N × ℝ) ≃ₜ N × ℝ :=
    (Equiv.ofBijective ι ⟨hι.injective, hsurj⟩).toHomeomorphOfContinuousOpen hι.continuous
      hι.isOpenMap
  -- the shells
  set C : ℕ → Set (InteriorSpace J (N × ℝ)) := fun n => ι ⁻¹'
    ({x | 1 ≤ ((n : ℝ) + 2) * u x ∧ ((n : ℝ) + 1) * u x ≤ 1} ×ˢ ({0} : Set ℝ))
  set U : ℕ → Set (N × ℝ) := fun n =>
    {x | 1 < ((n : ℝ) + 5 / 2) * u x ∧ ((n : ℝ) + 1 / 2) * u x < 1} ×ˢ Ioo (-1 : ℝ) 1
  have hUo : ∀ n, IsOpen (U n) := fun n => IsOpen.prod
    ((isOpen_lt continuous_const (hu.const_smul ((n : ℝ) + 5 / 2))).inter
      (isOpen_lt (hu.const_smul ((n : ℝ) + 1 / 2)) continuous_const)) isOpen_Ioo
  have hCU : ∀ n, C n ⊆ ι ⁻¹' U n := fun n z hz => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hz
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hpos := (hu0 (ι z).1).1
    rw [mem_singleton_iff] at h3
    exact ⟨⟨by nlinarith, by nlinarith⟩, by rw [h3]; norm_num⟩
  have hCc : ∀ n, IsCompact (C n) := fun n => e.isCompact_preimage.2 <| IsCompact.prod
    (IsCompact.of_isClosed_subset (huc (1 / ((n : ℝ) + 2)) (by positivity))
      ((isClosed_le continuous_const (hu.const_smul ((n : ℝ) + 2))).inter
        (isClosed_le (hu.const_smul ((n : ℝ) + 1)) continuous_const))
      fun x hx => show 1 / ((n : ℝ) + 2) ≤ u x by
        rw [div_le_iff₀ (by positivity)]
        linarith [hx.1])
    isCompact_singleton
  -- near a point only finitely many shells are met
  have hfin : ∀ z : InteriorSpace J (N × ℝ),
      ∃ O ∈ 𝓝 z, ∃ K : ℕ, ∀ n, K ≤ n → ∀ w ∈ O, ι w ∉ U n := by
    intro z
    have hz : 0 < u (ι z).1 := (hu0 _).1
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / u (ι z).1)
    refine ⟨{w | u (ι z).1 / 2 < u (ι w).1}, (isOpen_lt continuous_const
      (hu.comp (continuous_fst.comp hι.continuous))).mem_nhds (half_lt_self hz), K,
      fun n hn w hw h => ?_⟩
    have hw' : u (ι z).1 / 2 < u (ι w).1 := hw
    have hn' : (K : ℝ) ≤ n := Nat.cast_le.2 hn
    have hK' := (div_lt_iff₀ hz).1 hK
    obtain ⟨⟨-, h2⟩, -⟩ := h
    nlinarith [mul_le_mul_of_nonneg_right hn' hz.le]
  have hlf : LocallyFinite fun n => C (2 * n + 0) := fun z => by
    obtain ⟨O, hO, K, hK⟩ := hfin z
    exact ⟨O, hO, (finite_Iio K).subset fun n ⟨w, hw, hwO⟩ =>
      lt_of_not_ge fun h => hK _ (le_trans h (by omega)) w hwO (hCU _ hw)⟩
  -- one parity
  have stage : ∀ (r : ℕ) (c : N × ℝ → M), IsOpenEmbedding c → range c ⊆ (𝓡∂ 3).interior M →
      ∀ Q : Set (InteriorSpace J (N × ℝ)), IsClosed Q →
      (∀ z ∈ Q, IsLocalDiffeomorphAt J (𝓡∂ 3) ∞ c (ι z)) →
      ∃ T : M ≃ₜ M, (∀ y, y ∉ c '' (univ ×ˢ Ioo (-1) 1) → T y = y) ∧
        ∀ z ∈ Q ∪ ⋃ n, C (2 * n + r),
          IsLocalDiffeomorphAt J (𝓡∂ 3) ∞ (T ∘ c) (ι z) := by
    intro r c hc hi Q hQ hcQ
    let d : InteriorSpace J (N × ℝ) → InteriorSpace (𝓡∂ 3) M := fun z =>
      ⟨⟨c (ι z), hi ⟨ι z, rfl⟩⟩⟩
    have hd : IsOpenEmbedding d := IsOpenEmbedding.of_comp _ hκ (hc.comp hι)
    let O : Opens (InteriorSpace (𝓡∂ 3) M) := ⟨range d, hd.isOpen_range⟩
    let G : InteriorSpace J (N × ℝ) ≃ₜ O := hd.isEmbedding.toHomeomorph
    have hO : ∀ p : O, IsLocalDiffeomorphAt (𝓡 3) (𝓡∂ 3) ∞
        (interiorIncl (𝓡∂ 3) M ∘ Subtype.val) p := fun p =>
      IsLocalDiffeomorphAt.comp (𝓡∂ 3) M (FactorizationHomology.isLocalDiffeomorph_opens_val _ p)
        (isLocalDiffeomorph_interiorIncl (M := M) (I := 𝓡∂ 3) (ContinuousLinearEquiv.refl ℝ _) _)
    have hQr : Q ⊆ regularSet G := fun z hz =>
      IsLocalDiffeomorphAt.of_comp_left G.continuous.continuousAt (hO (G z))
        (IsLocalDiffeomorphAt.comp (𝓡∂ 3) M (hιd z) (hcQ z hz))
    choose T K hK hKU hTK hTQ hTd hT using fun n : ℕ => exists_regular_compact_small G hQ hQr
      (hCc (2 * n + r)) ((hUo (2 * n + r)).preimage hι.continuous) (hCU _)
      (hc.comp hι).continuous (show (0 : ℝ) < 1 / (n + 1) by positivity)
    choose T' hT' hT'out using fun n =>
      Canon.exists_homeomorph_extend (hc.comp hι) (T n) (hK n) (hTK n)
    have hdisj : Pairwise fun m n : ℕ => Disjoint (c '' U (2 * m + r)) (c '' U (2 * n + r)) := by
      have : ∀ {m n : ℕ}, m + 2 ≤ n → Disjoint (U m) (U n) := fun {m n} h =>
        disjoint_left.2 fun x hm hn => by
          have h' : (m : ℝ) + 2 ≤ n := by exact_mod_cast h
          have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
          have := (hu0 x.1).1
          nlinarith [hm.1.1, hn.1.2]
      intro m n hmn
      rcases lt_or_gt_of_ne hmn with h | h
      exacts [(disjoint_image_iff hc.injective).2 (this (by omega)),
        (disjoint_image_iff hc.injective).2 (this (by omega)).symm]
    have hout : ∀ n, ∀ y ∉ c '' U (2 * n + r), T' n y = y := fun n y hy =>
      hT'out n y fun ⟨z, hz, hzy⟩ => hy ⟨ι z, hKU n hz, hzy⟩
    obtain ⟨S, hSU, hSid⟩ := Topology.exists_homeomorph_of_null_supports T'
      (fun n => hc.isOpenMap _ (hUo (2 * n + r))) hdisj hout
      tendsto_one_div_add_atTop_nhds_zero_nat fun n y => by
        by_cases hy : y ∈ range (c ∘ ι)
        · obtain ⟨z, rfl⟩ := hy
          rw [hT']
          exact hTd n z
        · rw [hT'out n y fun ⟨z, _, hz⟩ => hy ⟨z, hz⟩, dist_self]
          positivity
    have hnear : ∀ z, (∀ n, ι z ∉ U (2 * n + r)) → ∀ᶠ w in 𝓝 z, S (c (ι w)) = c (ι w) := by
      intro z hz
      obtain ⟨V, hV, k, hk⟩ := hfin z
      have hV' : (V ∩ ⋂ n ∈ Finset.range k, (K n)ᶜ) ∈ 𝓝 z :=
        inter_mem hV ((Finset.iInter_mem_sets _).2 fun n _ =>
          (hK n).isClosed.isOpen_compl.mem_nhds fun h => hz n (hKU n h))
      filter_upwards [hV'] with w hw
      by_cases h : ∃ n, ι w ∈ U (2 * n + r)
      · obtain ⟨n, hn⟩ := h
        rw [hSU n ⟨_, hn, rfl⟩, show c (ι w) = (c ∘ ι) w from rfl, hT', hTK n w fun hwK => ?_]
        by_cases hnk : n < k
        · exact mem_iInter₂.1 hw.2 n (Finset.mem_range.2 hnk) hwK
        · exact hk (2 * n + r) (by omega) w hw.1 hn
      · exact hSid _ fun n hn => h ⟨n, hc.injective.mem_set_image.1 hn⟩
    have hreg : ∀ n z, ι z ∈ U (2 * n + r) → z ∈ regularSet ((T n).trans G) →
        IsLocalDiffeomorphAt J (𝓡∂ 3) ∞ (S ∘ c) (ι z) := fun n z hz h =>
      Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hιd z)
        (IsLocalDiffeomorphAt.comp (𝓡∂ 3) M h (hO _)) (by
          filter_upwards [((hUo (2 * n + r)).preimage hι.continuous).mem_nhds hz] with w hw
          show S (c (ι w)) = c (ι (T n w))
          rw [hSU n ⟨_, hw, rfl⟩]
          exact hT' n w)
    refine ⟨S, fun y hy => hSid y ?_, fun z hz => ?_⟩
    · rintro n ⟨p, hp, rfl⟩
      exact hy ⟨p, ⟨mem_univ _, hp.2⟩, rfl⟩
    · rcases hz with hz | hz
      · by_cases h : ∃ n, ι z ∈ U (2 * n + r)
        · obtain ⟨n, hn⟩ := h
          exact hreg n z hn (hT n (.inl hz))
        · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hιd z)
            (IsLocalDiffeomorphAt.comp (𝓡∂ 3) M (hιd z) (hcQ z hz)) ?_
          filter_upwards [hnear z (not_exists.1 h)] with w hw
          exact hw
      · obtain ⟨n, hn⟩ := mem_iUnion.1 hz
        exact hreg n z (hCU _ hn) (hT n (.inr hn))
  obtain ⟨T₁, hT₁out, hT₁⟩ := stage 0 c hc hi ∅ isClosed_empty fun z hz => hz.elim
  have hband : ∀ p, (T₁ ∘ c) p ∈ range c := fun p => by
    by_contra h
    have h' : T₁ (T₁ (c p)) = T₁ (c p) := hT₁out _ fun h' => h (image_subset_range _ _ h')
    exact h (by rw [comp_apply, T₁.injective h']; exact mem_range_self p)
  have hQ : IsClosed (∅ ∪ ⋃ n, C (2 * n + 0)) :=
    isClosed_empty.union (hlf.isClosed_iUnion fun n => (hCc _).isClosed)
  obtain ⟨T₂, hT₂out, hT₂⟩ := stage 1 (T₁ ∘ c) (T₁.isOpenEmbedding.comp hc)
    ((range_subset_iff.2 hband).trans hi) _ hQ hT₁
  refine ⟨T₁.trans T₂, fun y hy => ?_, fun x => ?_⟩
  · show T₂ (T₁ y) = y
    rw [hT₁out y hy]
    refine hT₂out y fun ⟨p, hp, hpy⟩ => hy ⟨p, hp, T₁.injective ?_⟩
    rw [hT₁out y hy]
    exact hpy
  obtain ⟨z, hz⟩ := hsurj (x, 0)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, z ∈ C n := by
    obtain ⟨hpos, hle⟩ := hu0 x
    have h1 : (1 : ℝ) ≤ 1 / u x := (one_le_div hpos).2 hle
    refine ⟨⌊1 / u x⌋₊ - 1, ?_⟩
    rw [show C = _ from rfl, mem_preimage, hz]
    refine ⟨⟨?_, ?_⟩, rfl⟩ <;>
      rw [Nat.cast_sub (Nat.le_floor (by exact_mod_cast h1)), Nat.cast_one]
    · have := (div_lt_iff₀ hpos).1 (Nat.lt_floor_add_one (1 / u x))
      linarith
    · have := (le_div_iff₀ hpos).1 (Nat.floor_le (zero_le_one.trans h1))
      linarith
  rw [← hz]
  refine hT₂ z ?_
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact .inl (.inr (mem_iUnion.2 ⟨n / 2, by rwa [show 2 * (n / 2) + 0 = n by omega]⟩))
  · exact .inr (mem_iUnion.2 ⟨n / 2, by rwa [show 2 * (n / 2) + 1 = n by omega]⟩)

end FloerTheory.BorderedUniqueness

end
