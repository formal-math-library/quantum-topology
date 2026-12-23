/-
The charts of the ends of a four-orbifold over links of isolated points do not matter.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.ExchangedLink

/-!
# Numbers of solutions and the charts of ends over links

Four-dimensional orbifolds have ends whose slices are links of isolated points of the strata.  Two
of them are homeomorphic, the bundles are isomorphic, and the other ends correspond.  The ends over
the links may have different charts.  Then regular data on the two orbifolds have homotopic numbers
of solutions.

## Main result

* `FurtherProofs.Orbifold.ModTwoSlice.exists_orbitBoundary_eq_outerNumber_of_isCovered`: **the
  charts of the ends over links do not matter.**
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold.ModTwoSlice

open OrbifoldSpace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {M₁ : Type*} [TopologicalSpace M₁]
  [OrbifoldSpace I₁ M₁] [T2Space M₁] [SigmaCompactSpace M₁] [MeasurableSpace M₁] [BorelSpace M₁]
  {T₁ : MetricFrame I₁ M₁ 4} {F₁ : QuaternionBundle T₁} {κ ι : Type} [Fintype κ] [Fintype ι]
  {N : κ → ModTwoSlice} {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {ε : κ → ℝ}
  {N₀ : ModTwoSlice} {ν : ℕ} {j : OpenPartialHomeomorph M₁ M}

/-- **The charts of ends over links do not matter.** -/
private theorem haveHomotopicNumbers_of_links (hM : IsCountingSpace I M ν)
    (hM₁ : IsCountingSpace I₁ M₁ ν) (hG : ∀ k, (N k).datum.IsUniformGroup (G k))
    (hN : ∀ k, IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (N k).datum.Slice))ᶜ)
    (hs : j.source = univ) (ht : j.target = univ) {S : Set κ} (L : Finset κ)
    (hL : ∀ i ∈ L, i ∉ S ∧ IsSimpleLink (N i) (G i) ∧ ε i = 1) :
    ∀ {T : MetricFrame I M 4} {F : QuaternionBundle T} {W : F.Ends (fun k => (N k).datum) ε}
      {W₁ : F₁.Ends (fun k => (N k).datum) ε} {U : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]},
      HasFreeEnds W G S → T₁.IsPositive T j → F₁.toMetricBundle.IsCovered F.toMetricBundle j U →
      (∀ x p q, U x (p * q) = U x p * U x q) →
      (∀ k ∉ L, ∃ r, ∀ t y, r < ε k * t → j ((W₁.endAt k).map (t, y)) = (W.endAt k).map (t, y) ∧
        U ((W₁.endAt k).map (t, y)) = .refl ℝ ℍ[ℝ]) →
      (∀ k r, ∃ r', ∀ t y, r' < ε k * t → ∃ s z, r < ε k * s ∧
        j ((W₁.endAt k).map (t, y)) = (W.endAt k).map (s, z)) → HaveHomotopicNumbers W W₁ G := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    intro T F W W₁ U hW hp hU hmul hj _
    choose r hr using fun k => hj k (Finset.notMem_empty k)
    obtain ⟨r', hr'⟩ := (Set.finite_range r).bddAbove
    exact hM.haveHomotopicNumbers_of_endAt_eq hG hN hW hM₁ hs ht hp hU hmul ⟨r', fun k t y h =>
      hr k t y ((hr' (mem_range_self k)).trans_lt h)⟩
  | insert i L hi ih =>
    intro T F W W₁ U hW hp hU hmul hj hn
    obtain ⟨hiS, hi', hεi⟩ := hL i (Finset.mem_insert_self i L)
    obtain ⟨T₂, F₂, W₂, V, r, h1, h2, h3, h4, h5⟩ := W.exists_exchanged W₁ i hs ht hp hU hmul hn
    obtain ⟨c, hrc, hc⟩ : ∃ c, r ≤ c ∧ 0 < c :=
      ⟨max r 1, le_max_left _ _, lt_max_of_lt_right one_pos⟩
    have hm {k : κ} (t : ℝ) : ε k * (t + ε k * c) = ε k * t + c := by
      rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
    have hm' {k : κ} (t : ℝ) : ε k * (t - ε k * c) = ε k * t - c := by
      rw [mul_sub, ← mul_assoc, W.sign_mul_self, one_mul]
    have hy (k) := (N k).connectedSpace.toNonempty
    have hε (k) : ∀ t, ∃ t', t < ε k * t' := fun t => ⟨ε k * (t + 1), by
      rw [← mul_assoc, W.sign_mul_self, one_mul]
      exact lt_add_one t⟩
    have hW₁ : HasFreeEnds W₁ G S := hW.of_map hs ht fun k => by
      obtain ⟨r', hr'⟩ := hn k 0
      obtain ⟨y⟩ := hy k
      obtain ⟨t, ht⟩ := hε k (max r' 0)
      obtain ⟨s, z, hs, h⟩ := hr' t y ((le_max_left _ _).trans_lt ht)
      exact ⟨(t, y), (s, z), (le_max_right _ _).trans_lt ht, hs, h⟩
    have hW₂ : HasFreeEnds W₂ G S := hW.of_map (j := .refl M) rfl rfl fun k => by
      obtain ⟨r', hr'⟩ := hn k 0
      obtain ⟨y⟩ := hy k
      obtain ⟨t, ht⟩ := hε k (max (max r' r) 0)
      have ht' := max_lt_iff.1 ((le_max_left _ _).trans_lt ht)
      by_cases hk : k = i
      · subst hk
        obtain ⟨s, z, hs, h⟩ := hr' t y ht'.1
        exact ⟨(t, y), (s, z), (le_max_right _ _).trans_lt ht, hs, (h5 t y ht'.2).1.trans h⟩
      · exact ⟨(t, y), (t, y), (le_max_right _ _).trans_lt ht, (le_max_right _ _).trans_lt ht,
          (h4 k hk t y ht'.2).1⟩
    have hA : HaveHomotopicNumbers (W.late hc.le) (W₂.late hc.le) G := by
      refine hM.haveHomotopicNumbers_of_isSimpleLink hG hN (hW.late hc.le) hiS hi' hεi h1 h2 h3
        (fun k hk => ⟨0, fun t y h => ?_⟩) fun r₀ => ?_
      · have h6 := h4 k hk (t + ε k * c) y (by rw [hm]; linarith)
        exact ⟨h6.1, (congrArg V h6.1).trans h6.2⟩
      · obtain ⟨r', hr'⟩ := hn i (r₀ + c)
        refine ⟨max r' 0, fun t y h => ?_⟩
        have h' := max_lt_iff.1 h
        obtain ⟨s, z, hs, h6⟩ := hr' (t + ε i * c) y (by rw [hm]; linarith)
        refine ⟨s - ε i * c, z, by rw [hm']; linarith, ?_⟩
        refine (h5 (t + ε i * c) y (by rw [hm]; linarith)).1.trans (h6.trans ?_)
        exact congrArg (fun s => (W.endAt i).map (s, z)) (sub_add_cancel s _).symm
    have hB : HaveHomotopicNumbers (W₂.late hc.le) (W₁.late hc.le) G := by
      refine ih (fun k hk => hL k (Finset.mem_insert_of_mem hk))
        (U := fun x => (U x).trans (V (j x)).symm) (hW₂.late hc.le)
        (by simpa using hp.trans h1.symm) (by simpa using hU.trans h2.symm)
        (fun x p q => (V (j x)).injective (by simp [h3, hmul])) (fun k hk => ?_) fun k r₀ => ?_
      · obtain rfl | hki := eq_or_ne k i
        · refine ⟨0, fun t y h => ?_⟩
          have h6 := h5 (t + ε k * c) y (by rw [hm]; linarith)
          exact ⟨h6.1.symm, (congrArg (fun u => (U _).trans u.symm) h6.2).trans
            (LinearIsometryEquiv.self_trans_symm _)⟩
        · obtain ⟨r', hr'⟩ := hj k (by simp [hk, hki])
          refine ⟨max r' 0, fun t y h => ?_⟩
          have h' := max_lt_iff.1 h
          have h6 := h4 k hki (t + ε k * c) y (by rw [hm]; linarith)
          have h7 := hr' (t + ε k * c) y (by rw [hm]; linarith)
          exact ⟨h7.1.trans h6.1.symm, (congrArg₂ (fun u v : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => u.trans v.symm)
            h7.2 ((congrArg V h7.1).trans h6.2)).trans rfl⟩
      · obtain rfl | hki := eq_or_ne k i
        · refine ⟨max r₀ 0, fun t y h => ⟨t, y, (le_max_left _ _).trans_lt h, ?_⟩⟩
          have h' := max_lt_iff.1 h
          exact (h5 (t + ε k * c) y (by rw [hm]; linarith)).1.symm
        · obtain ⟨r', hr'⟩ := hn k (max (r₀ + c) r)
          refine ⟨r', fun t y h => ?_⟩
          obtain ⟨s, z, hs, h6⟩ := hr' (t + ε k * c) y (by rw [hm]; linarith)
          have hs' := max_lt_iff.1 hs
          refine ⟨s - ε k * c, z, by rw [hm']; linarith,
            h6.trans ((h4 k hki s z hs'.2).1.symm.trans ?_)⟩
          exact congrArg (fun s => (W₂.endAt k).map (s, z)) (sub_add_cancel s _).symm
    exact (hM.haveHomotopicNumbers_late hG hN hW hc.le).trans (hA.trans (hB.trans
      (hM₁.haveHomotopicNumbers_late hG hN hW₁ hc.le).symm (hW₁.exists_isCountDatum_late hG hc))
        (hW₂.exists_isCountDatum_late hG hc)) (hW.exists_isCountDatum_late hG hc)

/-- **The charts of the ends over links do not matter.** -/
theorem exists_orbitBoundary_eq_outerNumber_of_isCovered {C : Set M} {C₁ : Set M₁}
    {P : Family F Unit} {P₁ : Family F₁ Unit}
    {W : F.Ends (Sum.elim (fun k => (N k).datum) fun _ : ι => N₀.datum) (Sum.elim ε fun _ => 1)}
    {W₁ : F₁.Ends (Sum.elim (fun k => (N k).datum) fun _ : ι => N₀.datum) (Sum.elim ε fun _ => 1)}
    {U : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    [SimplyConnectedSpace (Cover (𝓡 3) N₀.datum.Slice)] {s₀ : Finset (Move (𝓡 3) N₀.datum.Slice)}
    (hs₀ : IsUniformized (univ : Set (Cover (𝓡 3) N₀.datum.Slice)) s₀) (hN₀ : N₀.IsLink)
    (hν : 1 < ν) (hM : HasIndexStep ν I M) (hM₁ : HasIndexStep ν I₁ M₁) (hMs : IsSharp I M)
    (hMs₁ : IsSharp I₁ M₁) (hMc : ∀ x : M, HasSignChart 4 I x)
    (hMc₁ : ∀ x : M₁, HasSignChart 4 I₁ x) (hMi : ∀ x : M, ¬IsClopenOnStrata I {x})
    (hMi₁ : ∀ x : M₁, ¬IsClopenOnStrata I₁ {x})
    (hMe : ∀ S : Set M, IsClopen S → S.Nonempty →
      ∃ k p, 0 < ε k * p.1 ∧ (W.endAt (.inl k)).map p ∈ S)
    (hMC : ∀ S, IsClopenOnStrata I S → (S ∩ C).Nonempty → ∃ y ∈ S, 0 < W.time y)
    (hMC₁ : ∀ S, IsClopenOnStrata I₁ S → (S ∩ C₁).Nonempty → ∃ y ∈ S, 0 < W₁.time y)
    (hG : ∀ k, (N k).datum.IsSymmetryGroup (G k)) (hGd : ∀ k, (N k).datum.IsDetected (G k))
    (hN : ∀ k, IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (N k).datum.Slice))ᶜ)
    (hN₀' : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) N₀.datum.Slice))ᶜ)
    -- the map
    (hs : j.source = univ) (ht : j.target = univ) (hp : T₁.IsPositive T j)
    (hU : F₁.toMetricBundle.IsCovered F.toMetricBundle j U)
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hj : ∀ k t y, 0 < ε k * t →
      j ((W₁.endAt (.inl k)).map (t, y)) = (W.endAt (.inl k)).map (t, y) ∧
        U ((W₁.endAt (.inl k)).map (t, y)) = .refl ℝ ℍ[ℝ])
    (hι : ∀ i r, ∃ r', ∀ t y, r' < t → ∃ s z, r < s ∧
      j ((W₁.endAt (.inr i)).map (t, y)) = (W.endAt (.inr i)).map (s, z))
    -- the data
    (hP : IsRegularDatum P (N := outerSlice N N₀) W (outerGroups _ G) C)
    (hP₁ : IsRegularDatum P₁ (N := outerSlice N N₀) W₁ (outerGroups _ G) C₁) (t) :
    ∃ f, ∀ s, (W.outerNumber G P s t : ZMod 2) + W₁.outerNumber G P₁ s t =
      orbitBoundary G ε f s := by
  classical
  obtain ⟨f, hf⟩ := haveHomotopicNumbers_of_links (N := outerSlice N N₀)
    (G := outerGroups (fun _ => N₀.datum) G) (ε := Sum.elim ε fun _ => 1) (W := W) (W₁ := W₁)
    (U := U) ⟨hν, hM, hMs, hMi, hMc⟩ ⟨hν, hM₁, hMs₁, hMi₁, hMc₁⟩
    (Sum.rec (fun k => (hG k).isUniformGroup) fun _ => hN₀.isUniformGroup)
    (Sum.rec hN fun _ => hN₀') hs ht (Finset.univ.image Sum.inr)
    (fun k hk => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hk
      exact ⟨fun ⟨_, h⟩ => Sum.inl_ne_inr h,
        ⟨hN₀, rfl, ‹SimplyConnectedSpace (Cover (𝓡 3) N₀.datum.Slice)›, s₀, hs₀⟩, rfl⟩)
    (S := range Sum.inl) (fun S hS hne => let ⟨k, p, hp, hpS⟩ := hMe S hS hne
      ⟨.inl k, ⟨k, rfl⟩, hG k, hGd k, p, hp, hpS⟩) hp hU hmul (fun k hk => by
        rcases k with k | i
        · exact ⟨0, hj k⟩
        · exact (hk (Finset.mem_image_of_mem _ (Finset.mem_univ i))).elim) (fun k r => by
        rcases k with k | i
        · exact ⟨max r 0, fun t y h => ⟨t, y, (le_max_left _ _).trans_lt h,
            (hj k t y ((le_max_right _ _).trans_lt h)).1⟩⟩
        · obtain ⟨r', hr'⟩ := hι i r
          refine ⟨r', fun t y h => ?_⟩
          obtain ⟨s, z, hs, h1⟩ := hr' t y (h.trans_eq (one_mul t))
          exact ⟨s, z, hs.trans_eq (one_mul s).symm, h1⟩) ⟨hP, hMC⟩ ⟨hP₁, hMC₁⟩
  exact ⟨fun s => f fun k => k.rec s t, fun s =>
    (hf _).trans (orbitBoundary_outerGroups hN₀ _ s t)⟩

end FurtherProofs.Orbifold.ModTwoSlice
