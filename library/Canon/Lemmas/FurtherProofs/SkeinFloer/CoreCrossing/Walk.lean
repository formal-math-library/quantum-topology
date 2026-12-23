/-
The skeins which vanish when the core of a tube is filled in are spanned by core crossings.
-/
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoreCrossing.Classes
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoreCrossing.GeneralPosition
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoreCrossing.Strand

/-!
# The kernel of filling in the core of a tube

Let `c` be the core of a tube in a closed oriented three-manifold `M`.  The skeins of the complement
of `c` which vanish in `M` are the combinations of the differences of core crossings
(`FurtherProofs.SkeinFloer.IsCoreCrossing`).

By the presentation of the skein module of `M` off two circles
(`Skein.SkeinModule.surjective_and_ker_map_val_compl_circles`), with `c` and a parallel circle as
the two circles, it is enough to compare, for a framed link which misses both, the link with its
image under the push of the parallel circle to `c`.  The push crosses the strands of the link which pass
through the annulus between the circles, one after the other.

## Main results

* `FurtherProofs.SkeinFloer.setClass_sub_setClass_tubePush_mem`: the comparison.
* `FurtherProofs.SkeinFloer.mem_coreCrossingSpan_of_map_eq_zero`: the kernel.
-/

open Set Function Metric TopologicalSpace Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {π : EuclideanSpace ℝ (Fin 3) → M} {η : ℝ} {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-- A cut-off function of the plane, equal to `1` on the unit ball. -/
def planeBump : ContDiffBump (0 : ℝ × ℝ) :=
  ⟨1, 2, one_pos, one_lt_two⟩

/-- The push of the parallel circle at the distance `η` towards the core of the tube. -/
def tubePush (π : EuclideanSpace ℝ (Fin 3) → M) (η : ℝ) : ℝ → M → M :=
  tubeMove π planeBump (η, 0)

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- At the time `u` the circle at the distance `u η` is on the core. -/
theorem tubePush_mem_tubeCircle_iff (hfib : ∀ x y, π x = π y ↔ x - y ∈ tubeLattice)
    (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (x : M) :
    tubePush π η u x ∈ tubeCircle π 0 ↔ x ∈ tubeCircle π (u * η) := by
  rw [tubePush, tubeMove_mem_tubeCircle_iff hfib]
  have h1 : ∀ z : ℝ × ℝ, ‖z‖ ≤ 1 → planeBump z = 1 := fun z hz =>
    planeBump.one_of_mem_closedBall (by rwa [mem_closedBall, dist_zero_right])
  constructor
  · rintro ⟨p, rfl, hp1, hp2⟩
    simp only [mul_zero, sub_zero] at hp1 hp2
    refine ⟨p, ⟨?_, hp2⟩, rfl⟩
    have h2 : p 1 = u * planeBump (p 1, p 2) * η := sub_eq_zero.1 hp1
    have h3 : |p 1| ≤ 1 := by
      have h4 : 0 ≤ planeBump (p 1, p 2) := planeBump.nonneg
      have h5 : planeBump (p 1, p 2) ≤ 1 := planeBump.le_one
      rw [h2, abs_of_nonneg (mul_nonneg (mul_nonneg hu.1 h4) hη.1.le)]
      have h6 : u * planeBump (p 1, p 2) ≤ 1 := mul_le_one₀ hu.2 h4 h5
      exact (mul_le_of_le_one_left hη.1.le h6).trans (hη.2.trans (by norm_num))
    rw [h2, h1 _ (by rw [hp2, Prod.norm_mk, norm_zero, Real.norm_eq_abs]; simpa using h3), mul_one]
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    refine ⟨p, rfl, ?_, by simp [hp2]⟩
    have h3 : |u * η| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg hu.1 hη.1.le)]
      exact mul_le_one₀ hu.2 hη.1.le (hη.2.trans (by norm_num))
    rw [hp1, hp2, h1 _ (by rw [Prod.norm_mk, norm_zero, Real.norm_eq_abs]; simpa using h3), mul_one,
      sub_self]

variable [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M} {U₀ U₁ : Opens M}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- The comparison for a family of bands whose cores miss the wall: the push is an isotopy. -/
theorem setClass_tubePush_eq (hΨ : IsInteriorDiffeotopy I (tubePush π η))
    (hfib : ∀ x y, π x = π y ↔ x - y ∈ tubeLattice) (hη : η ∈ Ioc (0 : ℝ) (1 / 2))
    (hU₀ : (U₀ : Set M) = (tubeCircle π 0)ᶜ) (hU₁ : (U₁ : Set M) = (tubeCircle π η)ᶜ)
    (hb : IsBandFamily I b) (hb₀ : bandSet b ⊆ U₀) (hb₁ : bandSet b ⊆ U₁)
    (hw : ∀ i s, b i (s, 0) ∉ tubeWall π η) :
    setClass o U₀ R A (tubePush π η 1 '' bandSet b) = setClass o U₀ R A (bandSet b) := by
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine setClass_image_of_isInteriorDiffeotopy hΨ hb hb₀ ?_ fun u hu i s => ?_
  · rintro _ ⟨x, hx, rfl⟩
    have h1 := hb₁ hx
    rw [hU₁] at h1
    rw [hU₀, mem_compl_iff, tubePush_mem_tubeCircle_iff hfib hη hu1, one_mul]
    exact h1
  · rw [← SetLike.mem_coe, hU₀, mem_compl_iff, tubePush_mem_tubeCircle_iff hfib hη hu]
    rintro ⟨p, ⟨hp1, hp2⟩, hp⟩
    refine hw i s ⟨p, ⟨?_, hp2⟩, hp⟩
    rw [hp1]
    exact ⟨mul_nonneg hu.1 hη.1.le, mul_le_of_le_one_left hη.1.le hu.2⟩

omit [T2Space M] in
/-- The push carries the complement of the parallel circle into the complement of the core. -/
theorem tubePush_mem_of_mem (hfib : ∀ x y, π x = π y ↔ x - y ∈ tubeLattice)
    (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) (hU₀ : (U₀ : Set M) = (tubeCircle π 0)ᶜ)
    (hU₁ : (U₁ : Set M) = (tubeCircle π η)ᶜ) : ∀ x ∈ U₁, tubePush π η 1 x ∈ U₀ := by
  intro x hx
  rw [← SetLike.mem_coe, hU₁, mem_compl_iff] at hx
  rwa [← SetLike.mem_coe, hU₀, mem_compl_iff,
    tubePush_mem_tubeCircle_iff hfib hη (right_mem_Icc.2 zero_le_one), one_mul]

/-- Two framed links with the same class in the complement of the parallel circle have pushes with
the same class in the complement of the core. -/
theorem setClass_tubePush_congr (hfib : ∀ x y, π x = π y ↔ x - y ∈ tubeLattice)
    (hΨ : IsInteriorDiffeotopy I (tubePush π η)) (hΨo : o.Preserves o (tubePush π η 1))
    (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) (hU₀ : (U₀ : Set M) = (tubeCircle π 0)ᶜ)
    (hU₁ : (U₁ : Set M) = (tubeCircle π η)ᶜ) {b' : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hb₁ : bandSet b ⊆ U₁) (hb' : IsBandFamily I b') (hb₁' : bandSet b' ⊆ U₁)
    (h : setClass o U₁ R A (bandSet b) = setClass o U₁ R A (bandSet b')) :
    setClass o U₀ R A (tubePush π η 1 '' bandSet b) =
      setClass o U₀ R A (tubePush π η 1 '' bandSet b') := by
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hVU := tubePush_mem_of_mem hfib hη hU₀ hU₁
  rw [← map_setClass (hΨ.contMDiff_apply 1) (hΨ.injective 1 hu1) hΨo hVU hb hb₁, h,
    map_setClass (hΨ.contMDiff_apply 1) (hΨ.injective 1 hu1) hΨo hVU hb' hb₁']

/-- The crossings of the cores with the wall, in one period of the bands. -/
def wallCrossings (π : EuclideanSpace ℝ (Fin 3) → M) (η : ℝ) (b : Fin n → ℝ × ℝ → M) :
    Set (Fin n × ℝ) :=
  {q | q.2 ∈ Ico (0 : ℝ) 1 ∧ b q.1 (q.2, 0) ∈ tubeWall π η}

/-- **The comparison for bands in general position.**  If the cores cross the wall transversally,
the push of the parallel circle to the core of the tube changes the class of the framed link by
differences of core crossings: one for each crossing with the wall. -/
theorem setClass_sub_setClass_tubePush_mem_of_transverse (hE : Module.finrank ℝ E = 3)
    (hπ : IsLatticeCover I π tubeLattice)
    (hΨ : IsInteriorDiffeotopy I (tubePush π η)) (hΨo : o.Preserves o (tubePush π η 1))
    (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) (hU₀ : (U₀ : Set M) = (tubeCircle π 0)ᶜ)
    (hU₁ : (U₁ : Set M) = (tubeCircle π η)ᶜ) (N : ℕ) (b : Fin n → ℝ × ℝ → M)
    (hb : IsBandFamily I b) (hb₀ : bandSet b ⊆ U₀) (hb₁ : bandSet b ⊆ U₁)
    (htr : ∀ i s, b i (s, 0) ∈ tubeWall π η →
      deriv (fun r => (tubeNormal π (b i (r, 0))).2) s ≠ 0)
    (hN : (wallCrossings π η b).ncard ≤ N) :
    setClass o U₀ R A (bandSet b) - setClass o U₀ R A (tubePush π η 1 '' bandSet b) ∈
      coreCrossingSpan o U₀ R A π := by
  have hfib := hπ.2.2.2
  have hfract : ∀ {b : Fin n → ℝ × ℝ → M}, IsBandFamily I b → ∀ i s,
      b i (Int.fract s, 0) = b i (s, 0) := by
    intro b hb i s
    have h := apply_add_int_of_periodic (f := b i) (hb.2.1 i) (-⌊s⌋) s 0
    rw [← h, Int.fract]
    push_cast
    ring_nf
  have hfin : ∀ {b : Fin n → ℝ × ℝ → M}, IsBandFamily I b → (∀ i s, b i (s, 0) ∈ tubeWall π η →
      deriv (fun r => (tubeNormal π (b i (r, 0))).2) s ≠ 0) → (wallCrossings π η b).Finite :=
    fun hb htr => (finite_wall_crossings hπ
      (fun i => (hb.1 i).continuous.comp (by fun_prop)) htr).subset
        fun q hq => ⟨Ico_subset_Icc_self hq.1, hq.2⟩
  have hempty : ∀ {b : Fin n → ℝ × ℝ → M}, IsBandFamily I b → wallCrossings π η b = ∅ →
      ∀ i s, b i (s, 0) ∉ tubeWall π η := by
    intro b hb h0 i s hs
    have : (i, Int.fract s) ∈ wallCrossings π η b :=
      ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, by rwa [hfract hb]⟩
    rw [h0] at this
    exact this
  induction N generalizing b with
  | zero =>
    -- no crossings
    rw [setClass_tubePush_eq hΨ hfib hη hU₀ hU₁ hb hb₀ hb₁ (hempty hb
      ((ncard_eq_zero (hfin hb htr)).1 (Nat.le_zero.1 hN))), sub_self]
    exact Submodule.zero_mem _
  | succ N ih =>
    rcases (wallCrossings π η b).eq_empty_or_nonempty with h0 | hne
    · rw [setClass_tubePush_eq hΨ hfib hη hU₀ hU₁ hb hb₀ hb₁ (hempty hb h0), sub_self]
      exact Submodule.zero_mem _
    -- the crossing nearest to the core
    obtain ⟨⟨i₀, s₀⟩, ⟨hs₀, hW⟩, hmin⟩ := exists_min_image (wallCrossings π η b)
      (fun q => (tubeNormal π (b q.1 (q.2, 0))).1) (hfin hb htr) hne
    obtain ⟨p, ⟨hp1, hp2⟩, hp⟩ := hW
    have hp' : b i₀ (s₀, 0) = π !₂[p 0, p 1, 0] := by
      rw [← hp]
      congr 1
      ext j
      fin_cases j
      · simp
      · simp
      · simpa using hp2
    have hx₀ : p 1 ∈ Ioo 0 η := by
      have hmem : b i₀ (s₀, 0) ∈ bandSet b := ⟨i₀, s₀, 0, by simp, rfl⟩
      have h1 := hb₀ hmem
      have h2 := hb₁ hmem
      rw [hU₀, mem_compl_iff] at h1
      rw [hU₁, mem_compl_iff] at h2
      exact ⟨lt_of_le_of_ne hp1.1 fun h => h1 ⟨p, ⟨h.symm, hp2⟩, hp⟩,
        lt_of_le_of_ne hp1.2 fun h => h2 ⟨p, ⟨h, hp2⟩, hp⟩⟩
    obtain ⟨b', hb', hb₀', hb₁', hX, h₁, hoff, hcore⟩ := exists_crossed_strand o hE hπ hU₀ hU₁ R A
      hb hb₀ hb₁ hx₀ hp' (htr i₀ s₀ ⟨p, ⟨hp1, hp2⟩, hp⟩) fun i s x hx hs => by
        have h1 : b i (Int.fract s, 0) = π !₂[p 0, x, 0] := by
          rw [← hs]
          exact hfract hb i s
        have h2 := hmin (i, Int.fract s) ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, _,
          ⟨⟨by simpa using hx.1, by simpa using hx.2.le.trans hp1.2⟩, by simp⟩, h1.symm⟩
        simp only at h2
        rw [h1, hp', tubeNormal_apply hfib, tubeNormal_apply hfib] at h2
        exact absurd hx.2 (not_lt.2 (by simpa using h2))
    have htr' : ∀ i s, b' i (s, 0) ∈ tubeWall π η →
        deriv (fun r => (tubeNormal π (b' i (r, 0))).2) s ≠ 0 := by
      intro i s hs
      have h2 := hcore i s hs
      have h3 : b' i (s, 0) = b i (s, 0) := h2.eq_of_nhds
      have h4 : (fun r => (tubeNormal π (b' i (r, 0))).2) =ᶠ[𝓝 s]
          fun r => (tubeNormal π (b i (r, 0))).2 := by
        filter_upwards [h2] with r hr
        rw [hr]
      rw [h4.deriv_eq]
      exact htr i s (h3 ▸ hs)
    have hsub : wallCrossings π η b' ⊆ wallCrossings π η b \ {(i₀, s₀)} := by
      rintro ⟨i, s⟩ ⟨hs, hsW⟩
      have h3 : b' i (s, 0) = b i (s, 0) := (hcore i s hsW).eq_of_nhds
      refine ⟨⟨hs, by simpa [h3] using hsW⟩, ?_⟩
      rintro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact hoff hsW
    have hcard : (wallCrossings π η b').ncard ≤ N := by
      have h2 := ncard_le_ncard hsub ((hfin hb htr).subset sdiff_subset)
      rw [ncard_sdiff_singleton_of_mem (show (i₀, s₀) ∈ wallCrossings π η b from
        ⟨hs₀, p, ⟨hp1, hp2⟩, hp⟩)] at h2
      omega
    have h2 := ih b' hb' hb₀' hb₁' htr' hcard
    rw [← setClass_tubePush_congr hfib hΨ hΨo hη hU₀ hU₁ hb hb₁ hb' hb₁' h₁] at h2
    have h3 := Submodule.add_mem _ hX h2
    rwa [sub_add_sub_cancel] at h3

/-- **Comparison of a framed link with its push.**  For a framed link which misses the core of the
tube and a parallel circle, the push of the parallel circle to the core changes the class, in the
complement of the core, by differences of core crossings. -/
theorem setClass_sub_setClass_tubePush_mem (hE : Module.finrank ℝ E = 3)
    (hπ : IsLatticeCover I π tubeLattice)
    (hΨ : IsInteriorDiffeotopy I (tubePush π η)) (hΨo : o.Preserves o (tubePush π η 1))
    (hη : η ∈ Ioc (0 : ℝ) (1 / 2)) (hU₀ : (U₀ : Set M) = (tubeCircle π 0)ᶜ)
    (hU₁ : (U₁ : Set M) = (tubeCircle π η)ᶜ)
    (hb : IsBandFamily I b) (hb₀ : bandSet b ⊆ U₀) (hb₁ : bandSet b ⊆ U₁) :
    setClass o U₀ R A (bandSet b) - setClass o U₀ R A (tubePush π η 1 '' bandSet b) ∈
      coreCrossingSpan o U₀ R A π := by
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hmem₀ : ∀ x ∈ bandSet b, x ∉ tubeCircle π 0 := fun x hx => by
    have := hb₀ hx
    rwa [hU₀] at this
  have hmem₁ : ∀ x ∈ bandSet b, x ∉ tubeCircle π η := fun x hx => by
    have := hb₁ hx
    rwa [hU₁] at this
  have hcore : ∀ i s, b i (s, 0) ∈ bandSet b := fun i s => ⟨i, s, 0, by simp, rfl⟩
  obtain ⟨Φ, hΦ, hfix, htr⟩ := exists_wall_transverse hE hπ hη.1 hb
    (fun i s => hmem₀ _ (hcore i s)) (fun i s => hmem₁ _ (hcore i s))
  have hΦ₀ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ bandSet b, Φ u x ∈ U₀ := fun u hu x hx => by
    rw [← SetLike.mem_coe, hU₀, mem_compl_iff, hfix u hu 0 (Or.inl rfl)]
    exact hmem₀ x hx
  have hΦ₁ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ bandSet b, Φ u x ∈ U₁ := fun u hu x hx => by
    rw [← SetLike.mem_coe, hU₁, mem_compl_iff, hfix u hu η (Or.inr rfl)]
    exact hmem₁ x hx
  have hb' := isBandFamily_comp_of_isInteriorDiffeotopy hΦ hb hu1
  have he : bandSet (fun i p => Φ 1 (b i p)) = Φ 1 '' bandSet b := bandSet_comp (Φ 1) b
  have h₀ : setClass o U₀ R A (Φ 1 '' bandSet b) = setClass o U₀ R A (bandSet b) :=
    setClass_image_of_isInteriorDiffeotopy hΦ hb hb₀ (image_subset_iff.2 (hΦ₀ 1 hu1))
      fun u hu i s => hΦ₀ u hu _ (hcore i s)
  have h₁ : setClass o U₁ R A (Φ 1 '' bandSet b) = setClass o U₁ R A (bandSet b) :=
    setClass_image_of_isInteriorDiffeotopy hΦ hb hb₁ (image_subset_iff.2 (hΦ₁ 1 hu1))
      fun u hu i s => hΦ₁ u hu _ (hcore i s)
  have hb₀' : bandSet (fun i p => Φ 1 (b i p)) ⊆ U₀ := he ▸ image_subset_iff.2 (hΦ₀ 1 hu1)
  have hb₁' : bandSet (fun i p => Φ 1 (b i p)) ⊆ U₁ := he ▸ image_subset_iff.2 (hΦ₁ 1 hu1)
  rw [← he] at h₀ h₁
  rw [← h₀, ← setClass_tubePush_congr hπ.2.2.2 hΨ hΨo hη hU₀ hU₁ hb' hb₁' hb hb₁ h₁]
  exact setClass_sub_setClass_tubePush_mem_of_transverse hE hπ hΨ hΨo hη hU₀ hU₁ _ _ hb' hb₀'
    hb₁' htr le_rfl

end FurtherProofs.SkeinFloer
