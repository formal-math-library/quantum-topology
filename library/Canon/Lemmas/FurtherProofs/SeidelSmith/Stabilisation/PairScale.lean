import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.Crossings
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.PairMotions
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.LinkInverse
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ProductLinks

/-!
# The size of a small pair

The bundles of spheres over two close points are linked when the distance of these points changes,
and the grading does not change.

## Main results

* `SeidelSmith.eventually_areScaled`: the distance changes by a bounded factor.
* `SeidelSmith.exists_areScaled`: it changes between any two small values.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Filter Function Matrix Metric Set Topology
open FurtherProofs.SeidelSmith SymplecticKhovanov
open scoped ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

/-- A path of submanifolds at another speed. -/
theorem IsPotentialPath.comp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
    {F : ℝ → Set E} {Φ : ℝ → E → ℝ} {L : Set E} {f : ℝ → E → E} (h : IsPotentialPath d F Φ L f)
    {ι : ℝ → ℝ} (hι : ContDiff ℝ ∞ ι) (h0 : ι 0 = 0) (hι' : MapsTo ι (Icc 0 1) (Icc 0 1)) :
    IsPotentialPath d (fun s => F (ι s)) (fun s => Φ (ι s)) L fun s => f (ι s) := by
  obtain ⟨k, hk, he⟩ := h.exact
  have h1 : ContDiff ℝ ∞ fun q : ℝ × E => (ι q.1, q.2) :=
    (hι.comp contDiff_fst).prodMk contDiff_snd
  exact ⟨h.isCompact, h.isSubmanifold, h.contDiff.comp h1, fun y hy => by rw [h0, h.zero y hy],
    fun r hr => h.mapsTo _ (hι' hr), fun r hr => h.injOn _ (hι' hr),
    fun r hr => h.injective_fderiv _ (hι' hr), fun s => k (ι s), hk.comp h1,
    fun r hr => he _ (hι' hr)⟩

variable {n : ℕ} {c : Fin (2 * n) → ℂ} {A : Set (Slice n)} {a : Slice n → ℝ}

/-- The tuples with a pair whose size moves. -/
def scaledPair (c : Fin (2 * n) → ℂ) (t t' s : ℝ) : Fin (2 * (n + 1)) → ℂ :=
  insertPair c (-((1 - s) * t + s * t' : ℝ) : ℂ) ((1 - s) * t + s * t' : ℝ)

theorem scaledPair_zero (c : Fin (2 * n) → ℂ) (t t' : ℝ) :
    scaledPair c t t' 0 = insertPair c (-t : ℂ) t := by
  simp [scaledPair]

theorem scaledPair_one (c : Fin (2 * n) → ℂ) (t t' : ℝ) :
    scaledPair c t t' 1 = insertPair c (-t' : ℂ) t' := by
  simp [scaledPair]

theorem contDiff_scaledPair (c : Fin (2 * n) → ℂ) (t t' : ℝ) :
    ContDiff ℝ ∞ (scaledPair c t t') := by
  have h : ContDiff ℝ ∞ fun s : ℝ => (1 - s) * t + s * t' := by fun_prop
  exact contDiff_insertPair contDiff_const (Complex.ofRealCLM.contDiff.comp h).neg
    (Complex.ofRealCLM.contDiff.comp h)

/-- The bundles of spheres for the sizes `η` and `η'` of the pair are linked, with the same
gradings. -/
def AreScaled (c : Fin (2 * n) → ℂ) (A : Set (Slice n)) (a : Slice n → ℝ) (η η' : ℝ) : Prop :=
  ∀ ⦃x y : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ⦄ ⦃p : Path x y⦄,
    HasTrace (scaledPair c η η') p → ∀ ⦃b : Slice (n + 1) → ℝ⦄ ⦃α : ℝ⦄, IsSumGrading c η A a α b →
      ∃ b', LinkedAlong p (productSphere c η A) b (productSphere c η' A) b' ∧
        IsSumGrading c η' A a α b'

/-- The pair changes its size by a bounded factor. -/
theorem eventually_areScaled (hn : 1 ≤ n) (hc : Injective c) (h0 : ∀ k, c k ≠ 0)
    (hA : IsExactPath (2 * n) (fun _ => fibre n c) A fun _ => id)
    (ha : IsGrading (fibreVolume n) A a) {κ : ℝ} (hκ : -1 < κ) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ η' : ℝ, η' = η * (1 + κ * σ) →
      AreScaled c A a η η' := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → ℝ, ∀ s, ρ s = 1 + κ * s := ⟨_, fun _ => rfl⟩
  have hρ' : ContDiff ℝ ∞ ρ := by
    rw [funext hρ]
    fun_prop
  have hρ0 : ∀ s ∈ Icc (0 : ℝ) 1, ρ s ≠ 0 := fun s hs => by
    have h1 : 0 ≤ s * (1 + κ) := mul_nonneg hs.1 (by linarith)
    rw [hρ]
    rintro h2
    obtain rfl : s = 1 := by linarith [hs.2]
    linarith
  filter_upwards [eventually_isPotentialPath_bundlePoint (c := fun _ => c) (φ := fun _ => 0) hρ'
    contDiff_const hρ0 hn contDiff_const (fun _ _ => ⟨hc, h0⟩) hA, self_mem_nhdsWithin] with η
      ⟨Φ, e, hΦ, he, hee⟩ hη σ hσ η' hη' x y p hp b α hb
  have hv : ∀ s, (η * pairVector ρ (fun _ => 0) s : ℂ) = (η * (1 + κ * s) : ℝ) := fun s => by
    simp [pairVector, hρ]
  have hv0 : (η * pairVector ρ (fun _ => 0) 0 : ℂ) = η := by simp [hv]
  have hι : MapsTo (fun s : ℝ => σ * s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨mul_nonneg hσ.1 hs.1, mul_le_one₀ hσ.2 hs.1 hs.2⟩
  have hι' : ContDiff ℝ ∞ fun s : ℝ => σ * s := by fun_prop
  have hp' : HasTrace (fun s => movingPair (fun _ => c) ρ (fun _ => 0) (σ * s, η)) p := by
    simp only [movingPair, hv]
    unfold scaledPair at hp
    convert hp using 3 with s <;> rw [hη'] <;> push_cast <;> ring
  rw [← hv0] at hb
  obtain ⟨Θ, b', hΘ, hΘ0, hb', hL⟩ := (he.comp hι' (mul_zero σ) hι).exists_linkedAlong (by omega)
    ((contDiff_movingPair hρ' contDiff_const contDiff_const).comp (hι'.prodMk contDiff_const)) hp'
    (hΦ.comp hι' hι) (by rw [image_bundlePoint]; exact hb.1)
  have hee' : ∀ s, ∀ z ∈ A ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      e s (bundlePoint (fun _ => c) ρ (fun _ => 0) η 0 z) =
        bundlePoint (fun _ => c) ρ (fun _ => 0) η s z := hee
  have hS : ∀ s, e s '' (bundlePoint (fun _ => c) ρ (fun _ => 0) η 0 '' A ×ˢ sphere 0 1) =
      bundlePoint (fun _ => c) ρ (fun _ => 0) η s '' A ×ˢ sphere 0 1 := fun s => by
    rw [image_image]
    exact image_congr (hee' s)
  have hA' : A ⊆ fibre n c := fun Q hQ => hA.mapsTo 0 (left_mem_Icc.2 zero_le_one) hQ
  have hph : ∀ z ∈ A ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ r ∈ Icc (0 : ℝ) 1,
      Circle.exp (2 * Real.pi * Θ (bundlePoint (fun _ => c) ρ (fun _ => 0) η 0 z) r) =
        productPhase n * Circle.exp (2 * Real.pi * (a z.1 + 0)) := fun z hz r hr => by
    have h2 := hΘ.hasSquaredPhase _ (mem_image_of_mem _ hz) r hr
    rw [hS, hee' _ z hz] at h2
    exact phase_bundlePoint hn (ne_of_gt hη) (hρ0 _ (hι hr)) (hp' ⟨r, hr⟩).1 hc hA' hz
      (ha.2 z.1 hz.1) h2
  -- the grading does not change
  have hd := hΘ.abs_sub_le (g := fun y _ => b y) (ε := 0) ((hb.1.1.comp continuousOn_fst
    fun q hq => image_bundlePoint (c := fun _ => c) η 0 A ▸ hq.1)) (by norm_num)
    (fun y hy => (hΘ0 y hy).symm) (by
      rintro _ ⟨z, hz, rfl⟩ r hr
      refine ⟨0, abs_zero.le, ?_⟩
      have h1 := hΘ.hasSquaredPhase _ (mem_image_of_mem _ hz) r hr
      rwa [hph z hz r hr, ← hph z hz 0 (left_mem_Icc.2 zero_le_one), hΘ0 _ (mem_image_of_mem _ hz),
        ← add_zero (b _)] at h1)
  have hv1 : (η * pairVector ρ (fun _ => 0) σ : ℂ) = η' := by rw [hv, hη']
  simp only [mul_one, hS] at hb' hL
  rw [image_bundlePoint, image_bundlePoint, hv0, hv1] at hL
  refine ⟨b', hL, hL.isGrading, fun Q hQ N hN ht hN' => ?_⟩
  obtain ⟨v, hv, rfl⟩ := exists_pauli_eq hN ht hN'
  have hz : (Q, v) ∈ A ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨hQ, hv⟩
  have h1 := hb' _ (mem_image_of_mem _ hz)
  have h2 := hd _ (mem_image_of_mem _ hz) 1 (right_mem_Icc.2 zero_le_one)
  rw [hee' σ _ hz, sub_eq_zero.1 (abs_nonpos_iff.1 h2), bundlePoint, pairMatrix, hv1] at h1
  exact h1.trans (hb.2 Q hQ (pauli v) (conjTranspose_pauli v) (trace_pauli v) (pauli_mul_self hv))

/-- The size of the pair may be changed in two steps. -/
theorem exists_hasTrace_scaledPair {I : Set ℝ} (hI : Convex ℝ I)
    (hi : ∀ t ∈ I, Injective (insertPair c (-t : ℂ) t)) {t₁ t₂ t₃ : ℝ} (h1 : t₁ ∈ I) (h2 : t₂ ∈ I)
    (h3 : t₃ ∈ I) {x z : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ} {p : Path x z}
    (hp : HasTrace (scaledPair c t₁ t₃) p) :
    ∃ (y : _) (q : Path x y) (r : Path y z), HasTrace (scaledPair c t₁ t₂) q ∧
      HasTrace (scaledPair c t₂ t₃) r ∧ (q.trans r).Homotopic p := by
  let S : Set (Fin (2 * (n + 1)) → ℂ) := (fun t : ℝ => insertPair c (-t : ℂ) t) '' I
  have hS : Convex ℝ S := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ r s hr hs hrs
    refine ⟨r • t + s • t', hI ht ht' hr hs hrs, funext fun k => ?_⟩
    have h1 : (r : ℂ) + s = 1 := by exact_mod_cast hrs
    simp only [Pi.add_apply, Pi.smul_apply, insertPair]
    split_ifs
    · simp only [Complex.real_smul]
      linear_combination -c _ * h1
    · simp
      ring
    · simp
    · simp only [Complex.real_smul]
      linear_combination -c _ * h1
  have hγ : ∀ t ∈ I, ∀ t' ∈ I, ∀ s ∈ Icc (0 : ℝ) 1, scaledPair c t t' s ∈ S :=
    fun t ht t' ht' s hs => ⟨_, hI ht ht' (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s), rfl⟩
  have hSi : ∀ w ∈ S, Injective w := by
    rintro _ ⟨t, ht, rfl⟩
    exact hi t ht
  have hc : ∀ t t', Continuous (scaledPair c t t') := fun t t' =>
    (contDiff_scaledPair c t t').continuous
  have hx := hp 0
  have hz := hp 1
  rw [Path.source, Icc.coe_zero, scaledPair_zero] at hx
  rw [Path.target, Icc.coe_one, scaledPair_one] at hz
  obtain ⟨y, hy⟩ : ∃ y, IsConfigurationOf (insertPair c (-t₂ : ℂ) t₂) y := ⟨_, hi t₂ h2, rfl⟩
  obtain ⟨q, hq⟩ := exists_hasTrace (hc t₁ t₂) (fun s hs => hSi _ (hγ t₁ h1 t₂ h2 s hs))
    (by rwa [scaledPair_zero]) (by rwa [scaledPair_one])
  obtain ⟨r, hr⟩ := exists_hasTrace (hc t₂ t₃) (fun s hs => hSi _ (hγ t₂ h2 t₃ h3 s hs))
    (by rwa [scaledPair_zero]) (by rwa [scaledPair_one])
  have := hS.contractibleSpace ⟨_, mem_image_of_mem _ h1⟩
  refine ⟨y, q, r, hq, hr, homotopic_of_contractibleSpace (S := S) hSi
    (hasTrace_joinMotion hq hr) hp (continuousOn_joinMotion (hc _ _).continuousOn
      (hc _ _).continuousOn ?_) (hc _ _).continuousOn (joinMotion_mem (hγ t₁ h1 t₂ h2)
        (hγ t₂ h2 t₃ h3)) (hγ t₁ h1 t₃ h3) ?_ ?_⟩
  · rw [scaledPair_zero, scaledPair_one]
  · simp [joinMotion, scaledPair_zero]
  · norm_num [joinMotion, scaledPair_one]

/-- **The pair shrinks or grows** by any factor. -/
theorem exists_areScaled (hn : 1 ≤ n) (hc : Injective c) (h0 : ∀ k, c k ≠ 0)
    (hA : IsExactPath (2 * n) (fun _ => fibre n c) A fun _ => id)
    (ha : IsGrading (fibreVolume n) A a) :
    ∃ ε > 0, ∀ η ∈ Ioo (0 : ℝ) ε, ∀ η' ∈ Ioo (0 : ℝ) ε, AreScaled c A a η η' := by
  have hi : ∀ᶠ η : ℝ in 𝓝[>] 0, Injective (insertPair c (-η : ℂ) η) := by
    have h1 : ∀ k, ∀ᶠ η : ℝ in 𝓝[>] 0, c k ≠ -η ∧ c k ≠ η := fun k => by
      have h2 : Tendsto (fun η : ℝ => (η : ℂ)) (𝓝[>] 0) (𝓝 0) :=
        (Continuous.tendsto' (by fun_prop) _ _ Complex.ofReal_zero).mono_left nhdsWithin_le_nhds
      have h3 := h2.neg
      rw [neg_zero] at h3
      exact (h3.eventually_ne (h0 k).symm).and (h2.eventually_ne (h0 k).symm) |>.mono
        fun η h => ⟨h.1.symm, h.2.symm⟩
    filter_upwards [eventually_all.2 h1, self_mem_nhdsWithin] with η h2 hη
    refine injective_insertPair hc (fun h => ?_) (fun k => (h2 k).1) fun k => (h2 k).2
    rw [neg_eq_self, Complex.ofReal_eq_zero] at h
    exact ne_of_gt hη h
  obtain ⟨ε, hε, H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hi.and
    ((eventually_areScaled hn hc h0 hA ha (κ := 1) (by norm_num)).and
    (eventually_areScaled hn hc h0 hA ha (κ := -1 / 2) (by norm_num))))
  refine ⟨ε, hε, fun η hη η' hη' => ?_⟩
  have key : ∀ η ∈ Ioo (0 : ℝ) ε, ∀ η' ∈ Icc (η / 2) (2 * η), AreScaled c A a η η' := by
    intro η hη η' hη'
    obtain ⟨-, h1, h2⟩ := H hη
    have hη0 : η ≠ 0 := hη.1.ne'
    rcases le_total η η' with h | h
    · exact h1 ((η' - η) / η) ⟨div_nonneg (sub_nonneg.2 h) hη.1.le,
        (div_le_one hη.1).2 (by linarith [hη'.2])⟩ η' (by field_simp; ring)
    · exact h2 (2 * (η - η') / η) ⟨div_nonneg (by linarith) hη.1.le,
        (div_le_one hη.1).2 (by linarith [hη'.1])⟩ η' (by field_simp; ring)
  refine isPreconnected_Ioo.induction₂' (AreScaled c A a) (fun t ht => ?_)
    (fun t₁ t₂ t₃ h1 h2 h3 H1 H2 => ?_) hη hη'
  · have h1 : ∀ᶠ t' in 𝓝 t, t' ∈ Ioo (t / 2) (2 * t) :=
      Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.1])
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t' h2 h3
    exact ⟨key t ht t' (Ioo_subset_Icc_self h2), key t' h3 t
      ⟨by linarith [h2.2], by linarith [h2.1]⟩⟩
  · intro x z p hp b α hb
    obtain ⟨y, q, r, hq, hr, h⟩ := exists_hasTrace_scaledPair (convex_Ioo 0 ε)
      (fun t ht => (H ht).1) h1 h2 h3 hp
    obtain ⟨b₁, hL, hb₁⟩ := H1 hq hb
    obtain ⟨b₂, hL', hb₂⟩ := H2 hr hb₁
    exact ⟨b₂, (hL.trans hL').of_homotopic h, hb₂⟩

end SeidelSmith
