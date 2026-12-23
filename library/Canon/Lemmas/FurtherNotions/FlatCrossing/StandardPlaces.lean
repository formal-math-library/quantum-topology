/-
Flat strips at any places of a tube are moved to the places of a cable.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.FurtherNotions.FlatCrossing.Ambient

/-!
# Flat strips at standard places

A framed link may be flat in tubes with its strips at any places and of any widths.  An isotopy in
the tubes moves the strips to any other places in the same order, in particular to those of a
cable.

## Main definitions

* `FurtherNotions.FlatCrossing.IsFlatAt D e a x w L`: between the heights `-a` and `a` the framed link
  `L` consists of flat strips with the midpoints `x i k` and the half-widths `w i k`.

## Main results

* `FurtherNotions.FlatCrossing.isFlat_iff`: the strips of a cable.
* `FurtherNotions.FlatCrossing.IsFlatAt.exists_isFlatAt`: other places.
* `FurtherNotions.FlatCrossing.IsFlatAt.exists_isFlat`: the places of a cable.
-/

open Set Function Skein
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.FlatCrossing

/-- Disjoint segments of the real line are moved to other disjoint segments in the same order by a
family of diffeomorphisms of an open subset of the plane. -/
theorem exists_move_segments {D : Set ℂ} (hD : IsOpen D) {p q : ℝ}
    (hpq : ∀ u ∈ Icc p q, (u : ℂ) ∈ D) {N : ℕ} {x w x' w' : Fin N → ℝ} (hw : ∀ k, 0 < w k)
    (hw' : ∀ k, 0 < w' k) (hx : ∀ k l, k < l → x k + w k < x l - w l)
    (hx' : ∀ k l, k < l → x' k + w' k < x' l - w' l) (hxp : ∀ k, p ≤ x k - w k ∧ x k + w k ≤ q)
    (hxp' : ∀ k, p ≤ x' k - w' k ∧ x' k + w' k ≤ q) :
    ∃ Φ : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily D Φ ∧ ∀ k, ∀ t ∈ Icc (-1 : ℝ) 1,
      Φ 1 ((x k + w k * t : ℝ) : ℂ) = ((x' k + w' k * t : ℝ) : ℂ) := by
  -- the segments lie in disjoint open cells
  let U : Fin N → Set ℂ := fun k => {v | ∀ l, l ≠ k → |v.re - x k| / w k < |v.re - x l| / w l}
  have hU : ∀ k, IsOpen (U k) := fun k => by
    simp only [U, ofPred_forall]
    exact isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (by fun_prop) (by fun_prop)
  let T : Fin N → Set ℂ := fun k => (fun t : ℝ => ((x k + w k * t : ℝ) : ℂ)) '' Icc (-1) 1
  have hTc : ∀ k, IsCompact (T k) := fun k => isCompact_Icc.image (by fun_prop)
  -- segments in this order are disjoint
  have hsep : ∀ {y v : Fin N → ℝ}, (∀ k, 0 < v k) → (∀ k l, k < l → y k + v k < y l - v l) →
      ∀ k l, k ≠ l → ∀ t ∈ Icc (-1 : ℝ) 1, v l < |y k + v k * t - y l| := by
    intro y v hv hy k l hkl t ht
    rcases lt_or_gt_of_ne hkl with h | h
    · have h1 := hy k l h
      have h2 : v k * t ≤ v k := mul_le_of_le_one_right (hv k).le ht.2
      exact lt_abs.2 (Or.inr (by linarith))
    · have h1 := hy l k h
      have h2 : -v k ≤ v k * t := by nlinarith [hv k, ht.1]
      exact lt_abs.2 (Or.inl (by linarith))
  have hTU : ∀ k, T k ⊆ U k := by
    rintro k _ ⟨t, ht, rfl⟩ l hl
    have h1 := hsep hw hx k l (Ne.symm hl) t ht
    simp only [Complex.ofReal_re, add_sub_cancel_left]
    rw [abs_mul, abs_of_pos (hw k), mul_div_cancel_left₀ _ (hw k).ne']
    exact (abs_le.2 ht).trans_lt ((one_lt_div (hw l)).2 h1)
  choose χ hχ hχI hχ1 C hC hCU hχ0 using fun k =>
    Manifold.exists_contDiff_eq_one_near (hTc k) (hU k) (hTU k)
  let f : ℝ → ℂ → ℂ := fun s v => v + ∑ k, (s * χ k v) •
    (((x' k - x k : ℝ) : ℂ) + (w' k / w k - 1) • (v - (x k : ℂ)))
  have hf : ContDiff ℝ ∞ (uncurry f) := contDiff_snd.add <| ContDiff.sum fun k _ =>
    (contDiff_fst.mul ((hχ k).comp contDiff_snd)).smul
      (contDiff_const.add ((contDiff_snd.sub contDiff_const).const_smul _))
  have hnear : ∀ s k, ∀ y ∈ T k, f s =ᶠ[𝓝 y] fun v =>
      v + s • (((x' k - x k : ℝ) : ℂ) + (w' k / w k - 1) • (v - (x k : ℂ))) := fun s k y hy => by
    filter_upwards [(hχ1 k).filter_mono (nhds_le_nhdsSet hy), (hU k).mem_nhds (hTU k hy)]
      with v hv hvU
    simp only [f]
    rw [Finset.sum_eq_single k (fun l _ hl => ?_) (by simp), hv, mul_one]
    rw [hχ0 l v fun hvC => lt_asymm (hvU l hl) (hCU l hvC k (Ne.symm hl)), mul_zero, zero_smul]
  -- the places and half-widths at the time `s`
  let y : ℝ → Fin N → ℝ := fun s k => x k + s * (x' k - x k)
  let v : ℝ → Fin N → ℝ := fun s k => w k + s * (w' k - w k)
  have hval : ∀ s k, ∀ t ∈ Icc (-1 : ℝ) 1,
      f s ((x k + w k * t : ℝ) : ℂ) = ((y s k + v s k * t : ℝ) : ℂ) := fun s k t ht => by
    have h1 : (w k : ℂ) ≠ 0 := by exact_mod_cast (hw k).ne'
    rw [(hnear s k _ ⟨t, ht, rfl⟩).self_of_nhds]
    simp only [y, v]
    push_cast [Complex.real_smul]
    field_simp
    ring
  have hv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, 0 < v s k := fun s hs k => by
    rcases eq_or_lt_of_le hs.1 with h | h
    · simpa [v, ← h] using hw k
    · simp only [v]
      nlinarith [mul_pos h (hw' k), mul_nonneg (sub_nonneg.2 hs.2) (hw k).le]
  have hy : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k l, k < l → y s k + v s k < y s l - v s l := by
    intro s hs k l hkl
    rcases eq_or_lt_of_le hs.1 with h | h
    · simpa [y, v, ← h] using hx k l hkl
    · simp only [y, v]
      nlinarith [mul_pos h (sub_pos.2 (hx' k l hkl)),
        mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 (hx k l hkl)).le]
  have hyp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, p ≤ y s k - v s k ∧ y s k + v s k ≤ q := by
    intro s hs k
    simp only [y, v]
    constructor
    · nlinarith [mul_nonneg hs.1 (sub_nonneg.2 (hxp' k).1),
        mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 (hxp k).1)]
    · nlinarith [mul_nonneg hs.1 (sub_nonneg.2 (hxp' k).2),
        mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 (hxp k).2)]
  obtain ⟨Φ, τ, hΦ, -, -, -, hτ1, -, hΦf⟩ := Manifold.exists_supportedFamily_extending
    (K := ⋃ k, T k) (W := univ) (V := ∅) (O := D) (isCompact_iUnion hTc)
    isOpen_univ (subset_univ _) (f := f) hf.contDiffOn (fun y _ => by simp [f]) hD isOpen_empty
    (fun _ _ hy => hy.1.elim) (fun s hs a ha b hb hab => by
      obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 ha
      obtain ⟨l, t', ht', rfl⟩ := mem_iUnion.1 hb
      simp only [hval s _ _ ht, hval s _ _ ht', Complex.ofReal_inj] at hab
      have hkl : k = l := by
        by_contra hne
        have h1 := hsep (hv s hs) (hy s hs) k l hne t ht
        rw [hab, add_sub_cancel_left, abs_mul, abs_of_pos (hv s hs l)] at h1
        exact h1.not_ge (mul_le_of_le_one_right (hv s hs l).le (abs_le.2 ht'))
      subst hkl
      rw [mul_left_cancel₀ (hv s hs k).ne' (add_left_cancel hab)])
    (fun s hs a ha => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 ha
      have h1 : 1 + s * (w' k / w k - 1) ≠ 0 := by
        have h := hv s hs k
        have e : v s k = w k * (1 + s * (w' k / w k - 1)) := by
          have := (hw k).ne'
          simp only [v]
          field_simp
        rw [e] at h
        exact (pos_of_mul_pos_right h (hw k).le).ne'
      have h2 : HasFDerivAt (f s) ((1 + s * (w' k / w k - 1)) • ContinuousLinearMap.id ℝ ℂ) a := by
        refine HasFDerivAt.congr_of_eventuallyEq ?_ (hnear s k a hk)
        refine ((hasFDerivAt_id a).add ((((hasFDerivAt_id a).sub_const (x k : ℂ)).const_smul
          (w' k / w k - 1)).const_add ((x' k - x k : ℝ) : ℂ) |>.const_smul s)).congr_fderiv ?_
        refine ContinuousLinearMap.ext fun p => ?_
        simp
        ring
      rw [h2.fderiv]
      exact ⟨fun p q hpq => smul_right_injective ℂ h1 hpq, fun p => ⟨_, smul_inv_smul₀ h1 p⟩⟩)
    fun s hs a ha => Or.inl <| by
      obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 ha
      simp only [hval s k t ht]
      have h1 : |v s k * t| ≤ v s k := by
        rw [abs_mul, abs_of_pos (hv s hs k)]
        exact mul_le_of_le_one_right (hv s hs k).le (abs_le.2 ht)
      have h2 := abs_le.1 h1
      have h3 := hyp s hs k
      exact hpq _ ⟨by linarith, by linarith⟩
  refine ⟨Φ, hΦ, fun k t ht => ?_⟩
  rw [hΦf.self_of_nhdsSet _ (mem_iUnion.2 ⟨k, t, ht, rfl⟩) 1, hτ1, hval 1 k t ht]
  simp [y, v]

/-- The places of a cable are apart from each other. -/
theorem cablePlace_add_lt {m r : ℝ} (hr : 0 < r) {n : ℕ} {k l : Fin n} (hkl : k < l) :
    m + r * cableCentre n k + r / (2 * n) < m + r * cableCentre n l - r / (2 * n) := by
  have h1 : (0 : ℝ) < n := by exact_mod_cast k.pos
  have h2 : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
  have h3 : m + r * cableCentre n l - r / (2 * n) - (m + r * cableCentre n k + r / (2 * n)) =
      r / n * (2 * (l - k) - 1) := by
    simp only [cableCentre]
    field_simp
    ring
  have h4 : 0 < r / n * (2 * ((l : ℝ) - k) - 1) := mul_pos (by positivity) (by linarith)
  linarith

/-- The places of a cable lie in its segment. -/
theorem cablePlace_mem {m r : ℝ} (hr : 0 < r) {n : ℕ} (k : Fin n) :
    m - r ≤ m + r * cableCentre n k - r / (2 * n) ∧
      m + r * cableCentre n k + r / (2 * n) ≤ m + r := by
  have h1 : (0 : ℝ) < n := by exact_mod_cast k.pos
  have h2 : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.2
  have h3 : m + r * cableCentre n k - r / (2 * n) - (m - r) = r / n * (2 * k + 1 / 2) := by
    simp only [cableCentre]
    field_simp
    ring
  have h4 : m + r - (m + r * cableCentre n k + r / (2 * n)) =
      r / n * (2 * (n - k - 1) + 1 / 2) := by
    simp only [cableCentre]
    field_simp
    ring
  have h5 : 0 < r / n := by positivity
  have h6 : 0 ≤ r / n * (2 * (k : ℝ) + 1 / 2) := by positivity
  have h7 : 0 ≤ r / n * (2 * ((n : ℝ) - k - 1) + 1 / 2) := mul_nonneg h5.le (by linarith)
  constructor <;> linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}
  {N : ι → ℕ}

/-- The framed link `L` is flat in the tubes `e i`, at any places: between the heights `-a` and `a`
it consists of flat strips, which are vertical over the segments of the real line with the midpoints
`x i k` and the half-lengths `w i k`, and every strip is a lengthwise piece of a band with its face
up. -/
structure IsFlatAt (D : Set ℂ) (e : ι → ℂ × ℝ → M) (a : ℝ) (x w : ∀ i, Fin (N i) → ℝ)
    (L : FramedLink I M) : Prop where
  /-- There is nothing but the strips. -/
  mem_iff : ∀ i, ∀ v ∈ D, ∀ z ∈ Icc (-a) a, e i (v, z) ∈ (L : Set M) ↔
    ∃ k, ∃ t ∈ Icc (-1 : ℝ) 1, v = (x i k + w i k * t : ℝ)
  /-- The strips are pieces of bands of one family. -/
  exists_bands : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧ (L : Set M) = bandSet b ∧
    ∀ i k, ∃ j τ κ σ, 0 < κ * σ ∧ |σ| = 1 ∧ ∀ z ∈ Icc (-a) a, ∀ t ∈ Icc (-1 : ℝ) 1,
      b j (τ + κ * z, σ * t) = e i ((x i k + w i k * t : ℝ), z)

/-- A framed link that is flat at the places of cables is flat at these places. -/
theorem isFlat_iff {D : Set ℂ} {e : ι → ℂ × ℝ → M} {a m r : ℝ} {L : FramedLink I M} :
    IsFlat D e a m r N L ↔ IsFlatAt D e a (fun i k => m + r * cableCentre (N i) k)
      (fun i _ => r / (2 * N i)) L := by
  have h : ∀ i k t, m + r * cableStrand (N i) k t =
      m + r * cableCentre (N i) k + r / (2 * N i) * t := fun i k t => by
    rw [cableStrand]
    ring
  refine ⟨fun hL => ⟨?_, ?_⟩, fun hL => ⟨?_, ?_⟩⟩
  · simpa only [h] using hL.mem_iff
  · simpa only [h] using hL.exists_bands
  · simpa only [h] using hL.mem_iff
  · simpa only [h] using hL.exists_bands

/-- **Flat strips are moved to other places** in the same order, by an isotopy in the tubes. -/
theorem IsFlatAt.exists_isFlatAt [Finite ι] {D : Set ℂ} (hD : IsOpen D) {B a p q : ℝ}
    (ha : a < B) {e : ι → ℂ × ℝ → M} {x w x' w' : ∀ i, Fin (N i) → ℝ} {L : FramedLink I M}
    (he : IsTubes I (D ×ˢ Ioo (-B) B) e) (hL : IsFlatAt D e a x w L)
    (hpq : ∀ u ∈ Icc p q, (u : ℂ) ∈ D) (hw : ∀ i k, 0 < w i k) (hw' : ∀ i k, 0 < w' i k)
    (hx : ∀ i k l, k < l → x i k + w i k < x i l - w i l)
    (hx' : ∀ i k l, k < l → x' i k + w' i k < x' i l - w' i l)
    (hxp : ∀ i k, p ≤ x i k - w i k ∧ x i k + w i k ≤ q)
    (hxp' : ∀ i k, p ≤ x' i k - w' i k ∧ x' i k + w' i k ≤ q) :
    ∃ (C : Set (ℂ × ℝ)) (L' : FramedLink I M), IsCompact C ∧ C ⊆ D ×ˢ Ioo (-B) B ∧
      MovesIn (⋃ i, e i '' C) L L' ∧ IsFlatAt D e a x' w' L' := by
  have := L.isManifold
  have := L.t2Space
  choose Φ hΦ hΦ1 using fun i => exists_move_segments hD hpq (hw i) (hw' i) (hx i) (hx' i) (hxp i)
    (hxp' i)
  obtain ⟨β, hβ, -, hβ1, K, hK, hKB, hβ0⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_Icc (a := -a) (b := a)) isOpen_Ioo
    (Icc_subset_Ioo (neg_lt_neg ha) ha : Icc (-a) a ⊆ Ioo (-B) B)
  obtain ⟨C, G, hC, hCO, hG, hmove⟩ := exists_ambient (hD.prod isOpen_Ioo) he
    fun i => (hΦ i).fibre_fst hβ hK hKB hβ0
  have hG1 : ∀ i, ∀ v ∈ D, ∀ z ∈ Icc (-a) a, G (e i (v, z)) = e i (Φ i 1 v, z) :=
    fun i v hv z hz => by
      rw [hG i (v, z) ⟨hv, Icc_subset_Ioo (neg_lt_neg ha) ha hz⟩]
      simp only [hβ1.self_of_nhdsSet z hz, mul_one]
  obtain ⟨n, b, hb, hLb, hflat⟩ := hL.exists_bands
  have hseg : ∀ i k, ∀ t ∈ Icc (-1 : ℝ) 1, ((x i k + w i k * t : ℝ) : ℂ) ∈ D := fun i k t ht => by
    have h1 : |w i k * t| ≤ w i k := by
      rw [abs_mul, abs_of_pos (hw i k)]
      exact mul_le_of_le_one_right (hw i k).le (abs_le.2 ht)
    have h2 := abs_le.1 h1
    have h3 := hxp i k
    exact hpq _ ⟨by linarith, by linarith⟩
  have hGb : G '' (L : Set M) = bandSet fun j => G ∘ b j := by
    rw [hLb, TangleStack.bandSet_comp]
  refine ⟨C, ⟨G '' (L : Set M), n, _, isBandFamily_comp_diffeomorph hb G, hGb⟩, hC, hCO,
    hmove _ _ rfl, ⟨fun i v hv z hz => ?_, n, _, isBandFamily_comp_diffeomorph hb G, hGb,
      fun i k => ?_⟩⟩
  · obtain ⟨u, rfl⟩ := ((hΦ i).bijective 1).2 v
    have hu : u ∈ D := ((hΦ i).mem_iff 1 u).1 hv
    rw [← hG1 i u hu z hz]
    refine (G.injective.mem_set_image.trans (hL.mem_iff i u hu z hz)).trans
      (exists_congr fun k => exists_congr fun t => and_congr_right fun ht => ?_)
    rw [← hΦ1 i k t ht]
    exact ((hΦ i).bijective 1).1.eq_iff.symm
  · obtain ⟨j, τ, κ, σ, hκ, hσ, h⟩ := hflat i k
    exact ⟨j, τ, κ, σ, hκ, hσ, fun z hz t ht => by
      rw [h z hz t ht, hG1 i _ (hseg i k t ht) z hz, hΦ1 i k t ht]⟩

/-- **Flat strips are moved to the places of a cable** by an isotopy in the tubes. -/
theorem IsFlatAt.exists_isFlat [Finite ι] {D : Set ℂ} (hD : IsOpen D) {B a p q m r : ℝ}
    (ha : a < B) {e : ι → ℂ × ℝ → M} {x w : ∀ i, Fin (N i) → ℝ} {L : FramedLink I M}
    (he : IsTubes I (D ×ˢ Ioo (-B) B) e) (hL : IsFlatAt D e a x w L)
    (hpq : ∀ u ∈ Icc p q, (u : ℂ) ∈ D) (hw : ∀ i k, 0 < w i k)
    (hx : ∀ i k l, k < l → x i k + w i k < x i l - w i l)
    (hxp : ∀ i k, p ≤ x i k - w i k ∧ x i k + w i k ≤ q) (hr : 0 < r) (hm : p ≤ m - r)
    (hm' : m + r ≤ q) :
    ∃ (C : Set (ℂ × ℝ)) (L' : FramedLink I M), IsCompact C ∧ C ⊆ D ×ˢ Ioo (-B) B ∧
      MovesIn (⋃ i, e i '' C) L L' ∧ IsFlat D e a m r N L' := by
  simp only [isFlat_iff]
  refine hL.exists_isFlatAt hD ha he hpq hw (fun i k => ?_) hx
    (fun i k l hkl => cablePlace_add_lt hr hkl) hxp fun i k => ?_
  · have : (0 : ℝ) < N i := by exact_mod_cast k.pos
    positivity
  · have := cablePlace_mem (m := m) hr k
    constructor <;> linarith

end FurtherNotions.FlatCrossing
