/-
Framed links made flat in tubes.
-/
import Canon.Lemmas.FurtherNotions.FlatCrossing.Ambient
import Canon.Lemmas.FurtherNotions.FlatCrossing.Crossings
import Canon.Lemmas.FurtherNotions.FlatCrossing.Level
import Canon.Lemmas.FurtherNotions.FlatCrossing.Paths
import Canon.Lemmas.FurtherNotions.FlatCrossing.Straightening
import Canon.Lemmas.FurtherNotions.FlatCrossing.Stretch
import Canon.Lemmas.FurtherNotions.FlatCrossing.Thin
import Canon.Lemmas.FurtherNotions.FlatCrossing.Windows

/-!
# Flat crossings

Inside the tube over a punctured disc a framed link can be moved so that between two heights it
consists of flat vertical strips on one side of the centre, over the places of a cable.  The
isotopy takes place inside the tubes, so it does not cross the lines over the centres, and it is an
isotopy beside every framed link that misses the given one and the tubes.

## Main results

* `FurtherNotions.FlatCrossing.exists_isFlat_of_isTransverse`: the number of the strips is the number
  of points in which the cores cross a level transversally.
* `FurtherNotions.FlatCrossing.exists_isFlat`
-/

open Set Function Skein
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.FlatCrossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {ι : Type*} [Finite ι] {e : ι → ℂ × ℝ → M} {B a c : ℝ}

/-- The cores are made vertical near a level that they cross transversally, over given points of
the half-axis. -/
theorem exists_straight (hc : c ∈ Ioo (-B) B) (he : IsTubes I (annulus ×ˢ Ioo (-B) B) e)
    {L : FramedLink I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hL : (L : Set M) = bandSet b) (hreg : IsTransverse annulus e c b) {Q : Set ℂ}
    (hQ : IsCompact Q) (hQD : Q ⊆ annulus)
    (hLQ : ∀ i, ∀ v ∈ annulus, ∀ z ∈ Ioo (-B) B, e i (v, z) ∈ (L : Set M) → v ∈ Q)
    {N : ι → ℕ} (hN : ∀ i, N i = (crossings annulus e c b i).ncard) {x : ∀ i, Fin (N i) → ℝ}
    (hx : ∀ i, StrictMono (x i)) (hx0 : ∀ i k, x i k ∈ Ioo (0 : ℝ) 1) :
    ∃ (C : Set (ℂ × ℝ)) (b' : Fin n → ℝ × ℝ → M) (L' : FramedLink I M)
      (band : (Σ i, Fin (N i)) → Fin n) (s κ : (Σ i, Fin (N i)) → ℝ), IsCompact C ∧
      C ⊆ annulus ×ˢ Ioo (-B) B ∧ IsBandFamily I b' ∧ (L' : Set M) = bandSet b' ∧
      MovesIn (⋃ i, e i '' C) L L' ∧ IsCrossing annulus e c b' Sigma.fst band s κ ∧
      ∀ k, ∀ᶠ z in 𝓝 c, b' (band k) (time c s κ k z, 0) = e k.1 (x k.1 k.2, z) := by
  obtain ⟨N', band, s, κ, ν, b₁, hN', hb₁, hset₁, hcr, hν, hmono⟩ :=
    exists_isCrossing isOpen_annulus hc he hb hreg hQ hQD (hL ▸ hLQ)
  obtain rfl : N = N' := funext fun i => (hN i).trans (hN' i).symm
  have hO : IsOpen (annulus ×ˢ Ioo (-B) B) := isOpen_annulus.prod isOpen_Ioo
  have hcO : ∀ {v : ℂ}, v ∈ annulus → (v, c) ∈ annulus ×ˢ Ioo (-B) B := fun hv => ⟨hv, hc⟩
  have htime : ∀ k, time c s κ k c = s k := fun k => by simp [time]
  have hpt : ∀ k, b₁ (band k) (s k, 0) = e k.1 (ν k c, c) := fun k => by
    have h := (hν k).2.2.self_of_nhds
    rwa [htime] at h
  choose γ hγ hγ0 hγ1 hγD using fun i => exists_paths (v := fun k => ν ⟨i, k⟩ c) (fun k l h => by
    have h1 := hpt ⟨i, k⟩
    rw [show ν ⟨i, k⟩ c = ν ⟨i, l⟩ c from h, ← hpt ⟨i, l⟩] at h1
    obtain ⟨h2, m, h3⟩ := hb₁.isBandGerm.2.2.2.1 _ _ _ _ h1.symm
    exact eq_of_heq (Sigma.mk.inj_iff.1 (hcr.eq_of_eq ⟨i, k⟩ ⟨i, l⟩ h2.symm m h3)).2)
    (fun k => (hν ⟨i, k⟩).2.1) (hmono i) (hx i) (hx0 i)
  choose Θ hΘ hΘc hΘν using fun i => exists_straightening isOpen_annulus hc
    (ν := fun k => ν ⟨i, k⟩) (fun k => .of_forall fun z => (hν ⟨i, k⟩).1.contDiffAt) (hγ i) (hγ0 i)
    (hγD i)
  obtain ⟨C, G, hC, hCO, hG, hmove⟩ := exists_ambient hO he hΘ
  have hb₂ := isBandFamily_comp_diffeomorph hb₁ G
  have hL₂ : bandSet (fun i p => G (b₁ i p)) = G '' (L : Set M) := by
    rw [hL, ← hset₁]
    exact bandSet_comp G b₁
  refine ⟨C, _, ⟨bandSet fun i p => G (b₁ i p), n, _, hb₂, rfl⟩, band, s, κ, hC, hCO, hb₂, rfl,
    hmove _ _ hL₂, ⟨hcr.speed_ne_zero, hcr.eq_of_eq, fun i v hv j τ h => ?_⟩, fun k => ?_⟩
  · obtain ⟨q, hq⟩ := ((hΘ i).bijective 1).2 (v, c)
    have hqO : q ∈ annulus ×ˢ Ioo (-B) B := ((hΘ i).mem_iff 1 q).1 (hq ▸ hcO hv)
    have hqc : q.2 = c := (hΘc i 1 q).1 (by rw [hq])
    rw [← hq, ← hG i q hqO] at h
    exact hcr.exists_eq i q.1 hqO.1 j τ (by rw [G.injective h, ← hqc])
  · have h1 : ∀ᶠ z in 𝓝 c, (ν k z, z) ∈ annulus ×ˢ Ioo (-B) B :=
      ((hν k).1.continuous.continuousAt.prodMk continuousAt_id).preimage_mem_nhds
        (hO.mem_nhds (hcO (hν k).2.1))
    filter_upwards [(hν k).2.2, h1, hΘν k.1 k.2] with z h2 h3 h4
    rw [h2, hG _ _ h3]
    exact congrArg _ (h4.trans (by rw [hγ1]))

/-- **Flat crossings**, from a level that the cores cross transversally: the flat link has as many
strips in a tube as the level has crossings there. -/
theorem exists_isFlat_of_isTransverse (ha : 0 < a) (haB : a < B) (hc : c ∈ Ioo (-B) B)
    (he : IsTubes I (annulus ×ˢ Ioo (-B) B) e) {m r : ℝ} (hr : 0 < r) (hm : 0 < m - r)
    (hm1 : m + r < 1) {L : FramedLink I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hL : (L : Set M) = bandSet b) (hreg : IsTransverse annulus e c b)
    {Q : Set ℂ} (hQ : IsCompact Q) (hQD : Q ⊆ annulus)
    (hLQ : ∀ i, ∀ v ∈ annulus, ∀ z ∈ Ioo (-B) B, e i (v, z) ∈ (L : Set M) → v ∈ Q) :
    ∃ (C : Set (ℂ × ℝ)) (L' : FramedLink I M), IsCompact C ∧ C ⊆ annulus ×ˢ Ioo (-B) B ∧
      MovesIn (⋃ i, e i '' C) L L' ∧
      IsFlat annulus e a m r (fun i => (crossings annulus e c b i).ncard) L' := by
  obtain ⟨N, hN⟩ : ∃ N : ι → ℕ, ∀ i, N i = (crossings annulus e c b i).ncard := ⟨_, fun _ => rfl⟩
  rw [← funext hN]
  have hO : IsOpen (annulus ×ˢ Ioo (-B) B) := isOpen_annulus.prod isOpen_Ioo
  -- the places of the strips
  let x : ∀ i, Fin (N i) → ℝ := fun i k => m + r * cableCentre (N i) k
  let h : ι → ℝ := fun i => r / (2 * N i)
  have hN0 : ∀ {i}, Fin (N i) → (0 : ℝ) < N i := fun k => Nat.cast_pos.2 k.pos
  have hh0 : ∀ {i}, Fin (N i) → 0 < h i := fun k => div_pos hr (mul_pos two_pos (hN0 k))
  have hstrand : ∀ i k t, m + r * cableStrand (N i) k t = x i k + h i * t := fun i k t => by
    simp only [cableStrand, x, h]
    ring
  have hrh : ∀ {i}, Fin (N i) → r = 2 * h i * N i := fun {i} k => by
    have := (hN0 k).ne'
    simp only [h]
    field_simp
  have hxk : ∀ i k, x i k = m - r + 2 * h i * (2 * (k : ℝ) + 1) := fun i k => by
    have := (hN0 k).ne'
    simp only [cableCentre, x, h]
    field_simp
    ring
  have hxmono : ∀ i, StrictMono (x i) := fun i k l hkl => by
    have h1 : (k : ℝ) < (l : ℝ) := by exact_mod_cast hkl
    rw [hxk, hxk]
    nlinarith [hh0 k]
  have hxh : ∀ i k, ∀ u ∈ Icc (-h i) (h i), x i k + u ∈ Ioo (0 : ℝ) 1 := fun i k u hu => by
    have h1 : (k : ℝ) + 1 ≤ N i := by exact_mod_cast k.2
    have h2 := hh0 k
    have h3 := mul_nonneg h2.le (Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ (k : ℕ))
    have h4 := mul_le_mul_of_nonneg_left h1 h2.le
    have h5 := hrh k
    rw [hxk]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hx0 : ∀ i k, x i k ∈ Ioo (0 : ℝ) 1 := fun i k => by
    simpa using hxh i k 0 ⟨by linarith [hh0 k], (hh0 k).le⟩
  have hxann : ∀ {y : ℝ}, y ∈ Ioo (0 : ℝ) 1 → (y : ℂ) ∈ annulus := fun {y} hy => by
    rw [annulus, mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg hy.1.le]
    exact hy
  -- straight cores, flat bands, thin bands
  obtain ⟨C₁, b₁, L₁, band, s, κ, hC₁, hC₁O, hb₁, hL₁, hm₁, hcr₁, hcore⟩ :=
    exists_straight hc he hb hL hreg hQ hQD hLQ hN hxmono hx0
  obtain ⟨C₂, b₂, L₂, hC₂, hC₂O, hb₂, hL₂, hm₂, hcr₂, hflat⟩ := exists_windows hO he hb₁ hL₁ hcr₁
    (fun k => ⟨hxann (hx0 k.1 k.2), hc⟩) hcore
  choose ε hε hflat using hflat
  have hε0 : ∀ k, 0 < |ε k| := fun k => abs_pos.2 fun h0 => by
    have := hε k
    rw [h0, zero_mul] at this
    exact lt_irrefl _ this
  let σ : (Σ i, Fin (N i)) → ℝ := fun k => ε k / |ε k|
  have hσ : ∀ k, |σ k| = 1 := fun k => by
    simp only [σ]
    rw [abs_div, abs_abs, div_self (hε0 k).ne']
  obtain ⟨w₀, hw₀, hw₀h⟩ := NormalBand.exists_pos_forall_le (fun k => h k.1 / |ε k|) fun k =>
    div_pos (hh0 k.2) (hε0 k)
  -- the link stays over a compact part of the punctured disc
  have hbound : ∀ {C : Set (ℂ × ℝ)} {K K' : FramedLink I M} {Q' : Set ℂ},
      C ⊆ annulus ×ˢ Ioo (-B) B → MovesIn (⋃ i, e i '' C) K K' →
      (∀ i, ∀ v ∈ annulus, ∀ z ∈ Ioo (-B) B, e i (v, z) ∈ (K : Set M) → v ∈ Q') →
      ∀ i, ∀ v ∈ annulus, ∀ z ∈ Ioo (-B) B, e i (v, z) ∈ (K' : Set M) → v ∈ Q' ∪ Prod.fst '' C :=
    fun {C K K' Q'} hCO hK hQ' i v hv z hz h' => by
      rcases hK.1 h' with h' | h'
      · exact Or.inl (hQ' i v hv z hz h')
      · obtain ⟨j, q, hq, hqe⟩ := mem_iUnion.1 h'
        have h1 := (he.eq_of_eq j i q (hCO hq) _ ⟨hv, hz⟩ hqe).2
        exact Or.inr ⟨q, hq, by rw [h1]⟩
  have hQ₂ := hbound hC₂O hm₂ (hbound hC₁O hm₁ hLQ)
  have hQ₂c : IsCompact (Q ∪ Prod.fst '' C₁ ∪ Prod.fst '' C₂) :=
    (hQ.union (hC₁.image continuous_fst)).union (hC₂.image continuous_fst)
  have hQ₂D : Q ∪ Prod.fst '' C₁ ∪ Prod.fst '' C₂ ⊆ annulus :=
    union_subset (union_subset hQD (image_subset_iff.2 fun q hq => (hC₁O hq).1))
      (image_subset_iff.2 fun q hq => (hC₂O hq).1)
  obtain ⟨w, δ, hw, hw1, hww₀, hδ, hδB, hthin, honly⟩ := exists_thin isOpen_annulus hc he hb₂ hQ₂c
    hQ₂D (hL₂ ▸ hQ₂) hcr₂ (fun k => hxann (hx0 k.1 k.2)) hflat hw₀
  have hb₃ := hb₂.thinBand hw hw1
  let L₃ : FramedLink I M := ⟨bandSet (thinBand w b₂), n, _, hb₃, rfl⟩
  have hm₃ : MovesIn ∅ L₂ L₃ := movesIn_thinBand hb₂ hw hw1 hL₂ rfl
  have hεh : ∀ k, 0 < |ε k| * w ∧ |ε k| * w ≤ h k.1 := fun k =>
    ⟨mul_pos (hε0 k) hw, by
      have := hww₀.trans (hw₀h k)
      rwa [le_div_iff₀ (hε0 k), mul_comm] at this⟩
  -- the stretching
  choose Θ hΘ hΘx hΘz using fun i => exists_stretch isOpen_annulus ha haB hδ hδB hQ₂c hQ₂D
    (x := x i) (w := fun k => |ε ⟨i, k⟩| * w) (h := h i) (fun k => hεh ⟨i, k⟩)
    (fun k u hu => hxann (hxh i k u hu)) fun k l hkl => by
      have h1 : (1 : ℝ) ≤ |(k : ℝ) - l| := by
        have h2 : (1 : ℤ) ≤ |((k : ℕ) : ℤ) - (l : ℕ)| :=
          Int.one_le_abs (sub_ne_zero.2 fun h3 => hkl (Fin.ext (by exact_mod_cast h3)))
        exact_mod_cast h2
      have h2 : x i k - x i l = 4 * h i * ((k : ℝ) - l) := by
        rw [hxk, hxk]
        ring
      rw [h2, abs_mul, abs_of_pos (mul_pos four_pos (hh0 k))]
      nlinarith [hh0 k]
  obtain ⟨C₃, G, hC₃, hC₃O, hG, hmove⟩ := exists_ambient hO he hΘ
  have hb₄ := isBandFamily_comp_diffeomorph hb₃ G
  let L₄ : FramedLink I M := ⟨bandSet fun i p => G (thinBand w b₂ i p), n, _, hb₄, rfl⟩
  have hL₄ : (L₄ : Set M) = G '' (L₃ : Set M) := bandSet_comp G (thinBand w b₂)
  have hm₄ := hmove L₃ L₄ hL₄
  -- the strips
  have hstrip : ∀ i k, ∀ z ∈ Icc (-a) a, ∀ t ∈ Icc (-1 : ℝ) 1,
      G (b₂ (band ⟨i, k⟩) (s ⟨i, k⟩ + κ ⟨i, k⟩ * (δ / a) * z, w * t)) =
        e i ((x i k + h i * σ ⟨i, k⟩ * t : ℝ), z) := fun i k z hz t ht => by
    have hz' : c + δ / a * z ∈ Icc (c - δ) (c + δ) := by
      have h1 : |δ / a * z| ≤ δ := by
        rw [abs_mul, abs_of_pos (div_pos hδ ha), div_mul_eq_mul_div, div_le_iff₀ ha]
        exact mul_le_mul_of_nonneg_left (abs_le.2 hz) hδ.le
      constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
    have hu : |ε ⟨i, k⟩ * (w * t)| ≤ |ε ⟨i, k⟩| * w := by
      rw [abs_mul, abs_mul, abs_of_pos hw]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hw.le (abs_le.2 ht)) (abs_nonneg _)
    have h1 := hthin ⟨i, k⟩ _ hz' t ht
    rw [show time c s κ ⟨i, k⟩ (c + δ / a * z) = s ⟨i, k⟩ + κ ⟨i, k⟩ * (δ / a) * z by
      rw [time]; ring] at h1
    rw [h1, hG i _ ⟨hxann (hxh i k _ (abs_le.1 (hu.trans (hεh ⟨i, k⟩).2))), hδB hz'⟩]
    refine congrArg _ ((hΘx i k z hz _ (abs_le.1 hu)).trans ?_)
    have := (hε0 ⟨i, k⟩).ne'
    have := hw.ne'
    simp only [σ]
    congr 3
    field_simp
  have hface : ∀ i k, ∀ z ∈ Icc (-a) a, ∀ t ∈ Icc (-1 : ℝ) 1,
      G (thinBand w b₂ (band ⟨i, k⟩) (s ⟨i, k⟩ + κ ⟨i, k⟩ * (δ / a) * z, σ ⟨i, k⟩ * t)) =
        e i ((m + r * cableStrand (N i) k t : ℝ), z) := fun i k z hz t ht => by
    have h2 : σ ⟨i, k⟩ * t ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by
      rw [abs_mul, hσ, one_mul]
      exact abs_le.2 ht)
    have h3 : σ ⟨i, k⟩ * σ ⟨i, k⟩ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
    rw [thinBand_apply, hstrip i k z hz _ h2, hstrand, mul_assoc (h i), ← mul_assoc (σ _), h3,
      one_mul]
  refine ⟨C₁ ∪ C₂ ∪ C₃, L₄, (hC₁.union hC₂).union hC₃, union_subset (union_subset hC₁O hC₂O) hC₃O,
    (((hm₁.trans hm₂).trans hm₃).trans hm₄).mono ?_, ?_, ?_⟩
  · simp only [image_union, iUnion_union_distrib, union_empty]
    exact subset_rfl
  · intro i v hv z hz
    have haB' : Icc (-a) a ⊆ Ioo (-B) B := Icc_subset_Ioo (neg_lt_neg haB) haB
    have hvz : (v, z) ∈ annulus ×ˢ Ioo (-B) B := ⟨hv, haB' hz⟩
    constructor
    · intro h1
      obtain ⟨q, hq⟩ := ((hΘ i).bijective 1).2 (v, z)
      have hqO : q ∈ annulus ×ˢ Ioo (-B) B := ((hΘ i).mem_iff 1 q).1 (hq ▸ hvz)
      rw [hL₄, ← hq, ← hG i q hqO] at h1
      obtain ⟨y, h1, hy⟩ := h1
      obtain rfl : y = e i q := G.injective hy
      obtain ⟨j, τ, t, ht, h2⟩ := id h1
      rw [thinBand_apply] at h2
      have h3 : q.2 ∈ Icc (c - δ) (c + δ) :=
        hΘz i q.1 (hQ₂ i q.1 hqO.1 q.2 hqO.2 ((hm₃.1 h1).resolve_right (notMem_empty _))) q.2 hqO.2
          (by rw [hq]; exact hz)
      obtain ⟨⟨i', k⟩, t', ht', hi', h4⟩ := honly i q.1 hqO.1 q.2 h3 j τ t (abs_le.1 ht) h2
      obtain rfl : i' = i := hi'
      have h5 := hthin ⟨i', k⟩ q.2 h3 t' ht'
      rw [← h4] at h5
      have h6 : time c s κ ⟨i', k⟩ q.2 = s ⟨i', k⟩ + κ ⟨i', k⟩ * (δ / a) * (a / δ * (q.2 - c)) := by
        rw [time]
        field_simp
      have h7 : a / δ * (q.2 - c) ∈ Icc (-a) a := abs_le.1 (by
        rw [abs_mul, abs_of_pos (div_pos ha hδ), div_mul_eq_mul_div, div_le_iff₀ hδ]
        exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩) ha.le)
      have h8 := hstrip i' k _ h7 t' ht'
      rw [← h6, h5, hG i' _ hqO, hq] at h8
      have h9 : |σ ⟨i', k⟩ * t'| ≤ 1 := by
        rw [abs_mul, hσ, one_mul]
        exact abs_le.2 ht'
      have h10 : h i' * σ ⟨i', k⟩ * t' ∈ Icc (-h i') (h i') := abs_le.1 (by
        rw [mul_assoc, abs_mul, abs_of_pos (hh0 k)]
        exact mul_le_of_le_one_right (hh0 k).le h9)
      have h11 := (he.eq_of_eq i' i' _ hvz _ ⟨hxann (hxh i' k _ h10), haB' h7⟩ h8).2
      refine ⟨k, _, abs_le.1 h9, (congrArg Prod.fst h11).trans ?_⟩
      rw [hstrand, mul_assoc]
    · rintro ⟨k, t, ht, rfl⟩
      rw [← hface i k z hz t ht]
      exact ⟨_, _, σ ⟨i, k⟩ * t, by
        rw [abs_mul, hσ, one_mul]
        exact abs_le.2 ht, rfl⟩
  · refine ⟨n, _, hb₄, rfl, fun i k => ⟨band ⟨i, k⟩, s ⟨i, k⟩, κ ⟨i, k⟩ * (δ / a), σ ⟨i, k⟩, ?_,
      hσ _, fun z hz t ht => hface i k z hz t ht⟩⟩
    have h1 := hε ⟨i, k⟩
    have h2 : κ ⟨i, k⟩ * (δ / a) * σ ⟨i, k⟩ = ε ⟨i, k⟩ * κ ⟨i, k⟩ * (δ / a / |ε ⟨i, k⟩|) := by
      simp only [σ]
      ring
    rw [h2]
    exact mul_pos h1 (div_pos (div_pos hδ ha) (hε0 _))

/-- **Flat crossings.**  A framed link that stays over a compact part of the punctured disc in the
tubes is moved inside the tubes to one that is flat between the heights `-a` and `a`. -/
theorem exists_isFlat (ha : 0 < a) (haB : a < B) (he : IsTubes I (annulus ×ˢ Ioo (-B) B) e)
    {m r : ℝ} (hr : 0 < r) (hm : 0 < m - r) (hm1 : m + r < 1) (L : FramedLink I M) {Q : Set ℂ}
    (hQ : IsCompact Q) (hQD : Q ⊆ annulus)
    (hLQ : ∀ i, ∀ v ∈ annulus, ∀ z ∈ Ioo (-B) B, e i (v, z) ∈ (L : Set M) → v ∈ Q) :
    ∃ (C : Set (ℂ × ℝ)) (N : ι → ℕ) (L' : FramedLink I M), IsCompact C ∧
      C ⊆ annulus ×ˢ Ioo (-B) B ∧ MovesIn (⋃ i, e i '' C) L L' ∧ IsFlat annulus e a m r N L' := by
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  obtain ⟨c, hc, hreg⟩ := exists_isTransverse isOpen_annulus (ha.trans haB) he b
  obtain ⟨C, L', h⟩ :=
    exists_isFlat_of_isTransverse ha haB hc he hr hm hm1 hb hLb hreg hQ hQD hLQ
  exact ⟨C, _, L', h⟩

end FurtherNotions.FlatCrossing
