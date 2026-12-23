/-
Framed links are isotoped to links that run straight through a box.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.Strips
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.DisjointSupports

/-!
# Framed links that run straight through a box

A framed link that meets a box in a set whose closure does not reach the sides of the box is
isotopic to one that runs straight through it: in the given interval of pages it consists of
products with short arcs of given curves.  The link is straightened near one page, and then this
page is stretched over the interval.

## Main results

* `FurtherNotions.KirbyFullness.exists_isSupportedFamily_stretch`: the stretching.
* `FurtherNotions.KirbyFullness.IsBox.exists_straight`: the isotopy.
-/

open Set Function Filter Topology Skein FurtherNotions.KirbyIsotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyFullness

open Manifold

section Stretch

variable {α β a b a' b' : ℝ} {U K : Set E2}

/-- An interval is carried onto another one by an isotopy with compact support. -/
theorem exists_isSupportedFamily_interval (hab : a < b) (hab' : a' < b')
    (h : Icc a b ⊆ Ioo α β) (h' : Icc a' b' ⊆ Ioo α β) :
    ∃ Φ : ℝ → ℝ → ℝ, IsSupportedFamily (Ioo α β) Φ ∧
      ∀ r' ∈ Icc a' b', ∃ r ∈ Icc a b, Φ 1 r = r' := by
  have hba : 0 < b - a := by linarith
  have hm : 0 < (b' - a') / (b - a) := div_pos (by linarith) hba
  let ℓ : ℝ → ℝ := fun r => a' + (r - a) * ((b' - a') / (b - a))
  have hℓ : ∀ r ∈ Icc a b, ℓ r ∈ Icc a' b' := fun r hr => by
    have h1 : (r - a) * ((b' - a') / (b - a)) ≤ (b - a) * ((b' - a') / (b - a)) :=
      mul_le_mul_of_nonneg_right (by linarith [hr.2]) hm.le
    rw [mul_div_cancel₀ _ hba.ne'] at h1
    have h2 : 0 ≤ (r - a) * ((b' - a') / (b - a)) := mul_nonneg (by linarith [hr.1]) hm.le
    constructor <;> simp only [ℓ] <;> linarith
  let f : ℝ → ℝ → ℝ := fun s r => (1 - s) * r + s * ℓ r
  have hf : ∀ s r, HasDerivAt (f s) ((1 - s) + s * ((b' - a') / (b - a))) r := fun s r => by
    have h1 := ((hasDerivAt_id r).const_mul (1 - s)).add
      (((((hasDerivAt_id r).sub_const a).mul_const ((b' - a') / (b - a))).const_add a').const_mul s)
    exact HasDerivAt.congr_deriv (f := f s) h1 (by simp)
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (1 - s) + s * ((b' - a') / (b - a)) := fun s hs => by
    obtain h0 | h0 := hs.2.eq_or_lt
    · rw [h0, sub_self, zero_add, one_mul]
      exact hm
    · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hs.1 hm.le)
  obtain ⟨Φ, τ, hΦ, -, -, -, hτ, -, hΦf⟩ := exists_supportedFamily_extending (K := Icc a b)
    (O := Ioo α β) (f := f) isCompact_Icc isOpen_univ (subset_univ _)
    (ContDiff.contDiffOn (by
      simp only [uncurry_def, f, ℓ]
      fun_prop))
    (fun r _ => by simp [f]) isOpen_Ioo isOpen_empty (fun _ _ hy => hy.1.elim)
    (fun s hs r _ r' _ hrr => by
      have h1 : ((1 - s) + s * ((b' - a') / (b - a))) * (r - r') = 0 := by
        have h2 : f s r - f s r' = 0 := sub_eq_zero.2 hrr
        rw [← h2]
        simp only [f, ℓ]
        ring
      exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (hpos s hs).ne'))
    (fun s hs r _ => by
      have h1 : Injective (fderiv ℝ (f s) r) := by
        rw [(hf s r).hasFDerivAt.fderiv]
        refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
        simpa [(hpos s hs).ne'] using hv
      exact ⟨h1, LinearMap.injective_iff_surjective.1 h1⟩)
    (fun s hs r hr => Or.inl (convex_Ioo α β (h hr) (h' (hℓ r hr)) (by linarith [hs.2]) hs.1
      (by ring)))
  refine ⟨Φ, hΦ, fun r' hr' => ?_⟩
  have hab'' : 0 < b' - a' := by linarith
  have h3 : (r' - a') / (b' - a') ≤ 1 := (div_le_one hab'').2 (by linarith [hr'.2])
  have h4 : 0 ≤ (r' - a') / (b' - a') := div_nonneg (by linarith [hr'.1]) hab''.le
  have hr : a + (r' - a') / (b' - a') * (b - a) ∈ Icc a b := by
    constructor <;> nlinarith
  refine ⟨_, hr, ?_⟩
  rw [hΦf.self_of_nhdsSet _ hr, hτ]
  simp only [f, ℓ]
  field_simp
  ring

/-- **Stretching.**  An interval of pages is stretched over another one, over a compact set `K` of
the plane, by an isotopy with compact support that keeps the second coordinate. -/
theorem exists_isSupportedFamily_stretch (hab : a < b) (hab' : a' < b') (h : Icc a b ⊆ Ioo α β)
    (h' : Icc a' b' ⊆ Ioo α β) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ Ξ, IsSupportedFamily (Ioo α β ×ˢ U) Ξ ∧ (∀ t z, (Ξ t z).2 = z.2) ∧
      ∀ x ∈ K, ∀ r' ∈ Icc a' b', ∃ r ∈ Icc a b, Ξ 1 (r, x) = (r', x) := by
  obtain ⟨Φ, hΦ, hΦr⟩ := exists_isSupportedFamily_interval hab hab' h h'
  obtain ⟨β', hβ, -, hβ1, C, hC, hCU, hβ0⟩ := exists_contDiff_eq_one_near hK hU hKU
  refine ⟨_, hΦ.fibre_fst hβ hC hCU hβ0, fun _ _ => rfl, fun x hx r' hr' => ?_⟩
  obtain ⟨r, hr, e⟩ := hΦr r' hr'
  refine ⟨r, hr, ?_⟩
  show (Φ (1 * β' x) r, x) = _
  rw [hβ1.self_of_nhdsSet x hx, mul_one, e]

end Stretch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] {J : Set ℝ} {U : Set E2} {χ : ℝ × E2 → M} {n : ℕ} {b : Fin n → ℝ × ℝ → M}

namespace IsBox

/-- **Straightening in a box.**  Let the bands `b` meet the pages of a closed interval in points
over a compact set `K`.  Then an isotopy in the box carries thin bands to bands that consist over a
smaller interval of products with short arcs of given curves, for every value `t` of the parameter
across the bands.  The number of curves is the number of crossings of the cores with a page, which
may be chosen in any given part of the interval, and the new bands are images of points over this
part. -/
theorem exists_straight (h : IsBox I J U χ) (hb : IsBandFamily I b) {α β α' β' α₀ β₀ : ℝ}
    (hJ : Icc α β ⊆ J) (hα : α < α') (hαβ : α' < β') (hβ : β' < β) (h₀ : α₀ < β₀)
    (hαβ₀ : Ioo α₀ β₀ ⊆ Ioo α β) {K : Set E2} (hK : IsCompact K) (hKU : K ⊆ U)
    (hbK : ∀ r ∈ Icc α β, ∀ x ∈ U, χ (r, x) ∈ bandSet b → x ∈ K) {γ : ∀ k, Fin k → ℝ → E2}
    (hγ : ∀ k j, ContDiff ℝ ∞ (γ k j)) (hγ0 : ∀ k, Injective fun j => γ k j 0)
    (hγU : ∀ k j, γ k j 0 ∈ U) (hγ' : ∀ k j, deriv (γ k j) 0 ≠ 0) :
    ∃ (w : ℝ) (g : M → M), 0 < w ∧ w ≤ 1 ∧ IsIsotopyEnd I (χ '' (J ×ˢ U)) g ∧
      (∀ y ∈ bandSet (thinBand w b), g y ∈ χ '' (Icc α' β' ×ˢ U) → y ∈ χ '' (Ioo α₀ β₀ ×ˢ U)) ∧
      ∃ r₀ ∈ Ioo α₀ β₀, ∀ t, |t| ≤ 1 → ∀ r ∈ Icc α' β', ∀ x ∈ U,
        (∃ i s, g (b i (s, w * t)) = χ (r, x)) ↔
          ∃ j, γ (crossings U χ b r₀).ncard j (w * t) = x := by
  have hJ₁ : Ioo α β ⊆ J := Ioo_subset_Icc_self.trans hJ
  have h₁ := h.mono isOpen_Ioo hJ₁
  have h₂ := h₁.mono isOpen_Ioo hαβ₀
  obtain ⟨r, hr₀, ht⟩ := h₂.exists_isTransverseTo hb.1 h₀ subset_rfl
  have hr := hαβ₀ hr₀
  have hbK' : ∀ i s, b i (s, 0) ∈ χ '' ({r} ×ˢ U) → b i (s, 0) ∈ χ '' ({r} ×ˢ K) := by
    rintro i s ⟨⟨r', x⟩, ⟨hr' : r' = r, hx⟩, e⟩
    subst r'
    exact ⟨(r, x), ⟨rfl, hbK r (Ioo_subset_Icc_self hr) x hx ⟨i, s, 0, by simp, e.symm⟩⟩, e⟩
  obtain ⟨F, hF, ⟨C, hC, hCU, hFC⟩, -, hst⟩ :=
    h₂.exists_isStraightAt_ncard hb.isBandGerm hr₀ ht hK hKU hbK' hγ hγ0 hγU hγ'
  obtain ⟨hb₁, -⟩ := exists_isotopicB_of_isIsotopyEnd hF hb (L := ⟨_, n, b, hb, rfl⟩) rfl
  -- the isotoped bands lie over a compact set as well
  let K' : Set E2 := K ∪ Prod.snd '' C
  have hK' : IsCompact K' := hK.union (hC.image continuous_snd)
  have hKU' : K' ⊆ U := union_subset hKU (by
    rintro _ ⟨z, hz, rfl⟩
    exact (hCU hz).2)
  have hb₁K : ∀ r ∈ Icc α β, ∀ x ∈ U, χ (r, x) ∈ bandSet (fun i q => F (b i q)) → x ∈ K' := by
    intro r' hr' x hx hmem
    by_contra hxK
    have hF' : F (χ (r', x)) = χ (r', x) := hFC _ fun ⟨z, hz, e⟩ => hxK (Or.inr ⟨z, hz, by
      rw [h.injOn ⟨hJ₁ (hαβ₀ (hCU hz).1), (hCU hz).2⟩ ⟨hJ hr', hx⟩ e]⟩)
    obtain ⟨i, s, t, h1, h2⟩ := hmem
    exact hxK (Or.inl (hbK r' hr' x hx ⟨i, s, t, h1, hF.injective (h2.trans hF'.symm)⟩))
  obtain ⟨δ₀, hδ₀, hsub₀⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_Ioo.mem_nhds hr₀)
  rw [Real.closedBall_eq_Icc] at hsub₀
  have hsub := hsub₀.trans hαβ₀
  obtain ⟨δ, ⟨hstrip, hδ0 : 0 < δ, hδδ₀⟩, -, hδ1⟩ := (((hst.exists_strips h₁ hb₁
    (fun j => (hγ _ j).continuous) (hγU _) hδ₀ hsub hK' hKU' fun r' hr' =>
      hb₁K r' (Ioo_subset_Icc_self (hsub hr'))).and (Ioc_mem_nhdsGT hδ₀)).and
        (Ioc_mem_nhdsGT one_pos)).exists
  have hrδ₀ : Icc (r - δ) (r + δ) ⊆ Ioo α₀ β₀ :=
    (Icc_subset_Icc (by linarith) (by linarith)).trans hsub₀
  have hrδ := hrδ₀.trans hαβ₀
  obtain ⟨Ξ, hΞ, hΞ2, hΞr⟩ := exists_isSupportedFamily_stretch (a := r - δ) (b := r + δ)
    (by linarith) hαβ hrδ (Icc_subset_Ioo hα hβ) hK' h₁.isOpen_snd hKU'
  obtain ⟨G, hG, hGΞ, C', hC', hCU', hGC⟩ := h₁.exists_isIsotopyEnd hΞ
  -- the stretched interval
  have key : ∀ y ∈ bandSet (fun i q => F (b i q)), ∀ r' ∈ Icc α' β', ∀ x ∈ U, G y = χ (r', x) →
      ∃ r₂ ∈ Icc (r - δ) (r + δ), y = χ (r₂, x) := by
    intro y hy r' hr' x hx e
    have hr'' : r' ∈ Ioo α β := Icc_subset_Ioo hα hβ hr'
    have hy' : y ∈ χ '' (Ioo α β ×ˢ U) := by
      by_contra hn
      refine hn ⟨(r', x), ⟨hr'', hx⟩, ?_⟩
      rw [← e, hGC _ fun h => hn (image_mono hCU' h)]
    obtain ⟨⟨r₁, x₁⟩, hz, rfl⟩ := hy'
    rw [hGΞ _ hz] at e
    have e' := h₁.injOn (hΞ.mapsTo 1 hz) ⟨hr'', hx⟩ e
    obtain rfl : x₁ = x := by rw [← show (Ξ 1 (r₁, x₁)).2 = x₁ from hΞ2 1 _, e']
    obtain ⟨r₂, hr₂, e₂⟩ := hΞr x₁ (hb₁K r₁ (Ioo_subset_Icc_self hz.1) x₁ hx hy) r' hr'
    obtain rfl : r₂ = r₁ := congrArg Prod.fst ((hΞ.bijective 1).1 (e₂.trans e'.symm))
    exact ⟨r₂, hr₂, rfl⟩
  have hδt : ∀ t : ℝ, |t| ≤ 1 → |δ * t| ≤ δ := fun t ht => by
    rw [abs_mul, abs_of_pos hδ0]
    exact mul_le_of_le_one_right hδ0.le ht
  refine ⟨δ, G ∘ F, hδ0, hδ1, (hG.comp hF).mono ?_, ?_, r, hr₀, fun t ht r' hr' x hx => ?_⟩
  · exact union_subset (image_mono (prod_mono hJ₁ subset_rfl))
      (image_mono (prod_mono (hαβ₀.trans hJ₁) subset_rfl))
  · rintro _ ⟨i, s, t, ht, rfl⟩ ⟨⟨r', x⟩, ⟨hr', hx⟩, e⟩
    rw [thinBand_apply] at e ⊢
    obtain ⟨r₂, hr₂, e₂⟩ := key (F (b i (s, δ * t)))
      ⟨i, s, δ * t, (hδt t ht).trans hδ1, rfl⟩ r' hr' x hx e.symm
    rw [← hF.mem_iff, e₂]
    exact mem_image_of_mem χ ⟨hrδ₀ hr₂, hx⟩
  constructor
  · rintro ⟨i, s, e⟩
    obtain ⟨r₂, hr₂, e₂⟩ := key _ ⟨i, s, δ * t, (hδt t ht).trans hδ1, rfl⟩ r' hr' x hx e
    exact (hstrip _ (hδt t ht) r₂ hr₂ x hx).1 ⟨i, s, e₂⟩
  · intro hj
    obtain ⟨i, s, e⟩ := (hstrip _ (hδt t ht) r ⟨by linarith, by linarith⟩ x hx).2 hj
    obtain ⟨r₂, hr₂, e₂⟩ := hΞr x (hb₁K r (Ioo_subset_Icc_self hr) x hx
      ⟨i, s, δ * t, (hδt t ht).trans hδ1, e⟩) r' hr'
    obtain ⟨i', s', e'⟩ := (hstrip _ (hδt t ht) r₂ hr₂ x hx).2 hj
    refine ⟨i', s', ?_⟩
    show G (F (b i' (s', δ * t))) = _
    rw [e', hGΞ _ ⟨hrδ hr₂, hx⟩, e₂]

end IsBox

/-- Bands that are made thinner and moved by an isotopy of the manifold sweep out an isotopic
link. -/
theorem exists_isotopicB_thinBand {U : Set M} {g : M → M} (hg : IsIsotopyEnd I U g)
    (hb : IsBandFamily I b) {L : FramedLink I M} (hL : (L : Set M) = bandSet b) {w : ℝ} (hw : 0 < w)
    (hw1 : w ≤ 1) : IsBandFamily I (fun i q => g (thinBand w b i q)) ∧
      ∃ L' : FramedLink I M, (L' : Set M) = bandSet (fun i q => g (thinBand w b i q)) ∧
        L.IsotopicB L' := by
  have hb' := hb.thinBand hw hw1
  obtain ⟨h, L', hL', hLL'⟩ := exists_isotopicB_of_isIsotopyEnd hg hb'
    (L := ⟨bandSet (thinBand w b), n, _, hb', rfl⟩) rfl
  exact ⟨h, L', hL', (FramedLink.bandIsotopic_thinBand hb hw hw1 hL rfl).isotopic.trans _ _ _ hLL'⟩

end FurtherNotions.KirbyFullness

end
