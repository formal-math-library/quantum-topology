/-
Parallel copies along bands and the parallel cable.
-/
import Canon.Bridge.Proofs.Skein.Thicken
import Canon.Lemmas.Skein.Cable
import Canon.Other.Proofs.Skein.Threading
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Longitudes of a band and the parallel cable

`Canon.IsSmoothBand.longitudes` makes a framed link, given by curves with a normal vector field,
out of circles of constant height in an embedded band.  `Skein.cable` replaces a band by parallel
bands inside it.  Thickening the longitudes along their fields gives the parallel cable.

## Main results

* `Published2.Links.Skein.linkClass_longitudes`: longitudes of one band.
* `Published2.Links.Skein.linkClass_eq_cable`: longitudes of finitely many disjoint bands.
* `Published2.Links.Skein.exists_linkClass_eq_cable_of_isParallelCopies`: parallel copies of the
  components of a framed link.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.Skein

open _root_.Skein _root_.Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Disjoint embedded bands of half-width `δ` in the interior satisfy the band conditions over
the heights of absolute value at most `δ`. -/
private theorem bandConditions {n : ℕ} {e : Fin n → ℝ × ℝ → M} {δ : ℝ}
    (he : ∀ c, Canon.IsSmoothBand I (e c) δ)
    (hd : ∀ c c' t t' s s', |s| ≤ δ → |s'| ≤ δ → e c (t, s) = e c' (t', s') → c = c')
    (hint : ∀ c t s, |s| ≤ δ → I.IsInteriorPoint (e c (t, s))) :
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (e i)) ∧
      (∀ i s t, e i (s + 1, t) = e i (s, t)) ∧
      (∀ i s t, t ∈ {t : ℝ | |t| ≤ δ} → Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (e i) (s, t))) ∧
      (∀ i j s t s' t', t ∈ {t : ℝ | |t| ≤ δ} → t' ∈ {t : ℝ | |t| ≤ δ} →
        e i (s, t) = e j (s', t') → i = j ∧ t = t' ∧ ∃ k : ℤ, s' = s + k) ∧
      ∀ i s t, t ∈ {t : ℝ | |t| ≤ δ} → I.IsInteriorPoint (e i (s, t)) := by
  refine ⟨fun i => (he i).smooth, fun i s t => (he i).periodic t s,
    fun i s t ht => (he i).immersion s t ht, fun i j s t s' t' ht ht' h => ?_, hint⟩
  obtain rfl := hd i j s s' t t' ht ht' h
  exact ⟨rfl, (he i).injective s s' t t' ht ht' h⟩

/-- Bands of half-width `δ`, rescaled to half-width one, form a family of bands. -/
theorem isBandFamily_rescale {n : ℕ} {e : Fin n → ℝ × ℝ → M} {δ : ℝ} (hδ : 0 < δ)
    (he : ∀ c, Canon.IsSmoothBand I (e c) δ)
    (hd : ∀ c c' t t' s s', |s| ≤ δ → |s'| ≤ δ → e c (t, s) = e c' (t', s') → c = c')
    (hint : ∀ c t s, |s| ≤ δ → I.IsInteriorPoint (e c (t, s))) :
    IsBandFamily I fun c (p : ℝ × ℝ) => e c (p.1, δ * p.2) := by
  have key : ∀ c, (fun p => e (id c) (widthAffine 0 δ p)) = fun p : ℝ × ℝ => e c (p.1, δ * p.2) :=
    fun c => funext fun p => by simp [widthAffine]
  obtain ⟨h1, h2, h3, h4, h5⟩ := bandConditions_comp_widthAffine (W' := {t : ℝ | |t| ≤ 1})
    (bandConditions he hd hint) id (fun _ => 0) (fun _ => δ) (fun _ => hδ.ne')
    (fun j t ht => by
      show |0 + δ * t| ≤ δ
      rw [zero_add, abs_mul, abs_of_pos hδ]
      exact mul_le_of_le_one_right hδ.le ht) fun j j' h _ _ _ _ _ => h
  refine ⟨fun c => by simpa only [key] using h1 c, fun c s t => ?_, fun c s t ht => ?_,
    fun i j s t s' t' ht ht' h => ?_, fun c s t ht => ?_⟩
  · simpa using h2 c s t
  · have := h3 c s t ht
    rwa [key] at this
  · exact h4 i j s t s' t' ht ht' (by simpa using h)
  · simpa using h5 c s t ht

variable [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ E]

/-- The link `L` consists of longitudes at the heights `x j` of disjoint embedded bands `e c` of
half-width `δ` in the interior, `k c` of them in the band `c`.  Then thickening `L` along its
framing gives the parallel cable of the bands with multiplicities `k`. -/
theorem linkClass_eq_cable {n : ℕ} {e : Fin n → ℝ × ℝ → M} {δ : ℝ} (hδ : 0 < δ)
    (he : ∀ c, Canon.IsSmoothBand I (e c) δ)
    (hd : ∀ c c' t t' s s', |s| ≤ δ → |s'| ≤ δ → e c (t, s) = e c' (t', s') → c = c')
    (hint : ∀ c t s, |s| ≤ δ → I.IsInteriorPoint (e c (t, s)))
    (k : Fin n → ℕ) (L : Canon.FramedLink I M)
    (f : Fin L.numComponents ≃ (c : Fin n) × Fin (k c)) (x : Fin L.numComponents → ℝ)
    (hx : ∀ j j', (f j).1 = (f j').1 → x j = x j' → j = j') (hlt : ∀ j, |x j| < δ)
    (hL : ∀ j t, L.band j t = Canon.bandLongitude I (e (f j).1) (x j) t) :
    linkClass L = Quotient.mk (FramedLink.isotopySetoid I M)
      (cable I (fun c (p : ℝ × ℝ) => e c (p.1, δ * p.2)) k) := by
  have hB := isBandFamily_rescale hδ he hd hint
  -- the germ of bands along `L` given by the bands `e c` around the heights `x j`
  let G : Fin L.numComponents → ℝ × ℝ → M := fun j p => e (f j).1 (p.1, x j + p.2)
  have hG : IsBandGerm I G := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := bandConditions_comp_widthAffine (W' := {(0 : ℝ)})
      (bandConditions he hd hint) (fun j => (f j).1) x (fun _ => 1) (fun _ => one_ne_zero)
      (fun j t ht => by rw [mem_singleton_iff.1 ht]; simpa using (hlt j).le)
      fun j j' h t ht t' ht' h' => hx j j' h <| by
        simpa [mem_singleton_iff.1 ht, mem_singleton_iff.1 ht'] using h'
    have key : ∀ j, (fun p => e (f j).1 (widthAffine (x j) 1 p)) = G j := fun j =>
      funext fun p => by simp [widthAffine, G]
    refine ⟨fun j => key j ▸ h1 j, fun j s t => ?_, fun j s => ?_, fun i j s s' h => ?_,
      fun j s => ?_⟩
    · simpa using h2 j s t
    · have := h3 j s 0 rfl
      rwa [key] at this
    · have := h4 i j s 0 s' 0 rfl rfl (by simpa [G] using h)
      exact ⟨this.1, this.2.2⟩
    · simpa [G] using h5 j s 0 rfl
  have hGL : IsGermOf L G := by
    refine ⟨hG, fun j t => (tangentMap_core_eq_iff G j t _).2 ?_⟩
    rw [hL]
    refine ⟨by simp [G, Canon.bandLongitude], ?_⟩
    have h := ((((he (f j).1).smooth.mdifferentiableAt (by simp)) :
        MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (e (f j).1) (widthAffine (x j) 1 (t, 0))).hasMFDerivAt.comp
      ((t, 0) : ℝ × ℝ) (hasFDerivAt_widthAffine (x j) 1 (t, 0)).hasMFDerivAt).mfderiv
    rw [show e (f j).1 ∘ widthAffine (x j) 1 = G j from
      funext fun p => by simp [widthAffine, G]] at h
    refine (DFunLike.congr_fun h ((0 : ℝ), (1 : ℝ))).trans ?_
    show (mfderiv 𝓘(ℝ, ℝ × ℝ) I (e (f j).1) (t, x j + 1 * 0) : ℝ × ℝ →L[ℝ] E)
        ((0 : ℝ), (1 : ℝ) * 1) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (e (f j).1) (t, x j) : ℝ × ℝ →L[ℝ] E) ((0 : ℝ), (1 : ℝ))
    rw [mul_one]
    exact congrArg (fun r => (mfderiv 𝓘(ℝ, ℝ × ℝ) I (e (f j).1) (t, r) : ℝ × ℝ →L[ℝ] E)
      ((0 : ℝ), (1 : ℝ))) (by ring : x j + 1 * 0 = x j)
  obtain ⟨ε₀, hε₀, hband⟩ := exists_pos_forall_isBandFamily hG
  obtain ⟨ε, ⟨hεle, hεlt⟩, hε⟩ : ∃ ε : ℝ, (ε ≤ ε₀ ∧ ∀ j, |x j| + ε ≤ δ) ∧ 0 < ε := by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ ε₀ ∧ ∀ j, |x j| + ε ≤ δ := by
      refine nhdsWithin_le_nhds ((eventually_le_nhds hε₀).and (Filter.eventually_all.2 fun j => ?_))
      filter_upwards [eventually_le_nhds (sub_pos.2 (hlt j))] with ε h
      linarith
    exact (h.and self_mem_nhdsWithin).exists
  replace hband := hband ε hε hεle
  rw [linkClass_eq_germClass hGL, germClass_eq hG hε hband ⟨_, _, _, hband, rfl⟩ rfl]
  -- the heights in each band in increasing order
  let y : ∀ c, Fin (k c) → ℝ := fun c a => x (f.symm ⟨c, a⟩)
  let σ : ∀ c, Equiv.Perm (Fin (k c)) := fun c => Tuple.sort (y c)
  have hy : ∀ c, StrictMono (y c ∘ σ c) := fun c =>
    (Tuple.monotone_sort (y c)).strictMono_of_injective <| Injective.comp (fun a a' h => by
      simpa using hx (f.symm ⟨c, a⟩) (f.symm ⟨c, a'⟩) (by simp) h) (σ c).injective
  let u : Fin n → ℕ → ℝ := fun c j => if h : j < k c then (y c (σ c ⟨j, h⟩) - ε) / δ else 0
  let v : Fin n → ℕ → ℝ := fun c j => if h : j < k c then (y c (σ c ⟨j, h⟩) + ε) / δ else 0
  refine Quotient.sound ((FramedLink.cable_bandIsotopic hB k u v (fun c j hj => ?_)
    (fun c j hj => ?_) (fun c j hj => ?_) (fun c j' hj' j hj => ?_) _ ?_).isotopic.symm)
  · simp only [u, v, hj, ↓reduceDIte]
    gcongr
    linarith
  · simp only [u, hj, ↓reduceDIte]
    rw [le_div_iff₀ hδ]
    linarith [hεlt (f.symm ⟨c, σ c ⟨j, hj⟩⟩), neg_abs_le (x (f.symm ⟨c, σ c ⟨j, hj⟩⟩))]
  · simp only [v, hj, ↓reduceDIte]
    rw [div_le_iff₀ hδ]
    linarith [hεlt (f.symm ⟨c, σ c ⟨j, hj⟩⟩), le_abs_self (x (f.symm ⟨c, σ c ⟨j, hj⟩⟩))]
  · simp only [u, v, hj', hj.trans hj', ↓reduceDIte]
    gcongr
    have hlt' : y c (σ c ⟨j, hj.trans hj'⟩) < y c (σ c ⟨j', hj'⟩) :=
      hy c (show (⟨j, hj.trans hj'⟩ : Fin (k c)) < ⟨j', hj'⟩ from hj)
    by_contra hle
    push Not at hle
    have hm := hband.2.2.2.1 (f.symm ⟨c, σ c ⟨j, hj.trans hj'⟩⟩) (f.symm ⟨c, σ c ⟨j', hj'⟩⟩) 0
      ((y c (σ c ⟨j', hj'⟩) - y c (σ c ⟨j, hj.trans hj'⟩)) / 2 / ε) 0
      (-((y c (σ c ⟨j', hj'⟩) - y c (σ c ⟨j, hj.trans hj'⟩)) / 2 / ε)) ?_ ?_ ?_
    · have := hm.1
      simp at this
      omega
    · rw [abs_of_nonneg (by positivity), div_le_iff₀ hε]
      linarith
    · rw [abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ hε]
      linarith
    · simp only [thinBand_apply, G, Equiv.apply_symm_apply]
      refine congrArg (fun r => e c (0, r)) ?_
      show y c _ + _ = y c _ + _
      field_simp
      ring
  · ext z
    simp only [mem_iUnion, mem_image, mem_prod, mem_univ, true_and, Finset.mem_range, Prod.exists,
      exists_prop]
    constructor
    · rintro ⟨a, s, t, ht, rfl⟩
      have ha : y (f a).1 (σ _ ((σ _).symm (f a).2)) = x a := by simp [y]
      refine ⟨(f a).1, s, (x a + ε * t) / δ, ⟨((σ _).symm (f a).2 : Fin _), Fin.is_lt _, ?_⟩, ?_⟩
      · simp only [u, v, Fin.is_lt, ↓reduceDIte, Fin.eta, ha]
        constructor <;> gcongr <;> nlinarith [(abs_le.1 ht).1, (abs_le.1 ht).2]
      · rw [thinBand_apply, mul_div_cancel₀ _ hδ.ne']
    · rintro ⟨c, s, t, ⟨j, hj, ht⟩, rfl⟩
      simp only [u, v, hj, ↓reduceDIte, mem_Icc, div_le_iff₀ hδ, le_div_iff₀ hδ] at ht
      refine ⟨f.symm ⟨c, σ c ⟨j, hj⟩⟩, s, (δ * t - y c (σ c ⟨j, hj⟩)) / ε, ?_, ?_⟩
      · rw [abs_le, le_div_iff₀ hε, div_le_iff₀ hε]
        constructor <;> linarith [ht.1, ht.2]
      · rw [thinBand_apply]
        simp only [G, Equiv.apply_symm_apply]
        refine congrArg (fun r => e c (s, r)) ?_
        show y c _ + _ = _
        field_simp
        ring

/-- **Longitudes of a band and the parallel cable.**  Let `e` be an embedded band of half-width `δ`
in the interior of a Hausdorff manifold.  The framed link formed by `n` different longitudes of
`e`, thickened along its framing, is isotopic to the parallel cable which replaces the band, with
its height rescaled to `[-1, 1]`, by `n` parallel bands. -/
theorem linkClass_longitudes {e : ℝ × ℝ → M} {δ : ℝ} (h : Canon.IsSmoothBand I e δ)
    (hint : ∀ t s, |s| ≤ δ → I.IsInteriorPoint (e (t, s))) {n : ℕ} (s : Fin n → ℝ)
    (hinj : Injective s) (hs : ∀ j, |s j| < δ) :
    linkClass (h.longitudes s hinj hs) = Quotient.mk (FramedLink.isotopySetoid I M)
      (cable I (fun (_ : Fin 1) (p : ℝ × ℝ) => e (p.1, δ * p.2)) fun _ => n) :=
  linkClass_eq_cable h.width_pos (fun _ => h) (fun _ _ _ _ _ _ _ _ _ => Subsingleton.elim _ _)
    (fun _ => hint) (fun _ : Fin 1 => n) (h.longitudes s hinj hs)
    (Equiv.uniqueSigma fun _ : Fin 1 => Fin n).symm s (fun _ _ _ h => hinj h) hs fun _ _ => rfl

/-- **Parallel copies and the parallel cable.**  Let `L` be the union of `i c` parallel copies of
each component `c` of the framed link `K`, in a Hausdorff manifold without boundary.  Then some
family of bands thickens `K` along its framing, and its parallel cable with multiplicities `i`
thickens `L`. -/
theorem exists_linkClass_eq_cable_of_isParallelCopies [BoundarylessManifold I M]
    {K L : Canon.FramedLink I M} {i : Fin K.numComponents → ℕ} (h : K.IsParallelCopies i L) :
    ∃ b : Fin K.numComponents → ℝ × ℝ → M, IsBandFamily I b ∧
      linkClass K = Quotient.mk (FramedLink.isotopySetoid I M)
        (FramedLink.ofSet I (bandSet b)) ∧
      linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) (cable I b i) := by
  obtain ⟨e, δ', he', hd', hK, f, s, hs, hlt, hL⟩ := h
  -- a positive half-width, also when there is no component
  obtain ⟨δ, hδ, he, hd, hlt⟩ : ∃ δ : ℝ, 0 < δ ∧ (∀ c, Canon.IsSmoothBand I (e c) δ) ∧
      (∀ c c' t t' s s', |s| ≤ δ → |s'| ≤ δ → e c (t, s) = e c' (t', s') → c = c') ∧
      ∀ j, |s j| < δ := by
    rcases isEmpty_or_nonempty (Fin K.numComponents) with h | ⟨⟨c⟩⟩
    · exact ⟨1, one_pos, fun c => h.elim c, fun c => h.elim c, fun j => h.elim (f j).1⟩
    · exact ⟨δ', (he' c).width_pos, he', hd', hlt⟩
  have hint : ∀ c t s, |s| ≤ δ → I.IsInteriorPoint (e c (t, s)) := fun _ _ _ _ =>
    BoundarylessManifold.isInteriorPoint
  have hB := isBandFamily_rescale hδ he hd hint
  refine ⟨_, hB, ?_, linkClass_eq_cable hδ he hd hint i L f s hs hlt hL⟩
  rw [linkClass_eq_cable hδ he hd hint (fun _ => 1) K
    (Equiv.sigmaUnique _ fun _ => Fin 1).symm (fun _ => 0) (fun _ _ h _ => h)
    (fun _ => by simpa using hδ) hK,
    cable_one hB _ (FramedLink.coe_ofSet_bandSet hB)]

end Published2.Links.Skein
