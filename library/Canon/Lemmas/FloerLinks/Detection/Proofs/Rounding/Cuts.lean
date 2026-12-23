/-
Isotopic cuts: a change of width and a family of pieces and sheets.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Rounding.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width

/-!
# Isotopic cuts

Cuts of two admissible widths, and cuts of small width along a smooth family of pieces and sheets,
are carried to each other by diffeomorphisms that keep the signs of the suture functions on the
edges.  So the model of a piece may be changed in a family before it is cut.  If no sheet of the
family takes the value `-1`, they also keep the sign of the imaginary parts on the cuts, that is
the side of the sheet.

## Main results

* `FloerLinks.Detection.CarriesSide`: a map carries one side with a sign to another.
* `FloerLinks.Detection.KeepsPositiveInside`: a map keeps where a function is positive on a side.
* `FloerLinks.Detection.exists_carriesSide_cut_width`
* `FloerLinks.Detection.exists_carriesSide_cut_family`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FloerLinks.Detection

open Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The map carries the side of `u` to that of `w`, and on the edge the signs of `S` to those of
`T`. -/
def CarriesSide (E : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (u S w T : N → ℝ) : Prop :=
  ∀ x, (0 < w (E x) ↔ 0 < u x) ∧ (w (E x) = 0 ↔ u x = 0) ∧
    (u x = 0 → (0 < T (E x) ↔ 0 < S x) ∧ (T (E x) = 0 ↔ S x = 0))

variable {E F : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {u S w T r R : N → ℝ}

/-- Carrying is transitive. -/
theorem CarriesSide.trans (h : CarriesSide E u S w T) (h' : CarriesSide F w T r R) :
    CarriesSide (E.trans F) u S r R := fun x =>
  ⟨(h' (E x)).1.trans (h x).1, (h' (E x)).2.1.trans (h x).2.1, fun hx =>
    ⟨((h' (E x)).2.2 ((h x).2.1.2 hx)).1.trans ((h x).2.2 hx).1,
      ((h' (E x)).2.2 ((h x).2.1.2 hx)).2.trans ((h x).2.2 hx).2⟩⟩

/-- Carrying goes back along the inverse. -/
theorem CarriesSide.symm (h : CarriesSide E u S w T) : CarriesSide E.symm w T u S := fun y => by
  have hy := h (E.symm y)
  rw [E.apply_symm_apply] at hy
  exact ⟨hy.1.symm, hy.2.1.symm, fun h0 => ⟨((hy.2.2 (hy.2.1.1 h0)).1).symm,
    ((hy.2.2 (hy.2.1.1 h0)).2).symm⟩⟩

/-- Inside the side of `u` the function `g` is positive at the image just where `f` is at the
point. -/
def KeepsPositiveInside (E : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (u f g : N → ℝ) : Prop :=
  ∀ x, 0 < u x → (0 < g (E x) ↔ 0 < f x)

/-- Keeping is transitive along a carrying map. -/
theorem KeepsPositiveInside.trans {f g k : N → ℝ} (h : KeepsPositiveInside E u f g)
    (h' : KeepsPositiveInside F w g k) (hE : CarriesSide E u S w T) :
    KeepsPositiveInside (E.trans F) u f k :=
  fun x hx => (h' (E x) ((hE x).1.2 hx)).trans (h x hx)

/-- Keeping goes back along the inverse of a carrying map. -/
theorem KeepsPositiveInside.symm {f g : N → ℝ} (h : KeepsPositiveInside E u f g)
    (hE : CarriesSide E u S w T) :
    KeepsPositiveInside E.symm w g f := fun y hy => by
  have := h (E.symm y) ((hE (E.symm y)).1.1 (by rwa [E.apply_symm_apply]))
  rwa [E.apply_symm_apply, iff_comm] at this

/-- Off the sheet and the value `-1` the imaginary part of a sheet does not vanish. -/
theorem im_ne_zero_of_cutGauge_pos {P : Piece N} {φ : N → ℂ} (hφ : P.IsSheet φ)
    (hne : ∀ x ∈ P.side, φ x ≠ -1) {x : N} (hh : 0 ≤ P.height x)
    (hg : 0 < Piece.cutGauge φ x) : (φ x).im ≠ 0 := fun him => by
  have h1 : ‖φ x‖ * ‖φ x‖ = 1 := by rw [hφ.norm_eq_one x hh, one_mul]
  rw [Complex.norm_mul_self_eq_normSq, Complex.normSq_apply, him] at h1
  rcases mul_self_eq_one_iff.1 (by simpa using h1 : (φ x).re * (φ x).re = 1) with h | h
  exacts [hg.ne' (by simp [Piece.cutGauge, Complex.normSq_apply, h, him]),
    hne x hh (Complex.ext (by simpa using h) (by simpa using him))]

/-- Off the value `-1` the imaginary part of a sheet does not vanish on a cut. -/
theorem im_ne_zero_of_cutHeight_nonneg {P : Piece N} {φ : N → ℂ} {δ : ℝ} (hφ : P.IsSheet φ)
    (hδ : 0 < δ) (hne : ∀ x ∈ P.side, φ x ≠ -1) {x : N} (hx : 0 ≤ P.cutHeight φ δ x) :
    (φ x).im ≠ 0 := by
  obtain ⟨hh, hne₁⟩ := P.cutHeight_nonneg_subset hδ hx
  exact im_ne_zero_of_cutGauge_pos hφ hne (le_of_lt hh)
    (Complex.normSq_pos.2 (sub_ne_zero.2 fun h => hne₁ ⟨le_of_lt hh, h⟩))

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- Along a regular family of sides with transversal signs some diffeomorphism carries the first
to the last and keeps where a continuous family is positive, if it has no zero inside the sides. -/
theorem exists_carriesSide_keepsPositiveInside {H S : ℝ → N → ℝ}
    (hH : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => H p.1 p.2)
    (hS : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => S p.1 p.2)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (H t) x ≠ 0)
    (htr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = 0 → S t x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (H t y, S t y)) x)) :
    ∃ E : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, CarriesSide E (H 0) (S 0) (H 1) (S 1) ∧
      ∀ f : ℝ → N → ℝ, Continuous (fun p : ℝ × N => f p.1 p.2) →
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < H t x → f t x ≠ 0) →
        KeepsPositiveInside E (H 0) (f 0) (f 1) := by
  obtain ⟨e, hec, he0, -, he⟩ := exists_isotopy_of_family hH hS isCompact_univ isOpen_univ
    (subset_univ _) (fun _ _ _ _ => mem_univ _) hreg htr
  refine ⟨e 1, he 1 (right_mem_Icc.2 zero_le_one), fun f hf hne x hx => ?_⟩
  have hγ : Continuous fun t => f t (e t x) :=
    hf.comp (continuous_id.prodMk (hec.comp (continuous_id.prodMk continuous_const)))
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, f t (e t x) ≠ 0 := fun t ht =>
    hne t ht _ ((he t ht x).1.2 hx)
  have hx0 := he0 x
  rcases (h0 0 (left_mem_Icc.2 zero_le_one)).lt_or_gt with h | h
  · refine iff_of_false (fun h' => ?_) (by rw [hx0] at h; exact h.not_gt)
    obtain ⟨t, ht, h''⟩ := intermediate_value_Icc zero_le_one hγ.continuousOn ⟨h.le, h'.le⟩
    exact h0 t ht h''
  · refine iff_of_true (by_contra fun h' => ?_) (by rwa [hx0] at h)
    obtain ⟨t, ht, h''⟩ :=
      intermediate_value_Icc' zero_le_one hγ.continuousOn ⟨not_lt.1 h', h.le⟩
    exact h0 t ht h''

/-- Along a regular family of sides with transversal signs some diffeomorphism carries the first
to the last. -/
theorem exists_carriesSide_of_family {H S : ℝ → N → ℝ}
    (hH : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => H p.1 p.2)
    (hS : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => S p.1 p.2)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (H t) x ≠ 0)
    (htr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = 0 → S t x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (H t y, S t y)) x)) :
    ∃ E : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, CarriesSide E (H 0) (S 0) (H 1) (S 1) :=
  (exists_carriesSide_keepsPositiveInside hH hS hreg htr).imp fun _ h => h.1

/-- Cuts of two admissible widths of one sheet are carried to each other. -/
theorem exists_carriesSide_cut_width {P : Piece N} {φ : N → ℂ} {ε δ : ℝ} (hφ : P.IsSheet φ)
    (h : P.IsAdmissibleWidth φ ε) (hδ : δ ∈ Ioc 0 ε) :
    ∃ E : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
      CarriesSide E (P.cutHeight φ ε) (P.cutSign φ) (P.cutHeight φ δ) (P.cutSign φ) ∧
      ((∀ x ∈ P.side, φ x ≠ -1) →
        KeepsPositiveInside E (P.cutHeight φ ε) (fun x => (φ x).im) fun x => (φ x).im) := by
  have hγ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × N => P.cutHeight φ ((1 - p.1) * ε + p.1 * δ) p.2 :=
    (((Piece.contMDiff_cutGauge hφ.contMDiff).mul P.isCompactSide.contMDiff).comp
      contMDiff_snd).sub (((contMDiff_const.sub contMDiff_fst).mul contMDiff_const).add
        (contMDiff_fst.mul contMDiff_const))
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * ε + t * δ ∈ Ioc 0 ε := fun t ht => by
    constructor <;> nlinarith [ht.1, ht.2, hδ.1, hδ.2]
  obtain ⟨E, hE, hkeep⟩ := exists_carriesSide_keepsPositiveInside
    (H := fun t => P.cutHeight φ ((1 - t) * ε + t * δ)) (S := fun _ => P.cutSign φ) hγ
    ((Piece.contMDiff_cutSign hφ.contMDiff).comp contMDiff_snd)
    (fun t ht x hx => (h.2 _ (hmem t ht)).1.regular x hx)
    fun t ht x hx hs => (h.2 _ (hmem t ht)).2 x hx hs
  refine ⟨E, by simpa using hE, fun hne => ?_⟩
  simpa using hkeep (fun _ x => (φ x).im)
    (Complex.continuous_im.comp (hφ.contMDiff.continuous.comp continuous_snd))
    fun t ht x hx => im_ne_zero_of_cutHeight_nonneg hφ (hmem t ht).1 hne hx.le

/-- Cuts of small width along a smooth family of pieces and sheets are carried to each other. -/
theorem exists_carriesSide_cut_family {P : ℝ → Piece N} {Φ : ℝ → N → ℂ}
    (hH : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => (P p.1).height p.2)
    (hS : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => (P p.1).sign p.2)
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × N => Φ p.1 p.2)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, (P s).IsSheet (Φ s)) :
    ∃ δ₀ > (0 : ℝ), (∀ s ∈ Icc (0 : ℝ) 1, (P s).IsAdmissibleWidth (Φ s) δ₀) ∧
      ∀ δ ∈ Ioc 0 δ₀, ∃ E : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
        CarriesSide E ((P 0).cutHeight (Φ 0) δ) ((P 0).cutSign (Φ 0))
          ((P 1).cutHeight (Φ 1) δ) ((P 1).cutSign (Φ 1)) ∧
        ((∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ (P s).side, Φ s x ≠ -1) →
          KeepsPositiveInside E ((P 0).cutHeight (Φ 0) δ) (fun x => (Φ 0 x).im)
            fun x => (Φ 1 x).im) := by
  obtain ⟨δ₀, -, hpos, hadm⟩ := Piece.exists_isAdmissibleWidth_family isCompact_Icc isCompact_univ
    (fun _ _ => subset_univ _) hH hS hΦ hs one_pos
  refine ⟨δ₀, hpos, hadm, fun δ hδ => ?_⟩
  have hre : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => (Φ p.1 p.2).re :=
    Complex.reCLM.contDiff.contMDiff.comp hΦ
  have him : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => (Φ p.1 p.2).im :=
    Complex.imCLM.contDiff.contMDiff.comp hΦ
  have hg : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => Piece.cutGauge (Φ p.1) p.2 := by
    have e : (fun p : ℝ × N => Piece.cutGauge (Φ p.1) p.2) = fun p =>
        ((Φ p.1 p.2).re - 1) * ((Φ p.1 p.2).re - 1) + (Φ p.1 p.2).im * (Φ p.1 p.2).im :=
      funext fun p => by simp [Piece.cutGauge, Complex.normSq_apply]
    rw [e]
    exact ((hre.sub contMDiff_const).mul (hre.sub contMDiff_const)).add (him.mul him)
  obtain ⟨E, hE, hkeep⟩ := exists_carriesSide_keepsPositiveInside
    (H := fun t => (P t).cutHeight (Φ t) δ) (S := fun t => (P t).cutSign (Φ t))
    ((hg.mul hH).sub contMDiff_const) ((hg.mul hS).sub (hH.mul him))
    (fun t ht x hx => ((hadm t ht).2 δ hδ).1.regular x hx)
    fun t ht x hx hsx => ((hadm t ht).2 δ hδ).2 x hx hsx
  exact ⟨E, hE, fun hne => hkeep (fun t x => (Φ t x).im) him.continuous
    fun t ht x hx => im_ne_zero_of_cutHeight_nonneg (hs t ht) hδ.1 (hne t ht) hx.le⟩

end FloerLinks.Detection
