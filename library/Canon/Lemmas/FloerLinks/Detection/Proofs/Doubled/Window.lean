/-
Flows in a thin window about a sheet.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Doubled.Clamp
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarExistence

/-!
# Flows in a thin window about a sheet

Near a sheet one flow raises the imaginary part at unit speed and keeps the clamped height, and
near its rim another raises the height keeping the imaginary part; both keep the clamped suture
function near the edge.  In a thin window the short orbits of both stay in the window.

## Main definitions

* `FloerLinks.Detection.doubledWindow`

## Main results

* `FloerLinks.Detection.exists_windowFlows`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured
open scoped Manifold ContDiff

namespace FloerLinks.Detection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The window of half width `δ` about a sheet in the piece. -/
def doubledWindow (P : Piece N) (φ : N → ℂ) (δ : ℝ) : Set N :=
  {x | 0 ≤ P.height x ∧ 0 < (φ x).re ∧ |(φ x).im| < δ}

variable [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
/-- The differential of a function of a real function. -/
theorem mvfderiv_comp_real {σ : ℝ → ℝ} {g : N → ℝ} {x : N} (hσ : DifferentiableAt ℝ σ (g x))
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x) (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (σ ∘ g) x v = mvfderiv (𝓡 3) g x v * deriv σ (g x) :=
  DFunLike.congr_fun (hσ.hasDerivAt.hasFDerivAt.hasMFDerivAt.comp x hg.hasMFDerivAt).mfderiv v

omit [IsManifold (𝓡 3) ∞ N] in
/-- A clamped function is still along a vector that keeps it below the bound. -/
theorem IsClamp.mvfderiv_comp_eq_zero {σ : ℝ → ℝ} {a : ℝ} (h : IsClamp σ a) {g : N → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {x : N} {v : TangentSpace (𝓡 3) x}
    (hv : |g x| ≤ a → mvfderiv (𝓡 3) g x v = 0) : mvfderiv (𝓡 3) (σ ∘ g) x v = 0 := by
  rw [mvfderiv_comp_real (h.contDiff.differentiable (by simp) _)
    ((hg x).mdifferentiableAt (by simp)) v]
  rcases le_or_gt |g x| a with ha | ha
  · rw [hv ha, zero_mul]
  · rw [h.deriv_zero _ ha.le, mul_zero]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- A compact part of a neighbourhood catches the points of small gauge. -/
theorem exists_pos_mem_interior_of_gauge {φ : N → ℂ} (hφ : Continuous φ) {S K : Set N}
    (hS : IsCompact S) (hSK : ∀ x ∈ S, φ x = 1 → x ∈ interior K) :
    ∃ m > (0 : ℝ), ∀ x ∈ S, Piece.cutGauge φ x < m → x ∈ interior K := by
  have hl : Continuous (Piece.cutGauge φ) :=
    Complex.continuous_normSq.comp (hφ.sub continuous_const)
  rcases (S \ interior K).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun x hx _ => by_contra fun h => (he.le ⟨hx, h⟩ :)⟩
  obtain ⟨z, hz, hmin⟩ := (hS.diff isOpen_interior).exists_isMinOn hne hl.continuousOn
  refine ⟨Piece.cutGauge φ z, (Complex.normSq_nonneg _).lt_of_ne fun h => hz.2 (hSK z hz.1
    (sub_eq_zero.1 (Complex.normSq_eq_zero.1 h.symm))), fun x hx hlt => by_contra fun h =>
      (hmin ⟨hx, h⟩ : Piece.cutGauge φ z ≤ Piece.cutGauge φ x).not_gt hlt⟩

variable [T2Space N] [SigmaCompactSpace N]

/-- **The flows of the window.** -/
theorem exists_windowFlows {P : Piece N} {φ : N → ℂ} (hφ : P.IsSheet φ) :
    ∃ (σ : ℝ → ℝ) (a : ℝ) (_ : IsClamp σ a) (_ : a ≤ 1) (Φ Ψ : ℝ → N → N) (r : ℝ),
      0 < r ∧ r ≤ 1 / 2 ∧ Continuous (fun p : ℝ × N => Φ p.1 p.2) ∧
      Continuous (fun p : ℝ × N => Ψ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧ (∀ x, Ψ 0 x = x) ∧
      ∀ δ ∈ Ioc 0 r,
        (∀ x ∈ doubledWindow P φ δ, ∀ t, |(φ x).im + t| < δ →
          Φ t x ∈ doubledWindow P φ δ ∧ (φ (Φ t x)).im = (φ x).im + t ∧
            σ (P.height (Φ t x)) = σ (P.height x) ∧
            (σ (P.height x) ≤ r → σ (P.sign (Φ t x)) = σ (P.sign x))) ∧
        ∀ x ∈ doubledWindow P φ δ, σ (P.height x) ≤ r → ∀ d, σ (P.height x) + d ∈ Icc 0 r →
          Ψ d x ∈ doubledWindow P φ δ ∧ (φ (Ψ d x)).im = (φ x).im ∧
            σ (P.height (Ψ d x)) = σ (P.height x) + d ∧ σ (P.sign (Ψ d x)) = σ (P.sign x) := by
  have hc := hφ.contMDiff.continuous
  have hI : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hH := P.isCompactSide.contMDiff
  have hT := P.contMDiff_sign
  have hmd : ∀ {g : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x := fun hg x => (hg x).mdifferentiableAt (by simp)
  -- independence on the sheet near the edge and near the sutures
  have hS : IsCompact (P.sheet φ) := P.isCompact_side.of_isClosed_subset
    ((isClosed_le continuous_const P.continuous_height).inter (isClosed_eq hc continuous_const))
    fun x hx => hx.1
  have h2 := Canon.exists_pos_surjective_mfderiv (hI.prodMk_space hH) hS
    P.continuous_height.abs fun y hy hle =>
      (Canon.surjective_mfderiv_pair_iff (hmd hI y) (hmd hH y)).2 fun p q => by
        obtain ⟨v, h₁, h₂⟩ := (Canon.surjective_mfderiv_pair_iff (hmd hH y) (hmd hI y)).1
          (hφ.transverse y (abs_nonpos_iff.1 hle) hy.2) q p
        exact ⟨v, h₂, h₁⟩
  have h3 := Canon.exists_pos_surjective_mfderiv ((hI.prodMk_space hH).prodMk_space hT) hS
    (P.continuous_height.abs.max P.continuous_sign.abs) fun y hy hle => by
      refine (Canon.surjective_mfderiv_triple_iff (hmd hI y) (hmd hH y) (hmd hT y)).2
        fun p q s => ?_
      obtain ⟨hh, ht⟩ := max_le_iff.1 hle
      obtain ⟨v, hv⟩ := hφ.transverse_sutures y (abs_nonpos_iff.1 hh) (abs_nonpos_iff.1 ht) hy.2
        (q, s, p)
      have e := (mfderiv_pair_apply (hmd hH y) ((hmd hT y).prodMk_space (hmd hI y)) v).symm.trans hv
      have e' := (mfderiv_pair_apply (hmd hT y) (hmd hI y) v).symm.trans (congrArg Prod.snd e)
      exact ⟨v, (congrArg Prod.snd e' :), (congrArg Prod.fst e :), (congrArg Prod.fst e' :)⟩
  obtain ⟨τ, hτ, hτh⟩ := exists_pos_forall_abs_le (h2.and h3)
  set a := min τ 1
  have ha : 0 < a := lt_min hτ one_pos
  obtain ⟨hpair, htriple⟩ := hτh a (by rw [abs_of_pos ha]; exact min_le_left _ _)
  obtain ⟨σ, hσ⟩ := exists_isClamp ha
  -- the two flows
  set A₁ : Set N := {x | |P.height x| ≤ a}
  set B : Set N := {x | |P.sign x| ≤ a}
  have hA₁ : IsClosed A₁ := isClosed_le P.continuous_height.abs continuous_const
  have hB : IsClosed B := isClosed_le P.continuous_sign.abs continuous_const
  obtain ⟨Φ, X, V, hΦ, hV, hSV, hX⟩ := Canon.exists_flow_keeping hI hH hT hS hA₁ (hA₁.inter hB)
    (fun y hy => hφ.regular y hy.1 hy.2) (fun y hy h₁ => hpair y hy h₁)
    (fun y hy h₂ => (Canon.surjective_mfderiv_pair_iff (hmd hI y) (hmd hT y)).2 fun p q => by
      obtain ⟨v, h₁, -, h₃⟩ := (Canon.surjective_mfderiv_triple_iff (hmd hI y) (hmd hH y)
        (hmd hT y)).1 (htriple y hy (max_le h₂.1 h₂.2)) p 0 q
      exact ⟨v, h₁, h₃⟩)
    fun y hy h₁ h₂ => htriple y hy (max_le h₁ h₂.2)
  obtain ⟨Ψ, Y, V', hΨ, hV', hSV', hY⟩ := Canon.exists_flow_keeping hH hI hT
    (hS.inter_right hA₁) isClosed_univ hB
    (fun y hy h0 => by
      obtain ⟨v, -, hv⟩ := (Canon.surjective_mfderiv_pair_iff (hmd hI y) (hmd hH y)).1
        (hpair y hy.1 hy.2) 0 1
      exact (one_ne_zero (α := ℝ)) (hv.symm.trans (DFunLike.congr_fun h0 v)))
    (fun y hy _ => (Canon.surjective_mfderiv_pair_iff (hmd hH y) (hmd hI y)).2 fun p q => by
      obtain ⟨v, h₁, h₂⟩ := (Canon.surjective_mfderiv_pair_iff (hmd hI y) (hmd hH y)).1
        (hpair y hy.1 hy.2) q p
      exact ⟨v, h₂, h₁⟩)
    (fun y hy hb => (Canon.surjective_mfderiv_pair_iff (hmd hH y) (hmd hT y)).2 fun p q => by
      obtain ⟨v, -, h₂, h₃⟩ := (Canon.surjective_mfderiv_triple_iff (hmd hI y) (hmd hH y)
        (hmd hT y)).1 (htriple y hy.1 (max_le hy.2 hb)) 0 p q
      exact ⟨v, h₂, h₃⟩)
    fun y hy _ hb => (Canon.surjective_mfderiv_triple_iff (hmd hH y) (hmd hI y) (hmd hT y)).2
      fun p q s => by
        obtain ⟨v, h₁, h₂, h₃⟩ := (Canon.surjective_mfderiv_triple_iff (hmd hI y) (hmd hH y)
          (hmd hT y)).1 (htriple y hy.1 (max_le hy.2 hb)) q p s
        exact ⟨v, h₂, h₁, h₃⟩
  have hre : IsOpen {x | 0 < (φ x).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hc)
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨K, hK, hSK, hKV⟩ := exists_compact_between hS (hV.inter hre)
    (subset_inter hSV fun x hx => by simp [show φ x = 1 from hx.2])
  obtain ⟨K', hK', hSK', hKV'⟩ := exists_compact_between (hS.inter_right hA₁) (hV'.inter hre)
    (subset_inter hSV' fun x hx => by simp [show φ x = 1 from hx.1.2])
  obtain ⟨t₁, ht₁, hflow₁⟩ := exists_pos_forall_abs_le
    (eventually_forall_mem_flow hΦ hK (hV.inter hre) hKV)
  obtain ⟨t₂, ht₂, hflow₂⟩ := exists_pos_forall_abs_le
    (eventually_forall_mem_flow hΨ hK' (hV'.inter hre) hKV')
  obtain ⟨m, hm, hmem⟩ := exists_pos_mem_interior_of_gauge hc P.isCompact_side
    fun x hx h1 => hSK ⟨hx, h1⟩
  obtain ⟨m', hm', hmem'⟩ := exists_pos_mem_interior_of_gauge hc (P.isCompact_side.inter_right hA₁)
    fun x hx h1 => hSK' ⟨⟨hx.1, h1⟩, hx.2⟩
  set r := min (min (a / 4) (t₁ / 2)) (min t₂ (min (m / 3) (min (m' / 3) (1 / 2))))
  have hr₁ : r ≤ a / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hr₂ : r ≤ t₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr₃ : r ≤ t₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₄ : r ≤ m / 3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₅ : r ≤ m' / 3 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hr₆ : r ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨σ, a, hσ, min_le_right _ _, Φ, Ψ, r, by positivity, hr₆, hΦ.contMDiff.continuous,
    hΨ.contMDiff.continuous, hΦ.map_zero, hΨ.map_zero, fun δ hδ => ?_⟩
  have hgauge : ∀ x ∈ doubledWindow P φ δ, Piece.cutGauge φ x ≤ 2 * δ := fun x ⟨hx, hxr, hxi⟩ => by
    have h : (φ x).re * (φ x).re + (φ x).im * (φ x).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hφ.norm_eq_one x hx, one_pow]
    have hr1 : (φ x).re ≤ 1 := (Complex.re_le_norm _).trans_eq (hφ.norm_eq_one x hx)
    have hrr := mul_le_of_le_one_left hxr.le hr1
    have hii := mul_le_mul hxi.le hxi.le (abs_nonneg _) hδ.1.le
    rw [abs_mul_abs_self] at hii
    have hδδ := mul_le_of_le_one_left hδ.1.le (show δ ≤ 1 by linarith [hδ.2])
    simp only [Piece.cutGauge, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, sub_zero]
    linarith
  have hsmall : ∀ x, 0 ≤ P.height x → σ (P.height x) ≤ r →
      |P.height x| ≤ a / 2 := fun x h0 hle => by
    rw [abs_of_nonneg h0]
    refine not_lt.1 fun hlt => ?_
    linarith [hσ.half_le hlt.le]
  have hd := hσ.contDiff.contMDiff (n := ∞)
  constructor
  · intro x hx t ht
    have hxK : x ∈ K := interior_subset (hmem x hx.1 (by linarith [hgauge x hx, hδ.2]))
    have ht' : |t| ≤ t₁ := by
      obtain ⟨h1, h2⟩ := abs_lt.1 ht
      obtain ⟨h3, h4⟩ := abs_lt.1 hx.2.2
      exact abs_le.2 ⟨by linarith [hδ.2], by linarith [hδ.2]⟩
    have hV : ∀ s ∈ uIcc 0 t, Φ s x ∈ V ∩ {x | 0 < (φ x).re} := fun s hs =>
      hflow₁ s ((abs_le_abs_of_mem_uIcc_zero hs).trans ht') x hxK
    have hf : (φ (Φ t x)).im = (φ x).im + t := by
      simpa using hΦ.apply_eq_add_mul hI (c := 1) fun s hs => (hX _ (hV s hs).1).1
    have hHs : ∀ s ∈ uIcc 0 t, σ (P.height (Φ s x)) = σ (P.height x) := fun s hs => by
      simpa using hΦ.apply_eq_add_mul (hd.comp hH) (c := 0) (x := x) (τ := s) fun q hq =>
        hσ.mvfderiv_comp_eq_zero hH
          fun h => (hX _ (hV q (uIcc_subset_uIcc_left hs hq)).1).2.1 h
    have hnn : ∀ s ∈ uIcc 0 t, 0 ≤ P.height (Φ s x) := fun s hs => by
      refine not_lt.1 fun hlt => ?_
      have h1 := hσ.monotone hlt.le
      rw [hHs s hs, (hσ.sign_iff 0).2.2 rfl] at h1
      rcases hx.1.eq_or_lt with e | e
      · exact hlt.ne ((hσ.sign_iff _).2.1 (by rw [hHs s hs, ← e, (hσ.sign_iff 0).2.2 rfl]))
      · exact h1.not_gt ((hσ.sign_iff _).1.2 e)
    refine ⟨⟨hnn t right_mem_uIcc, (hV t right_mem_uIcc).2, by rw [hf]; exact ht⟩, hf,
      hHs t right_mem_uIcc, fun hle => ?_⟩
    simpa using hΦ.apply_eq_add_mul (hd.comp hT) (c := 0) (x := x) (τ := t) fun q hq =>
      hσ.mvfderiv_comp_eq_zero hT fun h => (hX _ (hV q hq).1).2.2
        ⟨(hsmall _ (hnn q hq) ((hHs q hq).trans_le hle)).trans (by linarith), h⟩
  · intro x hx hxr d hd'
    have hHx := hsmall x hx.1 hxr
    rw [hσ.eq_self _ hHx] at hd' hxr ⊢
    have hxK : x ∈ K' := interior_subset (hmem' x ⟨hx.1, show |P.height x| ≤ a by linarith⟩
      (by linarith [hgauge x hx, hδ.2]))
    have hdt : |d| ≤ t₂ := (abs_le.2 ⟨by linarith [hd'.1], by linarith [hd'.2, hx.1]⟩).trans hr₃
    have hV : ∀ s ∈ uIcc 0 d, Ψ s x ∈ V' ∩ {x | 0 < (φ x).re} := fun s hs =>
      hflow₂ s ((abs_le_abs_of_mem_uIcc_zero hs).trans hdt) x hxK
    have hHd : P.height (Ψ d x) = P.height x + d := by
      simpa using hΨ.apply_eq_add_mul hH (c := 1) fun s hs => (hY _ (hV s hs).1).1
    have hfd : (φ (Ψ d x)).im = (φ x).im := by
      simpa using hΨ.apply_eq_add_mul hI (c := 0) fun s hs => (hY _ (hV s hs).1).2.1 (mem_univ _)
    refine ⟨⟨by rw [hHd]; exact hd'.1, (hV d right_mem_uIcc).2, by rw [hfd]; exact hx.2.2⟩, hfd,
      ?_, ?_⟩
    · rw [hHd, hσ.eq_self]
      rw [abs_of_nonneg hd'.1]
      linarith [hd'.2]
    · simpa using hΨ.apply_eq_add_mul (hσ.contDiff.contMDiff.comp hT) (c := 0) (x := x) (τ := d)
        fun q hq => hσ.mvfderiv_comp_eq_zero hT fun h => (hY _ (hV q hq).1).2.2 h

end FloerLinks.Detection
