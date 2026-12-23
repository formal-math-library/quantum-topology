/-
Cuts of a piece and of a model of it with another height and sign.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Rounding.Cuts
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.LocalSide
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.SameSide
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Transverse
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Cuts of a model of a piece

The cuts of small width are carried to each other when the height changes with the side kept, and
when the sign moves linearly with the sutures transversal to the edge and to the sheet.  So a piece
cut along a sheet may be replaced by its image under a diffeomorphism, with a new height and sign,
cut along an isotopic sheet; if none of the sheets takes the value `-1` the side of the sheet is
kept.

## Main results

* `FloerLinks.Detection.exists_carriesSide_cut_height`
* `FloerLinks.Detection.exists_carriesSide_cut_signs`
* `FloerLinks.Detection.exists_carriesSide_cut_model`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FloerLinks.Detection

open Canon.Sutured
open Real (smoothTransition)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
private theorem contMDiff_transition (a b : ℝ) :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => smoothTransition (a * p.1 + b) :=
  (smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const)).contMDiff.comp contMDiff_fst

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
private theorem mixture_pos_iff {s a b : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : 0 < b ↔ 0 < a) :
    0 < (1 - s) * a + s * b ↔ 0 < a := by
  obtain ⟨h₀, h₁⟩ := hs
  constructor <;> intro hm
  · by_contra ha
    have hb : ¬0 < b := fun hb => ha (h.1 hb)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h₁) (not_lt.1 ha),
      mul_nonpos_of_nonneg_of_nonpos h₀ (not_lt.1 hb)]
  · rcases h₀.eq_or_lt with rfl | h0
    · simpa using hm
    · nlinarith [mul_nonneg (sub_nonneg.2 h₁) hm.le, mul_pos h0 (h.2 hm)]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
private theorem mixture_nonneg_iff {s a b : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : 0 ≤ b ↔ 0 ≤ a) :
    0 ≤ (1 - s) * a + s * b ↔ 0 ≤ a := by
  have h' : 0 < -b ↔ 0 < -a := by rw [neg_pos, neg_pos, ← not_le, ← not_le, h]
  rw [← not_lt, ← not_lt (a := a), not_iff_not, ← neg_pos, ← neg_pos (a := a),
    ← mixture_pos_iff hs h']
  ring_nf

/-- Cuts of small width do not see a change of the height that keeps the side. -/
theorem exists_carriesSide_cut_height {P Q : Piece N} {φ : N → ℂ} (h : P.HasSameSets Q)
    (hsign : Q.sign = P.sign) (hφ : P.IsSheet φ) :
    ∃ δ₀ > (0 : ℝ), Q.IsAdmissibleWidth φ δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀,
      ∃ E : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
        CarriesSide E (P.cutHeight φ δ) (P.cutSign φ) (Q.cutHeight φ δ) (Q.cutSign φ) ∧
        ((∀ x ∈ P.side, φ x ≠ -1) →
          KeepsPositiveInside E (P.cutHeight φ δ) (fun x => (φ x).im) fun x => (φ x).im) := by
  set H : ℝ → N → ℝ := fun s x =>
    (1 - smoothTransition s) * P.height x + smoothTransition s * Q.height x
  have hσ : ∀ s, smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have hnn : ∀ s x, 0 ≤ H s x ↔ 0 ≤ P.height x := fun s x =>
    mixture_nonneg_iff (hσ s) (h.height_nonneg_iff x)
  have hp : ∀ s x, 0 < H s x ↔ 0 < P.height x := fun s x =>
    mixture_pos_iff (hσ s) (h.height_pos_iff x)
  have hz : ∀ s x, H s x = 0 ↔ P.height x = 0 := fun s x => by
    rw [le_antisymm_iff, le_antisymm_iff, hnn, ← not_lt, ← not_lt (a := (0 : ℝ)), hp]
  have hH : ∀ s, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (H s) := fun s =>
    (contMDiff_const.mul P.isCompactSide.contMDiff).add
      (contMDiff_const.mul Q.isCompactSide.contMDiff)
  have hreg : ∀ s x, H s x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (H s) x ≠ 0 := by
    intro s x hx hd
    have hx' := (hz s x).1 hx
    obtain ⟨v, hv⟩ : ∃ v, 0 < mvfderiv (𝓡 3) P.height x v := by
      obtain ⟨v, hv⟩ : ∃ v, mvfderiv (𝓡 3) P.height x v ≠ 0 := by
        by_contra! hall
        exact P.isCompactSide.regular x hx' (ContinuousLinearMap.ext fun v => hall v)
      rcases lt_or_gt_of_ne hv with hlt | hgt
      · exact ⟨-v, by simpa using hlt⟩
      · exact ⟨v, hgt⟩
    have hQ := h.mfderiv_height_pos hx' hv
    have hd' := ((((P.isCompactSide.contMDiff x).mdifferentiableAt
      (by simp)).hasMFDerivAt).const_smul (1 - smoothTransition s)).add
        ((((Q.isCompactSide.contMDiff x).mdifferentiableAt
        (by simp)).hasMFDerivAt).const_smul (smoothTransition s))
    have he := hd'.mfderiv.symm.trans hd
    have hev : (1 - smoothTransition s) * mvfderiv (𝓡 3) P.height x v +
        smoothTransition s * mvfderiv (𝓡 3) Q.height x v = 0 :=
      congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D v) he
    exact ((mixture_pos_iff (hσ s) ⟨fun _ => hv, fun _ => hQ⟩).2 hv).ne' hev
  have hside : ∀ s, Canon.Chartwise.IsCompactSide (H s) := fun s =>
    ⟨hH s, hreg s, by simpa only [hnn] using P.isCompactSide.isCompact⟩
  let R : ℝ → Piece N := fun s =>
    { height := H s
      sign := P.sign
      filled := P.filled
      isCompactSide := hside s
      contMDiff_sign := P.contMDiff_sign
      transverse := fun x hx hs => Canon.Chartwise.surjective_mfderiv_prod_of_side
        ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp))
        ((hH s x).mdifferentiableAt (by simp)) ((P.contMDiff_sign x).mdifferentiableAt (by simp))
        ((hz s x).1 hx) hx (P.isCompactSide.regular x ((hz s x).1 hx)) (hreg s x hx)
        (Eventually.of_forall fun z hz' => (hnn s z).2 hz')
        (P.transverse x ((hz s x).1 hx) hs)
      isConnected := by simpa only [hnn] using P.isConnected
      filled_subset := by simpa only [hz] using P.filled_subset
      filled_components := by simpa only [hz] using P.filled_components }
  have hR : ∀ s, P.HasSameSets (R s) := fun s =>
    Piece.HasSameSets.of_side_eq (Set.ext (hnn s)) (fun x _ => ⟨Iff.rfl, Iff.rfl⟩) rfl
  obtain ⟨δ₀, hδ₀, hadm, hE⟩ := exists_carriesSide_cut_family (P := R) (Φ := fun _ => φ)
    (((contMDiff_const.sub ((smoothTransition.contDiff.contMDiff (n := ∞)).comp
      contMDiff_fst)).mul
      (P.isCompactSide.contMDiff.comp contMDiff_snd)).add
      (((smoothTransition.contDiff.contMDiff (n := ∞)).comp contMDiff_fst).mul
        (Q.isCompactSide.contMDiff.comp contMDiff_snd)))
    (P.contMDiff_sign.comp contMDiff_snd) (hφ.contMDiff.comp contMDiff_snd)
    fun s _ => (hR s).isSheet hφ
  have e0 : ∀ δ, (R 0).cutHeight φ δ = P.cutHeight φ δ ∧ (R 0).cutSign φ = P.cutSign φ ∧
      (R 1).cutHeight φ δ = Q.cutHeight φ δ ∧ (R 1).cutSign φ = Q.cutSign φ := fun δ => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> funext x <;>
      simp [Piece.cutHeight, Piece.cutSign, R, H, hsign]
  refine ⟨δ₀, hδ₀, ⟨hδ₀, fun δ hδ => ?_⟩, fun δ hδ => ?_⟩
  · obtain ⟨-, -, h1, h2⟩ := e0 δ
    have := (hadm 1 (right_mem_Icc.2 zero_le_one)).2 δ hδ
    rw [h1, h2] at this
    exact this
  · obtain ⟨h1, h2, h3, h4⟩ := e0 δ
    obtain ⟨E, hE, hkeep⟩ := hE δ hδ
    rw [h1, h2, h3, h4] at hE
    exact ⟨E, hE, fun hne => h1 ▸ hkeep fun t _ x hx => hne x ((hnn t x).1 hx)⟩

/-- Cuts of small width are carried to each other when the sign moves linearly with the sutures
transversal to the edge and to the sheet. -/
theorem exists_carriesSide_cut_signs {P Q : Piece N} {φ : N → ℂ} (hheight : Q.height = P.height)
    (hφ : P.IsSheet φ)
    (hmove : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, P.height x = 0 → (1 - s) * P.sign x + s * Q.sign x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.height y, (1 - s) * P.sign y + s * Q.sign y)) x) ∧
      (φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, (1 - s) * P.sign y + s * Q.sign y, (φ y).im)) x))) :
    ∃ δ₀ > (0 : ℝ), Q.IsAdmissibleWidth φ δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀,
      ∃ E : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
        CarriesSide E (P.cutHeight φ δ) (P.cutSign φ) (Q.cutHeight φ δ) (Q.cutSign φ) ∧
        ((∀ x ∈ P.side, φ x ≠ -1) →
          KeepsPositiveInside E (P.cutHeight φ δ) (fun x => (φ x).im) fun x => (φ x).im) := by
  set T : ℝ → N → ℝ := fun s y => (1 - s) * P.sign y + s * Q.sign y
  have hT : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => T p.1 p.2 :=
    ((contMDiff_const.sub contMDiff_fst).mul (P.contMDiff_sign.comp contMDiff_snd)).add
      (contMDiff_fst.mul (Q.contMDiff_sign.comp contMDiff_snd))
  have hTs : ∀ s, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (T s) := fun s =>
    (contMDiff_const.mul P.contMDiff_sign).add (contMDiff_const.mul Q.contMDiff_sign)
  -- one factor makes every band transversal
  obtain ⟨K, hK, hband⟩ : ∃ K : ℝ, 1 ≤ K ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, P.height x = 0 →
      |K * T s x| ≤ 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, T s y)) x) := by
    obtain ⟨W, hW, hgood, hWs⟩ : ∃ W : Set (ℝ × N), IsOpen W ∧
        (∀ p : ℝ × N, p.1 ∈ Icc 0 1 → P.height p.2 = 0 → T p.1 p.2 = 0 → p ∈ W) ∧
        ∀ p ∈ W, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
          (fun y => (P.height y, T p.1 y)) p.2) :=
      ⟨_, isOpen_interior, fun p hp hh hp0 => mem_interior_iff_mem_nhds.2 (by
        have h := eventually_surjective_mfderiv_sub_smul
          (F₁ := fun y => ((0 : ℝ), P.sign y - Q.sign y))
          (P.isCompactSide.contMDiff.prodMk_space (hTs p.1))
          (contMDiff_const.prodMk_space (P.contMDiff_sign.sub Q.contMDiff_sign))
          (hmove p.1 hp _ hh hp0).1
        have hlim : Tendsto (fun q : ℝ × N => (q.1 - p.1, q.2)) (𝓝 p) (𝓝 (0, p.2)) := by
          have hc : Continuous fun q : ℝ × N => (q.1 - p.1, q.2) := by fun_prop
          simpa using hc.tendsto p
        filter_upwards [hlim.eventually h] with q hq
        have e : (fun y => (P.height y, T q.1 y)) = fun y =>
            (P.height y, T p.1 y) - (q.1 - p.1) • ((0 : ℝ), P.sign y - Q.sign y) :=
          funext fun y => Prod.ext (by simp) (by simp [T]; ring)
        show Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, T q.1 y)) q.2)
        rw [e]
        exact hq), interior_subset⟩
    set Bad : Set (ℝ × N) := (Icc 0 1 ×ˢ {x | P.height x = 0}) \ W
    have hc : IsCompact Bad :=
      (isCompact_Icc.prod P.isCompactSide.isCompact_zeros).diff hW
    have hcont : ContinuousOn (fun p : ℝ × N => |T p.1 p.2|) Bad :=
      hT.continuous.abs.continuousOn
    rcases Bad.eq_empty_or_nonempty with he | hne
    · exact ⟨1, le_rfl, fun s hs x hx _ => hWs (s, x) (by_contra fun hW' =>
        (he ▸ (⟨⟨hs, hx⟩, hW'⟩ : (s, x) ∈ Bad) : (s, x) ∈ (∅ : Set _)))⟩
    obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn hne hcont
    have hm : 0 < |T p.1 p.2| := abs_pos.2 fun h0 => hp.2 (hgood p hp.1.1 hp.1.2 h0)
    refine ⟨max 1 (2 / |T p.1 p.2|), le_max_left _ _, fun s hs x hx hle => hWs (s, x) ?_⟩
    by_contra hW'
    have h1 : |T p.1 p.2| ≤ |T s x| := hmin (show (s, x) ∈ Bad from ⟨⟨hs, hx⟩, hW'⟩)
    rw [abs_mul, abs_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))] at hle
    have h2 := mul_le_mul (le_max_right 1 (2 / |T p.1 p.2|)) h1 hm.le
      (le_trans zero_le_one (le_max_left _ _))
    rw [div_mul_cancel₀ _ hm.ne'] at h2
    linarith
  set τ : ℝ → ℝ := fun s => smoothTransition (3 * s + -1)
  set r : ℝ → ℝ := fun s =>
    1 + (K - 1) * (smoothTransition (3 * s + 0) * smoothTransition (-3 * s + 3))
  have hτ : ∀ s, τ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hr : ∀ s, 1 ≤ r s := fun s => le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.2 hK) (mul_nonneg (smoothTransition.nonneg _)
      (smoothTransition.nonneg _)))
  have hcase : ∀ s, τ s = 0 ∨ τ s = 1 ∨ r s = K := fun s => by
    rcases le_or_gt (3 * s) 1 with h1 | h1
    · exact .inl (smoothTransition.zero_of_nonpos (by linarith))
    rcases le_or_gt 2 (3 * s) with h2 | h2
    · exact .inr (.inl (smoothTransition.one_of_one_le (by linarith)))
    refine .inr (.inr ?_)
    simp only [r]
    rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith)]
    ring
  have hsurj : ∀ s x, P.height x = 0 → |r s * T (τ s) x| ≤ 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, T (τ s) y)) x) := by
    intro s x hx hle
    have hrpos : 0 < r s := one_pos.trans_le (hr s)
    rw [abs_mul, abs_of_pos hrpos] at hle
    have hle' : |T (τ s) x| ≤ 1 := le_trans (le_mul_of_one_le_left (abs_nonneg _) (hr s)) hle
    rcases hcase s with h | h | h
    · have e : T (τ s) = P.sign := funext fun y => by simp [T, h]
      rw [e] at hle' ⊢
      exact P.transverse x hx hle'
    · have e : T (τ s) = Q.sign := funext fun y => by simp [T, h]
      rw [e] at hle' ⊢
      exact hheight ▸ Q.transverse x (hheight ▸ hx) hle'
    · exact hband _ (hτ s) x hx (by rw [abs_mul, abs_of_pos (one_pos.trans_le hK), ← h]; exact hle)
  have hscale : ∀ s x, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => (P.height y, T (τ s) y)) x) → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.height y, r s * T (τ s) y)) x) := by
    intro s x h
    have hrs : r s ≠ 0 := (one_pos.trans_le (hr s)).ne'
    have hf := (P.isCompactSide.contMDiff.prodMk_space (hTs (τ s)) x).mdifferentiableAt
      (n := ∞) (by simp)
    set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.id ℝ ℝ).prodMap (r s • ContinuousLinearMap.id ℝ ℝ)
    have e : (fun y => (P.height y, r s * T (τ s) y)) = L ∘ fun y => (P.height y, T (τ s) y) :=
      funext fun y => by simp [L]
    rw [e, mfderiv_comp x L.differentiableAt.mdifferentiableAt hf, mfderiv_eq_fderiv, L.fderiv]
    exact (show Surjective L from fun ⟨a, b⟩ => ⟨(a, (r s)⁻¹ * b), by
      simp [L, mul_inv_cancel_left₀ hrs]⟩).comp h
  let R : ℝ → Piece N := fun s =>
    { height := P.height
      sign := fun y => r s * T (τ s) y
      filled := ∅
      isCompactSide := P.isCompactSide
      contMDiff_sign := contMDiff_const.mul (hTs _)
      transverse := fun x hx hle => hscale s x (hsurj s x hx hle)
      isConnected := P.isConnected
      filled_subset := empty_subset _
      filled_components := fun y hy => hy.elim }
  have hRs : ∀ s, (R s).IsSheet φ := by
    intro s
    refine ⟨hφ.contMDiff, hφ.norm_eq_one, hφ.regular, hφ.transverse, fun x hx h0 h1 => ?_,
      fun x hx => hx.elim⟩
    have hrs : r s ≠ 0 := (one_pos.trans_le (hr s)).ne'
    have h2 := (hmove _ (hτ s) x hx ((mul_eq_zero.1 h0).resolve_left hrs)).2 h1
    set L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).prodMap
      ((r s • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ))
    have hf := (P.isCompactSide.contMDiff.prodMk_space ((hTs (τ s)).prodMk_space
      (Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff)) x).mdifferentiableAt (n := ∞) (by simp)
    show Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, r s * T (τ s) y, (φ y).im)) x)
    have e : (fun y => (P.height y, r s * T (τ s) y, (φ y).im)) =
        L ∘ fun y => (P.height y, T (τ s) y, (φ y).im) := funext fun y => by simp [L]
    have hf' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, T (τ s) y, (φ y).im)) x := hf
    rw [e, mfderiv_comp x L.differentiableAt.mdifferentiableAt hf', mfderiv_eq_fderiv, L.fderiv]
    exact (show Surjective L from fun ⟨a, b, c⟩ => ⟨(a, (r s)⁻¹ * b, c), by
      simp [L, mul_inv_cancel_left₀ hrs]⟩).comp h2
  have hpar : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N =>
      r p.1 * T (τ p.1) p.2 :=
    (contMDiff_const.add (contMDiff_const.mul
      ((contMDiff_transition 3 0).mul (contMDiff_transition (-3) 3)))).mul
      (hT.comp ((contMDiff_transition 3 (-1)).prodMk contMDiff_snd))
  obtain ⟨δ₀, hδ₀, hadm, hE⟩ := exists_carriesSide_cut_family (P := R) (Φ := fun _ => φ)
    (P.isCompactSide.contMDiff.comp contMDiff_snd) hpar (hφ.contMDiff.comp contMDiff_snd)
    fun s _ => hRs s
  have hr0 : r 0 = 1 ∧ τ 0 = 0 ∧ r 1 = 1 ∧ τ 1 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [r, τ, smoothTransition.zero_of_nonpos,
      smoothTransition.one_of_one_le]
  have e0 : ∀ δ, (R 0).cutHeight φ δ = P.cutHeight φ δ ∧ (R 0).cutSign φ = P.cutSign φ ∧
      (R 1).cutHeight φ δ = Q.cutHeight φ δ ∧ (R 1).cutSign φ = Q.cutSign φ := fun δ => by
    obtain ⟨a, b, c, d⟩ := hr0
    refine ⟨?_, ?_, ?_, ?_⟩ <;> funext x <;>
      simp [Piece.cutHeight, Piece.cutSign, R, T, a, b, c, d, hheight]
  refine ⟨δ₀, hδ₀, ⟨hδ₀, fun δ hδ => ?_⟩, fun δ hδ => ?_⟩
  · obtain ⟨-, -, h1, h2⟩ := e0 δ
    have := (hadm 1 (right_mem_Icc.2 zero_le_one)).2 δ hδ
    rw [h1, h2] at this
    exact this
  · obtain ⟨h1, h2, h3, h4⟩ := e0 δ
    obtain ⟨E, hE, hkeep⟩ := hE δ hδ
    rw [h1, h2, h3, h4] at hE
    exact ⟨E, hE, fun hne => h1 ▸ hkeep fun _ _ x hx => hne x hx⟩

/-- **A model of a piece cut along an isotopic sheet.**  A piece with the image of the side whose
sign is joined linearly to the image of the sign, with the sutures transversal to the edge and to
the image of the last sheet, is a sheeted piece whose small cuts are carried to the cut. -/
theorem exists_carriesSide_cut_model {P P₁ : Piece N} {φ : N → ℂ} {ε : ℝ} (hf : P.filled = ∅)
    (hf₁ : P₁.filled = ∅) (hφ : P.IsSheet φ) (hε : P.IsAdmissibleWidth φ ε)
    (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) {Φ : ℝ → N → ℂ}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × N => Φ p.1 p.2)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, P.IsSheet (Φ t)) (h0 : Φ 0 = φ) (hside : e '' P.side = P₁.side)
    (hmove : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, P₁.height x = 0 →
      (1 - s) * P.sign (e.symm x) + s * P₁.sign x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P₁.height y, (1 - s) * P.sign (e.symm y) + s * P₁.sign y)) x) ∧
      (Φ 1 (e.symm x) = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P₁.height y,
        (1 - s) * P.sign (e.symm y) + s * P₁.sign y, (Φ 1 (e.symm y)).im)) x))) :
    P₁.IsSheet (Φ 1 ∘ e.symm) ∧ ∃ δ₀ > (0 : ℝ), P₁.IsAdmissibleWidth (Φ 1 ∘ e.symm) δ₀ ∧
      ∀ δ ∈ Ioc 0 δ₀, ∃ D : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
        CarriesSide D (P₁.cutHeight (Φ 1 ∘ e.symm) δ) (P₁.cutSign (Φ 1 ∘ e.symm))
          (P.cutHeight φ ε) (P.cutSign φ) ∧
        ((∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.side, Φ t x ≠ -1) →
          KeepsPositiveInside D (P₁.cutHeight (Φ 1 ∘ e.symm) δ) (fun x => (Φ 1 (e.symm x)).im)
            fun x => (φ x).im) := by
  set ψ : N → ℂ := Φ 1 ∘ e.symm
  set P₂ := P.comap e.symm with hP₂
  have hψ₂ : P₂.IsSheet ψ := (hs 1 (right_mem_Icc.2 zero_le_one)).comap e.symm
  have hside₂ : P₁.side = P₂.side := by
    rw [hP₂, Piece.comap_side, ← hside]
    exact e.toEquiv.image_eq_preimage_symm _
  have hconn : IsConnected {x | 0 ≤ P₁.height x} := P₁.isConnected
  obtain ⟨hpos₂, hzero₂⟩ : (∀ x, 0 < P₁.height x ↔ 0 < P₂.height x) ∧
      ∀ x, P₁.height x = 0 ↔ P₂.height x = 0 := by
    have hi : ∀ x, 0 < P₁.height x ↔ 0 < P₂.height x := fun x => Set.ext_iff.1
      (P₁.isCompactSide.interior_eq.symm.trans ((congrArg interior hside₂).trans
        P₂.isCompactSide.interior_eq)) x
    refine ⟨hi, fun x => ?_⟩
    have h1 : 0 ≤ P₁.height x ↔ 0 ≤ P₂.height x := Set.ext_iff.1 hside₂ x
    rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt (a := (0 : ℝ)), hi, h1]
  let P₃ : Piece N :=
    { height := P₁.height
      sign := P₂.sign
      filled := ∅
      isCompactSide := P₁.isCompactSide
      contMDiff_sign := P₂.contMDiff_sign
      transverse := fun x hx hx' => Canon.Chartwise.surjective_mfderiv_prod_of_side
        ((P₂.isCompactSide.contMDiff x).mdifferentiableAt (by simp))
        ((P₁.isCompactSide.contMDiff x).mdifferentiableAt (by simp))
        ((P₂.contMDiff_sign x).mdifferentiableAt (by simp)) ((hzero₂ x).1 hx) hx
        (P₂.isCompactSide.regular x ((hzero₂ x).1 hx)) (P₁.isCompactSide.regular x hx)
        (Eventually.of_forall fun z hz => (Set.ext_iff.1 hside₂ z).2 hz)
        (P₂.transverse x ((hzero₂ x).1 hx) hx')
      isConnected := P₁.isConnected
      filled_subset := empty_subset _
      filled_components := fun y hy => hy.elim }
  have h23 : P₂.HasSameSets P₃ := Piece.HasSameSets.of_side_eq hside₂
    (fun x _ => ⟨Iff.rfl, Iff.rfl⟩) (by simp [P₃, hP₂, hf])
  have hψ₃ : P₃.IsSheet ψ := h23.isSheet hψ₂
  have hψ₁ : P₁.IsSheet ψ :=
    { hψ₃ with
      transverse_sutures := fun x hx hs' h1 => by
        have := (hmove 1 (right_mem_Icc.2 zero_le_one) x hx (by simp [hs'])).2 h1
        have e1 : (fun y => (P₁.height y, (1 - (1 : ℝ)) * P.sign (e.symm y) + 1 * P₁.sign y,
            (Φ 1 (e.symm y)).im)) = fun y => (P₁.height y, P₁.sign y, (ψ y).im) :=
          funext fun y => by simp [ψ]
        rw [e1] at this
        exact this
      ne_one_of_filled := fun x hx => absurd hx (by simp [hf₁]) }
  refine ⟨hψ₁, ?_⟩
  obtain ⟨δa, ha, hadA, hA⟩ := exists_carriesSide_cut_family (P := fun _ => P) (Φ := Φ)
    (P.isCompactSide.contMDiff.comp contMDiff_snd) (P.contMDiff_sign.comp contMDiff_snd) hΦ hs
  obtain ⟨δb, hb, -, hB⟩ := exists_carriesSide_cut_height h23 rfl hψ₂
  obtain ⟨δc, hc, hadC, hC⟩ := exists_carriesSide_cut_signs (P := P₃) (Q := P₁) rfl hψ₃
    fun s hs x hx h => hmove s hs x hx h
  refine ⟨min (min ε δa) (min δb δc), lt_min (lt_min hε.1 ha) (lt_min hb hc),
    hadC.mono ⟨lt_min (lt_min hε.1 ha) (lt_min hb hc),
      (min_le_right _ _).trans (min_le_right _ _)⟩, fun δ hδ => ?_⟩
  obtain ⟨A₀, hA₀, hk₀⟩ := exists_carriesSide_cut_width hφ hε
    ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  obtain ⟨A₁, hA₁, hk₁⟩ := hA δ ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  obtain ⟨A₃, hA₃, hk₃⟩ := hB δ ⟨hδ.1, hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨A₄, hA₄, hk₄⟩ := hC δ ⟨hδ.1, hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hA₂ : CarriesSide e (P.cutHeight (Φ 1) δ) (P.cutSign (Φ 1))
      (P₂.cutHeight ψ δ) (P₂.cutSign ψ) := fun x => by
    simp [hP₂, ψ, Piece.cutHeight, Piece.cutSign, Piece.cutGauge]
  rw [h0] at hA₁
  have hall := (((hA₀.trans hA₁).trans hA₂).trans hA₃).trans hA₄
  refine ⟨_, hall.symm, fun hne => ?_⟩
  have hne₁ : ∀ x ∈ P₂.side, ψ x ≠ -1 := fun x hx =>
    hne 1 (right_mem_Icc.2 zero_le_one) _ (by rwa [hP₂, Piece.comap_side] at hx)
  have hk₂ : KeepsPositiveInside e (P.cutHeight (Φ 1) δ) (fun x => (Φ 1 x).im) fun x => (ψ x).im :=
    fun x _ => by simp [ψ]
  have k₁ := hk₁ hne
  rw [h0] at k₁
  exact (((((hk₀ fun x hx => h0 ▸ hne 0 (left_mem_Icc.2 zero_le_one) x hx).trans k₁ hA₀).trans
    hk₂ (hA₀.trans hA₁)).trans (hk₃ hne₁) ((hA₀.trans hA₁).trans hA₂)).trans
    (hk₄ fun x hx => hne₁ x (hside₂ ▸ hx)) (((hA₀.trans hA₁).trans hA₂).trans hA₃)).symm hall

end FloerLinks.Detection
