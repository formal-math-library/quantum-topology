/-
A model of a cut piece with the sign prescribed near the sheet.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Rounding.Frames
import Canon.Lemmas.FloerLinks.Detection.Proofs.Rounding.Parent
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.SheetPath

/-!
# The parent with a prescribed sign near the sheet

Let a diffeomorphism carry a piece to the nonnegative part of a height, with sets on the edge where
the image of the sign is negative and where it is positive and, elsewhere, a tangent along which it
grows.  Let a second function have the same signs there beyond one, and grow along the same
tangents without moving the gauge, near the end sheet of a path of sheets.  Then a piece with this
height and with the second function as sign near the sheet has the cuts of the piece, for all
small widths.

## Main results

* `FloerLinks.Detection.exists_parentPiece`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FloerLinks.Detection

open Canon.Sutured
open Real (smoothTransition)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]

/-- A cut-off of a function: one up to `a` and zero from `b`. -/
private def cutBelow (a b t : ℝ) : ℝ := smoothTransition ((b - t) / (b - a))

private theorem cutBelow_eq_one {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : cutBelow a b t = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hab)).2 (by linarith))

private theorem cutBelow_eq_zero {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : cutBelow a b t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 hab).le)

private theorem contDiff_cutBelow (a b : ℝ) : ContDiff ℝ ∞ (cutBelow a b) :=
  smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

private theorem deriv_cutBelow {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    deriv (cutBelow a b) t = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => by
    rw [cutBelow_eq_zero hab ht]
    exact smoothTransition.nonneg _)

/-- **A model of a cut piece with a prescribed sign near the sheet.** -/
theorem exists_parentPiece {P : Piece N} {φ : N → ℂ} {ε γ : ℝ} {H σ : N → ℝ} {Φ : ℝ → N → ℂ}
    {Neg Pos : Set N} {V : (x : N) → Set (TangentSpace (𝓡 3) x)} (hf : P.filled = ∅)
    (hφ : P.IsSheet φ) (hε : P.IsAdmissibleWidth φ ε) (e : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)
    (hΦ : P.IsSheetPath Φ) (h0 : Φ 0 = φ) (hγ : 0 < γ)
    (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ)
    (hreg : ∀ x, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0)
    (hside : e '' P.side = {x | 0 ≤ H x})
    (hneg : ∀ x, H x = 0 → x ∈ Neg → P.sign (e.symm x) < 0 ∧
      (Piece.cutGauge (Φ 1 ∘ e.symm) x < γ → σ x < -1))
    (hpos : ∀ x, H x = 0 → x ∈ Pos → 0 < P.sign (e.symm x) ∧
      (Piece.cutGauge (Φ 1 ∘ e.symm) x < γ → 1 < σ x))
    (hmixed : ∀ x, H x = 0 → x ∉ Neg → x ∉ Pos → ∃ w ∈ V x, mvfderiv (𝓡 3) H x w = 0 ∧
      0 < mvfderiv (𝓡 3) (fun y => P.sign (e.symm y)) x w ∧
      (Piece.cutGauge (Φ 1 ∘ e.symm) x < γ → 0 < mvfderiv (𝓡 3) σ x w ∧
        mvfderiv (𝓡 3) (Piece.cutGauge (Φ 1 ∘ e.symm)) x w = 0 ∧
        mvfderiv (𝓡 3) (fun y => (Φ 1 (e.symm y)).im) x w = 0)) :
    ∃ P₁ : Piece N, P₁.height = H ∧ P₁.IsSheet (Φ 1 ∘ e.symm) ∧
      (∀ x, Piece.cutGauge (Φ 1 ∘ e.symm) x < γ / 8 → P₁.sign x = σ x) ∧
      (∀ x, H x = 0 → (x ∈ Neg → P₁.sign x < 0) ∧ (x ∈ Pos → 0 < P₁.sign x) ∧
        (x ∉ Neg → x ∉ Pos → ∃ w ∈ V x, mvfderiv (𝓡 3) H x w = 0 ∧
          0 < mvfderiv (𝓡 3) P₁.sign x w)) ∧
      ∃ δ₀ > (0 : ℝ), P₁.IsAdmissibleWidth (Φ 1 ∘ e.symm) δ₀ ∧
        ∀ δ ∈ Ioc 0 δ₀, ∃ D : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
          CarriesSide D (P₁.cutHeight (Φ 1 ∘ e.symm) δ) (P₁.cutSign (Φ 1 ∘ e.symm))
            (P.cutHeight φ ε) (P.cutSign φ) ∧
          ((∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.side, Φ t x ≠ -1) →
            KeepsPositiveInside D (P₁.cutHeight (Φ 1 ∘ e.symm) δ)
              (fun x => (Φ 1 (e.symm x)).im) fun x => (φ x).im) := by
  set ψ : N → ℂ := Φ 1 ∘ e.symm with hψdef
  set G := Piece.cutGauge ψ with hGdef
  set T₀ : N → ℝ := fun y => P.sign (e.symm y) with hT₀def
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ :=
    (hΦ.isSheet 1 (right_mem_Icc.2 zero_le_one)).contMDiff.comp e.symm.contMDiff
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := Piece.contMDiff_cutGauge hψ
  have hT₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ T₀ := P.contMDiff_sign.comp e.symm.contMDiff
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ x,
      HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) f x (mvfderiv (𝓡 3) f x) := fun hf x =>
    ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt
  have hchain : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ x v,
      mvfderiv (𝓡 3) (f ∘ G) x v = deriv f (G x) * mvfderiv (𝓡 3) G x v := by
    intro f hf x v
    have h := congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D v)
      ((((hf.differentiable (by simp)) (G x)).hasDerivAt.hasFDerivAt.hasMFDerivAt).comp x
        (hd hG x)).mfderiv
    change mvfderiv (𝓡 3) (f ∘ G) x v = mvfderiv (𝓡 3) G x v * deriv f (G x) at h
    rw [h, mul_comm]
  -- the two signs joined, growing along the tangents
  set χ : N → ℝ := cutBelow (γ / 2) γ ∘ G with hχdef
  set R : N → ℝ := fun y => (1 - χ y) * T₀ y + χ y * σ y with hRdef
  have hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ := (contDiff_cutBelow _ _).contMDiff.comp hG
  have hR : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ R :=
    ((contMDiff_const.sub hχ).mul hT₀).add (hχ.mul hσ)
  have hχ01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hhalf : γ / 2 < γ := half_lt_self hγ
  have hχ0 : ∀ x, γ ≤ G x → χ x = 0 ∧ deriv (cutBelow (γ / 2) γ) (G x) = 0 := fun x hx =>
    ⟨cutBelow_eq_zero hhalf hx, deriv_cutBelow hhalf hx⟩
  have hRneg : ∀ x, H x = 0 → x ∈ Neg → R x < 0 := by
    intro x hx hn
    obtain ⟨h₁, h₂⟩ := hneg x hx hn
    rcases lt_or_ge (G x) γ with hlt | hge
    · rcases (hχ01 x).1.eq_or_lt with h | h
      · simpa [R, ← h, T₀] using h₁
      · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.2 (hχ01 x).2) h₁.le) (mul_neg_of_pos_of_neg h ((h₂ hlt).trans (by norm_num)))
    · simpa [R, (hχ0 x hge).1, T₀] using h₁
  have hRpos : ∀ x, H x = 0 → x ∈ Pos → 0 < R x := by
    intro x hx hn
    obtain ⟨h₁, h₂⟩ := hpos x hx hn
    rcases lt_or_ge (G x) γ with hlt | hge
    · rcases (hχ01 x).1.eq_or_lt with h | h
      · simpa [R, ← h, T₀] using h₁
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (hχ01 x).2) h₁.le)
          (mul_pos h (zero_lt_one.trans (h₂ hlt)))
    · simpa [R, (hχ0 x hge).1, T₀] using h₁
  have hdR : ∀ x v, mvfderiv (𝓡 3) R x v =
      ((1 - χ x) * mvfderiv (𝓡 3) T₀ x v + T₀ x * (0 - mvfderiv (𝓡 3) χ x v)) +
        (χ x * mvfderiv (𝓡 3) σ x v + σ x * mvfderiv (𝓡 3) χ x v) := fun x v =>
    congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D v)
      ((((hasMFDerivAt_const (1 : ℝ) x).sub (hd hχ x)).mul (hd hT₀ x)).add
        ((hd hχ x).mul (hd hσ x))).mfderiv
  -- along the tangents the gauge is flat wherever a cut-off moves
  have hflat : ∀ x w, (G x < γ → mvfderiv (𝓡 3) G x w = 0) → ∀ a b, a < b → b ≤ γ →
      mvfderiv (𝓡 3) (cutBelow a b ∘ G) x w = 0 := by
    intro x w hw a b hab hb
    rw [hchain (contDiff_cutBelow a b)]
    rcases lt_or_ge (G x) γ with h | h
    · rw [hw h, mul_zero]
    · rw [deriv_cutBelow hab (hb.trans h), zero_mul]
  have hgrow : ∀ x, H x = 0 → x ∉ Neg → x ∉ Pos → ∃ w ∈ V x, mvfderiv (𝓡 3) H x w = 0 ∧
      0 < mvfderiv (𝓡 3) T₀ x w ∧ 0 < mvfderiv (𝓡 3) R x w ∧
      (G x < γ → mvfderiv (𝓡 3) G x w = 0) ∧
      (G x < γ → mvfderiv (𝓡 3) (fun y => (ψ y).im) x w = 0) := by
    intro x hx hn hp
    obtain ⟨w, hV, hw, hw₀, hnear⟩ := hmixed x hx hn hp
    refine ⟨w, hV, hw, hw₀, ?_, fun h => (hnear h).2.1, fun h => (hnear h).2.2⟩
    rw [hdR, hflat x w (fun h => (hnear h).2.1) _ _ hhalf le_rfl, sub_zero, mul_zero, mul_zero,
      add_zero, add_zero]
    rcases lt_or_ge (G x) γ with h | h
    · rcases (hχ01 x).1.eq_or_lt with h' | h'
      · simpa [← h'] using hw₀
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (hχ01 x).2) hw₀.le)
          (mul_pos h' (hnear h).1)
    · simpa [(hχ0 x h).1] using hw₀
  -- a factor makes the band of the sutures a product
  obtain ⟨m, hm, hband⟩ : ∃ m > 0, ∀ x, H x = 0 → |R x| < m →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (H z, R z)) x) := by
    set O := interior {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (H z, R z)) x)}
      with hO
    obtain ⟨m, hm, hle⟩ := (((isClosed_eq hH.continuous continuous_const).inter
      isOpen_interior.isClosed_compl).isCompact (s := {x | H x = 0} ∩ Oᶜ)).exists_forall_le'
        hR.continuous.abs.continuousOn (a := (0 : ℝ)) fun x hx => by
      refine abs_pos.2 fun hRx => hx.2 ?_
      obtain ⟨w, -, hw, -, hwR, -⟩ := hgrow x hx.1 (fun h => (hRneg x hx.1 h).ne hRx)
        fun h => (hRpos x hx.1 h).ne' hRx
      have hc := eventually_surjective_mfderiv_sub_smul (hH.prodMk_space hR)
        (contMDiff_const (c := (0 : ℝ × ℝ)))
        (surjective_prod_of_tangent hH hR (hreg x hx.1) hw hwR.ne')
      rw [hO, mem_interior_iff_mem_nhds]
      filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hc] with z hz
      have he : (fun y => (H y, R y) - (0 : ℝ) • (0 : ℝ × ℝ)) = fun y => (H y, R y) := by simp
      exact he ▸ hz
    exact ⟨m, hm, fun x hx hlt => interior_subset (by_contra fun h =>
      (hle x ⟨hx, h⟩).not_gt hlt : x ∈ O)⟩
  set K := max 1 (2 / m) with hKdef
  set k : N → ℝ := fun y => K + (1 - K) * (cutBelow (γ / 8) (γ / 4) ∘ G) y with hkdef
  set T : N → ℝ := fun y => k y * R y with hTdef
  have hK : 1 ≤ K := le_max_left _ _
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (cutBelow (γ / 8) (γ / 4) ∘ G) :=
    (contDiff_cutBelow _ _).contMDiff.comp hG
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k := contMDiff_const.add (contMDiff_const.mul hc)
  have hk1 : ∀ x, 1 ≤ k x := fun x => by
    have h1 := smoothTransition.le_one ((γ / 4 - G x) / (γ / 4 - γ / 8))
    have h2 : k x = 1 + (K - 1) * (1 - (cutBelow (γ / 8) (γ / 4) ∘ G) x) := by
      simp only [hkdef]; ring
    rw [h2]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith) (sub_nonneg.2 h1))
  have hT : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ T := hk.mul hR
  have hdT : ∀ x v, mvfderiv (𝓡 3) T x v = k x * mvfderiv (𝓡 3) R x v +
      R x * ((1 - K) * mvfderiv (𝓡 3) (cutBelow (γ / 8) (γ / 4) ∘ G) x v) := fun x v => by
    have h := congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D v)
      (((hasMFDerivAt_const K x).add ((hd hc x).const_smul (1 - K))).mul (hd hR x)).mfderiv
    change mvfderiv (𝓡 3) T x v = k x * mvfderiv (𝓡 3) R x v +
      R x * (0 + (1 - K) * mvfderiv (𝓡 3) (cutBelow (γ / 8) (γ / 4) ∘ G) x v) at h
    rw [h, zero_add]
  have hTgrow : ∀ x, H x = 0 → x ∉ Neg → x ∉ Pos → ∃ w ∈ V x, mvfderiv (𝓡 3) H x w = 0 ∧
      0 < mvfderiv (𝓡 3) T₀ x w ∧ 0 < mvfderiv (𝓡 3) T x w ∧
      (G x < γ → mvfderiv (𝓡 3) (fun y => (ψ y).im) x w = 0) := by
    intro x hx hn hp
    obtain ⟨w, hV, hw, hw₀, hwR, hwG, hwy⟩ := hgrow x hx hn hp
    refine ⟨w, hV, hw, hw₀, ?_, hwy⟩
    rw [hdT, hflat x w hwG _ _ (by linarith) (by linarith), mul_zero, mul_zero, add_zero]
    exact mul_pos (zero_lt_one.trans_le (hk1 x)) hwR
  have hTneg : ∀ x, H x = 0 → x ∈ Neg → T x < 0 := fun x hx h =>
    mul_neg_of_pos_of_neg (zero_lt_one.trans_le (hk1 x)) (hRneg x hx h)
  have hTpos : ∀ x, H x = 0 → x ∈ Pos → 0 < T x := fun x hx h =>
    mul_pos (zero_lt_one.trans_le (hk1 x)) (hRpos x hx h)
  have htrans : ∀ x, H x = 0 → |T x| ≤ 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (H y, T y)) x) := by
    intro x hx hTx
    rcases lt_or_ge (G x) (γ / 4) with hlt | hge
    · have hχ1 : χ x = 1 := cutBelow_eq_one hhalf (by linarith)
      have hbig : ¬1 < |σ x| := fun h => by
        refine (lt_of_lt_of_le h ?_).not_ge hTx
        have hRx : R x = σ x := by simp [R, hχ1]
        rw [hTdef]
        simp only [abs_mul, hRx]
        exact le_mul_of_one_le_left (abs_nonneg _) ((hk1 x).trans (le_abs_self _))
      obtain ⟨w, -, hw, -, hwT, -⟩ := hTgrow x hx
        (fun h => hbig ((lt_neg.1 ((hneg x hx h).2 (by linarith))).trans_le (neg_le_abs _)))
        fun h => hbig (((hpos x hx h).2 (by linarith)).trans_le (le_abs_self _))
      exact surjective_prod_of_tangent hH hT (hreg x hx) hw hwT.ne'
    · have hab : γ / 8 < γ / 4 := by linarith
      have hkx : k x = K := by simp [k, cutBelow_eq_zero hab hge]
      have hsmall : |R x| < m := by
        have h : K * |R x| ≤ 1 := by
          rwa [show T x = k x * R x from rfl, hkx, abs_mul, abs_of_pos (by linarith)] at hTx
        have h2 : 2 / m ≤ K := le_max_right _ _
        have h3 := (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans h
        rw [div_mul_eq_mul_div, div_le_one hm] at h3
        linarith [abs_nonneg (R x)]
      have hmd := hband x hx hsmall
      rw [Canon.surjective_mfderiv_pair_iff ((hH x).mdifferentiableAt (by simp))
        ((hR x).mdifferentiableAt (by simp))] at hmd
      refine (Canon.surjective_mfderiv_pair_iff ((hH x).mdifferentiableAt (by simp))
        ((hT x).mdifferentiableAt (by simp))).2 fun a b => ?_
      obtain ⟨v, hv₁, hv₂⟩ := hmd a (b / K)
      refine ⟨v, hv₁, ?_⟩
      rw [hdT, hkx, hv₂, hchain (contDiff_cutBelow _ _), deriv_cutBelow hab hge]
      field_simp
      ring
  have hside' : IsConnected {x | 0 ≤ H x} := by
    rw [← hside]
    exact P.isConnected.image e e.continuous.continuousOn
  have hcs : Canon.Chartwise.IsCompactSide H :=
    ⟨hH, hreg, (isClosed_le continuous_const hH.continuous).isCompact⟩
  let P₁ : Piece N :=
    { height := H
      sign := T
      filled := ∅
      isCompactSide := hcs
      contMDiff_sign := hT
      transverse := htrans
      isConnected := hside'
      filled_subset := empty_subset _
      filled_components := fun y hy => hy.elim }
  -- the sign of the piece is joined to the new one linearly
  have hmix : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, H x = 0 → (1 - s) * T₀ x + s * T x = 0 →
      x ∉ Neg ∧ x ∉ Pos := by
    intro s hs x hx h
    constructor <;> intro hm' <;> rcases hs.1.eq_or_lt with rfl | hs'
    · exact (hneg x hx hm').1.ne (by simpa using h)
    · linarith [mul_neg_of_pos_of_neg hs' (hTneg x hx hm'),
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs.2) (hneg x hx hm').1.le]
    · exact (hpos x hx hm').1.ne' (by simpa using h)
    · linarith [mul_pos hs' (hTpos x hx hm'),
        mul_nonneg (sub_nonneg.2 hs.2) (hpos x hx hm').1.le]
  have hsum : ∀ s : ℝ, ∀ x v, mvfderiv (𝓡 3) (fun y => (1 - s) * T₀ y + s * T y) x v =
      (1 - s) * mvfderiv (𝓡 3) T₀ x v + s * mvfderiv (𝓡 3) T x v := fun s x v =>
    congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D v)
      (((hd hT₀ x).const_smul (1 - s)).add ((hd hT x).const_smul s)).mfderiv
  obtain ⟨hψ₁, hcuts⟩ := exists_carriesSide_cut_model (P₁ := P₁) hf rfl hφ hε e hΦ.contMDiff
    hΦ.isSheet h0 hside fun s hs x hx hmx => by
      obtain ⟨hn, hp⟩ := hmix s hs x hx hmx
      obtain ⟨w, -, hw, hw₀, hwT, hwy⟩ := hTgrow x hx hn hp
      have hms : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (1 - s) * T₀ y + s * T y :=
        (contMDiff_const.mul hT₀).add (contMDiff_const.mul hT)
      have hpos' : 0 < mvfderiv (𝓡 3) (fun y => (1 - s) * T₀ y + s * T y) x w := by
        rw [hsum]
        rcases hs.1.eq_or_lt with rfl | hs'
        · simpa using hw₀
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) hw₀.le)
            (mul_pos hs' hwT)
      refine ⟨surjective_prod_of_tangent hH hms (hreg x hx) hw hpos'.ne', fun h1 => ?_⟩
      have hGx : G x = 0 := by simp [hGdef, Piece.cutGauge, hψdef, h1]
      have hw3 := hwy (by rwa [hGx])
      have hY : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (ψ y).im :=
        Complex.imCLM.contDiff.contMDiff.comp hψ
      -- the end sheet crosses the edge
      have hP₂ := (hΦ.isSheet 1 (right_mem_Icc.2 zero_le_one)).comap e.symm
      have hside₂ : (P.comap e.symm).side = {x | 0 ≤ H x} := by
        rw [Piece.comap_side, ← hside]
        exact (e.toEquiv.image_eq_preimage_symm _).symm
      have hz : (P.comap e.symm).height x = 0 := by
        refine le_antisymm (not_lt.1 fun hlt => ?_) (hside₂.ge (show 0 ≤ H x from hx.ge))
        have h2 : x ∈ interior {x | 0 ≤ H x} := by
          rw [← hside₂]
          exact (P.comap e.symm).isCompactSide.interior_eq.ge hlt
        rw [hcs.interior_eq] at h2
        exact h2.ne' hx
      have hty := Canon.Chartwise.surjective_mfderiv_prod_of_side
        (((P.comap e.symm).isCompactSide.contMDiff x).mdifferentiableAt (by simp))
        ((hH x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp)) hz hx
        ((P.comap e.symm).isCompactSide.regular x hz) (hreg x hx)
        (Eventually.of_forall fun z hz' => hside₂.le hz')
        (hP₂.transverse x hz h1)
      rw [Canon.surjective_mfderiv_pair_iff ((hH x).mdifferentiableAt (by simp))
        ((hY x).mdifferentiableAt (by simp))] at hty
      obtain ⟨n, hn₁, hn₂⟩ := hty 1 0
      obtain ⟨t, ht₁, ht₂⟩ := hty 0 1
      intro b
      have hdm := hsum s x
      set M := mvfderiv (𝓡 3) (fun y => (1 - s) * T₀ y + s * T y) x
      refine ⟨b.1 • n + b.2.2 • t + ((b.2.1 - b.1 * M n - b.2.2 * M t) / M w) • w, ?_⟩
      show mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (H y, (1 - s) * T₀ y + s * T y, (ψ y).im)) x _ = b
      refine ((mfderiv_pair_apply ((hH x).mdifferentiableAt (by simp))
        (((hms.prodMk_space hY) x).mdifferentiableAt (by simp)) _).trans (congrArg (Prod.mk _)
          (mfderiv_pair_apply ((hms x).mdifferentiableAt (by simp))
            ((hY x).mdifferentiableAt (by simp)) _))).trans ?_
      change (mvfderiv (𝓡 3) H x _, M _, mvfderiv (𝓡 3) (fun y => (ψ y).im) x _) = b
      simp only [map_add, map_smul, smul_eq_mul, hn₁, hn₂, ht₁, ht₂, hw, hw3]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> field_simp <;> ring
  refine ⟨P₁, rfl, hψ₁, fun x hx => ?_, fun x hx => ⟨hTneg x hx, hTpos x hx, fun hn hp => ?_⟩,
    hcuts⟩
  · show T x = σ x
    simp [T, k, R, χ, cutBelow_eq_one (show γ / 8 < γ / 4 by linarith) hx.le,
      cutBelow_eq_one hhalf (show G x ≤ γ / 2 by linarith)]
  · obtain ⟨w, hV, hw, -, hwT, -⟩ := hTgrow x hx hn hp
    exact ⟨w, hV, hw, hwT⟩

end FloerLinks.Detection

end
