/-
Between two copies of a sheet the rounded cut is a product relative to its signs.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Doubled.Deform
import Canon.Lemmas.FloerLinks.Detection.Proofs.Doubled.Sheet
import Canon.Lemmas.FloerLinks.Detection.Proofs.Doubled.Window
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSideTopology

/-!
# Between two copies of a sheet

Cut a piece along two nearby parallel copies of a sheet.  For small widths a component of the
rounded cut between the copies has, for either sign, a path connected part of its edge with that
sign that carries all its loops.

## Main results

* `FloerLinks.Detection.exists_forall_isLoopCarrier`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured
open scoped Manifold ContDiff

namespace FloerLinks.Detection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {δ : ℝ}

/-- In the window the gauge of the doubled map and the suture function of the cut. -/
theorem cut_eq_of_mem_window (hn : ∀ x, 0 ≤ P.height x → ‖φ x‖ = 1) (hδ : 0 < δ)
    (hδ₁ : δ ^ 2 ≤ 1) {P' : Piece N} {x : N} (hx : x ∈ doubledWindow P φ δ) :
    Piece.cutGauge (doubledMap δ ∘ φ) x = doubledGauge δ (φ x).im ∧
      P'.cutSign (doubledMap δ ∘ φ) x = doubledGauge δ (φ x).im *
        (P'.sign x + P'.height x * doubledSlope δ (φ x).im) := by
  have hU : Piece.cutGauge (doubledMap δ ∘ φ) x = doubledGauge δ (φ x).im :=
    normSq_doubledMap_sub_one_of_re hδ.ne' (hn x hx.1) hx.2.1.le
  refine ⟨hU, ?_⟩
  show Piece.cutGauge _ x * P'.sign x - P'.height x * (doubledMap δ (φ x)).im = _
  rw [hU, im_doubledMap hδ.ne' hδ₁ (hn x hx.1) hx.2.1.le (by rw [abs_of_pos hδ]; exact hx.2.2)]
  ring

/-- A connected set in the piece off the copies that meets the window lies in it. -/
theorem subset_window_of_isPreconnected (hφ : P.IsSheet φ) (hδ : 0 < δ) (hδ₁ : δ < 1)
    {S : Set N} (hS : IsPreconnected S)
    (hsub : ∀ x ∈ S, 0 ≤ P.height x ∧ 0 < Piece.cutGauge (doubledMap δ ∘ φ) x)
    (hmeet : (S ∩ doubledWindow P φ δ).Nonempty) : S ⊆ doubledWindow P φ δ := by
  have hre := Complex.continuous_re.comp hφ.contMDiff.continuous
  have him := (Complex.continuous_im.comp hφ.contMDiff.continuous).abs
  set O₁ := {x | 0 < (φ x).re} ∩ {x | |(φ x).im| < δ}
  set O₂ := {x | (φ x).re < 0} ∪ {x | δ < |(φ x).im|}
  have hdisj : Disjoint O₁ O₂ := Set.disjoint_left.2 fun x h₁ h₂ => by
    rcases h₂ with (h : (φ x).re < 0) | (h : δ < |(φ x).im|)
    · exact lt_asymm (show 0 < (φ x).re from h₁.1) h
    · exact lt_asymm (show |(φ x).im| < δ from h₁.2) h
  have h1 : S ⊆ O₁ := by
    refine hS.subset_left_of_subset_union
      ((isOpen_lt continuous_const hre).inter (isOpen_lt him continuous_const))
      ((isOpen_lt hre continuous_const).union (isOpen_lt continuous_const him)) hdisj
      (fun x hx => ?_) (hmeet.imp fun x hx => ⟨hx.1, hx.2.2⟩)
    obtain ⟨hH, hg⟩ := hsub x hx
    have hn := hφ.norm_eq_one x hH
    have h : (φ x).re * (φ x).re + (φ x).im * (φ x).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
    rcases lt_trichotomy |(φ x).im| δ with hi | hi | hi
    · rcases lt_trichotomy (φ x).re 0 with hr | hr | hr
      · exact .inr (.inl hr)
      · exfalso
        rw [hr, mul_zero, zero_add, ← abs_mul_abs_self] at h
        have := mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) (hi.trans hδ₁)
          (hi.trans hδ₁).le
        linarith
      · exact .inl ⟨hr, hi⟩
    · rcases lt_or_ge (φ x).re 0 with hr | hr
      · exact .inr (.inl hr)
      · exfalso
        refine hg.ne' ?_
        have he : (φ x).re = doubledEnd δ := by
          rw [re_eq_sqrt hn hr, ← sq_abs, hi, doubledEnd]
        exact Complex.normSq_eq_zero.2
          (sub_eq_zero.2 ((doubledMap_eq_one_iff hδ.ne' hn).2 he))
    · exact .inr (.inr hi)
  exact fun x hx => ⟨(hsub x hx).1, h1 hx⟩

variable [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
/-- The nonnegative part of a cut lies in the open piece off the sheet. -/
theorem height_pos_and_gauge_pos {ε : ℝ} {ψ : N → ℂ} (hε : 0 < ε) {x : N}
    (hx : 0 ≤ P.cutHeight ψ ε x) : 0 < P.height x ∧ 0 < Piece.cutGauge ψ x := by
  have h := hε.trans_le (sub_nonneg.1 hx)
  have hg : 0 < Piece.cutGauge ψ x :=
    (Complex.normSq_nonneg _).lt_of_ne fun e => by
      rw [Piece.cutGauge, ← e, zero_mul] at h
      exact h.false
  exact ⟨pos_of_mul_pos_right h hg.le, hg⟩

variable [T2Space N] [CompactSpace N]

omit [T2Space N] [CompactSpace N] in
/-- The components of a compact side are path connected. -/
theorem isPathConnected_connectedComponentIn_side {h : N → ℝ}
    (hh : Canon.Chartwise.IsCompactSide h) {x : N} (hx : 0 ≤ h x) :
    IsPathConnected (connectedComponentIn {y | 0 ≤ h y} x) := by
  have : LocallyPathConnectedSpace {y : N | 0 ≤ h y} := hh.locallyPathConnectedSpace
  rw [connectedComponentIn_eq_image (show x ∈ {y | 0 ≤ h y} from hx),
    ← pathComponent_eq_connectedComponent]
  exact isPathConnected_pathComponent.image continuous_subtype_val

/-- **Between two copies of a sheet**: for small widths of the doubling and of the cut either sign
part of the edge of a component between the copies carries its loops. -/
theorem exists_forall_isLoopCarrier (hφ : P.IsSheet φ) (hfill : P.filled = ∅) :
    ∃ δ₀ > (0 : ℝ), δ₀ ≤ 1 / 2 ∧ ∀ δ ∈ Ioc 0 δ₀, P.IsSheet (doubledMap δ ∘ φ) ∧
      ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, P.IsAdmissibleWidth (doubledMap δ ∘ φ) ε ∧
        ∀ x₀, 0 ≤ P.cutHeight (doubledMap δ ∘ φ) ε x₀ → 0 < (φ x₀).re → |(φ x₀).im| < δ →
          ∀ b : ℝ, b ^ 2 = 1 →
            IsLoopCarrier (connectedComponentIn {x | 0 ≤ P.cutHeight (doubledMap δ ∘ φ) ε x} x₀)
              {x ∈ connectedComponentIn {x | 0 ≤ P.cutHeight (doubledMap δ ∘ φ) ε x} x₀ |
                P.cutHeight (doubledMap δ ∘ φ) ε x = 0 ∧
                  0 ≤ b * P.cutSign (doubledMap δ ∘ φ) x} := by
  obtain ⟨δ₁, hδ₁, hδ₁', hsheet⟩ := exists_forall_isSheet_doubled hφ hfill
  obtain ⟨σ, a, hσ, ha₁, Φ, Ψ, r, hr, -, hΦ, hΨ, hΦ₀, hΨ₀, hmove⟩ := exists_windowFlows hφ
  refine ⟨min δ₁ r, lt_min hδ₁ hr, (min_le_left _ _).trans hδ₁', fun δ hδ => ?_⟩
  have hd : δ ≤ 1 / 2 := hδ.2.trans ((min_le_left _ _).trans hδ₁')
  have hdsq : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.1.le (hd.trans (by norm_num))
  have hψ := hsheet δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  refine ⟨hψ, ?_⟩
  set ψ := doubledMap δ ∘ φ
  set P' := clamped P hσ ha₁
  obtain ⟨ε₁, hε₁, hcarry⟩ := exists_carriesSide_clamped hψ hσ ha₁
  obtain ⟨g, hg0, hgδ, hg⟩ := exists_le_doubledSlope hδ.1 hdsq (5 / r)
  have hgU : 0 < doubledGauge δ g :=
    (doubledGauge_bounds hδ.1 hdsq (by rwa [abs_of_nonneg hg0])).1
  refine ⟨min ε₁ (min r (doubledGauge δ g * r)), lt_min hε₁ (lt_min hr (mul_pos hgU hr)),
    fun ε hε => ?_⟩
  obtain ⟨hadm, hadm', E, hE, hEmem⟩ := hcarry ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  refine ⟨hadm, fun x₀ hx₀ hre him b hb => ?_⟩
  have hεr : ε ≤ r := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεg : ε ≤ doubledGauge δ g * r := hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  set W := doubledWindow P φ δ
  set w := P.cutHeight ψ ε
  set w' := P'.cutHeight ψ ε
  set Q := connectedComponentIn {x | 0 ≤ w x} x₀
  set Q' := connectedComponentIn {x | 0 ≤ w' x} (E x₀)
  have hside : ∀ x, (0 < P'.height x ↔ 0 < P.height x) := fun x =>
    (clampedAt_side P hσ ha₁ 1 x).1
  have hx₀' : 0 ≤ w' (E x₀) := by
    rcases (show 0 ≤ w x₀ from hx₀).eq_or_lt with e | e
    · exact ((hE x₀).2.1.2 e.symm).ge
    · exact ((hE x₀).1.2 e).le
  -- the component goes into the window and onto that of the clamped cut
  have hE0 : E x₀ ∈ W := by
    have h := hEmem x₀ hx₀
    exact subset_window_of_isPreconnected hφ hδ.1 (by linarith) isPreconnected_connectedComponentIn
      (fun x hx => ⟨(connectedComponentIn_subset _ _ hx).1.le,
        (connectedComponentIn_subset _ _ hx).2⟩)
      ⟨x₀, mem_connectedComponentIn (height_pos_and_gauge_pos hε.1 hx₀),
        (height_pos_and_gauge_pos hε.1 hx₀).1.le, hre, him⟩ h
  have hin : ∀ S : Set N, IsPreconnected S → S ⊆ {x | 0 ≤ w' x} → (S ∩ W).Nonempty → S ⊆ W :=
    fun S hS hsub hmeet => subset_window_of_isPreconnected hφ hδ.1 (by linarith) hS
      (fun x hx => ⟨((hside x).1 (height_pos_and_gauge_pos hε.1 (hsub hx)).1).le,
        (height_pos_and_gauge_pos hε.1 (hsub hx)).2⟩) hmeet
  have hQ'W : Q' ⊆ W := hin Q' isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) ⟨E x₀, mem_connectedComponentIn hx₀', hE0⟩
  have himage : E.toHomeomorph '' Q = Q' := by
    rw [Homeomorph.image_connectedComponentIn _ (show x₀ ∈ {x | 0 ≤ w x} from hx₀)]
    congr 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases (show 0 ≤ w x from hx).eq_or_lt with e | e
      · exact ((hE x).2.1.2 e.symm).ge
      · exact ((hE x).1.2 e).le
    · intro hy
      refine ⟨E.symm y, ?_, E.apply_symm_apply y⟩
      have h := hE (E.symm y)
      rw [E.apply_symm_apply] at h
      rcases (show 0 ≤ w' y from hy).eq_or_lt with e | e
      · exact (h.2.1.1 e.symm).ge
      · exact (h.1.1 e).le
  have hval : ∀ x ∈ W, w' x = doubledGauge δ (b * (φ x).im) * σ (P.height x) - ε ∧
      b * P'.cutSign ψ x = doubledGauge δ (b * (φ x).im) * (b * (4 / a * σ (P.sign x)) +
        σ (P.height x) * doubledSlope δ (b * (φ x).im)) := fun x hx => by
    obtain ⟨h₁, h₂⟩ := cut_eq_of_mem_window hφ.norm_eq_one hδ.1 hdsq (P' := P') hx
    obtain ⟨hH, hT⟩ := clamped_apply P hσ ha₁ x
    have hUb : doubledGauge δ (b * (φ x).im) = doubledGauge δ (φ x).im ∧
        doubledSlope δ (b * (φ x).im) = b * doubledSlope δ (φ x).im := by
      rcases sq_eq_one_iff.1 hb with rfl | rfl <;> simp
    refine ⟨?_, ?_⟩
    · show Piece.cutGauge ψ x * P'.height x - ε = _
      rw [h₁, hH, hUb.1]
    · rw [h₂, hH, hT, hUb.1, hUb.2]
      ring
  have hbabs : ∀ t, |b * t| = |t| := fun t => by
    rcases sq_eq_one_iff.1 hb with rfl | rfl <;> simp
  have hbb : b * b = 1 := by rw [← sq, hb]
  obtain ⟨hflow, hlift⟩ := hmove δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
  have hcar : IsLoopCarrier Q' {x ∈ Q' | doubledGauge δ (b * (φ x).im) * σ (P.height x) = ε ∧
      0 ≤ b * (4 / a * σ (P.sign x)) + σ (P.height x) * doubledSlope δ (b * (φ x).im)} := by
    refine isLoopCarrier_doubled (W := W) (Φ := fun t => Φ (b * t)) (Ψ := Ψ) (h₁ := r) (B := 4)
      (H := fun x => σ (P.height x)) (f := fun x => b * (φ x).im)
      (T := fun x => b * (4 / a * σ (P.sign x)))
      (hσ.contDiff.continuous.comp P.continuous_height)
      (continuous_const.mul (Complex.continuous_im.comp hφ.contMDiff.continuous))
      (hΦ.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)) hΨ hδ.1 hdsq hε.1
      (fun x hx => ⟨?_, (hbabs _).trans_lt hx.2.2⟩) (fun x _ => ?_)
      (fun x => by rw [mul_zero]; exact hΦ₀ x) hΨ₀ (fun x hx t ht => ?_)
      (fun x hx hle d hd => ?_) (by linarith [hε.1]) (fun z hz0 hzδ hz => ?_)
      (isPathConnected_connectedComponentIn_side (hadm'.2 ε ⟨hε.1, le_rfl⟩).1 hx₀')
      (fun x hx => ⟨hQ'W hx, ?_⟩) fun S hS hmeet hsub => ?_
    · rcases hx.1.eq_or_lt with e | e
      · exact ((hσ.sign_iff _).2.2 e.symm).ge
      · exact ((hσ.sign_iff _).1.2 e).le
    · rw [hbabs, abs_mul, abs_of_pos (div_pos four_pos hσ.pos), div_mul_eq_mul_div,
        div_le_iff₀ hσ.pos]
      exact mul_le_mul_of_nonneg_left (hσ.bound _) four_pos.le
    · have hbt : |(φ x).im + b * t| < δ := by
        rwa [← hbabs, mul_add, ← mul_assoc, hbb, one_mul]
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hflow x hx (b * t) hbt
      refine ⟨h₁, ?_, h₃, fun hle => by rw [h₄ hle]⟩
      rw [h₂, mul_add, ← mul_assoc, hbb, one_mul]
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hlift x hx hle d hd
      exact ⟨h₁, by rw [h₂], h₃, by rw [h₄]⟩
    · have hgz : g ≤ z := not_lt.1 fun hlt => by
        have := mul_lt_mul_of_pos_right
          (doubledGauge_lt hδ.1 hdsq hz0 hlt hgδ.le) hr
        linarith
      have := mul_le_mul_of_nonneg_left (hg z hgz hzδ) hr.le
      rw [mul_div_cancel₀ _ hr.ne'] at this
      linarith
    · have : 0 ≤ w' x := (connectedComponentIn_subset _ _ hx :)
      rw [(hval x (hQ'W hx)).1] at this
      linarith
    · have hsub' : S ⊆ {x | 0 ≤ w' x} := fun x hx => by
        show 0 ≤ w' x
        rw [(hval x (hsub hx).1).1]
        linarith [(hsub hx).2]
      obtain ⟨z, hzS, hzQ⟩ := hmeet
      rw [show Q' = connectedComponentIn {x | 0 ≤ w' x} z from connectedComponentIn_eq hzQ]
      exact hS.subset_connectedComponentIn hzS hsub'
  have hpart : E.toHomeomorph '' {x ∈ Q | w x = 0 ∧ 0 ≤ b * P.cutSign ψ x} =
      {x ∈ Q' | doubledGauge δ (b * (φ x).im) * σ (P.height x) = ε ∧
        0 ≤ b * (4 / a * σ (P.sign x)) + σ (P.height x) * doubledSlope δ (b * (φ x).im)} := by
    have hiff : ∀ x ∈ Q, (w x = 0 ∧ 0 ≤ b * P.cutSign ψ x) ↔
        doubledGauge δ (b * (φ (E x)).im) * σ (P.height (E x)) = ε ∧
          0 ≤ b * (4 / a * σ (P.sign (E x))) +
            σ (P.height (E x)) * doubledSlope δ (b * (φ (E x)).im) := fun x hx => by
      have hEx : E x ∈ W := hQ'W (himage ▸ mem_image_of_mem _ hx)
      obtain ⟨h₁, h₂⟩ := hval (E x) hEx
      have hU := (doubledGauge_bounds hδ.1 hdsq
        (f := b * (φ (E x)).im) ((hbabs _).trans_lt hEx.2.2)).1
      rw [← (hE x).2.1, show w' (E x) = _ from h₁, sub_eq_zero]
      refine and_congr_right fun h0 => ?_
      obtain ⟨hp, hz⟩ := (hE x).2.2 ((hE x).2.1.1 (by rw [show w' (E x) = _ from h₁, h0, sub_self]))
      conv_rhs => rw [← mul_nonneg_iff_of_pos_left hU, ← h₂]
      rcases sq_eq_one_iff.1 hb with rfl | rfl
      · rw [one_mul, one_mul, le_iff_lt_or_eq, le_iff_lt_or_eq, hp, eq_comm, ← hz, eq_comm]
      · rw [neg_one_mul, neg_one_mul, neg_nonneg, neg_nonneg, ← not_lt, ← not_lt, hp]
    ext y
    constructor
    · rintro ⟨x, ⟨hxQ, hx⟩, rfl⟩
      exact ⟨himage ▸ mem_image_of_mem _ hxQ, (hiff x hxQ).1 hx⟩
    · rintro ⟨hy, hy'⟩
      obtain ⟨x, hxQ, rfl⟩ := himage.ge hy
      exact ⟨x, ⟨hxQ, (hiff x hxQ).2 hy'⟩, rfl⟩
  rw [← hpart, ← himage] at hcar
  have := hcar.image E.toHomeomorph.symm
  rwa [← image_comp, ← image_comp, E.toHomeomorph.symm_comp_self, image_id, image_id] at this

end FloerLinks.Detection
