/-
A small width for the comparison with a height below that of the piece.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.Assembly
import Canon.Lemmas.FloerLinks.Detection.Proofs.Rounding.CutAlgebra

/-!
# The width of the comparison

Let a function `u` lie below the height `H` of a sheeted piece near their common zeros, and let
the sign of the piece and a sign `S` grow along a tangent at the sutures among these.  Then the
comparison with a rounded cut of small width only asks for vectors where `u ≤ 0 < H`: at the other
points in question `H` and the sign of the piece are tiny, so a tangent of the edge serves.

## Main results

* `FloerLinks.Lattice.exists_width_of_zone`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured FloerLinks.Detection
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {P : Piece SphereThree} {φ : SphereThree → ℂ} {u S : SphereThree → ℝ}

/-- A derivative in space depends continuously on the point. -/
private theorem continuous_deriv {f : SphereThree → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {W : Space → Space} (hW : Continuous W) :
    Continuous fun y => mvfderiv (𝓡 3) f (Canon.toSphereThree y) (pushForward y (W y)) := by
  simp only [← fderiv_comp_toSphereThree hf]
  exact ((hf.comp Canon.contMDiff_toSphereThree).contDiff.continuous_fderiv (by simp)).clm_apply hW

/-- At a common zero a function below the height has its differential. -/
private theorem deriv_eq_height (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) {y : Space}
    (hy : u (Canon.toSphereThree y) = 0) (hH : P.height (Canon.toSphereThree y) = 0)
    (hle : ∀ᶠ x in 𝓝 (Canon.toSphereThree y), u x ≤ P.height x) (w : Space) :
    mvfderiv (𝓡 3) u (Canon.toSphereThree y) (pushForward y w) =
      mvfderiv (𝓡 3) P.height (Canon.toSphereThree y) (pushForward y w) := by
  have hmin : IsLocalMin (fun z => P.height (Canon.toSphereThree z) -
      u (Canon.toSphereThree z)) y :=
    (Canon.contMDiff_toSphereThree.continuous.continuousAt.eventually hle).mono fun z hz => by
      simpa [hy, hH] using hz
  have h := hmin.fderiv_eq_zero
  have hdH : DifferentiableAt ℝ (fun z => P.height (Canon.toSphereThree z)) y :=
    ((P.isCompactSide.contMDiff.comp Canon.contMDiff_toSphereThree).contDiff.differentiable
      (by simp)) y
  have hdu : DifferentiableAt ℝ (fun z => u (Canon.toSphereThree z)) y :=
    ((hu.comp Canon.contMDiff_toSphereThree).contDiff.differentiable (by simp)) y
  rw [fderiv_fun_sub hdH hdu, sub_eq_zero] at h
  rw [← fderiv_comp_toSphereThree hu, ← fderiv_comp_toSphereThree P.isCompactSide.contMDiff]
  exact congrArg (fun D : Space →L[ℝ] ℝ => D w) h.symm

/-- **Small widths need vectors only where the new height is not positive inside the piece.** -/
theorem exists_width_of_zone {g₀ : ℝ} (hφ : P.IsSheet φ) (hg₀ : 0 < g₀)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) (hS : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ S)
    (hpole : u SphereThree.northPole ≠ 0)
    (hnonneg : ∀ x, 0 ≤ u x → 0 ≤ P.height x ∧ g₀ < Piece.cutGauge φ x)
    (hpos : ∀ x, 0 < u x → 0 < P.height x)
    (hbelow : ∀ x, u x = 0 → P.height x = 0 → ∀ᶠ z in 𝓝 x, u z ≤ P.height z)
    (hSedge : ∀ x, u x = 0 → P.height x = 0 → S x = P.sign x)
    (hgrow : ∀ x, u x = 0 → P.height x = 0 → P.sign x = 0 → ∃ w,
      mvfderiv (𝓡 3) P.height x w = 0 ∧ 0 < mvfderiv (𝓡 3) P.sign x w ∧
        0 < mvfderiv (𝓡 3) S x w)
    (hzone : ∀ x, u x ≤ 0 → 0 < P.height x → 0 < Piece.cutGauge φ x →
      ∃ Z, 0 ≤ mvfderiv (𝓡 3) u x Z ∧ mvfderiv (𝓡 3) P.height x Z = 0 ∧
        mvfderiv (𝓡 3) P.sign x Z = 0 ∧ 0 < mvfderiv (𝓡 3) (Piece.cutGauge φ) x Z ∧
        (P.cutSign φ x = 0 → ∃ W, mvfderiv (𝓡 3) u x W = 0 ∧
          0 < mvfderiv (𝓡 3) (P.cutSign φ) x W ∧
          0 < 2 * (φ x).im ^ 2 * mvfderiv (𝓡 3) P.sign x W -
            (φ x).im * mvfderiv (𝓡 3) P.height x W * ((φ x).re + 2)))
    (hsame : ∀ x, u x = 0 → 0 < P.height x → S x * P.cutSign φ x ≤ 0 →
      ∃ w, mvfderiv (𝓡 3) u x w = 0 ∧ 0 < mvfderiv (𝓡 3) S x w ∧
        0 < Piece.cutGauge φ x * mvfderiv (𝓡 3) (P.cutSign φ) x w -
          P.cutSign φ x * mvfderiv (𝓡 3) (Piece.cutGauge φ) x w) :
    ∃ δ₁ > (0 : ℝ), ∀ δ ≤ δ₁,
      (∀ x, 0 < P.height x → 0 < Piece.cutGauge φ x → u x * P.cutHeight φ δ x ≤ 0 →
        ∃ v, 0 ≤ mvfderiv (𝓡 3) u x v ∧ 0 < mvfderiv (𝓡 3) (P.cutHeight φ δ) x v) ∧
      (∀ x, P.cutSign φ x = 0 → (u x = 0 ∨ (0 < P.height x ∧
        0 < Piece.cutGauge φ x ∧ u x * P.cutHeight φ δ x ≤ 0)) →
        HasFrame P φ δ u (fun _ => ⊤) x) ∧
      ∀ x, u x = 0 → S x * P.cutSign φ x ≤ 0 →
        ∃ w, mvfderiv (𝓡 3) u x w = 0 ∧ 0 < mvfderiv (𝓡 3) S x w ∧
          0 < Piece.cutGauge φ x * mvfderiv (𝓡 3) (P.cutSign φ) x w -
            P.cutSign φ x * mvfderiv (𝓡 3) (Piece.cutGauge φ) x w := by
  set G := Piece.cutGauge φ
  set C := P.cutSign φ
  have hGs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := Piece.contMDiff_cutGauge hφ.contMDiff
  have hCs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ C := Piece.contMDiff_cutSign hφ.contMDiff
  have hCH : ∀ δ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (P.cutHeight φ δ) := fun δ =>
    (hGs.mul P.isCompactSide.contMDiff).sub contMDiff_const
  have hwidth : ∀ δ x v, mvfderiv (𝓡 3) (P.cutHeight φ δ) x v =
      mvfderiv (𝓡 3) (P.cutHeight φ 0) x v := fun δ x v => by
    rw [(cut_deriv hφ δ x v).1, (cut_deriv hφ 0 x v).1]
  have hpush : ∀ {f : SphereThree → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      ∀ {W : Space → Space}, Continuous W →
      Continuous fun y => mvfderiv (𝓡 3) f (Canon.toSphereThree y) (pushForward y (W y)) :=
    fun hf _ hW => continuous_deriv hf hW
  have hspace : ∀ x, u x = 0 → ∃ y, Canon.toSphereThree y = x := fun x hx => by
    have : x ∈ range Canon.toSphereThree := by
      rw [Canon.range_toSphereThree]
      exact fun h => hpole (h ▸ hx)
    exact this
  -- near the common zeros one vector raises both heights
  set A : Set SphereThree := {x | ∃ v, 0 ≤ mvfderiv (𝓡 3) u x v ∧
    0 < mvfderiv (𝓡 3) (P.cutHeight φ 0) x v}
  have hA : ∀ x, u x = 0 → P.height x = 0 → x ∈ interior A := by
    intro x hx hH
    obtain ⟨y, rfl⟩ := hspace x hx
    have hGx : 0 < G (Canon.toSphereThree y) := hg₀.trans (hnonneg _ hx.ge).2
    obtain ⟨v, hv⟩ : ∃ v, 0 < mvfderiv (𝓡 3) P.height (Canon.toSphereThree y) v := by
      obtain ⟨v, hv⟩ : ∃ v, mvfderiv (𝓡 3) P.height (Canon.toSphereThree y) v ≠ 0 := by
        by_contra! h
        exact P.isCompactSide.regular _ hH (ContinuousLinearMap.ext fun v => h v)
      rcases lt_or_gt_of_ne hv with h | h
      · exact ⟨-v, by rw [map_neg]; exact neg_pos.2 h⟩
      · exact ⟨v, h⟩
    obtain ⟨X, rfl⟩ := exists_pushForward_eq y v
    rw [mem_interior_iff_mem_nhds, ← Canon.isOpenEmbedding_toSphereThree.map_nhds_eq,
      Filter.mem_map]
    have h1 : 0 < mvfderiv (𝓡 3) u (Canon.toSphereThree y) (pushForward y X) := by
      rwa [deriv_eq_height hu hx hH (hbelow _ hx hH)]
    have h2 : 0 < mvfderiv (𝓡 3) (P.cutHeight φ 0) (Canon.toSphereThree y) (pushForward y X) := by
      rw [(cut_deriv hφ 0 _ _).1, hH, zero_mul, add_zero]
      exact mul_pos hGx hv
    filter_upwards [(hpush hu continuous_const).continuousAt.eventually_mem (Ioi_mem_nhds h1),
      (hpush (hCH 0) continuous_const).continuousAt.eventually_mem (Ioi_mem_nhds h2)]
      with z hz hz'
    exact ⟨_, hz.le, hz'⟩
  -- near the common sutures one tangent serves as frame and moves both signs
  set B : Set SphereThree := {x | ∃ W, mvfderiv (𝓡 3) u x W = 0 ∧
    0 < G x * mvfderiv (𝓡 3) C x W - C x * mvfderiv (𝓡 3) G x W ∧
    0 < mvfderiv (𝓡 3) S x W ∧ ∃ v, 0 ≤ mvfderiv (𝓡 3) u x v ∧
      0 < mvfderiv (𝓡 3) (P.cutHeight φ 0) x v * mvfderiv (𝓡 3) C x W -
        mvfderiv (𝓡 3) (P.cutHeight φ 0) x W * mvfderiv (𝓡 3) C x v}
  have hB : ∀ x, u x = 0 → P.height x = 0 → P.sign x = 0 → x ∈ interior B := by
    intro x hx hH hT
    obtain ⟨y, rfl⟩ := hspace x hx
    have hGx : 0 < G (Canon.toSphereThree y) := hg₀.trans (hnonneg _ hx.ge).2
    obtain ⟨w, hw₁, hw₂, hw₃⟩ := hgrow _ hx hH hT
    obtain ⟨v, hv⟩ : ∃ v, 0 < mvfderiv (𝓡 3) P.height (Canon.toSphereThree y) v := by
      obtain ⟨v, hv⟩ : ∃ v, mvfderiv (𝓡 3) P.height (Canon.toSphereThree y) v ≠ 0 := by
        by_contra! h
        exact P.isCompactSide.regular _ hH (ContinuousLinearMap.ext fun v => h v)
      rcases lt_or_gt_of_ne hv with h | h
      · exact ⟨-v, by rw [map_neg]; exact neg_pos.2 h⟩
      · exact ⟨v, h⟩
    obtain ⟨X, rfl⟩ := exists_pushForward_eq y v
    obtain ⟨w, rfl⟩ := exists_pushForward_eq y w
    set W : Space → Space := fun z =>
      mvfderiv (𝓡 3) u (Canon.toSphereThree z) (pushForward z X) • w -
        mvfderiv (𝓡 3) u (Canon.toSphereThree z) (pushForward z w) • X
    have hWc : Continuous W := ((hpush hu continuous_const).smul continuous_const).sub
      ((hpush hu continuous_const).smul continuous_const)
    have hd := deriv_eq_height hu hx hH (hbelow _ hx hH)
    have hW : W y = mvfderiv (𝓡 3) P.height (Canon.toSphereThree y) (pushForward y X) • w := by
      simp only [W, hd, hw₁, zero_smul, sub_zero]
    have hC : ∀ v, mvfderiv (𝓡 3) C (Canon.toSphereThree y) v =
        G (Canon.toSphereThree y) * mvfderiv (𝓡 3) P.sign (Canon.toSphereThree y) v -
          (φ (Canon.toSphereThree y)).im *
            mvfderiv (𝓡 3) P.height (Canon.toSphereThree y) v := fun v => by
      rw [(cut_deriv hφ 0 _ v).2, hH, hT]
      ring
    have hC0 : C (Canon.toSphereThree y) = 0 := by simp [C, Piece.cutSign, hH, hT]
    have hCW : mvfderiv (𝓡 3) C (Canon.toSphereThree y) (pushForward y (W y)) =
        mvfderiv (𝓡 3) P.height (Canon.toSphereThree y) (pushForward y X) *
          (G (Canon.toSphereThree y) *
            mvfderiv (𝓡 3) P.sign (Canon.toSphereThree y) (pushForward y w)) := by
      rw [hW, map_smul, map_smul, smul_eq_mul, hC, hw₁, mul_zero, sub_zero]
    have h1 : 0 < G (Canon.toSphereThree y) *
        mvfderiv (𝓡 3) C (Canon.toSphereThree y) (pushForward y (W y)) -
        C (Canon.toSphereThree y) *
          mvfderiv (𝓡 3) G (Canon.toSphereThree y) (pushForward y (W y)) := by
      rw [hC0, zero_mul, sub_zero, hCW]
      exact mul_pos hGx (mul_pos hv (mul_pos hGx hw₂))
    have h2 : 0 < mvfderiv (𝓡 3) S (Canon.toSphereThree y) (pushForward y (W y)) := by
      rw [hW, map_smul, map_smul, smul_eq_mul]
      exact mul_pos hv hw₃
    have h3 : 0 < mvfderiv (𝓡 3) u (Canon.toSphereThree y) (pushForward y X) := by rwa [hd]
    have h4 : 0 < mvfderiv (𝓡 3) (P.cutHeight φ 0) (Canon.toSphereThree y) (pushForward y X) *
        mvfderiv (𝓡 3) C (Canon.toSphereThree y) (pushForward y (W y)) -
        mvfderiv (𝓡 3) (P.cutHeight φ 0) (Canon.toSphereThree y) (pushForward y (W y)) *
          mvfderiv (𝓡 3) C (Canon.toSphereThree y) (pushForward y X) := by
      rw [hCW, hW, map_smul, map_smul, smul_eq_mul, (cut_deriv hφ 0 _ _).1,
        (cut_deriv hφ 0 _ (pushForward y w)).1, hH, hw₁]
      simp only [zero_mul, add_zero, mul_zero, sub_zero]
      exact mul_pos (mul_pos hGx hv) (mul_pos hv (mul_pos hGx hw₂))
    have hg := hGs.continuous.comp Canon.contMDiff_toSphereThree.continuous
    have hc := hCs.continuous.comp Canon.contMDiff_toSphereThree.continuous
    rw [mem_interior_iff_mem_nhds, ← Canon.isOpenEmbedding_toSphereThree.map_nhds_eq,
      Filter.mem_map]
    filter_upwards [((hg.mul (hpush hCs hWc)).sub
        (hc.mul (hpush hGs hWc))).continuousAt.eventually_mem (Ioi_mem_nhds h1),
      (hpush hS hWc).continuousAt.eventually_mem (Ioi_mem_nhds h2),
      (hpush hu continuous_const).continuousAt.eventually_mem (Ioi_mem_nhds h3),
      (((hpush (hCH 0) continuous_const).mul (hpush hCs hWc)).sub
        ((hpush (hCH 0) hWc).mul (hpush hCs continuous_const))).continuousAt.eventually_mem
          (Ioi_mem_nhds h4)] with z hz₁ hz₂ hz₃ hz₄
    refine ⟨_, ?_, hz₁, hz₂, _, hz₃.le, hz₄⟩
    simp only [W, map_sub, map_smul, smul_eq_mul]
    ring
  -- away from these the height or the sign is bounded below
  have hcompact : ∀ (O : Set SphereThree) (f : SphereThree → ℝ), IsOpen O → Continuous f →
      (∀ x, 0 ≤ u x → x ∉ O → 0 < f x) → ∃ m > 0, ∀ x, 0 ≤ u x → f x < m → x ∈ O := by
    intro O f hO hf hpos'
    obtain ⟨m, hm, hle⟩ := (((isClosed_le continuous_const hu.continuous).inter
      hO.isClosed_compl).isCompact).exists_forall_le' hf.continuousOn
        (a := (0 : ℝ)) fun x hx => hpos' x hx.1 hx.2
    exact ⟨m, hm, fun x hx hlt => by_contra fun h => (hle x ⟨hx, h⟩).not_gt hlt⟩
  obtain ⟨mA, hmA, hmA'⟩ := hcompact (interior A) P.height isOpen_interior P.continuous_height
    fun x hx hxA => by
      refine (hnonneg x hx).1.lt_of_ne fun h => hxA (hA x ?_ h.symm)
      exact hx.eq_or_lt.elim Eq.symm fun h' => absurd h.symm (hpos x h').ne'
  obtain ⟨mB, hmB, hmB'⟩ := hcompact (interior B) (fun x => P.height x + |P.sign x|)
    isOpen_interior (P.continuous_height.add P.contMDiff_sign.continuous.abs) fun x hx hxB => by
      refine (add_nonneg (hnonneg x hx).1 (abs_nonneg _)).lt_of_ne fun h => hxB ?_
      obtain ⟨hH, hT⟩ := (add_eq_zero_iff_of_nonneg (hnonneg x hx).1 (abs_nonneg _)).1 h.symm
      exact hB x (hx.eq_or_lt.elim Eq.symm fun h' => absurd hH (hpos x h').ne') hH
        (abs_eq_zero.1 hT)
  have hy : ∀ x, 0 < P.height x → |(φ x).im| ≤ 1 := fun x hx =>
    (Complex.abs_im_le_norm _).trans (hφ.norm_eq_one x hx.le).le
  refine ⟨min (g₀ * mA) (g₀ * g₀ * mB / (g₀ + 1)) / 2, by positivity, fun δ hδ => ?_⟩
  have hmin := min_le_left (g₀ * mA) (g₀ * g₀ * mB / (g₀ + 1))
  have hmin' := min_le_right (g₀ * mA) (g₀ * g₀ * mB / (g₀ + 1))
  -- inside the new height and below the cut the height is tiny
  have htiny : ∀ x, 0 < u x → P.cutHeight φ δ x ≤ 0 → g₀ * P.height x ≤ δ := fun x hx h => by
    have hH := hnonneg x hx.le
    rw [Piece.cutHeight, sub_nonpos] at h
    exact (mul_le_mul_of_nonneg_right hH.2.le hH.1).trans h
  refine ⟨fun x hH hG hm => ?_, fun x hs hx => ?_, fun x hx hle => ?_⟩
  · rcases le_or_gt (u x) 0 with hle | hgt
    · obtain ⟨Z, hZu, hZH, -, hZG, -⟩ := hzone x hle hH hG
      exact ⟨Z, hZu, cutHeight_deriv_pos hφ δ hH hZH hZG⟩
    · have h := htiny x hgt (by by_contra! h; exact hm.not_gt (mul_pos hgt h))
      obtain ⟨v, hv, hv'⟩ : x ∈ A := interior_subset (hmA' x hgt.le (by
        by_contra! h'
        linarith [mul_le_mul_of_nonneg_left h' hg₀.le, mul_pos hg₀ hmA]))
      exact ⟨v, hv, by rwa [hwidth]⟩
  · have hframeB : x ∈ B → HasFrame P φ δ u (fun _ => ⊤) x := by
      rintro ⟨W, hW, hWC, -, v, hv, hdet⟩
      refine .inr ⟨W, trivial, hW, hWC, fun _ _ => ⟨v, hv, ?_⟩⟩
      rwa [hwidth, hwidth δ x W]
    rcases le_or_gt (P.height x) 0 with hH | hH
    · have hux : u x = 0 := hx.elim id fun h => absurd h.1 hH.not_gt
      have hH0 : P.height x = 0 := le_antisymm hH (hnonneg x hux.ge).1
      refine hframeB (interior_subset (hB x hux hH0 ?_))
      simpa [Piece.cutSign, hH0, (hg₀.trans (hnonneg x hux.ge).2).ne', C, G] using hs
    rcases le_or_gt (u x) 0 with hle | hgt
    · have hG : 0 < G x := hx.elim (fun h => hg₀.trans (hnonneg x h.ge).2) fun h => h.2.1
      obtain ⟨Z, hZu, hZH, hZT, hZG, hframe⟩ := hzone x hle hH hG
      obtain ⟨W, hW, hWC, hslope⟩ := hframe hs
      refine .inr ⟨W, trivial, hW, ?_, fun _ _ =>
        ⟨Z, hZu, cut_det_pos hφ δ hH hs hZH hZT hZG hslope⟩⟩
      rw [show P.cutSign φ x = 0 from hs, zero_mul, sub_zero]
      exact mul_pos hG hWC
    · have hm := (hx.resolve_left hgt.ne').2.2
      have h := htiny x hgt (by by_contra! h; exact hm.not_gt (mul_pos hgt h))
      have hgx := (hnonneg x hgt.le).2
      have hT : g₀ * |P.sign x| ≤ P.height x := by
        have h0 : G x * P.sign x = P.height x * (φ x).im := sub_eq_zero.1 hs
        calc g₀ * |P.sign x| ≤ G x * |P.sign x| :=
              mul_le_mul_of_nonneg_right hgx.le (abs_nonneg _)
          _ = |G x * P.sign x| := by rw [abs_mul, abs_of_pos (hg₀.trans hgx)]
          _ ≤ P.height x := by
            rw [h0, abs_mul, abs_of_pos hH]
            exact mul_le_of_le_one_right hH.le (hy x hH)
      refine hframeB (interior_subset (hmB' x hgt.le ?_))
      by_contra! h'
      have h1 : g₀ * g₀ * mB ≤ δ * (g₀ + 1) := by
        linarith [mul_le_mul_of_nonneg_left h' (mul_self_nonneg g₀),
          mul_le_mul_of_nonneg_left hT hg₀.le, mul_le_mul_of_nonneg_left h hg₀.le]
      have h2 := (div_le_iff₀ (by linarith : (0 : ℝ) < g₀ + 1)).2 h1
      linarith [div_pos (mul_pos (mul_pos hg₀ hg₀) hmB) (by linarith : (0 : ℝ) < g₀ + 1)]
  · rcases le_or_gt (P.height x) 0 with hH | hH
    · have hH0 : P.height x = 0 := le_antisymm hH (hnonneg x hx.ge).1
      have hT : P.sign x = 0 := by
        rw [hSedge x hx hH0] at hle
        simp only [C, Piece.cutSign, hH0, zero_mul, sub_zero] at hle
        by_contra hT
        have hG : 0 < G x := hg₀.trans (hnonneg x hx.ge).2
        rw [mul_left_comm] at hle
        exact hle.not_gt (mul_pos hG (mul_self_pos.2 hT))
      obtain ⟨W, hW, hWC, hWS, -⟩ := interior_subset (hB x hx hH0 hT)
      exact ⟨W, hW, hWS, hWC⟩
    · exact hsame x hx hH hle

end FloerLinks.Lattice

end
