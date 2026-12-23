/-
A box about the rim of a sheet.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FamilyLevel

/-!
# The box about the rim of a sheet

Near the rim of a sheet a piece is the product of the rim with a square: a point is given by a point
of the rim, the imaginary part of the map and the height.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_rimBox`
-/

noncomputable section

open Set Metric Function Filter Topology
open Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- Near the rim of a sheet a piece is the product of the rim with a square, whose sides are the
imaginary part and the height. -/
theorem exists_rimBox (hφ : P.IsSheet φ) :
    ∃ s₀ > (0 : ℝ), ∀ s ∈ Ioc 0 s₀,
      ∃ e : {x | 0 < (φ x).re ∧ |(φ x).im| < s ∧ P.height x ∈ Ico 0 s} ≃ₜ
          P.rim φ × {q : ℝ × ℝ | |q.1| < s ∧ q.2 ∈ Ico 0 s},
        (∀ x, ((e x).2 : ℝ × ℝ) = ((φ x).im, P.height x)) ∧
        ∀ x, x.1 ∈ P.rim φ → (e x).1.1 = x := by
  have hφc := hφ.contMDiff.continuous
  have hre : Continuous fun x => (φ x).re := Complex.continuous_re.comp hφc
  have him : Continuous fun x => (φ x).im := Complex.continuous_im.comp hφc
  have hh := P.isCompactSide.contMDiff
  let G : N → ℝ × ℝ := fun x => (P.height x, (φ x).im)
  have hrim : P.rim φ = {x | x ∈ {x | 0 < (φ x).re} ∧ (0 : ℝ) ≤ 1 ∧ G x = 0} := by
    ext x
    refine ⟨fun h => ⟨by simp [h.2], zero_le_one, Prod.ext h.1 (by simp [G, h.2])⟩, fun h => ?_⟩
    have h0 : P.height x = 0 := congrArg Prod.fst h.2.2
    exact ⟨h0, hφ.eq_one_of_im_eq_zero h0.ge (congrArg Prod.snd h.2.2) (le_of_lt h.1)⟩
  obtain ⟨O, hO, hCO, hOW, r₀, hr₀, hbox⟩ := exists_productBox (f := fun _ : N => (1 : ℝ))
    (isOpen_lt continuous_const hre) (hh.prodMk_space hφ.contMDiff_im).contMDiffOn
    contMDiffOn_const hrim (P.isCompact_edge.inter_right (isClosed_singleton.preimage hφc))
    (fun x hx => hφ.transverse x hx.1 hx.2) fun x _ h => absurd h one_ne_zero
  -- the points of the piece with small imaginary part and height are in the box
  obtain ⟨s₁, hs₁, hsO⟩ : ∃ s₁ > (0 : ℝ), ∀ x, 0 < (φ x).re → |(φ x).im| < s₁ →
      P.height x ∈ Ico 0 s₁ → x ∈ O := by
    have hK : IsCompact ((P.side ∩ {x | 0 ≤ (φ x).re}) \ O) :=
      (P.isCompact_side.inter_right (isClosed_le continuous_const hre)).diff hO
    obtain ⟨s₁, hs₁, h⟩ := hK.exists_forall_le' (f := fun x => max |(φ x).im| (P.height x))
      (him.abs.max hh.continuous).continuousOn (a := 0) fun x hx => by
        by_contra h0
        obtain ⟨h1, h2⟩ := max_le_iff.1 (not_lt.1 h0)
        exact hx.2 (hCO ⟨le_antisymm h2 hx.1.1,
          hφ.eq_one_of_im_eq_zero hx.1.1 (abs_nonpos_iff.1 h1) hx.1.2⟩)
    refine ⟨s₁, hs₁, fun x h1 h2 h3 => by_contra fun hx => ?_⟩
    exact (h x ⟨⟨h3.1, h1.le⟩, hx⟩).not_gt (max_lt h2 h3.2)
  refine ⟨min r₀ s₁, lt_min hr₀ hs₁, fun s hs => ?_⟩
  obtain ⟨e, he, -, heC⟩ := hbox s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  have hball : ∀ a b : ℝ, (a, b) ∈ ball (0 : ℝ × ℝ) s ↔ |a| < s ∧ |b| < s := fun a b => by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  have hto : ∀ x ∈ {x | 0 < (φ x).re ∧ |(φ x).im| < s ∧ P.height x ∈ Ico 0 s},
      x ∈ O ∧ (0 : ℝ) ≤ 1 ∧ (P.height x, (φ x).im) ∈ ball (0 : ℝ × ℝ) s := fun x hx =>
    ⟨hsO x hx.1 (hx.2.1.trans_le (hs.2.trans (min_le_right _ _)))
      ⟨hx.2.2.1, hx.2.2.2.trans_le (hs.2.trans (min_le_right _ _))⟩, zero_le_one,
      (hball _ _).2 ⟨by rw [abs_of_nonneg hx.2.2.1]; exact hx.2.2.2, hx.2.1⟩⟩
  have hfrom : ∀ q ∈ {q : ℝ × ℝ | |q.1| < s ∧ q.2 ∈ Ico 0 s}, q.swap ∈ ball (0 : ℝ × ℝ) s :=
    fun q hq => (hball _ _).2 ⟨by rw [abs_of_nonneg hq.2.1]; exact hq.2.2, hq.1⟩
  have hval : ∀ p q (hq : Prod.swap q ∈ ball (0 : ℝ × ℝ) s),
      (φ (e.symm (p, ⟨_, hq⟩))).im = q.1 ∧ P.height (e.symm (p, ⟨_, hq⟩)) = q.2 := fun p q hq => by
    have h := he (e.symm (p, ⟨_, hq⟩))
    rw [e.apply_symm_apply] at h
    exact ⟨(congrArg Prod.snd h).symm, (congrArg Prod.fst h).symm⟩
  have hinv : ∀ x : {x | 0 < (φ x).re ∧ |(φ x).im| < s ∧ P.height x ∈ Ico 0 s},
      (e.symm ((e ⟨x, hto x x.2⟩).1, ⟨_, hfrom ((φ x).im, P.height x) x.2.2⟩)).1 = x := fun x => by
    have h : ((e ⟨x, hto x x.2⟩).1, ⟨_, hfrom ((φ x).im, P.height x) x.2.2⟩) = e ⟨x, hto x x.2⟩ :=
      Prod.ext rfl (Subtype.ext (he ⟨x, hto x x.2⟩).symm)
    rw [h, e.symm_apply_apply]
  refine ⟨{
    toFun := fun x => ((e ⟨x, hto x x.2⟩).1, ⟨((φ x).im, P.height x), x.2.2⟩)
    invFun := fun w => ⟨e.symm (w.1, ⟨_, hfrom _ w.2.2⟩), hOW (e.symm _).2.1, ?_⟩
    left_inv := fun x => Subtype.ext (hinv x)
    right_inv := fun w => Prod.ext
      (show (e (e.symm (w.1, ⟨_, hfrom _ w.2.2⟩))).1 = w.1 by rw [e.apply_symm_apply])
      (Subtype.ext (Prod.ext (hval _ _ (hfrom _ w.2.2)).1 (hval _ _ (hfrom _ w.2.2)).2))
    continuous_toFun := (continuous_fst.comp (e.continuous.comp
      (continuous_subtype_val.subtype_mk fun x => hto x x.2))).prodMk
        (((him.comp continuous_subtype_val).prodMk
          (hh.continuous.comp continuous_subtype_val)).subtype_mk _)
    continuous_invFun := (continuous_subtype_val.comp (e.symm.continuous.comp
      (continuous_fst.prodMk ((continuous_swap.comp
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _)))).subtype_mk _ },
    fun x => rfl, fun x hx => heC _ hx⟩
  rw [(hval _ _ (hfrom _ w.2.2)).1, (hval _ _ (hfrom _ w.2.2)).2]
  exact w.2.2

end FurtherTheorems.ZeroSurgery
