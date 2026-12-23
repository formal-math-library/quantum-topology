import Canon.Lemmas.Knot.Concordance.AnnulusBordism
import Canon.Published3.Knot.ConcordanceSlabs

/-!
# The critical points in the slabs of a cobordism

When levels cut a cobordism into elementary cobordisms, every critical point lies in a slab, and
distinct critical points lie at distinct heights.  The cuts of an annulus can be described by the
function on the plane that covers it.

## Main results

* `Published3.IsElementaryCut.injOn`: the critical values are distinct.
* `Knot.IsAnnulusHeight.isElementaryCut_iff`: the cuts of an annulus.
-/

open Set
open scoped Manifold ContDiff

namespace Published3.IsElementaryCut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [CompactSpace W] [T2Space W]
  [IsManifold I ∞ W] {f : W → ℝ} {n : ℕ} {t : Fin (n + 1) → ℝ}

/-- Every critical point lies in a slab. -/
theorem exists_mem_Ioo (h : IsElementaryCut I f t) {x : W} (hx : Manifold.IsCriticalPoint I f x) :
    ∃ i : Fin n, f x ∈ Ioo (t i.castSucc) (t i.succ) := by
  by_contra! hc
  have key : ∀ j, t j < f x := fun j => by
    induction j using Fin.induction with
    | zero => exact lt_of_le_of_ne (h.mem_Icc x).1 (h.ne x hx 0).symm
    | succ i ih => exact lt_of_le_of_ne (not_lt.1 fun hi => hc i ⟨ih, hi⟩) (h.ne x hx _).symm
  exact (h.mem_Icc x).2.not_gt (key _)

/-- Distinct critical points lie at distinct heights. -/
theorem injOn (h : IsElementaryCut I f t) : InjOn f {x | Manifold.IsCriticalPoint I f x} :=
  fun x hx y hy e => by
    obtain ⟨i, hi⟩ := h.exists_mem_Ioo hx
    exact h.subsingleton i ⟨hx, hi⟩ ⟨hy, e ▸ hi⟩

end Published3.IsElementaryCut

namespace Knot.IsAnnulusHeight

open BordismB Manifold

variable {g : ℝ × ℝ → ℝ}

/-- A critical point of the induced function on the annulus is non-degenerate exactly when the
second derivative on the plane is. -/
theorem isNondegenerateCriticalPoint_annulusFun_annulusPoint_iff (hg : IsAnnulusHeight g)
    {p : ℝ × ℝ} (hp : fderiv ℝ g p = 0) :
    IsNondegenerateCriticalPointB (𝓡∂ 2) (annulusFun g) (annulusPoint p) ↔
      Function.Injective (fderiv ℝ (fderiv ℝ g) p) := by
  have hp2 := hg.snd_mem_Ioo_of_fderiv_eq_zero hp
  rw [injective_iff_map_eq_zero]
  refine ⟨fun h v hv => ?_, fun h =>
    hg.isNondegenerateCriticalPoint_annulusFun_annulusPoint hp2 hp fun v hv => ?_⟩
  · have hslit := annulusAngle_annulusPoint_mul_inv_mem_slitPlane p
    have hlift := annulusLift_fst_annulusPoint (Ioo_subset_Icc_self hp2)
    have hb := bijective_mfderiv_annulusLift p.1 hslit
      ((isInteriorPoint_iff_cylinderHeight_mem_Ioo _).1 h.1)
    have h1 : annulusFun g = g ∘ annulusLift p.1 := funext fun w => hg.annulusFun_eq _ w
    have hH := chartHessian_of_eventuallyEq_comp (f := annulusFun g) (g := g) h.1
      ((contMDiffAt_annulusLift p.1 hslit).of_le (by norm_cast))
      ((hg.contDiff.of_le (by norm_cast)).contDiffAt) (by rwa [hlift]) (by rw [h1])
    rw [hlift] at hH
    obtain ⟨u, rfl⟩ := hb.2 v
    by_contra hu
    obtain ⟨w, hw⟩ := h.2.2 u fun h0 => hu (by rw [h0]; exact map_zero _)
    exact hw ((hH u w).trans (DFunLike.congr_fun hv _))
  · by_contra! hc
    exact hv (h v (ContinuousLinearMap.ext hc))

/-- The boundary of the annulus consists of the points at the heights `0` and `1`. -/
theorem isBoundaryPoint_iff (hg : IsAnnulusHeight g) (w : (cylinder circle).carrier) :
    (𝓡∂ 2).IsBoundaryPoint w ↔ annulusFun g w = 0 ∨ annulusFun g w = 1 := by
  have h := cylinderHeight_mem_Icc circle w
  rw [hg.annulusFun_eq_zero_iff, hg.annulusFun_eq_one_iff, ← not_iff_not,
    ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
    isInteriorPoint_iff_cylinderHeight_mem_Ioo, not_or]
  exact ⟨fun h => ⟨h.1.ne', h.2.ne⟩, fun hw => ⟨h.1.lt_of_ne' hw.1, h.2.lt_of_ne hw.2⟩⟩

/-- **The elementary cuts of an annulus**, in terms of the function on the plane: the levels run
from `0` to `1`, the critical points are non-degenerate and lie on no level, and two critical points
in the same slab differ by a deck translation. -/
theorem isElementaryCut_iff (hg : IsAnnulusHeight g) {n : ℕ} {t : Fin (n + 1) → ℝ} :
    Published3.IsElementaryCut (𝓡∂ 2) (annulusFun g) t ↔
      StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
        (∀ p, fderiv ℝ g p = 0 →
          Function.Injective (fderiv ℝ (fderiv ℝ g) p) ∧ ∀ i, g p ≠ t i) ∧
        ∀ (i : Fin n) (p q : ℝ × ℝ), fderiv ℝ g p = 0 → g p ∈ Ioo (t i.castSucc) (t i.succ) →
          fderiv ℝ g q = 0 → g q ∈ Ioo (t i.castSucc) (t i.succ) → ∃ k : ℤ, p = q + deck k := by
  have hp2 := fun {p : ℝ × ℝ} (hp : fderiv ℝ g p = 0) => hg.snd_mem_Ioo_of_fderiv_eq_zero hp
  have hcrit := fun {p : ℝ × ℝ} (hp : fderiv ℝ g p = 0) =>
    (hg.isCriticalPoint_annulusFun_annulusPoint_iff (hp2 hp)).2 hp
  have hval := fun {p : ℝ × ℝ} (hp : fderiv ℝ g p = 0) =>
    hg.annulusFun_annulusPoint (Ioo_subset_Icc_self (hp2 hp))
  constructor
  · intro h
    have h0 : annulusFun g (annulusPoint (0, 0)) = 0 :=
      (hg.annulusFun_eq_zero_iff _).2 (cylinderHeight_annulusPoint (by simp))
    have h1 : annulusFun g (annulusPoint (0, 1)) = 1 :=
      (hg.annulusFun_eq_one_iff _).2 (cylinderHeight_annulusPoint (by simp))
    have ht0 := (h.mem_Icc (annulusPoint (0, 0))).1
    have ht1 := (h.mem_Icc (annulusPoint (0, 1))).2
    have hb0 := (h.isBoundaryPoint_iff _).1 ((hg.isBoundaryPoint_iff _).2 (Or.inl h0))
    have hb1 := (h.isBoundaryPoint_iff _).1 ((hg.isBoundaryPoint_iff _).2 (Or.inr h1))
    rw [h0] at ht0 hb0
    rw [h1] at ht1 hb1
    refine ⟨h.strictMono, (hb0.resolve_right fun e => ?_).symm, (hb1.resolve_left fun e => ?_).symm,
      fun p hp => ⟨(hg.isNondegenerateCriticalPoint_annulusFun_annulusPoint_iff hp).1
        (h.nondegenerate _ (hcrit hp)), fun i => hval hp ▸ h.ne _ (hcrit hp) i⟩,
      fun i p q hp hpi hq hqi => exists_eq_add_deck_of_annulusPoint_eq
        (Ioo_subset_Icc_self (hp2 hp)) (Ioo_subset_Icc_self (hp2 hq)) (h.subsingleton i
          ⟨hcrit hp, (hval hp).symm ▸ hpi⟩ ⟨hcrit hq, (hval hq).symm ▸ hqi⟩)⟩
    · linarith
    · linarith
  · rintro ⟨hmono, h0, h1, hreg, hsub⟩
    refine ⟨hg.contMDiff_annulusFun, hmono, ?_, ?_, fun w hw => ?_, fun w hw => ?_, fun i => ?_⟩
    · rw [h0, h1]
      exact hg.annulusFun_mem_Icc
    · rw [h0, h1]
      exact hg.isBoundaryPoint_iff
    · obtain ⟨p, -, rfl, hp⟩ := hg.exists_of_isCriticalPoint hw
      exact (hg.isNondegenerateCriticalPoint_annulusFun_annulusPoint_iff hp).2 (hreg p hp).1
    · obtain ⟨p, -, rfl, hp⟩ := hg.exists_of_isCriticalPoint hw
      rw [hval hp]
      exact (hreg p hp).2
    · rintro w ⟨hw, hwi⟩ w' ⟨hw', hwi'⟩
      obtain ⟨p, -, rfl, hp⟩ := hg.exists_of_isCriticalPoint hw
      obtain ⟨q, -, rfl, hq⟩ := hg.exists_of_isCriticalPoint hw'
      rw [hval hp] at hwi
      rw [hval hq] at hwi'
      obtain ⟨k, rfl⟩ := hsub i p q hp hwi hq hwi'
      exact annulusPoint_add_deck q k

end Knot.IsAnnulusHeight
