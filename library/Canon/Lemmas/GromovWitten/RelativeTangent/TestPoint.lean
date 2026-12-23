/-
Charts of curves with a given test point.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Atlas

/-!
# Charts of curves with a given test point

The discs of a cover may be made small, so every point of a stable curve off a finite set is a test
point of a chart of curves centred at the curve.

## Main results

* `GromovWitten.exists_curveChart_mem_testSet`.
-/

open Set Metric Filter Topology StableMappingClass.Moduli RiemannSurface

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n}

/-- Smaller discs leave more outside. -/
theorem testSet_subset_shrink (F : CoverDiscs C) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (ρ : ℝ) :
    F.testSet ρ ⊆ (F.shrink ht ht1).testSet ρ := by
  rintro x hx s ⟨z, hz, rfl⟩
  refine hx s ⟨t * z, ?_, (F.scaledCoord_symm_apply ht s z).symm⟩
  rw [mem_closedBall_zero_iff] at hz ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  nlinarith [norm_nonneg z]

/-- A point which is no centre lies off the discs when they are made small. -/
theorem exists_mem_testSet_shrink (F : CoverDiscs C) {y : C.carrier} (hy : y ∉ range F.center) :
    ∃ (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1), y ∈ (F.shrink ht ht1).testSet (3 / 2) := by
  obtain ⟨t, ⟨ht, ht1⟩, h⟩ :=
    ((eventually_of_mem (Ioc_mem_nhdsGT one_pos) fun (t : ℝ) (h : t ∈ Ioc 0 1) => h).and
      (eventually_all.2 fun s =>
        eventually_notMem_scaledDisc (s := s) fun h => hy ⟨s, h.symm⟩)).exists
  exact ⟨t, ht, ht1, fun s hs =>
    h s ht (image_mono (closedBall_subset_closedBall (by norm_num)) hs)⟩

end StableMappingClass.Moduli.CoverDiscs

namespace GromovWitten

variable {g n : ℕ}

/-- **A chart of curves with a given test point.**  Every point of a stable curve off a finite set
is a test point of a chart of curves centred at the curve. -/
theorem exists_curveChart_mem_testSet (hg : 2 < 2 * g + n) (C : StableNodalCurve g n) :
    ∃ Z : Set C.carrier, Z.Finite ∧ ∀ y ∉ Z,
      ∃ (c : OrbifoldChart (3 * g + n - 3) (StableNodalCurve.Moduli g n)) (K : CurveChart c)
        (e : Biholomorph C.carrier K.centre.carrier),
        c.toFun 0 = .mk C ∧ IsNodalIso C K.centre e ∧ e.toEquiv y ∈ K.discs.testSet (3 / 2) := by
  classical
  obtain ⟨F, f, P, r, hF, hf0, hmany⟩ := exists_coverDiscs C
    (2 * Module.finrank ℂ (holomorphicOneForms C.carrier) + 1 + 2 * C.nodes)
  have := (hF.exists_isSliceData hf0 hg hmany).1
  obtain ⟨F', r', hF', hsep⟩ := hF.exists_separate
  refine ⟨range F'.center, finite_range _, fun y hy => ?_⟩
  obtain ⟨t, ht, ht1, hyt⟩ := F'.exists_mem_testSet_shrink hy
  have hsub := F'.testSet_subset_shrink ht ht1 (3 / 2)
  obtain ⟨k, h, Λ, U, H, hh, hU⟩ := ((hF'.shrink ht ht1).exists_isSliceData hf0 hg hmany).2
    fun γ hγ δ hδ hne => (hsep γ hγ δ hδ hne).imp fun x hx => ⟨hsub hx.1, hsub hx.2.1, hx.2.2⟩
  obtain ⟨c, h0, -, -, -, K, hK⟩ := exists_curveChart_of_isSliceData H hh hU
    (hF'.shrink ht ht1) hf0 ((hF'.shrink ht ht1).hasExpectedDimension_zero hf0 hmany)
  have key : ∀ A : Σ C : StableNodalCurve g n, CoverDiscs C, A = ⟨C, F'.shrink ht ht1⟩ →
      ∃ e : Biholomorph C.carrier A.1.carrier, IsNodalIso C A.1 e ∧
        e.toEquiv y ∈ A.2.testSet (3 / 2) := by
    rintro _ rfl
    exact ⟨_, isNodalIso_refl C, hyt⟩
  exact ⟨c, K, (key _ hK).imp fun e he => ⟨h0, he⟩⟩

end GromovWitten
