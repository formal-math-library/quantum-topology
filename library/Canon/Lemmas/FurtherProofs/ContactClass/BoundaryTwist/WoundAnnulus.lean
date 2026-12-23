/-
Annuli that end on the tube of a knot, read in space.
-/
import Canon.Lemmas.Knot.TubeOpenEmbedding
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.LinkingSign
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.SpaceChart

/-!
# Annuli that end on the tube of a knot

A closed curve that an annulus joins to a curve on the tube of a knot winds along the core as often
as that curve does.

## Main result

* `FurtherProofs.ContactClass.exists_isWound`
-/

open Set Filter Function Topology Knot FloerAnalysis
open scoped Manifold Real unitInterval ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {N : BasedThreeManifold} {K : Knot.Link (𝓡 3) N.carrier 1} (T : Knot.Tube K)
  {p : N.carrier} {φ : N.carrier → EuclideanSpace ℝ (Fin 3)} {f : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- The point of the tube at a point of the circle and one of the disc, read in space. -/
def spaceTube (φ : N.carrier → EuclideanSpace ℝ (Fin 3)) (x : Circle × ℂ) :
    EuclideanSpace ℝ (Fin 3) :=
  φ (T 0 (Complex.arg (x.1 : ℂ), x.2))

/-- The tube in space at an angle. -/
theorem spaceTube_exp (t : ℝ) (w : ℂ) : spaceTube T φ (Circle.exp t, w) = φ (T 0 (t, w)) :=
  congrArg φ (T.apply_arg_exp 0 t w)

variable {T}

/-- The tube in space is continuous on the part that misses the pole. -/
theorem continuous_spaceTube (hφ : IsSpaceChart N p φ) (hT : ∀ t w, ‖w‖ ≤ 1 → T 0 (t, w) ≠ p)
    {Y : Type*} [TopologicalSpace Y] {u : Y → Circle × ℂ} (hu : Continuous u)
    (h : ∀ y, ‖(u y).2‖ ≤ 1) : Continuous fun y => spaceTube T φ (u y) :=
  continuous_iff_continuousAt.2 fun y =>
    (hφ.isLocalDiffeomorphAt _ (hT _ _ (h y))).contMDiffAt.continuousAt.comp
      (f := fun y => T 0 (Complex.arg ((u y).1 : ℂ), (u y).2))
      (T.isOpenEmbedding_apply_arg.continuous.comp hu).continuousAt

/-- **Annuli that end on the tube.**  The first end of the annulus winds along the core as often as
the second one. -/
theorem exists_isWound (hφ : IsSpaceChart N p φ) (hT : ∀ t w, ‖w‖ ≤ 1 → T 0 (t, w) ≠ p)
    (hf : ∀ t w, ‖w‖ ≤ 1 → 0 ≤ f (φ (T 0 (t, w)))) {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (A : C(Circle × I, N.carrier)) (hAp : ∀ x, A x ≠ p) (hAK : ∀ x, A x ∉ range (K 0))
    (hAf : ∀ x, 0 ≤ f (φ (A x))) (h0 : ∀ s, φ (A (Circle.exp s, 0)) = c s) {m q : ℤ}
    (h1 : ∀ s : ℝ, A (Circle.exp s, 1) = T 0 (m * s, Circle.exp (q * s))) :
    ∃ ℓ : C(Circle, EuclideanSpace ℝ (Fin 3)),
      (∀ z, ℓ z = spaceTube T φ (z ^ m, (z ^ q : Circle))) ∧
        IsWound f (fun t => φ (K 0 t)) c ℓ m := by
  have hexp : ∀ (n : ℤ) (t : ℝ), Circle.exp t ^ n = Circle.exp (n * t) := fun n t => by
    rw [← zsmul_eq_mul, Circle.exp_zsmul]
  have hz : ∀ z : Circle, ‖((z ^ q : Circle) : ℂ)‖ ≤ 1 := fun z => (Circle.norm_coe _).le
  have hc : Continuous fun z : Circle => ((z ^ q : Circle) : ℂ) :=
    continuous_subtype_val.comp (continuous_zpow q)
  refine ⟨⟨fun z => spaceTube T φ (z ^ m, (z ^ q : Circle)),
    continuous_spaceTube hφ hT ((continuous_zpow m).prodMk hc) hz⟩, fun z => rfl, ⟨?_, ?_⟩⟩
  · refine ⟨⟨fun x => φ (A (x.2, x.1)), continuous_iff_continuousAt.2 fun x =>
      (hφ.isLocalDiffeomorphAt _ (hAp _)).contMDiffAt.continuousAt.comp
        (f := fun x : I × Circle => A (x.2, x.1)) (by fun_prop)⟩, fun s => h0 s, fun z => ?_,
        fun x => ⟨hAf _, ?_⟩⟩
    · obtain ⟨s, rfl⟩ := exists_exp_eq z
      show φ (A (Circle.exp s, 1)) = spaceTube T φ _
      rw [h1, hexp, hexp, spaceTube_exp]
    · rintro ⟨t, ht⟩
      have h2 : K 0 t ≠ p := T.core 0 t ▸ hT t 0 (by simp)
      exact hAK _ ⟨t, hφ.injOn h2 (hAp _) ht⟩
  · have hr : ∀ x : I × Circle, ‖((1 - x.1 : ℝ) : ℂ) * (x.2 ^ q : Circle)‖ ≤ 1 := fun x => by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg
        (sub_nonneg.2 x.1.2.2)]
      exact sub_le_self _ x.1.2.1
    have hcr : Continuous fun x : I × Circle => ((1 - x.1 : ℝ) : ℂ) * (x.2 ^ q : Circle) :=
      (Complex.continuous_ofReal.comp (by fun_prop)).mul (hc.comp continuous_snd)
    refine ⟨⟨fun x => spaceTube T φ (x.2 ^ m, ((1 - x.1 : ℝ) : ℂ) * (x.2 ^ q : Circle)),
      continuous_spaceTube hφ hT (((continuous_zpow m).comp continuous_snd).prodMk hcr) hr⟩,
      fun z => ?_, fun s => ?_, fun x => hf _ _ (hr x)⟩
    · show spaceTube T φ (z ^ m, ((1 - (0 : ℝ) : ℝ) : ℂ) * (z ^ q : Circle)) = _
      rw [sub_zero, Complex.ofReal_one, one_mul]
      rfl
    · show spaceTube T φ
        (Circle.exp s ^ m, ((1 - (1 : ℝ) : ℝ) : ℂ) * (Circle.exp s ^ q : Circle)) = _
      rw [sub_self, Complex.ofReal_zero, zero_mul, hexp, spaceTube_exp, T.core]

end FurtherProofs.ContactClass

end
