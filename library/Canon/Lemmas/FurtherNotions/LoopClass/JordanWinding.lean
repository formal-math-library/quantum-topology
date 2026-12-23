/-
A simple closed curve of the plane runs at most once around the origin.
-/
import Canon.Lemmas.Jordan.PeriodicLines
import Canon.Lemmas.FurtherNotions.LoopClass.Winding

/-!
# Simple closed curves and the origin

A simple closed curve of the plane without the origin runs once around the origin, in one of the
two directions, if the origin is inside, and otherwise it does not run around the origin.

* `FurtherNotions.LoopClass.isJordanCurve_range`
* `FurtherNotions.LoopClass.HasWinding.of_injective`
-/

open Set Topology Complex Jordan ContinuousLog
open scoped Real

namespace FurtherNotions.LoopClass

variable {c : ℝ → ℂ} {T : ℝ} {w : ℤ}

/-- The image of a closed curve without double points is a Jordan curve. -/
theorem isJordanCurve_range (hT : 0 < T) (hc : Continuous c) (hp : Function.Periodic c T)
    (hi : ∀ s t, c s = c t → Congruent T s t) : IsJordanCurve (range c) := by
  have : Fact (0 < T) := ⟨hT⟩
  have hfc : Continuous hp.lift := continuous_quot_lift _ hc
  have hfi : Function.Injective hp.lift := fun x y hxy => by
    induction x using QuotientAddGroup.induction_on with
    | _ s =>
    induction y using QuotientAddGroup.induction_on with
    | _ t =>
    obtain ⟨n, hn⟩ := hi s t hxy
    refine QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨n, ?_⟩)
    rw [hn, zsmul_eq_mul, add_sub_cancel_left]
  refine ⟨hp.lift ∘ (AddCircle.homeomorphCircle hT.ne').symm, hfc.comp (Homeomorph.continuous _),
    hfi.comp (Homeomorph.injective _), ?_⟩
  rw [range_comp, (Homeomorph.surjective _).range_eq, image_univ]
  refine Subset.antisymm ?_ fun z ⟨t, ht⟩ => ⟨t, ht⟩
  rintro _ ⟨x, rfl⟩
  induction x using QuotientAddGroup.induction_on with
  | _ t => exact ⟨t, rfl⟩

/-- A simple closed curve that does not run around the origin does not have the origin inside. -/
theorem notMem_inside_of_hasWinding_zero (hT : 0 < T) (hi : ∀ s t, c s = c t → Congruent T s t)
    (hw : HasWinding c T 0) : (0 : ℂ) ∉ inside (range c) := by
  obtain ⟨F, hF, hFc, hFT⟩ := hw
  have hc : Continuous c := (funext hFc : (fun u => exp (F u)) = c) ▸ hF.cexp
  have hp : Function.Periodic F T := fun u => by simpa using hFT u
  have hpc : Function.Periodic c T := fun u => by rw [← hFc, hp, hFc]
  intro h0
  have hJ := isJordanCurve_range hT hc hpc hi
  -- the logarithm of the curve is a function of its points
  have hlog : HasLogOn (fun z : ℂ => (z - 0) ^ (1 : ℤ) * 1) (range c) := by
    have hφ : ∀ u, F (Function.invFun c (c u)) = F u := fun u => by
      obtain ⟨n, hn⟩ := hi _ u (Function.invFun_eq ⟨u, rfl⟩ : c (Function.invFun c (c u)) = c u)
      rw [hn]
      exact hp.int_mul n u
    refine ⟨fun z => F (Function.invFun c z), ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      set g : Icc 0 T → range c := fun u => ⟨c u, mem_range_self _⟩
      have hg : Continuous g := (hc.comp continuous_subtype_val).subtype_mk _
      have hs : Function.Surjective g := by
        rintro ⟨_, u, rfl⟩
        obtain ⟨v, hv, n, hn⟩ := Congruent.exists_mem_Ico hT 0 u
        refine ⟨⟨v, hv.1, by linarith [hv.2]⟩, Subtype.ext ?_⟩
        change c v = c u
        rw [hn]
        exact hpc.int_mul n u
      refine (hg.isClosedMap.isQuotientMap hg hs).continuous_iff.2 ?_
      exact (hF.comp continuous_subtype_val).congr fun u => (hφ u).symm
    · rintro _ ⟨u, rfl⟩
      dsimp only
      rw [hφ, hFc, sub_zero, zpow_one, mul_one]
  have h1 := eq_zero_of_hasLogOn_zpow_mul hJ.isCompact h0.1 h0.2 (h := fun _ => 1)
    continuousOn_const (fun _ _ => one_ne_zero) hlog
  norm_num at h1

/-- **A simple closed curve runs at most once around the origin:** once, in one of the two
directions, if the origin is inside, and not at all otherwise. -/
theorem HasWinding.of_injective (hT : 0 < T) (hi : ∀ s t, c s = c t → Congruent T s t)
    (hw : HasWinding c T w) :
    ((0 : ℂ) ∈ inside (range c) ∧ (w = 1 ∨ w = -1)) ∨ ((0 : ℂ) ∉ inside (range c) ∧ w = 0) := by
  rcases eq_or_ne w 0 with rfl | hw0
  · exact Or.inr ⟨notMem_inside_of_hasWinding_zero hT hi hw, rfl⟩
  obtain ⟨F, hF, hFc, hFT⟩ := hw
  left
  have hF' : Continuous fun t => F (T * t) := hF.comp (continuous_const.mul continuous_id)
  have hper : ∀ t : ℝ, F (T * (t + 1)) = F (T * t) + w * (2 * π * I) := fun t => by
    rw [mul_add, mul_one, hFT]
  have hinj : ∀ s t : ℝ, exp (F (T * s)) = exp (F (T * t)) → ∃ n : ℤ, t = s + n := fun s t h => by
    rw [hFc, hFc] at h
    obtain ⟨n, hn⟩ := hi _ _ h
    refine ⟨-n, ?_⟩
    push_cast
    have h1 : T * s = T * (t + n) := by rw [hn]; ring
    linarith [mul_left_cancel₀ hT.ne' h1]
  constructor
  · obtain ⟨F', hF'c, hr, hper', hinj'⟩ := exists_reparam_period hF' hw0 hper hinj
    have h1 := (isJordanCurve_exp_line hF'c hper' hinj').2.1
    have h2 : (range fun t => exp (F' t)) = range c := by
      have h3 : (range fun t => exp (F' t)) = exp '' range F' := (range_comp exp F')
      have h4 : (range fun t : ℝ => F (T * t)) = range F :=
        (Function.Surjective.range_comp (fun u => ⟨u / T, mul_div_cancel₀ u hT.ne'⟩) F)
      rw [h3, hr, h4, ← range_comp]
      exact congrArg range (funext hFc)
    rwa [h2] at h1
  · rcases le_total 0 w with h0 | h0
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      left
      exact_mod_cast period_eq_one hF' (N := n) (Nat.pos_of_ne_zero fun h => hw0 (by simp [h]))
        (fun t => by simpa using hper t) hinj
    · obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat h0
      right
      have h1 := period_eq_one (hF'.comp continuous_neg) (N := n)
        (Nat.pos_of_ne_zero fun h => hw0 (by simp [h])) (fun t => by
          have h2 := hper (-(t + 1))
          rw [show -(t + 1) + 1 = -t by ring] at h2
          simp only [Function.comp_apply]
          rw [h2]
          push_cast
          ring) (fun s t h => by
          obtain ⟨m, hm⟩ := hinj _ _ h
          exact ⟨-m, by push_cast; linarith⟩)
      simp [h1]

end FurtherNotions.LoopClass
