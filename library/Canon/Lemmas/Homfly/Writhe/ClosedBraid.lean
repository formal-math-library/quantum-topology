/-
The closed braid in the annulus and the closed braid in space have the same writhe and link.
-/
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Braid.ClosureDiagram.Components
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Homfly.Annulus.Closure
import Canon.Lemmas.Homfly.Writhe.Points
import Canon.Lemmas.Homfly.Writhe.Projection

/-!
# The writhe and the link of a closed braid in the annulus

The closed braid of a word, squashed into the annulus, is deformed to the closed braid of space by
pulling the radii back linearly.  Hence its writhe is the exponent sum of the word and its link is
a closure of the braid of the word.

## Main results

* `Homfly.AnnulusLoop.isFramed_strandCurves`: strands around the axis with the vertical field
  are framed closed curves.
* `Homfly.AnnulusLoop.writhe_curves_strandPos`: the writhe.
* `Homfly.AnnulusLoop.exists_isClosure_link`: the link.
-/

noncomputable section

namespace Homfly

namespace AnnulusLoop

open Set Function Braid Braid.ClosedBraid
open scoped ContDiff Manifold

variable {n m : ℕ}

/-- Strands around the axis that close up by a permutation, run through over the unit interval
with the vertical field, are framed closed curves. -/
theorem isFramed_strandCurves {π : Equiv.Perm (Fin n)} {P : Fin n → ℝ → ℝ × ℝ}
    (hs : ∀ a, ContDiff ℝ ∞ (P a)) (hper : ∀ a θ, P a (θ + 2 * Real.pi) = P (π a) θ)
    (hinj : ∀ θ, Injective fun a => P a θ) (hpos : ∀ a θ, 0 < (P a θ).1)
    {f : Fin m → Fin n} (hf : ∀ k : Fin n, ∃! c : Fin m, π.SameCycle (f c) k) :
    Writhe.IsFramed
      (fun j t => cyl (P (f j) (turnSpeed π (f j) * t)) (turnSpeed π (f j) * t))
      fun _ _ => vertical := by
  have hlin : ∀ j, ContDiff ℝ ∞ fun t : ℝ => turnSpeed π (f j) * t := fun j =>
    contDiff_const.mul contDiff_id
  have hre : ∀ (j : Fin m) (t : ℝ), turnSpeed π (f j) * t =
      (minimalPeriod π (f j) : ℝ) * (2 * Real.pi * t) := fun j t => by
    unfold turnSpeed; ring
  refine ⟨fun j => contDiff_cyl ((hs _).comp (hlin j)) (hlin j), fun _ => contDiff_const,
    fun j t => ?_, fun _ _ => rfl, fun i j s t e => ?_, fun j t => ?_⟩
  · simp only [hre, mul_add (2 * Real.pi) t 1, mul_one]
    exact periodic_strandCurve π P hper (f j) (2 * Real.pi * t)
  · simp only [hre] at e
    obtain ⟨rfl, k, hk⟩ := strandCurve_eq_imp π P hper hinj hpos hf e
    refine ⟨rfl, k, ?_⟩
    have := Real.two_pi_pos
    nlinarith
  · exact (LinearIndependent.pair_iff' (deriv_cyl_ne_zero (hs _) (hpos _) (turnSpeed_pos π _) t)).2
      fun a h => vertical_ne_smul_deriv (hs _) (hpos _) (turnSpeed_pos π _) t a h.symm

variable (w : List (Fin (n - 1) × Bool))

/-- The strands of a closed braid with the radii moved by the amount `1 - u` towards the squashed
ones. -/
def pullPos (u : ℝ) (a : Fin n) (θ : ℝ) : ℝ × ℝ :=
  (u * (strandPos w a θ).1 + (1 - u) * squash (strandPos w a θ).1, (strandPos w a θ).2)

/-- The strands are framed closed curves at every stage of the pulling. -/
theorem isFramed_pullPos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Writhe.IsFramed (fun j t => cyl (pullPos w u (cycleMin (strandPerm w) j)
        (turnSpeed (strandPerm w) (cycleMin (strandPerm w) j) * t))
      (turnSpeed (strandPerm w) (cycleMin (strandPerm w) j) * t)) fun _ _ => vertical := by
  have hc := isConfLoop_strandPos w
  have hlt : ∀ {a b : ℝ}, 0 < a → a < b →
      u * a + (1 - u) * squash a < u * b + (1 - u) * squash b := fun {a b} ha hab => by
    have := squash_lt_squash ha hab
    rcases hu.1.eq_or_lt with rfl | h0
    · simpa using this
    · nlinarith [mul_pos h0 (sub_pos.2 hab), mul_nonneg (sub_nonneg.2 hu.2) (sub_pos.2 this).le]
  refine isFramed_strandCurves (fun a => ((contDiff_const.mul (hc.contDiff_r a)).add
      (contDiff_const.mul (contDiff_squash (hc.contDiff_r a) (hc.pos a)))).prodMk (hc.contDiff_z a))
    (fun a θ => ?_) (fun θ a b h => ?_) (fun a θ => ?_) (existsUnique_sameCycle_cycleMin _)
  · show (_, _) = (_, _)
    rw [hc.shift_r a θ, hc.shift_z a θ]
  · have h1 := congrArg Prod.fst h
    refine hc.inj θ a b ?_ (by simpa using congrArg Prod.snd h)
    rcases lt_trichotomy (strandPos w a θ).1 (strandPos w b θ).1 with h' | h' | h'
    · exact absurd h1 (hlt (hc.pos a θ) h').ne
    · exact h'
    · exact absurd h1 (hlt (hc.pos b θ) h').ne'
  · have h1 := hc.pos a θ
    have h2 := zero_lt_one.trans (one_lt_squash h1)
    show (0 : ℝ) < u * _ + (1 - u) * _
    rcases hu.1.eq_or_lt with rfl | h0
    · simpa using h2
    · nlinarith [mul_pos h0 h1, mul_nonneg (sub_nonneg.2 hu.2) h2.le]

/-- The curves of the closed braid in the annulus are the first stage of the pulling. -/
theorem pullPos_zero : (fun j t => cyl (pullPos w 0 (cycleMin (strandPerm w) j)
      (turnSpeed (strandPerm w) (cycleMin (strandPerm w) j) * t))
        (turnSpeed (strandPerm w) (cycleMin (strandPerm w) j) * t)) =
    fun j => ((curves (strandPerm w) (fun k θ => (strandPos w k θ).1)
      (fun k θ => (strandPos w k θ).2) (cycleMin (strandPerm w))).2.2.2 j).1 := by
  funext j t
  simp [pullPos, curves, squashPos]

/-- The last stage of the pulling is the closed braid of space. -/
theorem isClosedBraidFrom_pullPos :
    IsClosedBraidFrom w (cycleMin (strandPerm w))
      (isFramed_pullPos w (right_mem_Icc.2 zero_le_one)).link := by
  refine ⟨existsUnique_sameCycle_cycleMin _, fun c t => ?_⟩
  have h : turnSpeed (strandPerm w) (cycleMin (strandPerm w) c) * (t / (2 * Real.pi)) =
      minimalPeriod (strandPerm w) (cycleMin (strandPerm w) c) * t := by
    rw [turnSpeed]
    field_simp
  simp [pullPos, h]

variable {F : Set ℂ}

/-- **The writhe of a closed braid in the annulus is the exponent sum.** -/
theorem writhe_curves_strandPos :
    (curves (strandPerm w) (fun k θ => (strandPos w k θ).1)
      (fun k θ => (strandPos w k θ).2) (cycleMin (strandPerm w))).writhe =
      Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w))) := by
  have hf := isClosedBraidFrom_pullPos w
  have hc := isConfLoop_strandPos w
  rw [← writhe_closureOrientation w, (hf.isMarking hf.isProjectionOf_planeDiagram).writhe_eq,
    ← Writhe.writhe_vertical_eq _ hf.isProjectionOf_planeDiagram]
  have hC : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => cyl (pullPos w p.1 (cycleMin (strandPerm w) j)
        (turnSpeed (strandPerm w) (cycleMin (strandPerm w) j) * p.2))
      (turnSpeed (strandPerm w) (cycleMin (strandPerm w) j) * p.2) := fun j => by
    have hl : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        turnSpeed (strandPerm w) (cycleMin (strandPerm w) j) * p.2 :=
      contDiff_const.mul contDiff_snd
    exact contDiff_cyl (((contDiff_fst.mul ((hc.contDiff_r _).comp hl)).add
      ((contDiff_const.sub contDiff_fst).mul ((contDiff_squash (hc.contDiff_r _)
        (hc.pos _)).comp hl))).prodMk ((hc.contDiff_z _).comp hl)) hl
  have key := Writhe.writhe_eq_of_family (C := fun u j t => cyl
      (pullPos w u (cycleMin (strandPerm w) j)
        (turnSpeed (strandPerm w) (cycleMin (strandPerm w) j) * t))
      (turnSpeed (strandPerm w) (cycleMin (strandPerm w) j) * t))
    (V := fun _ _ _ => vertical) hC (fun _ => contDiff_const) fun u hu => isFramed_pullPos w hu
  rw [pullPos_zero] at key
  exact key

/-- **The link of a closed braid in the annulus is a closure of the braid.** -/
theorem exists_isClosure_link
    (hT : IsSurfaceTangle F ∅ ∅ (curves (strandPerm w) (fun k θ => (strandPos w k θ).1)
      (fun k θ => (strandPos w k θ).2) (cycleMin (strandPerm w)))) :
    ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
        (numCycles (strandPerm w)),
      IsClosure (BraidGroup.mk n (FreeGroup.mk w)) K ∧ Knot.Link.Equivalent hT.link K := by
  have hu : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨(isFramed_pullPos w (right_mem_Icc.2 zero_le_one)).link,
    ⟨w, _, rfl, ⟨_, isClosedBraidFrom_pullPos w⟩, Knot.Link.IsotopicB.refl _⟩,
    (show Knot.Link.IsotopicB hT.link _ from ?_).equivalent⟩
  have hc := isConfLoop_strandPos w
  refine ⟨fun u => (isFramed_pullPos w (hu u)).link, fun i => ?_, ?_, ?_⟩
  · have hl : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        turnSpeed (strandPerm w) (cycleMin (strandPerm w) i) * (p.2 / (2 * Real.pi)) :=
      contDiff_const.mul (contDiff_snd.div_const _)
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        cyl (pullPos w (Real.smoothTransition p.1) (cycleMin (strandPerm w) i)
          (turnSpeed (strandPerm w) (cycleMin (strandPerm w) i) * (p.2 / (2 * Real.pi))))
          (turnSpeed (strandPerm w) (cycleMin (strandPerm w) i) * (p.2 / (2 * Real.pi))) :=
      contDiff_cyl (((hs.mul ((hc.contDiff_r _).comp hl)).add
        ((contDiff_const.sub hs).mul ((contDiff_squash (hc.contDiff_r _)
          (hc.pos _)).comp hl))).prodMk ((hc.contDiff_z _).comp hl)) hl
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact this.contMDiff
  · exact Knot.Link.ext fun i t => by
      simp [Real.smoothTransition.zero, pullPos]; rfl
  · exact Knot.Link.ext fun i t => by simp [Real.smoothTransition.one]

end AnnulusLoop

end Homfly
