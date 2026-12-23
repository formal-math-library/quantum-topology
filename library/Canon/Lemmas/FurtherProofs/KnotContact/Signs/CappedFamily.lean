/-
Operators inserted at the punctures of a problem, as functions of the scale.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Patched
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SignRule

/-!
# Insertion at moving scales

The boundary condition and the term of order zero of a problem with operators inserted at its
punctures are patched maps.  They are smooth also in the scale and in the time, if the operators
belong to families.

## Main results

* `KnotContact.DiscProblem.exists_isApart`: at small scales the inserted operators are apart.
* `KnotContact.DiscProblem.contDiff_cappedFrame`,
  `KnotContact.DiscProblem.contDiffOn_cappedPotential`: joint smoothness.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

theorem insertedCoord_ofReal_re (x ε s : ℝ) :
    (insertedCoord x ε s).re = (ε ^ 2)⁻¹ * (s - x) := by
  rw [insertedCoord, ← Complex.ofReal_sub, Complex.real_smul, ← Complex.ofReal_mul,
    Complex.ofReal_re]

theorem insertedCoord_mem {x ε : ℝ} {z : ℂ} (hz : z ∈ upperHalf) :
    insertedCoord x ε z ∈ upperHalf := by
  have h : (insertedCoord x ε z).im = (ε ^ 2)⁻¹ * z.im := by
    rw [insertedCoord, Complex.smul_im, Complex.sub_im, Complex.ofReal_im, sub_zero, smul_eq_mul]
  show 0 ≤ (insertedCoord x ε z).im
  rw [h]
  exact mul_nonneg (by positivity) hz

theorem insertedPoint_mem {x ε : ℝ} {z : ℂ} (hz : z ∈ upperHalf) :
    insertedPoint x ε z ∈ upperHalf := by
  have h : (insertedPoint x ε z).im = ε ^ 2 * z.im := by
    rw [insertedPoint, Complex.add_im, Complex.smul_im, Complex.ofReal_im, zero_add, smul_eq_mul]
  show 0 ≤ (insertedPoint x ε z).im
  rw [h]
  exact mul_nonneg (by positivity) hz

/-- Real points are apart also in the plane. -/
theorem IsApart.ofReal {ι : Type*} {x κ : ι → ℝ} {r : ℝ} (h : IsApart x κ r) :
    IsApart (fun i => (x i : ℂ)) κ r where
  pos := h.pos
  nonneg := h.nonneg
  add_le i j hij := by
    rw [← Complex.ofReal_sub, Complex.norm_real]
    exact h.add_le i j hij
  outer i := by
    rw [Complex.norm_real]
    exact h.outer i

namespace DiscProblem

variable {P : DiscProblem} {top : EndOperator}

theorem cappedFrame_eq_patched (C : Fin P.arity → EndOperator) (ε : ℝ) :
    P.cappedFrame top C ε = patched P.frame P.puncture
      (fun i s => (C i).frame (insertedCoord (P.puncture i) ε s).re) top.frame (fun _ => ε) ε :=
  rfl

theorem cappedPotential_eq_patched (C : Fin P.arity → EndOperator) (ε : ℝ) :
    P.cappedPotential top C ε = patched P.potential (fun i => (P.puncture i : ℂ))
      (fun i => insertedPotential (P.puncture i) ε (C i).potential) top.potential (fun _ => ε) ε :=
  rfl

/-- At small scales the inserted operators are apart. -/
theorem exists_isApart (h : Function.Injective P.puncture) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, IsApart P.puncture (fun _ => ε) ε := by
  have h1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i j, i ≠ j → 2 * ε + 2 * ε < ‖P.puncture i - P.puncture j‖ :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hij =>
      (by fun_prop : Continuous fun ε : ℝ => 2 * ε + 2 * ε).continuousAt.eventually_lt_const
        (by simpa using sub_ne_zero.2 (h.ne hij))
  have h2 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i, 2 * (‖P.puncture i‖ + 2 * ε) * ε < 1 :=
    eventually_all.2 fun i =>
      (by fun_prop : Continuous fun ε : ℝ =>
        2 * (‖P.puncture i‖ + 2 * ε) * ε).continuousAt.eventually_lt_const (by simp)
  obtain ⟨ε₀, hε₀, H⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨h3, h4⟩ := H (y := ε) (by rw [dist_zero_right, Real.norm_of_nonneg hε.1.le]; exact hε.2)
  exact ⟨fun _ => hε.1, hε.1.le, fun i j hij => (h3 i j hij).le, fun i => (h4 i).le⟩

variable {C : Fin P.arity → EndOperator} {Z : ∀ i, EndFamily (C i)} {e : ℝ → ℝ}

/-- The inserted boundary conditions are smooth also in the scale and in the time. -/
theorem contDiff_cappedFrame (he : ContDiff ℝ ∞ e)
    (hsep : ∀ t, IsApart P.puncture (fun _ => e t) (e t)) (hpos : ∀ t, 0 < e t)
    (hP : ContDiffOn ℝ ∞ P.frame {s | ∀ i, s ≠ P.puncture i}) (hT : ContDiff ℝ ∞ top.frame) :
    ContDiff ℝ ∞ fun y : ℝ × ℝ => P.cappedFrame top
      (fun i => ((Z i).frame y.1, (Z i).potential y.1, ⟨0, Fin.elim0⟩)) (e y.1) y.2 := by
  have h := contDiffOn_patched (S := univ) (x := P.puncture) (f := P.frame) (g := top.frame)
    (F := fun i t s => (Z i).frame t (insertedCoord (P.puncture i) (e t) s).re)
    (hP.mono fun s hs i h => hs.2 ⟨i, h.symm⟩) hT.contDiffOn (fun i => ?_) (fun _ => he) he hsep
  · rw [univ_prod_univ, contDiffOn_univ] at h
    exact h
  · simp only [insertedCoord_ofReal_re]
    exact ((Z i).contDiff_frame.comp (contDiff_fst.prodMk ((((he.comp contDiff_fst).pow 2).inv
      fun y => pow_ne_zero 2 (hpos y.1).ne').mul (contDiff_snd.sub contDiff_const)))).contDiffOn

/-- The inserted terms of order zero are smooth also in the scale and in the time. -/
theorem contDiffOn_cappedPotential (he : ContDiff ℝ ∞ e)
    (hsep : ∀ t, IsApart P.puncture (fun _ => e t) (e t)) (hpos : ∀ t, 0 < e t)
    (hP : ContDiffOn ℝ ∞ P.potential (puncturedHalf P.puncture))
    (hT : ContDiffOn ℝ ∞ top.potential upperHalf) :
    ContDiffOn ℝ ∞ (fun y : ℝ × ℂ => P.cappedPotential top
      (fun i => ((Z i).frame y.1, (Z i).potential y.1, ⟨0, Fin.elim0⟩)) (e y.1) y.2)
        (univ ×ˢ upperHalf) := by
  refine contDiffOn_patched (S := upperHalf) (x := fun i => (P.puncture i : ℂ))
    (f := P.potential) (g := top.potential)
    (F := fun i t => insertedPotential (P.puncture i) (e t) ((Z i).potential t))
    (hP.mono fun z hz => ⟨hz.1, fun i h => hz.2 ⟨i, h.symm⟩⟩) hT (fun i => ?_) (fun _ => he) he
    fun t => (hsep t).ofReal
  have h1 : ContDiff ℝ ∞ fun y : ℝ × ℂ => (e y.1 ^ 2)⁻¹ := ((he.comp contDiff_fst).pow 2).inv
    fun y => pow_ne_zero 2 (hpos y.1).ne'
  exact h1.contDiffOn.smul ((Z i).contDiffOn_potential.comp (contDiff_fst.prodMk
    (h1.smul (contDiff_snd.sub contDiff_const))).contDiffOn fun y hy =>
      ⟨mem_univ _, insertedCoord_mem hy.2⟩)

end DiscProblem

end KnotContact

end
