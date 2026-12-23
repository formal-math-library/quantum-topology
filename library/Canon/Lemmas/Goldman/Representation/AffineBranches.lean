/-
Two crossing planes of representations of a Baumslag–Solitar group.
-/
import Canon.Lemmas.Goldman.Representation.CommutingPairs
import Canon.Lemmas.Goldman.Representation.Generators
import Canon.Lemmas.GroupHomology.OneRelator
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.PoissonLie.AffineDouble
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Representations that fill two crossing planes

A representation of the Baumslag–Solitar group `⟨a, s | s a s⁻¹ = a²⟩` by affine motions of the
line sends `a` to the translation by some `β` and `s` to `t ↦ exp r * t + b`, where `β = 0` or
`exp r = 2`: these are two planes that cross in a line.  Over an open subset of the plane a smooth
family with injective differentials runs through all of them once, but no such family is an
embedding onto a neighbourhood of a point where the planes cross.

## Main definitions

* `Goldman.AffineBranches.rep`: the representation with given numbers `β`, `r` and `b`.
* `Goldman.AffineBranches.coords`: these numbers.
* `Goldman.AffineBranches.branches`: the family, over `Goldman.AffineBranches.domain`.

## Main results

* `Goldman.AffineBranches.isEmbedding_coords`, `Goldman.AffineBranches.range_coords`
* `Goldman.AffineBranches.injective_branches`, `Goldman.AffineBranches.surjective_branches`,
  `Goldman.AffineBranches.contMDiff_branches`, `Goldman.AffineBranches.immersion_branches`
* `Goldman.AffineBranches.false_of_covering`: the crossing is singular.
-/

open TopologicalSpace PoissonLie.Examples FoxHomology
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.AffineBranches

/-- The affine motion `t ↦ exp r * t + b`. -/
def motion (r b : ℝ) : Aff := ((r, b) : ℝ × ℝ)

theorem motion_mul (r b r' b' : ℝ) :
    motion r b * motion r' b' = motion (r + r') (b + Real.exp r * b') := rfl

/-- The representation that sends `a` to the translation by `β` and `s` to `t ↦ exp r * t + b`. -/
def rep (β r b : ℝ) (h : Real.exp r * β = 2 * β) : BaumslagSolitarGroup →* Aff :=
  PresentedGroup.toGroup (f := ![motion 0 β, motion r b]) fun w hw => by
    rw [Set.mem_singleton_iff.1 hw]
    simp only [baumslagSolitarRel, map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, one_mul]
    simp only [motion_mul]
    rw [h]
    simp only [add_zero, zero_add, Real.exp_zero, one_mul]
    congr 1
    ring

@[simp] theorem rep_zero {β r b : ℝ} (h : Real.exp r * β = 2 * β) :
    rep β r b h (PresentedGroup.of 0) = motion 0 β := by simp [rep]

@[simp] theorem rep_one {β r b : ℝ} (h : Real.exp r * β = 2 * β) :
    rep β r b h (PresentedGroup.of 1) = motion r b := by simp [rep]

/-- Every representation is given by three numbers. -/
theorem exists_rep_eq (φ : BaumslagSolitarGroup →* Aff) : ∃ β r b h, rep β r b h = φ := by
  obtain ⟨⟨α, β⟩, ha⟩ : ∃ p : ℝ × ℝ, φ (PresentedGroup.of 0) = motion p.1 p.2 := ⟨_, rfl⟩
  obtain ⟨⟨r, b⟩, hs⟩ : ∃ p : ℝ × ℝ, φ (PresentedGroup.of 1) = motion p.1 p.2 := ⟨_, rfl⟩
  have h : φ (PresentedGroup.of 1) * φ (PresentedGroup.of 0) * (φ (PresentedGroup.of 1))⁻¹ *
      (φ (PresentedGroup.of 0))⁻¹ * (φ (PresentedGroup.of 0))⁻¹ = 1 := by
    simp only [← map_inv, ← map_mul]
    exact (congrArg φ (PresentedGroup.one_of_mem (rels := {baumslagSolitarRel}) rfl)).trans
      (map_one φ)
  rw [ha, hs, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, one_mul] at h
  simp only [motion_mul] at h
  have h1 := congrArg (fun p : Aff => (p : ℝ × ℝ).1) h
  have h2 := congrArg (fun p : Aff => (p : ℝ × ℝ).2) h
  simp only [motion] at h1 h2
  obtain rfl : α = 0 := by linarith
  simp only [add_zero, Real.exp_zero, one_mul] at h2
  refine ⟨β, r, b, by linarith, PresentedGroup.ext fun i => ?_⟩
  fin_cases i
  · exact (rep_zero _).trans ha.symm
  · exact (rep_one _).trans hs.symm

/-- The numbers `β`, `r` and `b` of a representation. -/
def coords (φ : BaumslagSolitarGroup →* Aff) : ℝ × ℝ × ℝ :=
  ((show ℝ × ℝ from φ (PresentedGroup.of 0)).2, φ (PresentedGroup.of 1))

@[simp] theorem coords_rep {β r b : ℝ} (h : Real.exp r * β = 2 * β) :
    coords (rep β r b h) = (β, r, b) := by
  rw [coords, rep_zero, rep_one]
  rfl

/-- The numbers that belong to representations. -/
def crossing : Set (ℝ × ℝ × ℝ) := {z | Real.exp z.2.1 * z.1 = 2 * z.1}

theorem range_coords : Set.range coords = crossing := by
  ext ⟨β, r, b⟩
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨β, r, b, h, rfl⟩ := exists_rep_eq φ
    rw [← hφ, coords_rep]
    exact h
  · exact fun h => ⟨rep β r b h, coords_rep h⟩

/-- The motions at the generators, from the numbers. -/
def motions (i : Fin 2) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ![(0 : ℝ × ℝ × ℝ →L[ℝ] ℝ).prod (.fst ℝ ℝ (ℝ × ℝ)), .snd ℝ ℝ (ℝ × ℝ)] i

theorem apply_of (φ : BaumslagSolitarGroup →* Aff) (i : Fin 2) :
    φ (PresentedGroup.of i) = (show Aff from motions i (coords φ)) := by
  obtain ⟨β, r, b, h, rfl⟩ := exists_rep_eq φ
  rw [coords_rep]
  fin_cases i
  · exact rep_zero h
  · exact rep_one h

theorem isEmbedding_coords : @Topology.IsEmbedding _ _ (TopologicalSpace.induced
    (fun φ : BaumslagSolitarGroup →* Aff => (φ : BaumslagSolitarGroup → Aff)) inferInstance) _
    coords := by
  let _ := TopologicalSpace.induced (fun φ : BaumslagSolitarGroup →* Aff =>
    (φ : BaumslagSolitarGroup → Aff)) inferInstance
  have : IsTopologicalGroup Aff := topologicalGroup_of_lieGroup 𝓘(ℝ, ℝ × ℝ) ∞
  have h := MonoidHom.isEmbedding_generators (G := Aff)
    (PresentedGroup.closure_range_of {baumslagSolitarRel})
  have hi : ∀ i, Continuous fun φ : BaumslagSolitarGroup →* Aff =>
      (show ℝ × ℝ from φ (PresentedGroup.of i)) := fun i => (continuous_apply i).comp h.continuous
  refine Topology.IsEmbedding.of_comp ((hi 0).snd.prodMk (hi 1))
    (g := fun z i => (show Aff from motions i z)) (continuous_pi fun i => (motions i).continuous) ?_
  convert h using 1
  exact funext fun φ => funext fun i => (apply_of φ i).symm

/-- The plane without two lines. -/
def domain : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | x 0 ≠ 0} ∩ {x | x 0 ≠ 1}, (isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun (by fun_prop) continuous_const)⟩

/-- The translation to which `a` goes, on one branch `0`. -/
def shiftPart (t : ℝ) : ℝ := if t < 0 then 0 else Real.log t

/-- The logarithm of the factor of the motion to which `s` goes, on the other branch `log 2`. -/
def scalePart (t : ℝ) : ℝ := if t < 0 then Real.log t else Real.log 2

theorem exp_scalePart_mul (t : ℝ) : Real.exp (scalePart t) * shiftPart t = 2 * shiftPart t := by
  by_cases h : t < 0 <;> simp [scalePart, shiftPart, h, Real.exp_log]

/-- The family that runs through both planes. -/
def branches (x : domain) : BaumslagSolitarGroup →* Aff :=
  rep (shiftPart (x.1 0)) (scalePart (x.1 0)) (x.1 1) (exp_scalePart_mul _)

theorem hasDerivAt_shiftPart {t : ℝ} (h : t ≠ 0) :
    HasDerivAt shiftPart (if t < 0 then 0 else t⁻¹) t := by
  rcases h.lt_or_gt with h | h
  · rw [if_pos h]
    exact (hasDerivAt_const t 0).congr_of_eventuallyEq
      ((eventually_lt_nhds h).mono fun u hu => if_pos hu)
  · rw [if_neg h.not_gt]
    exact (Real.hasDerivAt_log h.ne').congr_of_eventuallyEq
      ((eventually_gt_nhds h).mono fun u hu => if_neg (not_lt.2 hu.le))

theorem hasDerivAt_scalePart {t : ℝ} (h : t ≠ 0) :
    HasDerivAt scalePart (if t < 0 then t⁻¹ else 0) t := by
  rcases h.lt_or_gt with h | h
  · rw [if_pos h]
    exact (Real.hasDerivAt_log h.ne).congr_of_eventuallyEq
      ((eventually_lt_nhds h).mono fun u hu => if_pos hu)
  · rw [if_neg h.not_gt]
    exact (hasDerivAt_const t (Real.log 2)).congr_of_eventuallyEq
      ((eventually_gt_nhds h).mono fun u hu => if_neg (not_lt.2 hu.le))

theorem contDiffAt_shiftPart {t : ℝ} (h : t ≠ 0) : ContDiffAt ℝ ∞ shiftPart t := by
  rcases h.lt_or_gt with h | h
  · exact contDiffAt_const.congr_of_eventuallyEq
      ((eventually_lt_nhds h).mono fun u hu => if_pos hu)
  · exact (Real.contDiffAt_log.2 h.ne').congr_of_eventuallyEq
      ((eventually_gt_nhds h).mono fun u hu => if_neg (not_lt.2 hu.le))

theorem contDiffAt_scalePart {t : ℝ} (h : t ≠ 0) : ContDiffAt ℝ ∞ scalePart t := by
  rcases h.lt_or_gt with h | h
  · exact (Real.contDiffAt_log.2 h.ne).congr_of_eventuallyEq
      ((eventually_lt_nhds h).mono fun u hu => if_pos hu)
  · exact contDiffAt_const.congr_of_eventuallyEq
      ((eventually_gt_nhds h).mono fun u hu => if_neg (not_lt.2 hu.le))

theorem motion_inj {r b r' b' : ℝ} : motion r b = motion r' b' ↔ r = r' ∧ b = b' :=
  Prod.ext_iff

theorem injective_branches : Function.Injective branches := fun x y h => by
  have h0 := DFunLike.congr_fun h (PresentedGroup.of 0)
  have h1 := DFunLike.congr_fun h (PresentedGroup.of 1)
  simp only [branches, rep_zero, rep_one, motion_inj, true_and] at h0 h1
  have hx : x.1 0 ≠ 0 ∧ x.1 0 ≠ 1 := x.2
  have hy : y.1 0 ≠ 0 ∧ y.1 0 ≠ 1 := y.2
  have h2 : x.1 0 = y.1 0 := by
    have hpos : ∀ z : domain, ¬ z.1 0 < 0 → Real.log (z.1 0) ≠ 0 := fun z hz =>
      Real.log_ne_zero_of_pos_of_ne_one (lt_of_le_of_ne (not_lt.1 hz) (Ne.symm z.2.1)) z.2.2
    by_cases h3 : x.1 0 < 0 <;> by_cases h4 : y.1 0 < 0 <;>
      simp only [shiftPart, scalePart, h3, h4, if_true, if_false] at h0 h1
    · exact neg_injective (Real.log_injOn_pos (neg_pos.2 h3) (neg_pos.2 h4)
        (by simpa only [Real.log_neg_eq_log] using h1.1))
    · exact absurd h0.symm (hpos y h4)
    · exact absurd h0 (hpos x h3)
    · exact Real.log_injOn_pos (lt_of_le_of_ne (not_lt.1 h3) (Ne.symm hx.1))
        (lt_of_le_of_ne (not_lt.1 h4) (Ne.symm hy.1)) h0
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · exact h2
  · exact h1.2

theorem surjective_branches : Function.Surjective branches := fun φ => by
  obtain ⟨β, r, b, h, rfl⟩ := exists_rep_eq φ
  by_cases hβ : β = 0
  · subst hβ
    have hr := Real.exp_pos r
    refine ⟨⟨!₂[-Real.exp r, b], by simp, ?_⟩, PresentedGroup.ext fun i => ?_⟩
    · show -Real.exp r ≠ 1
      linarith
    · fin_cases i <;> simp [branches, shiftPart, scalePart, hr]
  · have hr : r = Real.log 2 := by
      rw [← Real.log_exp r, mul_right_cancel₀ hβ h]
    subst hr
    have hb := Real.exp_pos β
    refine ⟨⟨!₂[Real.exp β, b], by simp, ?_⟩, PresentedGroup.ext fun i => ?_⟩
    · simpa using hβ
    · fin_cases i <;> simp [branches, shiftPart, scalePart, hb.not_gt]

/-- The values at the generators, as functions on the plane. -/
def genValue (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  ![(0, shiftPart (z 0)), (scalePart (z 0), z 1)] i

theorem branches_of (x : domain) (i : Fin 2) :
    branches x (PresentedGroup.of i) = (show Aff from genValue i x.1) := by
  fin_cases i
  · exact rep_zero _
  · exact rep_one _

theorem contDiffAt_genValue (i : Fin 2) {z : EuclideanSpace ℝ (Fin 2)} (hz : z 0 ≠ 0) :
    ContDiffAt ℝ ∞ (genValue i) z := by
  have h : ∀ j : Fin 2, ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) => z j) z := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  fin_cases i
  · exact contDiffAt_const.prodMk (ContDiffAt.comp z (contDiffAt_shiftPart hz) (h 0))
  · exact (ContDiffAt.comp z (contDiffAt_scalePart hz) (h 0)).prodMk (h 1)

/-- The values at the generators are smooth. -/
theorem contMDiff_branches (i : Fin 2) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun x => branches x (PresentedGroup.of i) := by
  simp only [branches_of]
  exact fun x => (contDiffAt_genValue i x.2.1).contMDiffAt.comp x contMDiff_subtype_val.contMDiffAt

/-- The differentials of the values at the generators have no common kernel. -/
theorem immersion_branches (x : domain) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)
    (h : ∀ i, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ × ℝ)
      (fun y => branches y (PresentedGroup.of i)) x v = 0) : v = 0 := by
  have hx : x.1 0 ≠ 0 := x.2.1
  have hp : ∀ j : Fin 2, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => z j)
      (EuclideanSpace.proj (𝕜 := ℝ) j) x.1 := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have h1 : ∀ i, fderiv ℝ (genValue i) x.1 v = 0 := fun i => by
    have h2 := mfderiv_comp_apply (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (I'' := 𝓘(ℝ, ℝ × ℝ)) x
      (g := genValue i) (f := (Subtype.val : domain → _))
      ((contDiffAt_genValue i hx).contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) v
    rw [Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv] at h2
    have h3 : (fun y => branches y (PresentedGroup.of i)) =
        fun y : domain => (show Aff from genValue i y.1) := funext fun y => branches_of y i
    have h4 : @id (ℝ × ℝ) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ × ℝ)
      (fun y => branches y (PresentedGroup.of i)) x v) = 0 := h i
    rw [h3] at h4
    exact h2.symm.trans h4
  have h5 : (if x.1 0 < 0 then 0 else (x.1 0)⁻¹) * @id (EuclideanSpace ℝ (Fin 2)) v 0 = 0 :=
    congrArg Prod.snd (((hasFDerivAt_const (0 : ℝ) x.1).prodMk
      ((hasDerivAt_shiftPart hx).comp_hasFDerivAt x.1 (hp 0))).fderiv ▸ h1 0)
  have h6 := ((hasDerivAt_scalePart hx).comp_hasFDerivAt x.1 (hp 0)).prodMk (hp 1) |>.fderiv ▸ h1 1
  have h7 : (if x.1 0 < 0 then (x.1 0)⁻¹ else 0) * @id (EuclideanSpace ℝ (Fin 2)) v 0 = 0 :=
    congrArg Prod.fst h6
  refine PiLp.ext fun i => ?_
  fin_cases i
  · show @id (EuclideanSpace ℝ (Fin 2)) v 0 = 0
    by_cases hneg : x.1 0 < 0
    · simpa [hneg, hx] using h7
    · simpa [hneg, hx] using h5
  · exact congrArg Prod.snd h6

/-- A map with injective differential that covers a neighbourhood of `f x₀` in a set `C` makes `C`
a neighbourhood, if `C` holds lines through `f x₀` whose directions span the space. -/
theorem mem_nhds_of_lines {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {x₀ : E} {C S : Set F} (hf : ContDiffAt ℝ ∞ f x₀)
    (hA : Function.Injective (fderiv ℝ f x₀)) (hmem : ∀ᶠ x in 𝓝 x₀, f x ∈ C)
    (himg : ∀ W ∈ 𝓝 x₀, f '' W ∈ 𝓝[C] (f x₀)) (hS : Submodule.span ℝ S = ⊤)
    (hC : ∀ w ∈ S, ∀ t : ℝ, f x₀ + t • w ∈ C) : C ∈ 𝓝 (f x₀) := by
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt
  have htop : (fderiv ℝ f x₀).range = ⊤ := top_unique (hS ▸ Submodule.span_le.2 fun w hw =>
    CommutingPairs.mem_range_of_line hd hA himg (hC w hw))
  rw [← (hf.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj htop]
  exact hmem

/-- No map with injective differential covers a neighbourhood of a point where the planes cross. -/
theorem false_of_covering {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ × ℝ × ℝ} {x₀ : E} {b : ℝ} (hf : ContDiffAt ℝ ∞ f x₀)
    (hA : Function.Injective (fderiv ℝ f x₀)) (hx₀ : f x₀ = (0, Real.log 2, b))
    (hmem : ∀ᶠ x in 𝓝 x₀, f x ∈ crossing) (himg : ∀ W ∈ 𝓝 x₀, f '' W ∈ 𝓝[crossing] (f x₀)) :
    False := by
  have h := mem_nhds_of_lines hf hA hmem himg
    (S := {(1, 0, 0), (0, 1, 0), (0, 0, 1)}) ?_ ?_
  · rw [hx₀] at h
    have hc : Continuous fun t : ℝ => (t, Real.log 2 + t, b) := by fun_prop
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (t, Real.log 2 + t, b) ∈ crossing :=
      (show Filter.Tendsto (fun t : ℝ => (t, Real.log 2 + t, b)) (𝓝 0) (𝓝 (0, Real.log 2, b)) by
        simpa using hc.tendsto 0).eventually h
    obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
    have h1 := mul_right_cancel₀ ht0 (show Real.exp (Real.log 2 + t) * t = 2 * t from ht)
    rw [Real.exp_add, Real.exp_log two_pos] at h1
    exact ht0 (Real.exp_eq_one_iff t |>.1 (by linarith))
  · refine top_unique fun z _ => ?_
    have h1 : ∀ w ∈ ({(1, 0, 0), (0, 1, 0), (0, 0, 1)} : Set (ℝ × ℝ × ℝ)), ∀ c : ℝ,
        c • w ∈ Submodule.span ℝ ({(1, 0, 0), (0, 1, 0), (0, 0, 1)} : Set (ℝ × ℝ × ℝ)) :=
      fun w hw c => Submodule.smul_mem _ c (Submodule.subset_span hw)
    convert add_mem (add_mem (h1 (1, 0, 0) (by simp) z.1) (h1 (0, 1, 0) (by simp) z.2.1))
      (h1 (0, 0, 1) (by simp) z.2.2)
    simp
  · rw [hx₀]
    rintro w (rfl | rfl | rfl) t <;> simp [crossing, Real.exp_log]

end Goldman.AffineBranches
