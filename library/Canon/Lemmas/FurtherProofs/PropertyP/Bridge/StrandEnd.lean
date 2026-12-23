/-
The end of the region off the strands in the ring.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HoleRoots
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.StrandRing
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.StrandTube

/-!
# The end of the region in the ring

The part of the ring where the height of the region is small and positive is the product of the line
with a three-manifold, and the functions which define the covering of the ring are, up to squares,
functions on the three-manifold.

## Main definitions

* `FurtherProofs.PropertyP.strandEnd`: the coordinates.
* `FurtherProofs.PropertyP.IsStrandTube.rootData`: the functions on the three-manifold.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

section Level

variable {r : ℝ}

/-- The height at a time on the end. -/
def strandLevel (r t : ℝ) : ℝ := r / (1 + Real.exp t)

/-- The time on the end at a height. -/
def strandTime (r u : ℝ) : ℝ := Real.log (r / u - 1)

theorem strandLevel_mem (hr : 0 < r) (t : ℝ) : strandLevel r t ∈ Ioo 0 r := by
  have h := Real.exp_pos t
  exact ⟨div_pos hr (by linarith), div_lt_self hr (by linarith)⟩

theorem strandLevel_mem_tube {ρ : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) (t : ℝ) :
    strandLevel r t ∈ Ioo (-ρ) ρ := by
  have h := strandLevel_mem hr t
  exact ⟨by linarith [h.1], h.2.trans_le hrρ⟩

theorem strandTime_strandLevel (hr : 0 < r) (t : ℝ) : strandTime r (strandLevel r t) = t := by
  rw [strandTime, strandLevel, div_div_cancel₀ hr.ne', add_sub_cancel_left, Real.log_exp]

theorem strandLevel_strandTime {u : ℝ} (hu : u ∈ Ioo 0 r) : strandLevel r (strandTime r u) = u := by
  have h : 1 < r / u := (one_lt_div hu.1).2 hu.2
  rw [strandLevel, strandTime, Real.exp_log (sub_pos.2 h), add_sub_cancel,
    div_div_cancel₀ (hu.1.trans hu.2).ne']

theorem strandLevel_le_iff (hr : 0 < r) {s t : ℝ} :
    strandLevel r s ≤ strandLevel r t ↔ t ≤ s := by
  have h1 := Real.exp_pos s
  have h2 := Real.exp_pos t
  rw [strandLevel, strandLevel, div_le_div_iff_of_pos_left hr (by linarith) (by linarith),
    add_le_add_iff_left, Real.exp_le_exp]

theorem strandTime_nonpos {u : ℝ} (hr : 0 < r) (hu : r ≤ u) : strandTime r u ≤ 0 := by
  have h1 : 0 < r / u := div_pos hr (hr.trans_le hu)
  have h2 : r / u ≤ 1 := (div_le_one (hr.trans_le hu)).2 hu
  rw [strandTime, ← Real.log_abs, abs_of_nonpos (by linarith)]
  exact Real.log_nonpos (by linarith) (by linarith)

theorem isLocalDiffeomorph_strandLevel (hr : 0 < r) :
    IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (strandLevel r) := fun _ =>
  ⟨{ toFun := strandLevel r
     invFun := strandTime r
     source := univ
     target := Ioo 0 r
     map_source' := fun t _ => strandLevel_mem hr t
     map_target' := fun _ _ => mem_univ _
     left_inv' := fun t _ => strandTime_strandLevel hr t
     right_inv' := fun _ hu => strandLevel_strandTime hu
     open_source := isOpen_univ
     open_target := isOpen_Ioo
     contMDiffOn_toFun := (contDiff_const.div (contDiff_const.add Real.contDiff_exp) fun _ =>
       (add_pos one_pos (Real.exp_pos _)).ne').contMDiff.contMDiffOn
     contMDiffOn_invFun := ((((contDiffOn_const.div contDiffOn_id fun _ hu => hu.1.ne').sub
       contDiffOn_const).log fun _ hu => (sub_pos.2 ((one_lt_div hu.1).2 hu.2)).ne')).contMDiffOn },
    mem_univ _, fun _ _ => rfl⟩

end Level

section End

variable {F G : ℝ × ℂ → ℝ × ℂ} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {T : S × ℝ → ℝ × ℂ} {c ρ r : ℝ}

/-- The coordinates of the end of the region in the ring. -/
def strandEnd (F : ℝ × ℂ → ℝ × ℂ) (T : S × ℝ → ℝ × ℂ) (r : ℝ) (p : ℝ × (Circle × S)) : ℂ × ℂ :=
  strandPoint F (p.2.1, T (p.2.2, strandLevel r p.1))

variable (h : IsStrandMap F G) (hT : IsStrandTube c ρ T) (hr : 0 < r) (hrρ : r ≤ ρ)

include h hT hr hrρ

theorem isLocalDiffeomorph_strandEnd :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 2))) 𝓘(ℝ, ℂ × ℂ) ∞ (strandEnd F T r) := by
  let D : (ℝ × (Circle × S)) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 2)),
      (𝓡 1).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))⟯ (Circle × (S × ℝ)) :=
    { toFun := fun p => (p.2.1, (p.2.2, p.1))
      invFun := fun p => (p.2.2, (p.1, p.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := contMDiff_snd.fst.prodMk (contMDiff_snd.snd.prodMk contMDiff_fst)
      contMDiff_invFun := contMDiff_snd.snd.prodMk (contMDiff_fst.prodMk contMDiff_snd.fst) }
  intro p
  have h1 := (D.isLocalDiffeomorph p).comp _ _ (IsLocalDiffeomorphAt.prodMap
    ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.2.1) (IsLocalDiffeomorphAt.prodMap
      ((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph p.2.2)
        (isLocalDiffeomorph_strandLevel hr p.1)))
  have h2 := IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph
    p.2.1) (hT.isLocalDiffeomorphAt p.2.2 (strandLevel_mem_tube hr hrρ p.1))
  exact (h1.comp _ _ h2).comp _ _ (h.isLocalDiffeomorph_strandPoint _)

theorem injective_strandEnd : Injective (strandEnd F T r) := fun p q hpq => by
  have h1 := Prod.ext_iff.1 (h.injective_strandPoint hpq)
  have h2 := Prod.ext_iff.1 (hT.injOn ⟨mem_univ _, strandLevel_mem_tube hr hrρ p.1⟩
    ⟨mem_univ _, strandLevel_mem_tube hr hrρ q.1⟩ h1.2)
  have h3 := congrArg (strandTime r) h2.2
  rw [strandTime_strandLevel hr, strandTime_strandLevel hr] at h3
  exact Prod.ext h3 (Prod.ext h1.1 h2.1)

theorem strandHeight_strandEnd (p : ℝ × (Circle × S)) :
    strandHeight c (G (ballPoint (strandEnd F T r p))) = strandLevel r p.1 := by
  rw [strandEnd, h.symm_ballPoint_strandPoint, hT.height_eq _ (strandLevel_mem_tube hr hrρ p.1)]

theorem range_strandEnd : range (strandEnd F T r) = h.region c (isOpen_Ioo (a := 0) (b := r)) := by
  refine Subset.antisymm (range_subset_iff.2 fun p => ⟨_, ?_, rfl⟩) ?_
  · show strandHeight c (T (p.2.2, strandLevel r p.1)) ∈ Ioo 0 r
    rw [hT.height_eq _ (strandLevel_mem_tube hr hrρ p.1)]
    exact strandLevel_mem hr p.1
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨s, hs⟩ := hT.exists_eq (p := p.2) (abs_lt.2 ⟨by linarith [hp.1, hT.pos],
      hp.2.trans_le hrρ⟩)
    exact ⟨(strandTime r (strandHeight c p.2), (p.1, s)), by
      rw [strandEnd, strandLevel_strandTime hp, hs]⟩

end End

section Roots

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {T : S × ℝ → ℝ × ℂ} {c ρ r : ℝ} (hT : IsStrandTube c ρ T) (hc : 0 < c) (hc' : c ≤ 1 / 16)
include hT hc hc'

theorem IsStrandTube.sq_add_one_ne_zero (s : S) {u : ℝ} (hu : u ∈ Ico 0 ρ) :
    (T (s, u)).2 ^ 2 + 1 ≠ 0 := by
  have h1 := hT.height_eq s ⟨by linarith [hu.1, hT.pos], hu.2⟩
  have h2 := ne_I_of_strandProfile_nonneg hc hc' (z := (T (s, u)).2) (by
    rw [strandHeight] at h1
    linarith [hu.1, sq_nonneg (T (s, u)).1])
  rw [show (T (s, u)).2 ^ 2 + 1 = ((T (s, u)).2 - Complex.I) * ((T (s, u)).2 - -Complex.I) by
    linear_combination Complex.I_sq]
  exact mul_ne_zero (sub_ne_zero.2 h2.1) (sub_ne_zero.2 h2.2)

/-- The functions on the boundary of the region in the ring. -/
def IsStrandTube.rootData (m : ℕ) : RootData (Fin 2) (Circle × S) where
  toFun := ![fun y => y.1 ^ m * ((T (y.2, 0)).2 ^ 2 + 1), fun y => y.1]
  continuous_toFun := by
    have h1 : Continuous fun y : Circle × S => (y.1 : ℂ) :=
      continuous_subtype_val.comp continuous_fst
    exact Fin.forall_fin_two.2 ⟨(h1.pow m).mul ((((hT.contMDiff.continuous.comp
      (continuous_snd.prodMk continuous_const)).snd).pow 2).add continuous_const), h1⟩
  ne_zero := Fin.forall_fin_two.2 ⟨fun y => mul_ne_zero (pow_ne_zero m (Circle.coe_ne_zero _))
    (hT.sq_add_one_ne_zero hc hc' y.2 ⟨le_rfl, hT.pos⟩), fun y => Circle.coe_ne_zero _⟩

variable {F G : ℝ × ℂ → ℝ × ℂ} (h : IsStrandMap F G) (hr : 0 < r) (hrρ : r ≤ ρ)
include h hr hrρ

/-- On the end the functions which define the covering of the ring are functions on the boundary of
the region, up to squares. -/
theorem exists_root_strandEnd (m : ℕ) : ∃ k : Fin 2 → ℝ × (Circle × S) → ℂ,
    (∀ i, Continuous (k i)) ∧ ∀ i p, smoothRing.label m i (strandEnd F T r p) =
      k i p ^ 2 * (hT.rootData hc hc' m).toFun i p.2 := by
  have hq : Continuous (strandEnd F T r) :=
    (isLocalDiffeomorph_strandEnd h hT hr hrρ).contMDiff.continuous
  have hl : Continuous (strandLevel r) := (isLocalDiffeomorph_strandLevel hr).contMDiff.continuous
  have hz : Continuous fun p : ℝ × (Circle × S) => (p.2.1 : ℂ) :=
    continuous_subtype_val.comp continuous_snd.fst
  have h1 (n : ℕ) : IsSquareTimes univ (fun p : ℝ × (Circle × S) => (p.2.1 : ℂ) ^ n)
      fun p => (strandEnd F T r p).1 ^ n := by
    refine .of_slitPlane (hz.pow n).continuousOn (hq.fst.pow n).continuousOn fun p _ => ?_
    have h2 : (strandEnd F T r p).1 = Real.exp (F (T (p.2.2, strandLevel r p.1))).1 * p.2.1 := rfl
    rw [h2, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero n (Circle.coe_ne_zero _)),
      ← Complex.ofReal_pow]
    exact Complex.ofReal_mem_slitPlane.2 (pow_pos (Real.exp_pos _) n)
  have h2 : IsSquareTimes univ (fun p : ℝ × (Circle × S) => (T (p.2.2, 0)).2 ^ 2 + 1)
      fun p => (T (p.2.2, strandLevel r p.1)).2 ^ 2 + 1 := by
    have h3 := IsSquareTimes.of_homotopy (U := univ) (K := fun q : ℝ × (ℝ × (Circle × S)) =>
      (T (q.2.2.2, q.1 * strandLevel r q.2.1)).2 ^ 2 + 1) (((hT.contMDiff.continuous.comp
        (continuous_snd.snd.snd.prodMk (continuous_fst.mul (hl.comp
          continuous_snd.fst)))).snd.pow 2).add continuous_const).continuousOn fun t ht p _ => by
      have h4 := strandLevel_mem hr p.1
      exact hT.sq_add_one_ne_zero hc hc' p.2.2 ⟨mul_nonneg ht.1 h4.1.le,
        (mul_le_of_le_one_left h4.1.le ht.2).trans_lt (h4.2.trans_le hrρ)⟩
    simp only [zero_mul, one_mul] at h3
    exact h3
  have h3 : IsSquareTimes univ
      (fun p : ℝ × (Circle × S) => (T (p.2.2, strandLevel r p.1)).2 ^ 2 + 1)
      fun p => smoothHole (strandEnd F T r p) := by
    refine .of_slitPlane ((((hT.contMDiff.continuous.comp (continuous_snd.snd.prodMk (hl.comp
      continuous_fst))).snd.pow 2).add continuous_const).continuousOn)
        (smoothRing.contDiffOn.continuousOn.comp_continuous hq fun p => ?_).continuousOn
          fun p _ => ?_
    · exact ⟨pointOver_ne_zero _, (h.ringHeight_strandPoint_lt _).trans (by norm_num)⟩
    · have h4 := strandLevel_mem hr p.1
      have h5 := hT.sq_add_one_ne_zero hc hc' p.2.2 ⟨h4.1.le, h4.2.trans_le hrρ⟩
      rw [strandEnd, smoothHole_strandPoint]
      exact h.hole_div_mem _ (fun h6 => h5 (by rw [h6, Complex.I_sq, neg_add_cancel]))
        fun h6 => h5 (by rw [h6, neg_sq, Complex.I_sq, neg_add_cancel])
  have key : ∀ i, IsSquareTimes univ (fun p => (hT.rootData hc hc' m).toFun i p.2)
      fun p => smoothRing.label m i (strandEnd F T r p) :=
    Fin.forall_fin_two.2 ⟨(h1 m).mul (h2.trans h3), by
      have h4 := h1 1
      simp only [pow_one] at h4
      exact h4⟩
  choose k hk hk' using key
  exact ⟨k, fun i => continuousOn_univ.1 (hk i), fun i p => (hk' i p trivial).2⟩

end Roots

end FurtherProofs.PropertyP
