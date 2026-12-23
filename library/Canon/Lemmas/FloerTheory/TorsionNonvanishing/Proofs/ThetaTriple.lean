/-
The triple of a winding and the winding with one index less, and its distinguished point.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Diagram
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SpiralFactor
import Canon.Lemmas.FloerAnalysis.HS.OrientedBand

/-!
# The triple of taking one index out of a winding

The circles of a winding of `A` and those of `A - j` are, in all bands but that of `j`, graphs
that differ by a small sine and cross twice; in the dual band of `j` the wound circle crosses the
dual circle once, within the gap.  With the lower circles they form a triple diagram.

## Main definitions

* `FloerTheory.TorsionNonvanishing.WindFrame.shiftHeights`: the heights of the circles of `A - j`.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift`: the conditions on them.
* `FloerTheory.TorsionNonvanishing.WindFrame.thetaPoint`: the distinguished point.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.triple`: the triple diagram.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.crosses`: the two families are transverse.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.eq_or_eq_of_mem`: their common points.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.thetaPoint_mem`: the point is on both tori.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand bandDeriv IsPositiveAt)

namespace WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {d k : ℕ} (F : WindFrame X d k)

/-- The heights of the circles with the index `j` taken out: the translates by a small sine, and
the dual circle itself. -/
def shiftHeights (j : Fin k) (h : Fin d → ℝ → ℝ) (η ψ : ℝ) : Fin d → ℝ → ℝ :=
  update (fun l s => h l s + η * Real.sin (s - ψ)) (F.idx j) 0

/-- The translate by the sine off the index. -/
theorem shiftHeights_of_ne {j : Fin k} {l : Fin d} (hl : l ≠ F.idx j) (h : Fin d → ℝ → ℝ)
    (η ψ s : ℝ) : F.shiftHeights j h η ψ l s = h l s + η * Real.sin (s - ψ) := by
  rw [shiftHeights, update_of_ne hl]

/-- The dual circle at the index. -/
theorem shiftHeights_idx (j : Fin k) (h : Fin d → ℝ → ℝ) (η ψ : ℝ) :
    F.shiftHeights j h η ψ (F.idx j) = 0 :=
  update_self _ _ _

/-- Taking an index out keeps the other bands. -/
theorem windBand_erase (A : Finset (Fin k)) (n : ℤ) {j : Fin k} {l : Fin d} (hl : l ≠ F.idx j) :
    F.windBand (A.erase j) n l = F.windBand A n l := by
  by_cases hr : l ∈ range F.idx
  · obtain ⟨i, rfl⟩ := hr
    have hij : i ≠ j := fun e => hl (e ▸ rfl)
    simp [windBand_idx, Finset.mem_erase, hij]
  · rw [F.windBand_of_notMem_range _ n hr, F.windBand_of_notMem_range _ n hr]

/-- The winding of `A` by `h` and that of `A - j` by the shifted heights are small translates
that cross off the lower circles. -/
structure IsThetaShift (A : Finset (Fin k)) (j : Fin k) (n : ℤ) (h : Fin d → ℝ → ℝ) (η ψ : ℝ) :
    Prop where
  /-- The index is wound. -/
  mem : j ∈ A
  /-- The first translate is small. -/
  small : F.IsSmallTranslate n h
  /-- So is the second. -/
  small_shift : F.IsSmallTranslate n (F.shiftHeights j h η ψ)
  /-- The sine is not zero. -/
  ne_zero : η ≠ 0
  /-- The translates cross off the lower circles. -/
  notMem_lower : ∀ l, l ≠ F.idx j → ∀ m : ℤ,
    F.windBand A n l (ψ + m * π, h l (ψ + m * π)) ∉ circleSet F.lower

open scoped Classical in
/-- The angle of the top crossing of a translate. -/
def thetaAngle (A : Finset (Fin k)) (n : ℤ) (ψ : ℝ) (l : Fin d) : ℝ :=
  if IsPositiveAt (F.windBand A n l) 0 then ψ else ψ + π

/-- The distinguished point: the top crossings and that of the wound circle with the dual one. -/
def thetaPoint (A : Finset (Fin k)) (j : Fin k) (n : ℤ) (h : Fin d → ℝ → ℝ) (ψ : ℝ) :
    SymmetricProductSpace X d :=
  SymmetricProductSpace.mk fun l =>
    if l = F.idx j then F.dual j (F.windAngle n h j (-3 / 4), -3 / 4)
    else F.windBand A n l (F.thetaAngle A n ψ l, h l (F.thetaAngle A n ψ l))

variable {F}

namespace IsThetaShift

variable [RiemannSurface X] {A : Finset (Fin k)} {j : Fin k} {n : ℤ} {h : Fin d → ℝ → ℝ} {η ψ : ℝ}
  (hs : F.IsThetaShift A j n h η ψ)

include hs

/-- A circle of `A - j` off the index. -/
theorem erase_exp {l : Fin d} (hl : l ≠ F.idx j) (s : ℝ) :
    F.family (A.erase j) n (F.shiftHeights j h η ψ) l (Circle.exp s) =
      F.windBand A n l (s, h l s + η * Real.sin (s - ψ)) := by
  rw [F.family_exp _ n (hs.small_shift.periodic l), F.windBand_erase A n hl,
    F.shiftHeights_of_ne hl]

/-- The circle of `A - j` at the index is the dual circle. -/
theorem erase_idx_exp (s : ℝ) :
    F.family (A.erase j) n (F.shiftHeights j h η ψ) (F.idx j) (Circle.exp s) =
      F.dual j (s, -3 / 4) := by
  rw [F.family_exp _ n (hs.small_shift.periodic _), F.windBand_of_notMem n (by simp),
    F.shiftHeights_idx, nearBand, subBand]
  simp

/-- **The common points of the two families**: the crossings of the translates at `ψ` and `ψ + π`
and that of the wound circle with the dual one. -/
theorem eq_or_eq_of_mem {l l' : Fin d} {x : X} (hx : x ∈ range (F.family A n h l))
    (hx' : x ∈ range (F.family (A.erase j) n (F.shiftHeights j h η ψ) l')) :
    l' = l ∧ ((l = F.idx j ∧ x = F.dual j (F.windAngle n h j (-3 / 4), -3 / 4)) ∨
      l ≠ F.idx j ∧ ∃ m : ℤ, x = F.windBand A n l (ψ + m * π, h l (ψ + m * π))) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, hv⟩ := hx'
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain ⟨t, rfl⟩ := Circle.exp_surjective v
  have hh := hs.small
  rcases eq_or_ne l' (F.idx j) with rfl | hl'
  · rw [hs.erase_idx_exp] at hv
    obtain rfl := F.eq_idx_of_windBand_eq_dual (p := (s, h l s)) (q := (t, -3 / 4))
      (hh.abs_lt l s) (by norm_num)
      ((F.family_exp A n (hh.periodic l) s).symm.trans hv.symm)
    obtain ⟨m, hm⟩ := (hh.dual_mem_family_iff hs.mem (p := (t, -3 / 4)) (by norm_num)).1
      ⟨_, hv.symm⟩
    refine ⟨rfl, Or.inl ⟨rfl, ?_⟩⟩
    rw [← hv, show t = F.windAngle n h j (-3 / 4) + m * (2 * π) from hm,
      (F.isBand_dual j).periodic_int]
  · have hlt := hs.small_shift.abs_lt l' t
    rw [F.shiftHeights_of_ne hl'] at hlt
    rw [hs.erase_exp hl', F.family_exp A n (hh.periodic l)] at hv
    obtain rfl := F.windBand_disjoint A n (p := (t, _)) (q := (s, h l s)) hlt (hh.abs_lt l s) hv
    refine ⟨rfl, Or.inr ⟨hl', ?_⟩⟩
    obtain ⟨h2, m, hm⟩ := (F.isBand_windBand A n l').injective (t, _) (s, h l' s) hlt
      (hh.abs_lt l' s) hv
    simp only at h2 hm
    have hst : s = t + ((-m : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
    rw [hst, (hh.periodic l').int_mul (-m) t, add_eq_left, mul_eq_zero,
      or_iff_right hs.ne_zero, Real.sin_eq_zero_iff] at h2
    obtain ⟨q, hq⟩ := h2
    refine ⟨q + 2 * -m, ?_⟩
    rw [F.family_exp A n (hh.periodic l'),
      show ψ + ((q + 2 * -m : ℤ) : ℝ) * π = s by rw [hst]; push_cast; linarith]

/-- A common point of the two families is off the lower circles. -/
theorem notMem_lower_of_mem {l l' : Fin d} {x : X} (hx : x ∈ range (F.family A n h l))
    (hx' : x ∈ range (F.family (A.erase j) n (F.shiftHeights j h η ψ) l')) :
    x ∉ circleSet F.lower := by
  obtain ⟨-, ⟨-, rfl⟩ | ⟨hl, m, rfl⟩⟩ := hs.eq_or_eq_of_mem hx hx'
  · refine F.dual_near_notMem_lower ⟨by norm_num, by norm_num⟩ fun a ha => ?_
    have hw := hs.small.abs_windAngle_sub_lt (i := j) (t := -3 / 4) (by norm_num)
    rw [turnShift, turns_half, mul_zero, sub_zero] at hw
    have := F.near_gap j a _ ha 0
    simp only [Int.cast_zero, zero_mul, sub_zero] at this
    linarith
  · exact hs.notMem_lower l hl m

/-- **The two families are transverse.** -/
theorem crosses : CurveFamily.Crosses (F.family A n h)
    (F.family (A.erase j) n (F.shiftHeights j h η ψ)) := by
  have hsm : ∀ {B : Finset (Fin k)} {g : Fin d → ℝ → ℝ}, F.IsSmallTranslate n g → ∀ l,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => F.family B n g l (Circle.exp θ) := fun hg l =>
    ((F.isSmoothEmbedding_family _ n (hg.contDiff l) (hg.periodic l)
      (hg.abs_lt l)).contMDiff.comp contMDiff_circleExp).of_le (by simp)
  intro l l' u v he
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain ⟨t, rfl⟩ := Circle.exp_surjective v
  obtain ⟨rfl, hcases⟩ := hs.eq_or_eq_of_mem ⟨_, rfl⟩ ⟨_, he.symm⟩
  have hh := hs.small
  rcases hcases with ⟨rfl, hx⟩ | ⟨hl, -⟩
  · -- the wound circle is a graph over the height
    obtain ⟨w, hwd⟩ : ∃ w, HasDerivAt (F.windAngle n h j) w (-3 / 4) :=
      ⟨_, (hh.differentiableAt_windAngle (i := j) (t := -3 / 4) (by norm_num)).hasDerivAt⟩
    obtain ⟨σ, r, hr, hσ, hvel⟩ := exists_velocity_of_path (F.isBand_dual j)
      (hsm hh (F.idx j)) ((hh.isCurveFamily A).injective (F.idx j))
      ((hh.isCurveFamily A).velocity_ne_zero (F.idx j))
      (q := fun x => (F.windAngle n h j x, x)) (v := (w, 1)) (t := -3 / 4) (by norm_num)
      (hwd.prodMk (hasDerivAt_id _)) (by simp) (by
        filter_upwards [Ioo_mem_nhds (a := (-39 / 40 : ℝ)) (b := 39 / 40) (by norm_num)
          (by norm_num)] with x hx
        exact (hh.dual_mem_family_iff hs.mem (p := (F.windAngle n h j x, x))
          (abs_lt.2 ⟨by linarith [hx.1], hx.2⟩)).2 ⟨0, by simp⟩)
    obtain rfl := (hh.isCurveFamily A).injective (F.idx j) (hσ.trans hx.symm)
    have hev : ∀ᶠ x in 𝓝 t, F.family (A.erase j) n (F.shiftHeights j h η ψ) (F.idx j)
        (Circle.exp x) = F.dual j (x, -3 / 4) := Eventually.of_forall hs.erase_idx_exp
    rw [hvel, (F.isBand_dual j).velocity_eq (hsm hs.small_shift _)
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (-3 / 4 : ℝ))) hev]
    have hp : bandDeriv (F.dual j) (id t, -3 / 4) =
        bandDeriv (F.dual j) (F.windAngle n h j (-3 / 4), -3 / 4) := by
      rw [hs.erase_idx_exp] at he
      obtain ⟨-, m, hm⟩ := (F.isBand_dual j).injective (t, -3 / 4)
        (F.windAngle n h j (-3 / 4), -3 / 4) (by norm_num) (by norm_num) (he.symm.trans hx)
      simp only at hm
      rw [id, show t = F.windAngle n h j (-3 / 4) + m * (2 * π) by linarith]
      exact (F.isBand_dual j).bandDeriv_periodic_int _ _ _
    rw [hp, map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul]
    exact mul_ne_zero hr ((F.isBand_dual j).im_conj_mul_ne_zero (by norm_num) (by simp))
  · have hB := F.isBand_windBand A n l'
    rw [hs.erase_exp hl, F.family_exp A n (hh.periodic l')] at he
    have hlt := hs.small_shift.abs_lt l' t
    rw [F.shiftHeights_of_ne hl] at hlt
    obtain ⟨h2, m, hm⟩ := hB.injective (t, _) (s, h l' s) hlt (hh.abs_lt l' s) he.symm
    simp only at h2 hm
    have hst : s = t + ((-m : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
    have hsin : Real.sin (s - ψ) = 0 := by
      rw [hst, (hh.periodic l').int_mul (-m) t, add_eq_left, mul_eq_zero,
        or_iff_right hs.ne_zero] at h2
      rw [hst, add_sub_right_comm, Real.sin_add_int_mul_two_pi, h2]
    have hev : ∀ᶠ x in 𝓝 s, F.family (A.erase j) n (F.shiftHeights j h η ψ) l' (Circle.exp x) =
        F.windBand A n l' (x, h l' x + η * Real.sin (x - ψ)) :=
      Eventually.of_forall (hs.erase_exp hl)
    have hts : Circle.exp t = Circle.exp s := Circle.exp_eq_exp.2 ⟨m, by linarith⟩
    have hd := ((hh.contDiff l').differentiable (by simp) s).hasDerivAt
    rw [hts, hB.velocity_eq (hsm hh l') ((hasDerivAt_id s).prodMk hd)
        (Eventually.of_forall fun x => F.family_exp A n (hh.periodic l') x),
      hB.velocity_eq (hsm hs.small_shift l') ((hasDerivAt_id s).prodMk
        (hd.add (((hasDerivAt_id s).sub_const ψ).sin.const_mul η))) hev]
    simp only [id, hsin, mul_zero, add_zero, mul_one, Pi.add_apply]
    refine hB.im_conj_mul_ne_zero (p := (s, h l' s)) (hh.abs_lt l' s) ?_
    have hc : Real.cos (s - ψ) ≠ 0 := fun hc => by
      have := Real.sin_sq_add_cos_sq (s - ψ)
      rw [hc, hsin] at this
      norm_num at this
    simpa using mul_ne_zero hs.ne_zero hc

/-- The distinguished point is on both tori. -/
theorem thetaPoint_mem : F.thetaPoint A j n h ψ ∈ torus (range ∘ F.family A n h) ∩
    torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)) := by
  refine ⟨⟨_, fun l => ?_, rfl⟩, ⟨_, fun l => ?_, rfl⟩⟩ <;>
    simp only [comp_apply] <;> split_ifs with hl
  · subst hl
    exact (hs.small.dual_mem_family_iff hs.mem
      (p := (F.windAngle n h j (-3 / 4), -3 / 4)) (by norm_num)).2 ⟨0, by simp⟩
  · exact ⟨_, F.family_exp A n (hs.small.periodic l) _⟩
  · subst hl
    exact ⟨_, hs.erase_idx_exp _⟩
  · refine ⟨_, (hs.erase_exp hl (F.thetaAngle A n ψ l)).trans ?_⟩
    rw [thetaAngle]
    split_ifs <;> simp

/-- **The triple diagram** of the lower circles and the windings of `A` and `A - j`. -/
def triple (hd : 0 < d) (hA : IsPreconnected (circleSet (F.family A n h))ᶜ)
    (hA' : IsPreconnected (circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ)))ᶜ) :
    MultiDiagram 3 where
  two_le := by norm_num
  genus := d
  k := 1
  d := d
  d_add_one := rfl
  d_pos := hd
  Surface := X
  nonemptySurface := ⟨F.z⟩
  isOfType := F.isOfType
  curve := ![F.lower, F.family A n h, F.family (A.erase j) n (F.shiftHeights j h η ψ)]
  w := fun _ => F.z
  curve_isSmoothEmbedding := by
    intro i
    fin_cases i
    exacts [F.lower_isSmoothEmbedding,
      fun l => F.isSmoothEmbedding_family _ n (hs.small.contDiff l) (hs.small.periodic l)
        (hs.small.abs_lt l),
      fun l => F.isSmoothEmbedding_family _ n (hs.small_shift.contDiff l)
        (hs.small_shift.periodic l) (hs.small_shift.abs_lt l)]
  curve_disjoint := by
    intro i
    fin_cases i
    exacts [F.lower_disjoint, F.disjoint_family _ n hs.small.abs_lt,
      F.disjoint_family _ n hs.small_shift.abs_lt]
  transverse := by
    have hflip : ∀ {x y : ℂ}, ((starRingEnd ℂ) x * y).im ≠ 0 → ((starRingEnd ℂ) y * x).im ≠ 0 :=
      fun h => by
        rw [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
        exact fun h' => h (by linarith)
    have h01 := hs.small.crosses_lower_family A
    have h02 := hs.small_shift.crosses_lower_family (A.erase j)
    intro i i' hii m m' s u he
    fin_cases i <;> fin_cases i'
    exacts [absurd rfl hii, h01 m m' s u he, h02 m m' s u he, hflip (h01 m' m u s he.symm),
      absurd rfl hii, hs.crosses m m' s u he, hflip (h02 m' m u s he.symm),
      hflip (hs.crosses m' m u s he.symm), absurd rfl hii]
  no_triple_point := by
    intro i i' i'' h₁ h₂ h₃ m m' m''
    have key : ∀ m m' m'' x, x ∈ range (F.lower m) → x ∈ range (F.family A n h m') →
        x ∉ range (F.family (A.erase j) n (F.shiftHeights j h η ψ) m'') :=
      fun m m' m'' x hl hb hc => hs.notMem_lower_of_mem hb hc (mem_iUnion.2 ⟨m, hl⟩)
    refine eq_empty_of_forall_notMem fun x hx => ?_
    fin_cases i <;> fin_cases i' <;> fin_cases i''
    all_goals first
      | exact absurd rfl h₁
      | exact absurd rfl h₂
      | exact absurd rfl h₃
      | exact key _ _ _ x hx.1.1 hx.1.2 hx.2
      | exact key _ _ _ x hx.1.1 hx.2 hx.1.2
      | exact key _ _ _ x hx.1.2 hx.1.1 hx.2
      | exact key _ _ _ x hx.1.2 hx.2 hx.1.1
      | exact key _ _ _ x hx.2 hx.1.1 hx.1.2
      | exact key _ _ _ x hx.2 hx.1.2 hx.1.1
  w_injective := injective_of_subsingleton _
  w_notMem := fun _ i => by
    fin_cases i
    exacts [F.z_notMem_lower, F.z_notMem_family hs.small.abs_lt,
      F.z_notMem_family hs.small_shift.abs_lt]
  component := by
    intro i p hp
    refine ⟨0, ?_, fun m _ => Subsingleton.elim _ _⟩
    have hw : ∀ C : Set X, IsPreconnected Cᶜ → p ∉ C → F.z ∉ C →
        F.z ∈ connectedComponentIn Cᶜ p := fun C hC hp hq =>
      hC.subset_connectedComponentIn hp subset_rfl hq
    fin_cases i
    exacts [hw _ F.lower_isPreconnected hp F.z_notMem_lower,
      hw _ hA hp (F.z_notMem_family hs.small.abs_lt),
      hw _ hA' hp (F.z_notMem_family hs.small_shift.abs_lt)]

end IsThetaShift

end WindFrame

end FloerTheory.TorsionNonvanishing

end
