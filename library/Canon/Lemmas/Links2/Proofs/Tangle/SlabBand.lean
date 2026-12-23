/-
Slab bands and framed tangles in a box.
-/
import Canon.Lemmas.Tangle.SkeletonLink
import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabField
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabMap
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabSegment
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabStraightening

/-!
# Slab bands are framed tangles in a box

A slab band, `Canon.IsSlabBand`, is a tuple of curves with fields between the planes at the heights
`0` and `1`; a framed tangle, `FramedTangleB`, is such a tuple in a box. In Euclidean coordinates
the two agree as follows.

* A framed tangle in a box of height `1` is a slab band exactly when no arc is horizontal at an end
  and its ends are numbered from left to right on each face.
* A slab band comes from a framed tangle exactly when its ends lie in the plane `y = 0`, carry the
  vector `(0, -1, 0)` and all its points satisfy `0 < x` and `|y| < 1`.
* Every slab band is homotopic to one that comes from a framed tangle.

## Main statements

* `Published2.Links.SlabBand.isSlabBand_iff`, `Published2.Links.SlabBand.exists_isSlabBand`
* `Published2.Links.SlabBand.exists_eqOn_iff`
* `Published2.Links.SlabBand.exists_slabHomotopic`
-/

noncomputable section

open Canon Set Function
open scoped ContDiff

namespace Published2.Links.SlabBand

open TangleB (tripleOfEuclid)

variable {n m a l : ℕ}

/-- The components of a framed tangle, in Euclidean coordinates. -/
def strand (T : FramedTangleB a l) : Fin a ⊕ Fin l → ℝ → EuclideanSpace ℝ (Fin 3)
  | .inl i, t => tripleOfEuclid.symm (T.arc i t)
  | .inr j, t => tripleOfEuclid.symm (T.circle j t)

/-- The framing of a framed tangle, in Euclidean coordinates. -/
def field (T : FramedTangleB a l) : Fin a ⊕ Fin l → ℝ → EuclideanSpace ℝ (Fin 3)
  | .inl i, t => tripleOfEuclid.symm (T.arcFrame i t)
  | .inr j, t => tripleOfEuclid.symm (T.circleFrame j t)

/-- The end `b` of the `i`-th arc. -/
def endPoint (T : FramedTangleB a l) (p : Fin a × Fin 2) : ℝ × ℝ × ℝ :=
  T.arc p.1 ((p.2 : ℕ) : ℝ)

/-- The components of a framed tangle are smooth. -/
theorem contDiff_strand (T : FramedTangleB a l) (c : Fin a ⊕ Fin l) :
    ContDiff ℝ ∞ (strand T c) := by
  rcases c with i | j
  · exact tripleOfEuclid.symm.contDiff.comp (T.arc_contDiff i)
  · exact tripleOfEuclid.symm.contDiff.comp (T.circle_contDiff j)

/-- The framing of a framed tangle is smooth. -/
theorem contDiff_field (T : FramedTangleB a l) (c : Fin a ⊕ Fin l) :
    ContDiff ℝ ∞ (field T c) := by
  rcases c with i | j
  · exact tripleOfEuclid.symm.contDiff.comp (T.arcFrame_contDiff i)
  · exact tripleOfEuclid.symm.contDiff.comp (T.circleFrame_contDiff j)

/-- The velocity of a component of a framed tangle, in Euclidean coordinates. -/
theorem derivWithin_strand (T : FramedTangleB a l) (c : Fin a ⊕ Fin l) {t : ℝ}
    (ht : t ∈ slabTimes c) : derivWithin (strand T c) (slabTimes c) t =
      tripleOfEuclid.symm (Sum.elim (fun i => deriv (T.arc i) t) (fun j => deriv (T.circle j) t)
        c) := by
  rw [(((contDiff_strand T c).differentiable (by simp)) t).derivWithin
    (uniqueDiffOn_slabTimes c t ht)]
  rcases c with i | j
  · exact TangleB.deriv_tripleOfEuclid_symm_comp (T.arc_contDiff i) t
  · exact TangleB.deriv_tripleOfEuclid_symm_comp (T.circle_contDiff j) t

/-- The Euclidean point with given coordinates. -/
theorem symm_apply (p : ℝ × ℝ × ℝ) : (tripleOfEuclid.symm p) = !₂[p.1, p.2.1, p.2.2] := rfl

/-- A function that is differentiable at an end of the unit interval and positive inside it, and
vanishes at the end, does not decrease from there. -/
theorem zero_le_endDir_mul_deriv {f : ℝ → ℝ} (b : Fin 2) (hf : DifferentiableAt ℝ f ((b : ℕ) : ℝ))
    (h0 : f ((b : ℕ) : ℝ) = 0) (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < f t) :
    0 ≤ endDir b * deriv f ((b : ℕ) : ℝ) := by
  have hg : HasDerivAt (fun s : ℝ => f (((b : ℕ) : ℝ) + endDir b * s))
      (endDir b * deriv f ((b : ℕ) : ℝ)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => ((b : ℕ) : ℝ) + endDir b * s) (endDir b) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (endDir b)).const_add ((b : ℕ) : ℝ)
    have h2 : HasDerivAt f (deriv f ((b : ℕ) : ℝ)) (((b : ℕ) : ℝ) + endDir b * 0) := by
      simpa using hf.hasDerivAt
    exact (h2.comp 0 h1).congr_deriv (mul_comm _ _)
  refine ge_of_tendsto (hg.tendsto_slope_zero_right) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
  have hmem : ((b : ℕ) : ℝ) + endDir b * s ∈ Ioo (0 : ℝ) 1 := by
    fin_cases b <;> simp [endDir] <;> constructor <;> linarith [hs.1, hs.2]
  simp only [zero_add, mul_zero, add_zero, h0, sub_zero, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 hs.1.le) (hpos _ hmem).le

/-- The ends of a framed tangle lie on the two segments. -/
theorem endPoint_mem (T : FramedTangleB a l) (p : Fin a × Fin 2) :
    endPoint T p ∈ TangleB.endLines T.width T.height := by
  obtain ⟨i, b⟩ := p
  fin_cases b
  · simpa [endPoint] using T.arc_zero_mem i
  · simpa [endPoint] using T.arc_one_mem i

/-- A nonzero triple and a triple that is no multiple of it are independent in Euclidean space. -/
theorem linearIndependent_symm {v w : ℝ × ℝ × ℝ} (hv : v ≠ 0) (h : ∀ r : ℝ, w ≠ r • v) :
    LinearIndependent ℝ ![tripleOfEuclid.symm v, tripleOfEuclid.symm w] := by
  refine (LinearIndependent.pair_iff' (by simpa using hv)).2 fun r hr => h r ?_
  rw [← map_smul] at hr
  exact (tripleOfEuclid.symm.injective hr).symm

/-- A framed tangle in a box of height `1` is a slab band with the ends numbered by `e` exactly when
no arc is horizontal at an end and `e` numbers the ends on the lower and on the upper face in the
order of their first coordinates. -/
theorem isSlabBand_iff (T : FramedTangleB a l) (hT : T.height = 1)
    (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m) :
    IsSlabBand e (strand T) (field T) ↔
      (∀ i (b : Fin 2), (deriv (T.arc i) ((b : ℕ) : ℝ)).2.2 ≠ 0) ∧
        IsEndNumbering (fun p => decide ((endPoint T p).2.2 = 1)) (fun p => (endPoint T p).1)
          e := by
  have hb : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> simp
  have hends := endPoint_mem T
  have hder : ∀ i (b : Fin 2),
      derivWithin (strand T (.inl i)) (Icc (0 : ℝ) 1) ((b : ℕ) : ℝ) 2 =
        (deriv (T.arc i) ((b : ℕ) : ℝ)).2.2 := fun i b => by
    have h := derivWithin_strand T (.inl i) (hb b)
    rw [show derivWithin (strand T (.inl i)) (Icc (0 : ℝ) 1) ((b : ℕ) : ℝ) = _ from h, symm_apply]
    simp
  constructor
  · intro h
    refine ⟨fun i b h0 => ?_, fun p => ?_, fun j k hjk => ?_, fun j k hjk => ?_⟩
    · have := h.transverse i b
      rw [hder, h0] at this
      simp at this
    · have h1 := h.end_height p.1 p.2
      rw [tangleBoundaryPoint_two] at h1
      have h2 : (endPoint T p).2.2 = if (e p).isRight then (1 : ℝ) else 0 := by
        simpa [strand, symm_apply, endPoint] using h1
      cases h3 : (e p).isRight <;> simp [h2, h3]
    · simpa [strand, symm_apply] using! h.bottom_strictMono hjk
    · simpa [strand, symm_apply] using! h.top_strictMono hjk
  · rintro ⟨htr, hnum⟩
    exact
      { smooth := fun c => (contDiff_strand T c).contDiffOn
        smooth_field := fun c => (contDiff_field T c).contDiffOn
        periodic := fun j t => congrArg tripleOfEuclid.symm (T.circle_periodic j t)
        periodic_field := fun j t => congrArg tripleOfEuclid.symm (T.circleFrame_periodic j t)
        independent := fun c t ht => by
          rw [derivWithin_strand T c ht]
          rcases c with i | j
          · exact linearIndependent_symm (T.arc_deriv_ne_zero i t ht)
              (T.arcFrame_not_tangent i t ht)
          · exact linearIndependent_symm (T.circle_deriv_ne_zero j t)
              (T.circleFrame_not_tangent j t)
        eq_imp := fun c d s hs t ht h => by
          rcases c with i | i <;> rcases d with j | j
          · obtain ⟨rfl, rfl⟩ := T.arc_injective i j s hs t ht (tripleOfEuclid.symm.injective h)
            exact ⟨rfl, .inl rfl⟩
          · exact absurd (tripleOfEuclid.symm.injective h) (T.arc_ne_circle i j s hs t)
          · exact absurd (tripleOfEuclid.symm.injective h).symm (T.arc_ne_circle j i t ht s)
          · have hper : ∀ k x, T.circle k (Int.fract x) = T.circle k x := fun k x => by
              rw [Int.fract]
              simpa using (T.circle_periodic k).sub_int_mul_eq (x := x) ⌊x⌋
            obtain ⟨rfl, hf⟩ := T.circle_injective i j (Int.fract s)
              ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ (Int.fract t)
              ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
              (by rw [hper, hper]; exact tripleOfEuclid.symm.injective h)
            obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 hf.symm
            exact ⟨rfl, .inr ⟨⟨i, rfl⟩, k, by linarith⟩⟩
        arc_mem_slab := fun i t ht => by
          obtain ⟨-, -, -, -, h5, h6⟩ := T.arc_mem_openBox i t ht
          simpa [strand, symm_apply] using! And.intro h5 (hT ▸ h6)
        circle_mem_slab := fun j t => by
          obtain ⟨-, -, -, -, h5, h6⟩ := T.circle_mem_openBox j t
          simpa [strand, symm_apply] using! And.intro h5 (hT ▸ h6)
        end_height := fun i b => by
          rw [tangleBoundaryPoint_two, hnum.isRight_eq]
          obtain ⟨-, -, -, h⟩ := hends (i, b)
          rw [hT] at h
          have : strand T (.inl i) ((b : ℕ) : ℝ) 2 = (endPoint T (i, b)).2.2 := by
            simp [strand, symm_apply, endPoint]
          rw [this]
          rcases h with h | h <;> simp [h]
        bottom_strictMono := fun j k hjk => by
          simpa [strand, symm_apply] using! hnum.bottom_strictMono hjk
        top_strictMono := fun j k hjk => by
          simpa [strand, symm_apply] using! hnum.top_strictMono hjk
        transverse := fun i b => by
          rw [hder]
          have hd : HasDerivAt (fun t => (T.arc i t).2.2) (deriv (T.arc i) ((b : ℕ) : ℝ)).2.2
              ((b : ℕ) : ℝ) :=
            ((T.arc_contDiff i).differentiable (by simp) _).hasDerivAt.hasFDerivAt.snd.snd
              |>.hasDerivAt.congr_deriv (by simp)
          have hf := (hd.sub_const (endPoint T (i, b)).2.2).const_mul (faceSign (e (i, b)))
          have hz0 := hnum.isRight_eq (i, b)
          obtain ⟨-, -, -, hz1⟩ := hends (i, b)
          rw [hT] at hz1
          have h0 := zero_le_endDir_mul_deriv b hf.differentiableAt (by simp [endPoint])
            fun t ht => by
              obtain ⟨-, -, -, -, h5, h6⟩ := T.arc_mem_openBox i t ht
              rw [hT] at h6
              rcases hz1 with hz1 | hz1 <;> rcases he : e (i, b) with q | q <;>
                simp [he, hz1, faceSign] at hz0 ⊢ <;> linarith
          rw [hf.deriv] at h0
          refine lt_of_le_of_ne (by linarith) (Ne.symm ?_)
          have h1 := left_ne_zero_of_mul_eq_one (endDir_mul_self b)
          have h2 := left_ne_zero_of_mul_eq_one (faceSign_mul_self (e (i, b)))
          exact mul_ne_zero h2 (mul_ne_zero h1 (htr i b))
        end_field := fun i b => by
          fin_cases b <;> simp [field, symm_apply, T.arcFrame_zero, T.arcFrame_one] }

/-- The ends of a framed tangle in a box of height `1` with no arc horizontal at an end can be
numbered so that it is a slab band. -/
theorem exists_isSlabBand (T : FramedTangleB a l) (hT : T.height = 1)
    (htr : ∀ i (b : Fin 2), (deriv (T.arc i) ((b : ℕ) : ℝ)).2.2 ≠ 0) :
    ∃ (n m : ℕ) (e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m), IsSlabBand e (strand T) (field T) := by
  obtain ⟨n, m, e, he⟩ := exists_isEndNumbering (ι := Fin a × Fin 2)
    (top := fun p => decide ((endPoint T p).2.2 = 1)) (X := fun p => (endPoint T p).1) <| by
      intro p q htop hX
      obtain ⟨-, -, hp, hp'⟩ := endPoint_mem T p
      obtain ⟨-, -, hq, hq'⟩ := endPoint_mem T q
      rw [hT] at hp' hq'
      have hz : (endPoint T p).2.2 = (endPoint T q).2.2 := by
        rcases hp' with h | h <;> rcases hq' with h' | h' <;> simp [h, h'] at htop ⊢
      have hb : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> simp
      obtain ⟨h1, h2⟩ := T.arc_injective p.1 q.1 _ (hb p.2) _ (hb q.2)
        (Prod.ext hX (Prod.ext (hp.trans hq.symm) hz))
      exact Prod.ext h1 (Fin.ext (by exact_mod_cast h2))
  exact ⟨n, m, e, (isSlabBand_iff T hT e).2 ⟨htr, he⟩⟩

variable {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A slab band is bounded. -/
theorem exists_bound (h : IsSlabBand e γ W) :
    ∃ w : ℝ, 0 < w ∧ ∀ c, ∀ t ∈ slabTimes c, ‖γ c t‖ < w := by
  have hc : IsCompact (⋃ c, (fun t => ‖γ c t‖) '' Icc (0 : ℝ) 1) := isCompact_iUnion fun c =>
    isCompact_Icc.image_of_continuousOn
      ((h.smooth c).continuousOn.mono (Icc_subset_slabTimes c)).norm
  obtain ⟨B, hB⟩ := hc.bddAbove
  have hB' : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, ‖γ c t‖ < max B 0 + 1 := fun c t ht =>
    (hB (mem_iUnion.2 ⟨c, t, ht, rfl⟩)).trans_lt ((le_max_left B 0).trans_lt (lt_add_one _))
  refine ⟨max B 0 + 1, by positivity, fun c t ht => ?_⟩
  rcases c with i | j
  · exact hB' _ t ht
  · have hper : γ (.inr j) (Int.fract t) = γ (.inr j) t := by
      rw [Int.fract]
      simpa using (h.periodic j).sub_int_mul_eq (x := t) ⌊t⌋
    rw [← hper]
    exact hB' _ _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

/-- A slab band comes from a framed tangle in a box of height `1` exactly when its ends lie in the
plane `y = 0` and carry the vector `(0, -1, 0)` and all its points satisfy `0 < x` and `|y| < 1`. -/
theorem exists_eqOn_iff (h : IsSlabBand e γ W) :
    (∃ T : FramedTangleB a l, T.height = 1 ∧
        ∀ c, ∀ t ∈ slabTimes c, strand T c t = γ c t ∧ field T c t = W c t) ↔
      (∀ i (b : Fin 2), γ (.inl i) ((b : ℕ) : ℝ) 1 = 0 ∧ W (.inl i) ((b : ℕ) : ℝ) = sightVector) ∧
        ∀ c, ∀ t ∈ slabTimes c, 0 < γ c t 0 ∧ |γ c t 1| < 1 := by
  have hb : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> simp
  constructor
  · rintro ⟨T, hT, hTe⟩
    have hends := endPoint_mem T
    refine ⟨fun i b => ⟨?_, ?_⟩, fun c t ht => ?_⟩
    · rw [← (hTe (.inl i) _ (hb b)).1]
      simpa [strand, symm_apply] using! (hends (i, b)).2.2.1
    · rw [← (hTe (.inl i) _ (hb b)).2]
      fin_cases b <;> simp [field, symm_apply, T.arcFrame_zero, T.arcFrame_one, sightVector]
    · rw [← (hTe c t ht).1]
      rcases c with i | j
      · by_cases hI : t ∈ Ioo (0 : ℝ) 1
        · obtain ⟨h1, -, h3, h4, -⟩ := T.arc_mem_openBox i t hI
          simpa [strand, symm_apply, abs_lt] using! And.intro h1 ⟨h3, h4⟩
        · obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
            rcases ht.1.eq_or_lt with h0 | h0
            · exact ⟨0, by simp [← h0]⟩
            · exact ⟨1, by simpa using le_antisymm ht.2 (not_lt.1 fun h1 => hI ⟨h0, h1⟩)⟩
          obtain ⟨h1, -, h3, -⟩ := hends (i, b)
          simpa [strand, symm_apply, show (T.arc i ((b : ℕ) : ℝ)).2.1 = 0 from h3] using! h1
      · obtain ⟨h1, -, h3, h4, -⟩ := T.circle_mem_openBox j t
        simpa [strand, symm_apply, abs_lt] using! And.intro h1 ⟨h3, h4⟩
  · rintro ⟨hend, hbox⟩
    obtain ⟨w, hw, hbd⟩ := exists_bound h
    have hγw : ∀ c, ∀ t ∈ slabTimes c, γ c t 0 < w := fun c t ht =>
      (le_abs_self _).trans_lt ((PiLp.norm_apply_le (γ c t) 0).trans_lt (hbd c t ht))
    choose f hf hfe using fun i => exists_contDiff_eqOn_Icc zero_lt_one (h.smooth (.inl i))
    choose g hg hge using fun i => exists_contDiff_eqOn_Icc zero_lt_one (h.smooth_field (.inl i))
    have hsmooth : ∀ j, ContDiff ℝ ∞ (γ (.inr j)) := fun j => contDiffOn_univ.1 (h.smooth (.inr j))
    have hd : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
        deriv (f i) t = derivWithin (γ (.inl i)) (Icc (0 : ℝ) 1) t := fun i t ht => by
      rw [← ((hf i).differentiable (by simp) t).derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
      exact derivWithin_congr (hfe i) (hfe i ht)
    have hmem : ∀ i (b : Fin 2), tripleOfEuclid (f i ((b : ℕ) : ℝ)) ∈ TangleB.endLines w 1 :=
      fun i b => by
        rw [hfe i (hb b)]
        have h2 := h.end_height i b
        rw [tangleBoundaryPoint_two] at h2
        refine ⟨(hbox (.inl i) _ (hb b)).1, hγw _ _ (hb b), (hend i b).1, ?_⟩
        cases h3 : (e (i, b)).isRight
        · exact .inl (by simpa [h3] using! h2)
        · exact .inr (by simpa [h3] using! h2)
    have hframe : ∀ i (b : Fin 2), tripleOfEuclid (g i ((b : ℕ) : ℝ)) = (0, -1, 0) := fun i b => by
      rw [hge i (hb b), (hend i b).2, sightVector, TangleB.tripleOfEuclid_vec]
    have hd' : ∀ j t, deriv (γ (.inr j)) t = derivWithin (γ (.inr j)) univ t := fun j t => by
      rw [derivWithin_univ]
    refine ⟨{
      width := w
      height := 1
      width_pos := hw
      height_pos := one_pos
      arc := fun i t => tripleOfEuclid (f i t)
      circle := fun j t => tripleOfEuclid (γ (.inr j) t)
      arcFrame := fun i t => tripleOfEuclid (g i t)
      circleFrame := fun j t => tripleOfEuclid (W (.inr j) t)
      arc_contDiff := fun i => tripleOfEuclid.contDiff.comp (hf i)
      circle_contDiff := fun j => tripleOfEuclid.contDiff.comp (hsmooth j)
      circle_periodic := fun j t => congrArg tripleOfEuclid (h.periodic j t)
      arc_deriv_ne_zero := fun i t ht h0 => by
        rw [TangleB.deriv_tripleOfEuclid_comp (hf i), hd i t ht] at h0
        exact h.deriv_ne_zero (.inl i) ht (tripleOfEuclid.map_eq_zero_iff.1 h0)
      circle_deriv_ne_zero := fun j t h0 => by
        rw [TangleB.deriv_tripleOfEuclid_comp (hsmooth j), hd'] at h0
        exact h.deriv_ne_zero (.inr j) (mem_univ t) (tripleOfEuclid.map_eq_zero_iff.1 h0)
      arc_injective := fun i i' t ht t' ht' h0 => by
        have h1 := tripleOfEuclid.injective h0
        rw [hfe i ht, hfe i' ht'] at h1
        obtain ⟨h2, h3 | ⟨⟨j, hj⟩, -⟩⟩ := h.eq_imp (.inl i) (.inl i') t ht t' ht' h1
        · exact ⟨Sum.inl_injective h2, h3⟩
        · simp at hj
      circle_injective := fun j j' t ht t' ht' h0 => by
        obtain ⟨h2, h3 | ⟨-, k, hk⟩⟩ := h.eq_imp (.inr j) (.inr j') t (mem_univ t) t' (mem_univ t')
          (tripleOfEuclid.injective h0)
        · exact ⟨Sum.inr_injective h2, h3⟩
        · refine ⟨Sum.inr_injective h2, ?_⟩
          have hk' : |(k : ℝ)| < 1 := abs_lt.2
            ⟨by linarith [ht.2, ht'.1], by linarith [ht.1, ht'.2]⟩
          have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk')
          simp [hk, hk0]
      arc_ne_circle := fun i j t ht t' h0 => by
        have h1 := tripleOfEuclid.injective h0
        rw [hfe i ht] at h1
        simpa using (h.eq_imp (.inl i) (.inr j) t ht t' (mem_univ t') h1).1
      arc_mem_openBox := fun i t ht => by
        have ht' := Ioo_subset_Icc_self ht
        have h1 := hbox (.inl i) t ht'
        have h2 := h.arc_mem_slab i t ht
        rw [hfe i ht']
        exact ⟨h1.1, hγw _ t ht', (abs_lt.1 h1.2).1, (abs_lt.1 h1.2).2, h2.1, h2.2⟩
      circle_mem_openBox := fun j t => by
        have h1 := hbox (.inr j) t (mem_univ t)
        have h2 := h.circle_mem_slab j t
        exact ⟨h1.1, hγw (.inr j) t (mem_univ t), (abs_lt.1 h1.2).1, (abs_lt.1 h1.2).2, h2.1, h2.2⟩
      arc_zero_mem := fun i => by simpa using hmem i 0
      arc_one_mem := fun i => by simpa using hmem i 1
      arcFrame_not_tangent := fun i t ht r h0 => by
        rw [TangleB.deriv_tripleOfEuclid_comp (hf i), hd i t ht, ← map_smul, hge i ht] at h0
        exact h.ne_smul (.inl i) ht r (tripleOfEuclid.injective h0)
      arcFrame_zero := fun i => by simpa using hframe i 0
      arcFrame_one := fun i => by simpa using hframe i 1
      arcFrame_contDiff := fun i => tripleOfEuclid.contDiff.comp (hg i)
      circleFrame_not_tangent := fun j t r h0 => by
        rw [TangleB.deriv_tripleOfEuclid_comp (hsmooth j), hd', ← map_smul] at h0
        exact h.ne_smul (.inr j) (mem_univ t) r (tripleOfEuclid.injective h0)
      circleFrame_periodic := fun j t => congrArg tripleOfEuclid (h.periodic_field j t)
      circleFrame_contDiff := fun j => tripleOfEuclid.contDiff.comp
        (contDiffOn_univ.1 (h.smooth_field (.inr j))) }, rfl, fun c t ht => ?_⟩
    rcases c with i | j
    · exact ⟨by simp [strand, hfe i ht], by simp [field, hge i ht]⟩
    · exact ⟨by simp [strand], by simp [field]⟩

/-- A slab band stays one when its field is multiplied by a positive number. -/
theorem smul_field (h : IsSlabBand e γ W) {r : ℝ} (hr : 0 < r) :
    IsSlabBand e γ fun c t => r • W c t :=
  { h with
    smooth_field := fun c => (h.smooth_field c).const_smul r
    periodic_field := fun i t => congrArg (r • ·) (h.periodic_field i t)
    independent := fun c t ht => LinearIndependent.pair_iff.2 fun x y he => by
      have := LinearIndependent.pair_iff.1 (h.independent c t ht) x (y * r) (by
        rw [mul_smul]
        exact he)
      exact ⟨this.1, (mul_eq_zero.1 this.2).resolve_right hr.ne'⟩
    end_field := fun i b => by simpa [hr, hr.ne'] using h.end_field i b }

/-- A slab band is homotopic to the one with its field multiplied by a positive number. -/
theorem homotopic_smul_field (h : IsSlabBand e γ W) {r : ℝ} (hr : 0 < r) :
    SlabHomotopic e (γ, W) (γ, fun c t => r • W c t) := by
  refine .of_fields h (smul_field h hr) fun c t ht u hu => ?_
  have hu' : 0 < (1 - u) + u * r := by nlinarith [hu.1, hu.2, mul_pos hu.1 hr]
  have := (smul_field h hu').independent c t ht
  rwa [add_smul, mul_smul] at this

/-- The combination of a point with the same point scaled and shifted horizontally. -/
theorem combo_slabShear (r s x : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (1 - r) • p + r • slabShear s s (fun _ => x) p =
      slabShear (1 - r + r * s) (1 - r + r * s) (fun _ => r * x) p := by
  ext j
  fin_cases j <;> simp [slabShear] <;> ring

/-- Scaling both horizontal coordinates and shifting the first one moves a slab band by a
homotopy. -/
theorem homotopic_slabShear (h : IsSlabBand e γ W) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    IsSlabBand e (fun c t => slabShear s s (fun _ => x) (γ c t)) (slabSqueeze s W) ∧
      SlabHomotopic e (γ, W) (fun c t => slabShear s s (fun _ => x) (γ c t), slabSqueeze s W) := by
  have hf : ∀ y v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (slabShear s s fun _ => x) y v = slabShear s s (fun _ => 0) v := fun y v => by
    rw [(hasFDerivAt_slabShear (differentiableAt_const _)).2]
    simp [slabShear]
  have hband : IsSlabBand e (fun c t => slabShear s s (fun _ => x) (γ c t)) (slabSqueeze s W) := by
    have e₂ : slabSqueeze s W = fun c t =>
        fderiv ℝ (slabShear s s fun _ => x) (γ c t) (W c t) :=
      funext fun c => funext fun t => (hf _ _).symm
    rw [e₂]
    exact h.map (fun c t _ => contDiffAt_slabShear contDiffAt_const contDiffAt_const contDiffAt_id
        contDiffAt_const) (fun c x => slabShear_two _ _ _ x)
      (fun c t _ => injective_fderiv_slabShear hs.ne' hs.ne' (differentiableAt_const _))
      (fun c d u _ t _ he => slabShear_injective hs.ne' hs.ne' _ he)
      ⟨fun p => rfl, fun j k hjk => by simpa [hs] using h.bottom_strictMono hjk,
        fun j k hjk => by simpa [hs] using h.top_strictMono hjk⟩
      fun i b => by simpa [hf, hs] using (h.end_field i b).2
  have hk : ∀ r ∈ Ioo (0 : ℝ) 1, 1 - r + r * s ≠ 0 := fun r hr =>
    (by nlinarith [hr.1, hr.2, mul_pos hr.1 hs] : 0 < 1 - r + r * s).ne'
  refine ⟨hband, .of_segment h hband (fun r hr c d u hu t ht he => ?_) fun c t ht r hr => ?_⟩
  · rw [combo_slabShear, combo_slabShear] at he
    exact h.eq_imp c d u hu t ht (slabShear_injective (hk r hr) (hk r hr) _ he)
  · have hd : derivWithin (fun t => slabShear s s (fun _ => x) (γ c t)) (slabTimes c) t =
        slabShear s s (fun _ => 0) (derivWithin (γ c) (slabTimes c) t) := by
      rw [← hf (γ c t)]
      exact ((hasFDerivAt_slabShear (differentiableAt_const _)).1.hasFDerivAt
        |>.comp_hasDerivWithinAt t ((h.smooth c).differentiableOn (by simp) t ht).hasDerivWithinAt
        |>.derivWithin (uniqueDiffOn_slabTimes c t ht))
    rw [hd, slabSqueeze, combo_slabShear, combo_slabShear]
    refine LinearIndependent.pair_iff.2 fun y z he =>
      LinearIndependent.pair_iff.1 (h.independent c t ht) y z
        (slabShear_injective (hk r hr) (hk r hr) (fun _ => r * 0) ?_)
    rw [show slabShear _ _ (fun _ => r * 0) (0 : EuclideanSpace ℝ (Fin 3)) = 0 by
      ext j; fin_cases j <;> simp [slabShear], ← he]
    ext j
    fin_cases j <;> simp [slabShear] <;> ring

/-- Every slab band is homotopic to one that is given by a framed tangle. -/
theorem exists_slabHomotopic (h : IsSlabBand e γ W) : ∃ T : FramedTangleB a l, T.height = 1 ∧
    IsSlabBand e (strand T) (field T) ∧ SlabHomotopic e (γ, W) (strand T, field T) := by
  obtain ⟨γ₁, W₁, h₁, hh₁⟩ := h.exists_straight
  obtain ⟨B, hB, hbd⟩ := exists_bound h₁.toIsSlabBand
  obtain ⟨hb₂, hh₂⟩ := homotopic_slabShear h₁.toIsSlabBand (inv_pos.2 hB) 1
  have hb₃ := smul_field hb₂ hB
  have hh₃ := homotopic_smul_field hb₂ hB
  obtain ⟨η, hη, hst⟩ := h₁.straight
  have h0 : ∀ c, ∀ t ∈ slabTimes c, ∀ j, |B⁻¹ * γ₁ c t j| < 1 := fun c t ht j => by
    rw [abs_mul, abs_of_pos (inv_pos.2 hB), inv_mul_lt_one₀ hB]
    exact (PiLp.norm_apply_le (γ₁ c t) j).trans_lt (hbd c t ht)
  obtain ⟨T, hT, hTe⟩ := (exists_eqOn_iff hb₃).2 <| by
    refine ⟨fun i b => ?_, fun c t ht => ?_⟩
    · obtain ⟨h1, h2⟩ := hst i b ((b : ℕ) : ℝ) (by simpa using hη)
      refine ⟨?_, ?_⟩
      · rw [slabShear_one, h1]
        rcases e (i, b) with j | j <;> simp [endLine, tangleBoundaryPoint]
      · rw [slabSqueeze, h2]
        ext j
        fin_cases j <;> simp [slabShear, sightVector, hB.ne']
    · simp only [slabShear_zero, slabShear_one]
      exact ⟨by linarith [(abs_lt.1 (h0 c t ht 0)).1], h0 c t ht 1⟩
  have hγ := fun c t ht => (hTe c t ht).1
  have hW := fun c t ht => (hTe c t ht).2
  exact ⟨T, hT, hb₃.congr hγ hW, hh₁.trans (hh₂.trans (hh₃.trans (.of_eqOn hb₃ hγ hW)))⟩

end Published2.Links.SlabBand
