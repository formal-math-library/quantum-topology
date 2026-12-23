/-
The feet of 1-handles may be moved to any places by an isotopy of the face.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.SupportedBalls
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Heights
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardFeet

/-!
# Moving the feet of 1-handles

Two relative 2-handlebodies built on `M_{s,t}` with the same number of 1-handles have isotopic
1-handles: an isotopy of the front face carries the feet of the first to those of the second.

## Main definitions

* `FurtherNotions.RelativeHandlebody.freePart s t h`: the part of the slab of height `h` off the feet of
  the handles of `M_{s,t}`.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.exists_isFaceIsotopy`: the isotopy of the feet.
* `FurtherNotions.RelativeHandlebody.Handlebody.exists_isIsotopic`: it carries the 2-handles along.
-/

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The part of the slab of height `h` off the feet of `s` handles on its floor and of `t` handles
on its ceiling. -/
def freePart (s t : ℕ) (h : ℝ) : Set Space :=
  slab h \ (balls (standardFeet s 0) ∪ balls (standardFeet t h))

/-- The point with the third coordinate of `p` replaced by `z`. -/
def atHeight (p : Space) (z : ℝ) : Space :=
  !₂[p 0, p 1, z]

/-- A ball of a standard foot contains with a point all points of the same vertical line that are
nearer to the plane of the centres. -/
theorem atHeight_mem_balls {n : ℕ} {z a : ℝ} {p : Space} (hp : p ∈ balls (standardFeet n z))
    (ha : |a - z| ≤ |p 2 - z|) : atHeight p a ∈ balls (standardFeet n z) := by
  obtain ⟨_, ⟨i, hi, rfl⟩, b, v, hv, rfl⟩ := hp
  refine ⟨_, ⟨i, hi, rfl⟩, b, !₂[v 0, v 1, 8 * (a - z)], ?_, ?_⟩
  · rw [standardFoot_apply_two, add_sub_cancel_left] at ha
    rw [mem_closedBall_zero_iff, ← abs_of_nonneg (norm_nonneg _),
      ← abs_of_pos (two_pos (α := ℝ)), ← sq_le_sq] at hv ⊢
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hv ⊢
    have h2 : (8 * (a - z)) ^ 2 ≤ v 2 ^ 2 := by
      rw [sq_le_sq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at ha
      linarith
    refine le_trans ?_ hv
    simpa using h2
  · ext j
    cases b <;> fin_cases j <;> simp [standardFoot, atHeight]

/-- The union of the balls of the standard feet is closed. -/
theorem isClosed_balls_standardFeet (n : ℕ) (z : ℝ) : IsClosed (balls (standardFeet n z)) := by
  have h : balls (standardFeet n z) = ⋃ φ ∈ standardFeet n z, ⋃ b, φ b '' closedBall 0 2 := by
    ext p
    simp [balls]
  rw [h]
  refine (isFeet_standardFeet n z).finite.isClosed_biUnion fun φ hφ =>
    isClosed_iUnion_of_finite fun b => ?_
  obtain ⟨i, -, rfl⟩ := hφ
  exact ((isCompact_closedBall 0 2).image (contDiff_standardFoot i z b).continuous).isClosed

/-- The part of the slab off the feet is open. -/
theorem isOpen_freePart (s t : ℕ) (h : ℝ) : IsOpen (freePart s t h) :=
  (slab h).isOpen.sdiff ((isClosed_balls_standardFeet s 0).union (isClosed_balls_standardFeet t h))

/-- The part of the slab off the feet contains with a point the vertical segment from there to the
height `1 / 2`. -/
theorem atHeight_mem_freePart {s t : ℕ} {h a : ℝ} (hh : 1 ≤ h) {p : Space}
    (hp : p ∈ freePart s t h) (ha : a ∈ uIcc (p 2) (1 / 2)) : atHeight p a ∈ freePart s t h := by
  obtain ⟨⟨h0 : 0 < p 2, h1 : p 2 < h⟩, hp⟩ := hp
  have e : atHeight p a 2 = a := rfl
  have e' : atHeight (atHeight p a) (p 2) = p := by
    ext j
    fin_cases j <;> rfl
  rw [mem_uIcc] at ha
  refine ⟨⟨?_, ?_⟩, fun hb => hp ?_⟩
  · show 0 < a
    rcases ha with ha | ha <;> linarith
  · show a < h
    rcases ha with ha | ha <;> linarith
  · refine hb.imp (fun hb => ?_) fun hb => ?_
    · have h2 := abs_sub_le_of_mem_balls hb
      rw [e, sub_zero, abs_le] at h2
      rw [← e']
      refine atHeight_mem_balls hb ?_
      rw [e, sub_zero, sub_zero, abs_of_pos h0]
      refine le_trans ?_ (le_abs_self a)
      rcases ha with ha | ha <;> linarith
    · have h2 := abs_sub_le_of_mem_balls hb
      rw [e, abs_le] at h2
      rw [← e']
      refine atHeight_mem_balls hb ?_
      rw [e, abs_sub_comm, abs_sub_comm a, abs_of_pos (sub_pos.2 h1)]
      refine le_trans ?_ (le_abs_self _)
      rcases ha with ha | ha <;> linarith

/-- The plane of height `1 / 2` is free of feet. -/
theorem mem_freePart_of_eq {s t : ℕ} {h : ℝ} (hh : 1 ≤ h) {p : Space} (hp : p 2 = 1 / 2) :
    p ∈ freePart s t h := by
  refine ⟨⟨?_, ?_⟩, fun hb => ?_⟩
  · show 0 < p 2
    linarith
  · show p 2 < h
    linarith
  · rcases hb with hb | hb <;> have h2 := abs_sub_le_of_mem_balls hb <;>
      rw [hp, abs_le] at h2 <;> linarith

/-- The free part of the slab is connected. -/
theorem isPreconnected_freePart (s t : ℕ) {h : ℝ} (hh : 1 ≤ h) :
    IsPreconnected (freePart s t h) := by
  refine isPreconnected_of_forall !₂[0, 0, 1 / 2] fun p hp => ?_
  refine ⟨atHeight p '' uIcc (p 2) (1 / 2) ∪ {q | q 2 = 1 / 2}, union_subset ?_ fun q hq =>
    mem_freePart_of_eq hh hq, Or.inr rfl, Or.inl ⟨p 2, left_mem_uIcc, ?_⟩, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact atHeight_mem_freePart hh hp ha
  · ext j
    fin_cases j <;> rfl
  · refine IsPreconnected.union (atHeight p (1 / 2)) (mem_image_of_mem _ right_mem_uIcc) rfl
      (isPreconnected_uIcc.image _ ?_) (Convex.isPreconnected ?_)
    · refine Continuous.continuousOn ?_
      unfold atHeight
      fun_prop
    · intro x (hx : x 2 = _) y (hy : y 2 = _) a b _ _ hab
      show (a • x + b • y) 2 = 1 / 2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx, hy]
      rw [← add_mul, hab, one_mul]

/-- The end of an isotopy of the front face carries the free part of the slab to the free part. -/
theorem Handlebody.IsFaceIsotopy.apply_one_mem_freePart {s t : ℕ} {h h' : ℝ} {F : ℝ → Space → Space}
    (hF : IsFaceIsotopy s t h h' F) {p : Space} (hp : p ∈ freePart s t h) :
    F 1 p ∈ freePart s t h' := by
  refine ⟨hF.apply_mem_slab_iff.2 hp.1, fun hb => hp.2 (hb.imp (fun hb => ?_) ?_)⟩
  · have e := (hF.bijective 1).1 (hF.floor 1 (F 1 p) (Or.inr hb))
    rwa [e] at hb
  · rintro ⟨_, ⟨i, hi, rfl⟩, b, v, hv, e⟩
    have hq : standardFoot i h b v ∈ balls (standardFeet t h) := ⟨_, ⟨i, hi, rfl⟩, b, v, hv, rfl⟩
    have e' := congrFun (congrFun (raise_standardFoot (h' - h) i h) b) v
    rw [add_sub_cancel] at e'
    rwa [← (hF.bijective 1).1 ((hF.apply_eq_raise (Or.inr hq)).trans (e'.trans e))]

/-- An isotopy with compact support in the free part of the slab is an isotopy of the front face. -/
theorem isFaceIsotopy_of_isSupportedFamily {s t : ℕ} {h : ℝ} {Θ : ℝ → Space → Space}
    (hΘ : Manifold.IsSupportedFamily (freePart s t h) Θ) :
    Handlebody.IsFaceIsotopy s t h h Θ := by
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  refine ⟨hΘ.1, funext hΘ.2.1, fun u => ⟨Θ' u, hΘ'.contDiff u, fun p => (hinv u p).1,
    fun p => (hinv u p).2⟩, fun u p hp => hΘ.eq_of_notMem u fun hf => ?_, fun _ => 0, by simp,
    fun u p hp => ?_⟩
  · exact hp.elim (fun hp => (not_lt.2 hp : ¬ 0 < p 2) hf.1.1) fun hp => hf.2 (Or.inl hp)
  · rw [raise_zero, id]
    exact hΘ.eq_of_notMem u fun hf => hp.elim (fun hp => (not_lt.2 hp : ¬ p 2 < h) hf.1.2)
      fun hp => hf.2 (Or.inr hp)

namespace OneHandlebody

variable {s t : ℕ} (V V' : OneHandlebody s t)

/-- The feet of the 1-handles are disjoint balls in the free part of the slab. -/
theorem isBallFamily_handles :
    IsBallFamily 2 (freePart s t V.height) fun (i : V.handles × Bool) => i.1.1 i.2 := by
  have h0 : (0 : Space) ∈ closedBall (0 : Space) 2 := mem_closedBall_self zero_le_two
  refine ⟨fun i => V.isFeet.contDiff _ (V.mem_feet i.1.2) _, fun i x hx => ?_,
    fun {i j} x hx y hy h => ?_, fun i x hx => ⟨V.mem_slab _ i.1.2 _ x hx, ?_⟩⟩
  · have hdet : (fderiv ℝ (i.1.1 i.2) x).det ≠ 0 := V.region.det_ne_zero (V.mem_feet i.1.2) _ hx
    exact ((fderiv ℝ (i.1.1 i.2) x).toContinuousLinearEquivOfDetNeZero hdet).bijective
  · obtain ⟨h1, h2, h3⟩ := V.isFeet.injective _ (V.mem_feet i.1.2) _ (V.mem_feet j.1.2) _ _ x hx
      y hy h
    exact ⟨Prod.ext (Subtype.ext h1) h2, h3⟩
  · rintro (⟨φ, hφ, b, v, hv, h⟩ | ⟨φ, hφ, b, v, hv, h⟩)
    · obtain ⟨h1, -, -⟩ := V.isFeet.injective φ (Or.inl (Or.inl hφ)) _ (V.mem_feet i.1.2) _ _ v hv
        x hx h
      obtain ⟨k, -, rfl⟩ := hφ
      have h2 := (V.mem_slab _ i.1.2 false 0 h0).1
      rw [← h1] at h2
      simp [standardFoot] at h2
    · obtain ⟨h1, -, -⟩ := V.isFeet.injective φ (Or.inr hφ) _ (V.mem_feet i.1.2) _ _ v hv x hx h
      obtain ⟨k, -, rfl⟩ := hφ
      have h2 := (V.mem_slab _ i.1.2 false 0 h0).2
      rw [← h1] at h2
      simp [standardFoot] at h2

variable {V V'}

/-- **The feet of the 1-handles may be moved to any places.**  Two relative 2-handlebodies built on
`M_{s,t}` with the same number of 1-handles have isotopic 1-handles. -/
theorem exists_isFaceIsotopy (e : V.handles ≃ V'.handles) :
    ∃ F, Handlebody.IsFaceIsotopy s t V.height V'.height F ∧ ∀ (φ : V.handles) (b : Bool),
      EqOn ((e φ).1 b) (F 1 ∘ φ.1 b) (closedBall 0 2) := by
  have hfin : Finite V.handles := (V.isFeet.finite.subset fun _ => V.mem_feet).to_subtype
  have h0 : (0 : Space) ∈ closedBall (0 : Space) 2 := mem_closedBall_self zero_le_two
  have hV := V.isBallFamily_handles
  have hV' := V'.isBallFamily_handles
  obtain ⟨S, hS⟩ := Handlebody.exists_isFaceIsotopy s t V.one_le_height V'.one_le_height
  have hd : ∀ (i : V.handles × Bool) (x : Space), fderiv ℝ (S 1 ∘ i.1.1 i.2) x =
      (fderiv ℝ (S 1) (i.1.1 i.2 x)).comp (fderiv ℝ (i.1.1 i.2) x) := fun i x =>
    fderiv_comp x ((hS.contDiff_apply 1).differentiable (by simp) _)
      ((hV.contDiff i).differentiable (by simp) x)
  obtain ⟨Θ, hΘ, hΘe⟩ := IsBallFamily.exists_isSupportedFamily (U := freePart s t V'.height)
    (f := fun i : V.handles × Bool => S 1 ∘ i.1.1 i.2) (g := fun i => (e i.1).1 i.2) two_pos
    (by simp) (isOpen_freePart s t V'.height) (isPreconnected_freePart s t V'.one_le_height)
    ⟨fun i => (hS.contDiff_apply 1).comp (hV.contDiff i), fun i x hx => by
        rw [hd]
        exact (hS.bijective_fderiv 1 _).comp (hV.bijective_fderiv i x hx),
      fun x hx y hy h => hV.eq_of_eq x hx y hy ((hS.bijective 1).1 h),
      fun i x hx => hS.apply_one_mem_freePart (hV.mem i x hx)⟩
    ⟨fun i => hV'.contDiff (e i.1, i.2), fun i => hV'.bijective_fderiv (e i.1, i.2),
      fun {i j} x hx y hy h => by
        obtain ⟨h1, h2⟩ := hV'.eq_of_eq (i := (e i.1, i.2)) (j := (e j.1, j.2)) x hx y hy h
        exact ⟨Prod.ext (e.injective (Prod.mk.inj h1).1) (Prod.mk.inj h1).2, h2⟩,
      fun i => hV'.mem (e i.1, i.2)⟩
    fun i => by
      rw [hd]
      have h1 := hS.det_pos 1 (i.1.1 i.2 0)
      have h2 : 0 < (fderiv ℝ (i.1.1 i.2) 0).det * (fderiv ℝ ((e i.1).1 i.2) 0).det := by
        obtain ⟨φ, b⟩ := i
        cases b
        · exact mul_pos (V.isFeet.det_false_pos _ (V.mem_feet φ.2) 0 h0)
            (V'.isFeet.det_false_pos _ (V'.mem_feet (e φ).2) 0 h0)
        · exact mul_pos_of_neg_of_neg (V.isFeet.det_true_neg _ (V.mem_feet φ.2) 0 h0)
            (V'.isFeet.det_true_neg _ (V'.mem_feet (e φ).2) 0 h0)
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp] at h1 h2 ⊢
      rw [mul_assoc]
      exact mul_pos h1 h2
  obtain ⟨F, hF, hFe⟩ := hS.exists_trans (isFaceIsotopy_of_isSupportedFamily hΘ)
  refine ⟨F, hF, fun φ b v hv => ?_⟩
  rw [hFe]
  exact (hΘe (φ, b) v hv).symm

end OneHandlebody

/-- A relative 2-handlebody is isotopic to one with any given 1-handles, of the same number. -/
theorem Handlebody.exists_isIsotopic {s t : ℕ} (W : Handlebody s t) (V' : OneHandlebody s t)
    (e : W.handles ≃ V'.handles) : ∃ L, W.IsIsotopic ⟨V', L⟩ := by
  obtain ⟨F, hF, h⟩ := OneHandlebody.exists_isFaceIsotopy e
  exact ⟨_, W.isIsotopic_carryTo V' hF ⟨fun φ hφ => ⟨_, (e ⟨φ, hφ⟩).2, h ⟨φ, hφ⟩⟩, fun φ' hφ' =>
    ⟨_, (e.symm ⟨φ', hφ'⟩).2, by simpa using h (e.symm ⟨φ', hφ'⟩)⟩⟩⟩

end FurtherNotions.RelativeHandlebody

end
