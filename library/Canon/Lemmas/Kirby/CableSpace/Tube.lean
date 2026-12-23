/-
The exterior of a cable of straight parallel copies and its decomposition.
-/
import Canon.Lemmas.Clasper.TubeShrink
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Cable spaces

Let `T` be a tube of a link and `a i` numbers of copies.  The cable of straight parallel copies
has the components `t ↦ T i (t, c)`, `c` running through `a i` points of the real axis, and a tube
inside the solid tori of `T`.  Its exterior is the exterior of the link together with the cable
spaces `T i (ℝ × K)`, `K` the disc of radius two less `a i` discs, each meeting the exterior of
the link in the collar `T i (ℝ × {1 ≤ ‖w‖ ≤ 2})` of a boundary torus.

## Main definitions

* `Knot.Tube.cableDisc`: the disc with holes.
* `Knot.Tube.cableLink`, `Knot.Tube.cableTube`: the cable and its tube.

## Main results

* `Knot.Tube.exterior_cableTube`, `Knot.Tube.exterior_inter_piece`,
  `Knot.Tube.interior_cableTube_cover`: the decomposition.
* `Knot.Tube.exists_homeomorph_piece`, `Knot.Tube.exists_homeomorph_collar`: a cable space is the
  product of the circle with the disc with holes, a collar that of the torus with an interval.
-/

open scoped Manifold ContDiff Topology
open Set Metric Topology

noncomputable section

namespace Knot.Tube

/-! ### The disc with holes -/

/-- The centres of `k` holes on the real axis. -/
def cableCentre (k : ℕ) (j : Fin k) : ℝ := (2 * (j : ℕ) + 1) / (2 * k) - 1 / 2

/-- The radius of each of `k` holes. -/
def cableRadius (k : ℕ) : ℝ := 1 / (4 * k)

/-- The disc of radius two less `k` open discs on the real axis. -/
def cableDisc (k : ℕ) : Set ℂ :=
  {z | ‖z‖ ≤ 2 ∧ ∀ j : Fin k, cableRadius k ≤ ‖z - cableCentre k j‖}

/-- The map of the plane into the middle disc of radius one that carries the unit disc onto the
`j`-th hole. -/
def cablePlug (k : ℕ) (j : Fin k) (w : ℂ) : ℂ :=
  cableCentre k j + (Real.sqrt 2 * cableRadius k) • Clasper.discShrink w

variable {k : ℕ}

theorem cableRadius_pos (j : Fin k) : 0 < cableRadius k := by
  have : 0 < k := Fin.pos j
  unfold cableRadius
  positivity

theorem cableCentre_add_le {i j : Fin k} (h : i < j) :
    cableCentre k i + 4 * cableRadius k ≤ cableCentre k j := by
  have hk : 0 < (k : ℝ) := Nat.cast_pos.2 (Fin.pos i)
  have hij : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast Fin.lt_def.1 h
  rw [cableCentre, cableCentre, cableRadius, ← sub_nonneg]
  have : (2 * ((j : ℕ) : ℝ) + 1) / (2 * k) - 1 / 2 -
      ((2 * ((i : ℕ) : ℝ) + 1) / (2 * k) - 1 / 2 + 4 * (1 / (4 * k))) =
      (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) - 1) / k := by
    field_simp
    ring
  rw [this]
  exact div_nonneg (by linarith) hk.le

theorem abs_cableCentre_add_le (j : Fin k) : |cableCentre k j| + 2 * cableRadius k ≤ 1 / 2 := by
  have hk : 0 < (k : ℝ) := Nat.cast_pos.2 (Fin.pos j)
  have hj : ((j : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast j.2
  have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  have e : cableCentre k j = (2 * ((j : ℕ) : ℝ) + 1 - k) / (2 * k) := by
    rw [cableCentre]
    field_simp
  rw [e, cableRadius, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * k),
    show 2 * (1 / (4 * (k : ℝ))) = 1 / (2 * k) by field_simp; ring, ← add_div,
    div_le_iff₀ (by positivity)]
  rcases abs_cases (2 * ((j : ℕ) : ℝ) + 1 - k) with h | h <;> linarith [h.1]

theorem norm_cableCentre (j : Fin k) : ‖(cableCentre k j : ℂ)‖ = |cableCentre k j| := by
  rw [Complex.norm_real, Real.norm_eq_abs]

theorem norm_discShrink (w : ℂ) : ‖Clasper.discShrink w‖ = ‖w‖ / Real.sqrt (1 + ‖w‖ ^ 2) := by
  rw [Clasper.discShrink, OpenPartialHomeomorph.univUnitBall_apply, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_inv_mul]

theorem norm_cablePlug_sub (j : Fin k) (w : ℂ) :
    ‖cablePlug k j w - cableCentre k j‖ =
      Real.sqrt 2 * cableRadius k * (‖w‖ / Real.sqrt (1 + ‖w‖ ^ 2)) := by
  rw [cablePlug, add_sub_cancel_left, norm_smul, norm_discShrink, Real.norm_eq_abs,
    abs_of_pos (mul_pos (by positivity) (cableRadius_pos j))]

theorem norm_cablePlug_sub_lt (j : Fin k) (w : ℂ) :
    ‖cablePlug k j w - cableCentre k j‖ < 2 * cableRadius k := by
  have hr := cableRadius_pos j
  have h2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [cablePlug, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos (by positivity) hr)]
  calc Real.sqrt 2 * cableRadius k * ‖Clasper.discShrink w‖
      < Real.sqrt 2 * cableRadius k * 1 :=
        mul_lt_mul_of_pos_left (Clasper.norm_discShrink_lt_one w) (mul_pos (by positivity) hr)
    _ ≤ 2 * cableRadius k := by nlinarith

theorem norm_cablePlug_lt (j : Fin k) (w : ℂ) : ‖cablePlug k j w‖ < 1 / 2 := by
  have h := norm_sub_norm_le (cablePlug k j w) (cableCentre k j)
  linarith [norm_cableCentre j, norm_cablePlug_sub_lt j w, abs_cableCentre_add_le j]

theorem cablePlug_injective {i j : Fin k} {v w : ℂ} (h : cablePlug k i v = cablePlug k j w) :
    i = j ∧ v = w := by
  have key : ∀ {i j : Fin k} (v w : ℂ), i < j → cablePlug k i v ≠ cablePlug k j w := by
    intro i j v w hij e
    have h1 := norm_cablePlug_sub_lt i v
    have h2 := norm_cablePlug_sub_lt j w
    rw [e] at h1
    have h3 : ‖(cableCentre k j : ℂ) - cableCentre k i‖ ≤
        ‖cablePlug k j w - cableCentre k i‖ + ‖cablePlug k j w - cableCentre k j‖ := by
      calc _ = ‖(cablePlug k j w - cableCentre k i) - (cablePlug k j w - cableCentre k j)‖ := by
            congr 1
            ring
        _ ≤ _ := norm_sub_le _ _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [cableCentre_add_le hij, cableRadius_pos i])] at h3
    linarith [cableCentre_add_le hij]
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact absurd h (key v w hij)
  · refine ⟨rfl, Clasper.discShrink_injective
      (smul_right_injective ℂ (mul_pos (by positivity) (cableRadius_pos i)).ne'
        (add_left_cancel h))⟩
  · exact absurd h.symm (key w v hij)

theorem cablePlug_zero (j : Fin k) : cablePlug k j 0 = cableCentre k j := by
  rw [cablePlug, Clasper.discShrink_zero, smul_zero, add_zero]

theorem cablePlug_circle (j : Fin k) {w : ℂ} (hw : ‖w‖ = 1) :
    cablePlug k j w = cableCentre k j + cableRadius k * w := by
  rw [cablePlug, Clasper.discShrink, OpenPartialHomeomorph.univUnitBall_apply, hw, smul_smul,
    Complex.real_smul, one_pow, show (1 : ℝ) + 1 = 2 by norm_num, mul_comm (Real.sqrt 2),
    mul_inv_cancel_right₀ (by positivity)]

theorem norm_cablePlug_sub_lt_iff (j : Fin k) (w : ℂ) :
    ‖cablePlug k j w - cableCentre k j‖ < cableRadius k ↔ ‖w‖ < 1 := by
  have hr := cableRadius_pos j
  have hs : 0 < Real.sqrt (1 + ‖w‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [norm_cablePlug_sub, mul_comm (Real.sqrt 2), mul_assoc, mul_lt_iff_lt_one_right hr,
    ← mul_div_assoc, div_lt_one hs, Real.lt_sqrt (by positivity), mul_pow,
    Real.sq_sqrt (by norm_num)]
  constructor <;> intro h <;> nlinarith [norm_nonneg w]

/-- Every point of a hole is in the image of the open unit disc. -/
theorem exists_cablePlug_eq (j : Fin k) {z : ℂ} (hz : ‖z - cableCentre k j‖ < cableRadius k) :
    ∃ w : ℂ, ‖w‖ < 1 ∧ cablePlug k j w = z := by
  have hs : 0 < Real.sqrt 2 * cableRadius k := mul_pos (by positivity) (cableRadius_pos j)
  set u := (Real.sqrt 2 * cableRadius k)⁻¹ • (z - (cableCentre k j : ℂ))
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  have hu : u ∈ (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℂ ℂ).target := by
    rw [OpenPartialHomeomorph.univUnitBall_target, mem_ball_zero_iff, norm_smul, norm_inv,
      Real.norm_eq_abs, abs_of_pos hs, inv_mul_lt_iff₀ hs, mul_one]
    exact hz.trans_le (le_mul_of_one_le_left (cableRadius_pos j).le h1)
  have hw : cablePlug k j ((OpenPartialHomeomorph.univUnitBall :
      OpenPartialHomeomorph ℂ ℂ).symm u) = z := by
    rw [cablePlug, Clasper.discShrink, OpenPartialHomeomorph.right_inv _ hu, smul_smul,
      mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]
  exact ⟨_, (norm_cablePlug_sub_lt_iff j _).1 (hw ▸ hz), hw⟩

theorem contDiff_cablePlug (j : Fin k) : ContDiff ℝ ∞ (cablePlug k j) :=
  contDiff_const.add (Clasper.contDiff_discShrink.const_smul _)

theorem injective_fderiv_cablePlug (j : Fin k) (w : ℂ) :
    Function.Injective (fderiv ℝ (cablePlug k j) w) := by
  have h : HasFDerivAt (cablePlug k j)
      ((Real.sqrt 2 * cableRadius k) • fderiv ℝ Clasper.discShrink w) w := by
    change HasFDerivAt (fun x => (cableCentre k j : ℂ) +
      (Real.sqrt 2 * cableRadius k) • Clasper.discShrink x) _ w
    exact (((Clasper.contDiff_discShrink.differentiable (by simp) w).hasFDerivAt).const_smul
      (Real.sqrt 2 * cableRadius k)).const_add ((cableCentre k j : ℝ) : ℂ)
  rw [h.fderiv]
  exact (smul_right_injective ℂ (mul_pos (by positivity) (cableRadius_pos j)).ne').comp
    (Clasper.injective_fderiv_discShrink w)

theorem cableDisc_subset : cableDisc k ⊆ closedBall 0 2 := fun z hz => by
  simpa using hz.1

/-- The collar of the outer circle lies in the disc with holes. -/
theorem mem_cableDisc_of_one_le {z : ℂ} (h1 : 1 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2) : z ∈ cableDisc k :=
  ⟨h2, fun j => by
    linarith [norm_sub_norm_le z (cableCentre k j), norm_cableCentre j, abs_cableCentre_add_le j,
      cableRadius_pos j]⟩

/-! ### The cable and its tube -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n} (T : Tube L) (a : Fin n → ℕ)

/-- The solid torus of the `k`-th copy, inside that of its component. -/
def cableMap (k : Fin (∑ i, a i)) (p : ℝ × ℂ) : M :=
  T (finSigmaFinEquiv.symm k).1 (p.1, cablePlug _ (finSigmaFinEquiv.symm k).2 p.2)

theorem contMDiff_cableMap (k : Fin (∑ i, a i)) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T.cableMap a k) :=
  (T.contMDiff_self _).comp
    (contDiff_fst.prodMk ((contDiff_cablePlug _).comp contDiff_snd)).contMDiff

theorem mfderiv_cableMap_injective (k : Fin (∑ i, a i)) (p : ℝ × ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T.cableMap a k) p) := by
  set j := (finSigmaFinEquiv.symm k).2
  have hd : HasFDerivAt (fun p : ℝ × ℂ => (p.1, cablePlug _ j p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((fderiv ℝ (cablePlug _ j) p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
    hasFDerivAt_fst.prodMk
      (((contDiff_cablePlug j).differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd)
  change Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
    (T (finSigmaFinEquiv.symm k).1 ∘ fun p : ℝ × ℂ => (p.1, cablePlug _ j p.2)) p)
  rw [mfderiv_comp p ((T.contMDiff_self _).mdifferentiableAt (by simp))
    (hd.differentiableAt.mdifferentiableAt), mfderiv_eq_fderiv, hd.fderiv]
  refine (T.mfderiv_self_injective _ _).comp ?_
  intro u v huv
  have huv' : ((u.1, fderiv ℝ (cablePlug _ j) p.2 u.2) : ℝ × ℂ) =
      (v.1, fderiv ℝ (cablePlug _ j) p.2 v.2) := huv
  exact Prod.ext (Prod.mk.inj huv').1 (injective_fderiv_cablePlug j p.2 (Prod.mk.inj huv').2)

theorem cableMap_injective {k l : Fin (∑ i, a i)} {s t : ℝ} {v w : ℂ}
    (h : T.cableMap a k (s, v) = T.cableMap a l (t, w)) :
    k = l ∧ v = w ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  unfold cableMap at h
  rcases hk : finSigmaFinEquiv.symm k with ⟨i, j⟩
  rcases hl : finSigmaFinEquiv.symm l with ⟨i', j'⟩
  rw [hk, hl] at h
  obtain ⟨hi, hz, hm⟩ := T.injective h
  change i = i' at hi
  subst hi
  change cablePlug (a i) j v = cablePlug (a i) j' w at hz
  obtain ⟨rfl, hvw⟩ := cablePlug_injective hz
  exact ⟨finSigmaFinEquiv.symm.injective (hk.trans hl.symm), hvw, hm⟩

/-- The cable: `a i` straight copies of the `i`-th component along the tube. -/
def cableLink : Link (𝓡 3) M (∑ i, a i) where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun k t := T.cableMap a k (t, 0)
  contMDiff' _ := (T.contMDiff_cableMap a _).comp (contDiff_id.prodMk contDiff_const).contMDiff
  periodic' _ t := T.periodic _ t _
  mfderiv_ne_zero' k t := by
    refine mfderiv_comp_ne_zero (T.contMDiff (finSigmaFinEquiv.symm k).1) (hasDerivAt_id t)
      (hasDerivAt_const t (cablePlug _ (finSigmaFinEquiv.symm k).2 0)) (Or.inl one_ne_zero)
      (T.mfderiv_injective _ _)
  injective' _ _ _ _ h := ⟨(T.cableMap_injective a h).1, (T.cableMap_injective a h).2.2⟩

/-- The tube of the cable inside the solid tori of the tube. -/
def cableTube : Tube (T.cableLink a) where
  toFun := T.cableMap a
  contMDiff' k := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact T.contMDiff_cableMap a k
  periodic' k t w := T.periodic _ t _
  mfderiv_injective' k p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact T.mfderiv_cableMap_injective a k p
  injective' _ _ _ _ _ _ h := T.cableMap_injective a h
  core' _ _ := rfl

theorem cableTube_apply (k : Fin (∑ i, a i)) (t : ℝ) (w : ℂ) :
    T.cableTube a k (t, w) =
      T (finSigmaFinEquiv.symm k).1 (t, cablePlug _ (finSigmaFinEquiv.symm k).2 w) :=
  rfl

/-! ### The decomposition -/

/-- The exterior of the cable is that of the link with the cable spaces. -/
theorem exterior_cableTube :
    (T.cableTube a).exterior = T.exterior ∪ ⋃ i, T i '' (univ ×ˢ cableDisc (a i)) := by
  ext x
  constructor
  · intro hx
    by_cases h : x ∈ T.exterior
    · exact Or.inl h
    obtain ⟨i, ⟨t, z⟩, ⟨-, hz⟩, rfl⟩ := mem_iUnion.1 (not_not.1 h)
    rw [mem_ball_zero_iff] at hz
    refine Or.inr (mem_iUnion.2 ⟨i, (t, z), ⟨mem_univ _, by linarith, fun j => ?_⟩, rfl⟩)
    by_contra hj
    obtain ⟨w, hw, hwz⟩ := exists_cablePlug_eq j (not_le.1 hj)
    refine hx (mem_iUnion.2 ⟨finSigmaFinEquiv ⟨i, j⟩, (t, w), ⟨mem_univ _, by simpa using hw⟩, ?_⟩)
    rw [cableTube_apply, Equiv.symm_apply_apply, hwz]
  · intro hx hc
    obtain ⟨k, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hc
    rw [mem_ball_zero_iff] at hw
    rw [cableTube_apply] at hx
    set i := (finSigmaFinEquiv.symm k).1
    set j := (finSigmaFinEquiv.symm k).2
    rcases hx with hx | hx
    · linarith [T.apply_mem_exterior_iff.1 hx, norm_cablePlug_lt j w]
    · obtain ⟨i', ⟨s, z⟩, ⟨-, hz⟩, h⟩ := mem_iUnion.1 hx
      obtain ⟨rfl, rfl, -⟩ := T.injective h
      exact (hz.2 j).not_gt ((norm_cablePlug_sub_lt_iff j w).2 hw)

/-- A cable space meets the exterior of the link in the collar of the torus. -/
theorem exterior_inter_piece (i : Fin n) :
    T.exterior ∩ T i '' (univ ×ˢ cableDisc (a i)) =
      T i '' (univ ×ˢ {w | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2}) := by
  ext x
  constructor
  · rintro ⟨hx, ⟨t, z⟩, ⟨-, hz⟩, rfl⟩
    exact ⟨(t, z), ⟨mem_univ _, T.apply_mem_exterior_iff.1 hx, hz.1⟩, rfl⟩
  · rintro ⟨⟨t, z⟩, ⟨-, h1, h2⟩, rfl⟩
    exact ⟨T.apply_mem_exterior_iff.2 h1, (t, z), ⟨mem_univ _, mem_cableDisc_of_one_le h1 h2⟩, rfl⟩

/-- Images of different solid tori are disjoint. -/
theorem disjoint_image {i i' : Fin n} (h : i ≠ i') (S S' : Set (ℝ × ℂ)) :
    Disjoint (T i '' S) (T i' '' S') := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨t, z⟩, -, rfl⟩ ⟨⟨s, z'⟩, -, h'⟩
  exact h (T.injective h').1.symm

/-- The interiors of the two sides cover the exterior of the cable. -/
theorem interior_cableTube_cover :
    interior (Subtype.val ⁻¹' T.exterior : Set (T.cableTube a).exterior) ∪
      interior (Subtype.val ⁻¹' (⋃ i, T i '' (univ ×ˢ cableDisc (a i)))) = univ := by
  have := L.t2Space
  refine eq_univ_of_forall fun x => ?_
  by_cases hx : (x : M) ∈ T.closedTube
  · obtain ⟨i, ⟨t, z⟩, ⟨-, hz⟩, hxe⟩ := mem_iUnion.1 hx
    refine Or.inr (mem_interior.2 ⟨Subtype.val ⁻¹' (T i '' (univ ×ˢ ball (0 : ℂ) 2)),
      fun y hy => ?_,
      (T.isOpenMap i _ (isOpen_univ.prod isOpen_ball)).preimage continuous_subtype_val,
      (t, z), ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩, hxe⟩)
    · obtain ⟨⟨s, w⟩, ⟨-, hw⟩, hye⟩ := hy
      have hyX : (y : M) ∈ T.exterior ∪ ⋃ i, T i '' (univ ×ˢ cableDisc (a i)) :=
        T.exterior_cableTube a ▸ y.2
      rcases hyX with h | h
      · rw [← hye] at h
        exact mem_iUnion.2 ⟨i, (s, w), ⟨mem_univ _, mem_cableDisc_of_one_le
          (T.apply_mem_exterior_iff.1 h) (mem_ball_zero_iff.1 hw).le⟩, hye⟩
      · exact h
    · linarith [mem_closedBall_zero_iff.1 hz]
  · exact Or.inl (mem_interior.2 ⟨Subtype.val ⁻¹' T.closedTubeᶜ,
      fun y hy h => hy (T.closedTube_eq ▸ Or.inl h),
      T.isCompact_closedTube.isClosed.isOpen_compl.preimage continuous_subtype_val, hx⟩)

/-- The solid torus as a space: an open embedding of `S¹ × ℂ`. -/
theorem exists_isOpenEmbedding_circle (i : Fin n) :
    ∃ Φ : UnitAddCircle × ℂ → M, IsOpenEmbedding Φ ∧
      ∀ (x : ℝ) w, Φ ((x : UnitAddCircle), w) = T i (2 * Real.pi * x, w) := by
  have hper : ∀ w, Function.Periodic (fun x : ℝ => T i (2 * Real.pi * x, w)) 1 := fun w x => by
    simp only [mul_add, mul_one]
    exact T.periodic i _ w
  let Φ : UnitAddCircle × ℂ → M := fun p => (hper p.2).lift p.1
  have hΦ : ∀ (x : ℝ) w, Φ ((x : UnitAddCircle), w) = T i (2 * Real.pi * x, w) := fun x w =>
    (hper w).lift_coe x
  have hq : IsOpenQuotientMap (Prod.map ((↑) : ℝ → UnitAddCircle) (id : ℂ → ℂ)) :=
    IsOpenQuotientMap.prodMap
      ((AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).isOpenQuotientMap) IsOpenQuotientMap.id
  let S : ℝ × ℂ → M := fun p => T i (2 * Real.pi * p.1, p.2)
  have hS : Φ ∘ Prod.map ((↑) : ℝ → UnitAddCircle) id = S := funext fun p => hΦ p.1 p.2
  have hSc : Continuous S := (T.continuous i).comp (by fun_prop)
  have hSo : IsOpenMap S :=
    (T.isOpenMap i).comp
      ((Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).prodCongr (Homeomorph.refl ℂ)).isOpenMap
  have hinj : Function.Injective Φ := by
    rintro ⟨θ, w⟩ ⟨θ', w'⟩ h
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    obtain ⟨x', rfl⟩ := QuotientAddGroup.mk_surjective θ'
    rw [hΦ, hΦ] at h
    obtain ⟨-, hw, m, hm⟩ := T.injective h
    refine Prod.ext ((QuotientAddGroup.eq_iff_sub_mem).2 ?_) hw
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨m, ?_⟩
    have h2 : x - x' = m := mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) (by linarith)
    simp [h2]
  refine ⟨Φ, .of_continuous_injective_isOpenMap
    (hq.continuous_comp_iff.1 (hS ▸ hSc)) hinj fun U hU => ?_, hΦ⟩
  rw [← hq.surjective.image_preimage U, ← image_comp, hS]
  exact hSo _ (hU.preimage hq.continuous)

/-- **A cable space**: a solid torus over a part of the plane is a product with the circle. -/
theorem exists_homeomorph_piece (i : Fin n) (S : Set ℂ) :
    ∃ e : ↥(T i '' (univ ×ˢ S)) ≃ₜ UnitAddCircle × ↥S,
      ∀ (x : ℝ) (w : S), (e.symm ((x : UnitAddCircle), w) : M) = T i (2 * Real.pi * x, w) := by
  obtain ⟨Φ, hΦe, hΦ⟩ := T.exists_isOpenEmbedding_circle i
  have hr : range (fun p : UnitAddCircle × ↥S => Φ (p.1, p.2)) = T i '' (univ ×ˢ S) := by
    ext y
    constructor
    · rintro ⟨⟨θ, w⟩, rfl⟩
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
      exact ⟨(2 * Real.pi * x, w), ⟨mem_univ _, w.2⟩, (hΦ x w).symm⟩
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      refine ⟨(((t / (2 * Real.pi) : ℝ) : UnitAddCircle), ⟨w, hw⟩), (hΦ _ w).trans ?_⟩
      rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
  have he : IsEmbedding (fun p : UnitAddCircle × ↥S => Φ (p.1, p.2)) :=
    hΦe.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  refine ⟨((Homeomorph.setCongr hr.symm).trans he.toHomeomorph.symm), fun x w => ?_⟩
  exact hΦ x w

/-- **The collar of a boundary torus** is the torus times an interval. -/
theorem exists_homeomorph_collar (i : Fin n) :
    ∃ e : ↥(T i '' (univ ×ˢ {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2})) ≃ₜ
        (UnitAddCircle × UnitAddCircle) × ↥(Icc (1 : ℝ) 2),
      ∀ (x y : ℝ) (ρ : Icc (1 : ℝ) 2),
        (e.symm (((x : UnitAddCircle), (y : UnitAddCircle)), ρ) : M) =
          T i (2 * Real.pi * x, (ρ : ℝ) * Circle.exp (2 * Real.pi * y)) := by
  obtain ⟨e, he⟩ := T.exists_homeomorph_piece i {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2}
  let g : UnitAddCircle × ↥(Icc (1 : ℝ) 2) → ↥{w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2} := fun p =>
    ⟨((p.2 : ℝ) : ℂ) * (AddCircle.toCircle p.1 : ℂ), by
      have h : ‖((p.2 : ℝ) : ℂ) * (AddCircle.toCircle p.1 : ℂ)‖ = p.2 := by
        simp [Circle.norm_coe, abs_of_nonneg (zero_le_one.trans p.2.2.1)]
      rw [mem_ofPred_eq, h]
      exact p.2.2⟩
  have hgc : Continuous g :=
    ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp
        (AddCircle.continuous_toCircle.comp continuous_fst))).subtype_mk _
  have hinj : Function.Injective g := by
    rintro ⟨θ, ρ⟩ ⟨θ', ρ'⟩ h
    have h0 := congrArg Subtype.val h
    have hρ : (ρ : ℝ) = ρ' := by
      have h1 := congrArg norm h0
      simpa [g, Circle.norm_coe, abs_of_nonneg (zero_le_one.trans ρ.2.1),
        abs_of_nonneg (zero_le_one.trans ρ'.2.1)]
        using h1
    refine Prod.ext (AddCircle.injective_toCircle one_ne_zero (Subtype.ext ?_)) (Subtype.ext hρ)
    simp only [g, hρ] at h0
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le ρ'.2.1).ne') h0
  have hsurj : Function.Surjective g := by
    rintro ⟨w, h1, h2⟩
    have hne : w ≠ 0 := fun h => by norm_num [h] at h1
    obtain ⟨θ, hθ⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective
      ⟨((‖w‖⁻¹ : ℝ) : ℂ) * w, mem_sphere_zero_iff_norm.2 (by
        rw [norm_mul, Complex.norm_real, norm_inv, norm_norm,
          inv_mul_cancel₀ (by simpa using hne)])⟩
    refine ⟨(θ, ⟨‖w‖, h1, h2⟩), Subtype.ext ?_⟩
    rw [AddCircle.homeomorphCircle_apply] at hθ
    show ((‖w‖ : ℝ) : ℂ) * (AddCircle.toCircle θ : ℂ) = w
    rw [hθ, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by simpa using hne),
      Complex.ofReal_one, one_mul]
  let G := hgc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj, hsurj⟩)
  refine ⟨e.trans (((Homeomorph.refl UnitAddCircle).prodCongr G.symm).trans
    (Homeomorph.prodAssoc _ _ _).symm), fun x y ρ => (he x (g (y, ρ))).trans ?_⟩
  simp [g, AddCircle.toCircle_apply_mk]

end Knot.Tube
