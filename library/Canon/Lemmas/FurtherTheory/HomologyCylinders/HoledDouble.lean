/-
A disc with three holes in a standard surface whose boundary circles are independent.
-/
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurfaceType
import Canon.Lemmas.Manifold.DiscNonseparating
import Canon.Lemmas.Surface.RoundDouble

/-!
# A disc with three holes in a standard surface

The standard surface of genus `g` with one boundary circle is the double of a disc with `g` holes,
without a disc in the lower sheet.  For `g ≥ 3` we put three of the holes around the origin, where
the leaves of the flat Y-clasper are, and the others far away.  The upper sheet is then a planar
part of the surface in which the three leaves of a Y-clasper lie round independent curves: a closed
curve goes out of a hole in the upper sheet and comes back in the lower one.

## Main results

* `FurtherTheory.HomologyCylinders.exists_planarPart`.
-/

open Set Metric Topology Surface Clasper OpenPartialHomeomorph
open scoped Pointwise

noncomputable section

namespace FurtherTheory.HomologyCylinders

open FiniteTypeFoundations

section Sheet

variable {Φ : EuclideanSpace ℝ (Fin 2) → ℝ} {s : ℝ}

/-- The point over `w` on the sheet of sign `s` of a double. -/
def sheetPoint (hs : s * s = 1) (w : {w | 0 ≤ Φ w}) : doubleSet Φ :=
  ⟨point₃ ((w : EuclideanSpace ℝ (Fin 2)) 0) ((w : EuclideanSpace ℝ (Fin 2)) 1) (s * √(Φ w)), by
    change _ ^ 2 = Φ (planePoint _ _)
    simp only [point₃_zero, point₃_one, point₃_two]
    rw [planePoint_eta, mul_pow, pow_two, hs, one_mul, Real.sq_sqrt w.2]⟩

theorem continuous_sheetPoint (hΦ : Continuous Φ) (hs : s * s = 1) :
    Continuous (sheetPoint (Φ := Φ) hs) :=
  (continuous_point₃ ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val)
    (continuous_const.mul (hΦ.comp continuous_subtype_val).sqrt)).subtype_mk _

theorem doubleBase_sheetPoint (hs : s * s = 1) (w : {w | 0 ≤ Φ w}) :
    doubleBase (sheetPoint hs w) = w := Subtype.ext (planePoint_eta _)

/-- A point of the sheet of sign `s` lies over the point under it. -/
theorem sheetPoint_doubleBase (hs : s * s = 1) {q : doubleSet Φ}
    (h : 0 ≤ s * (q : EuclideanSpace ℝ (Fin 3)) 2) : sheetPoint hs (doubleBase q) = q := by
  refine Subtype.ext (Eq.trans ?_ (point₃_eta _))
  change point₃ _ _ _ = point₃ _ _ _
  congr 1
  rw [← doubleSet_sq_two q]
  have e : (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = (s * (q : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 := by
    rw [mul_pow, pow_two s, hs, one_mul]
  rw [e, Real.sqrt_sq h, ← mul_assoc, hs, one_mul]

/-- The interior of a sheet is a part of the plane. -/
theorem isOpenEmbedding_sheetPoint (hΦ : Continuous Φ) (hs : s * s = 1) :
    IsOpenEmbedding fun w : {w // 0 < Φ w} => sheetPoint (Φ := Φ) hs ⟨w, w.2.le⟩ := by
  have hc : Continuous fun w : {w // 0 < Φ w} => sheetPoint (Φ := Φ) hs ⟨w, w.2.le⟩ :=
    (continuous_sheetPoint hΦ hs).comp (continuous_subtype_val.subtype_mk _)
  refine ⟨.of_comp hc (continuous_subtype_val.comp continuous_doubleBase) ?_, ?_⟩
  · have : (Subtype.val ∘ doubleBase) ∘
        (fun w : {w // 0 < Φ w} => sheetPoint (Φ := Φ) hs ⟨w, w.2.le⟩) = Subtype.val :=
      funext fun w => congrArg Subtype.val (doubleBase_sheetPoint hs _)
    rw [this]
    exact IsEmbedding.subtypeVal
  · have : range (fun w : {w // 0 < Φ w} => sheetPoint (Φ := Φ) hs ⟨w, w.2.le⟩) =
        {q : doubleSet Φ | 0 < s * (q : EuclideanSpace ℝ (Fin 3)) 2} := by
      ext q
      constructor
      · rintro ⟨w, rfl⟩
        show 0 < s * (s * √(Φ w))
        rw [← mul_assoc, hs, one_mul]
        exact Real.sqrt_pos.2 w.2
      · intro hq
        refine ⟨⟨doubleBase q, ?_⟩, sheetPoint_doubleBase hs (le_of_lt hq)⟩
        rw [← doubleSet_sq_two q]
        exact pow_two_pos_of_ne_zero (right_ne_zero_of_mul (ne_of_gt hq))
    rw [this]
    exact isOpen_lt continuous_const (continuous_const.mul
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val))

end Sheet


section Holes

/-- The centres of the holes: three around the origin, the others in a row far to the left. -/
def holeCentre (i : ℕ) : ℂ :=
  if h : i < 3 then 26 / 5 * slotDir ⟨i, h⟩ else ((-(10 + 2 * i) : ℝ) : ℂ)

theorem holeCentre_coe (k : Fin 3) : holeCentre k = 26 / 5 * slotDir k := dif_pos k.2

theorem holeCentre_of_le {i : ℕ} (h : 3 ≤ i) : holeCentre i = ((-(10 + 2 * i) : ℝ) : ℂ) :=
  dif_neg (not_lt.2 h)

theorem norm_holeCentre_coe (k : Fin 3) : ‖holeCentre k‖ = 26 / 5 := by
  rw [holeCentre_coe, norm_mul, norm_slotDir, mul_one]
  norm_num

theorem norm_holeCentre_of_le {i : ℕ} (h : 3 ≤ i) : ‖holeCentre i‖ = 10 + 2 * i := by
  rw [holeCentre_of_le h, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]

theorem norm_holeCentre_le (i : ℕ) : ‖holeCentre i‖ ≤ 10 + 2 * i := by
  by_cases h : i < 3
  · have := norm_holeCentre_coe ⟨i, h⟩
    have h0 : (0 : ℝ) ≤ i := i.cast_nonneg
    simp only at this
    linarith
  · exact (norm_holeCentre_of_le (not_lt.1 h)).le

theorem norm_holeCentre_ge (i : ℕ) : 26 / 5 ≤ ‖holeCentre i‖ := by
  by_cases h : i < 3
  · exact (norm_holeCentre_coe ⟨i, h⟩).ge
  · have h0 : (0 : ℝ) ≤ i := i.cast_nonneg
    rw [norm_holeCentre_of_le (not_lt.1 h)]
    linarith

/-- The directions of two slots are far apart. -/
theorem one_le_norm_slotDir_sub {j k : Fin 3} (h : j ≠ k) : 1 ≤ ‖slotDir j - slotDir k‖ := by
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [← one_le_sq_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply, slotDir_eq_cases,
    slotDir_eq_cases]
  fin_cases j <;> fin_cases k <;> first | exact absurd rfl h | simp <;> nlinarith

/-- Two centres are far apart. -/
theorem lt_dist_holeCentre {i j : ℕ} (h : i ≠ j) : 1 < dist (holeCentre i) (holeCentre j) := by
  wlog hij : i < j generalizing i j
  · rw [dist_comm]
    exact this h.symm (lt_of_le_of_ne (not_lt.1 hij) h.symm)
  by_cases hj : j < 3
  · have e := holeCentre_coe ⟨i, hij.trans hj⟩
    have e' := holeCentre_coe ⟨j, hj⟩
    have h1 := one_le_norm_slotDir_sub (j := ⟨i, hij.trans hj⟩) (k := ⟨j, hj⟩) fun h' =>
      h (congrArg Fin.val h')
    have h5 : ‖(26 / 5 : ℂ)‖ = 26 / 5 := by norm_num
    simp only at e e'
    rw [e, e', dist_eq_norm, ← mul_sub, norm_mul, h5]
    linarith
  · have hn := norm_holeCentre_of_le (not_lt.1 hj)
    have h1 := norm_holeCentre_le i
    have h2 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have h3 := norm_sub_norm_le (holeCentre j) (holeCentre i)
    rw [dist_comm, dist_eq_norm]
    linarith

/-- The radius of the disc. -/
def discRadius (g : ℕ) : ℝ := 2 * g + 12

theorem discRadius_pos (g : ℕ) : 0 < discRadius g := by unfold discRadius; positivity

/-- The plane, scaled so that the disc becomes the unit disc. -/
def scaling (g : ℕ) : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  (Homeomorph.smulOfNeZero (discRadius g)⁻¹ (inv_ne_zero (discRadius_pos g).ne')).trans
    Complex.orthonormalBasisOneI.repr.toHomeomorph

theorem dist_scaling (g : ℕ) (ζ ζ' : ℂ) :
    dist (scaling g ζ) (scaling g ζ') = dist ζ ζ' / discRadius g := by
  simp only [scaling, Homeomorph.trans_apply, LinearIsometryEquiv.coe_toHomeomorph,
    LinearIsometryEquiv.dist_map, Homeomorph.smulOfNeZero_apply]
  rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 (discRadius_pos g).le), inv_mul_eq_div]

theorem scaling_zero (g : ℕ) : scaling g 0 = 0 := by simp [scaling]

theorem norm_scaling (g : ℕ) (ζ : ℂ) : ‖scaling g ζ‖ = ‖ζ‖ / discRadius g := by
  have h := dist_scaling g ζ 0
  rwa [scaling_zero, dist_zero_right, dist_zero_right] at h

/-- The profile of the disc without the holes. -/
def holeProfile (g : ℕ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  roundProfile (fun i : Fin g => scaling g (holeCentre i)) fun _ => 2 / 5 / discRadius g

theorem holeProfile_cond (g : ℕ) : (∀ _ : Fin g, 0 < 2 / 5 / discRadius g) ∧
    (∀ i : Fin g, ‖scaling g (holeCentre i)‖ + 2 / 5 / discRadius g < 1) ∧
    Pairwise fun i j : Fin g => 2 / 5 / discRadius g + 2 / 5 / discRadius g <
      dist (scaling g (holeCentre i)) (scaling g (holeCentre j)) := by
  have h0 := discRadius_pos g
  refine ⟨fun _ => by positivity, fun i => ?_, fun i j hij => ?_⟩
  · rw [norm_scaling, ← add_div, div_lt_one h0]
    have h1 := norm_holeCentre_le i
    have h2 : (i : ℝ) + 1 ≤ g := by exact_mod_cast i.2
    unfold discRadius
    linarith
  · beta_reduce
    rw [dist_scaling, ← add_div, div_lt_div_iff_of_pos_right h0]
    have := lt_dist_holeCentre (fun h => hij (Fin.ext h))
    linarith

theorem holeProfile_pos_iff (g : ℕ) (ζ : ℂ) : 0 < holeProfile g (scaling g ζ) ↔
    ‖ζ‖ < discRadius g ∧ ∀ i : Fin g, 2 / 5 < dist ζ (holeCentre i) := by
  obtain ⟨h1, h2, h3⟩ := holeProfile_cond g
  have h0 := discRadius_pos g
  rw [← not_le, holeProfile, roundProfile_nonpos_iff h1 h2 h3, norm_scaling, one_le_div h0]
  simp only [dist_scaling, div_le_div_iff_of_pos_right h0]
  push Not
  rfl

theorem holeProfile_nonneg_iff (g : ℕ) (ζ : ℂ) : 0 ≤ holeProfile g (scaling g ζ) ↔
    ‖ζ‖ ≤ discRadius g ∧ ∀ i : Fin g, 2 / 5 ≤ dist ζ (holeCentre i) := by
  obtain ⟨h1, h2, h3⟩ := holeProfile_cond g
  have h0 := discRadius_pos g
  rw [← not_lt, holeProfile, roundProfile_neg_iff h1 h2 h3, norm_scaling, one_lt_div h0]
  simp only [dist_scaling, div_lt_div_iff_of_pos_right h0]
  push Not
  rfl

/-- The disc around the origin without three discs. -/
def threeHoledDisc : Set ℂ := {ζ | ‖ζ‖ < 10 ∧ ∀ k : Fin 3, 2 / 5 < ‖ζ - 26 / 5 * slotDir k‖}

theorem isOpen_threeHoledDisc : IsOpen threeHoledDisc := by
  have : threeHoledDisc = {ζ | ‖ζ‖ < 10} ∩ ⋂ k : Fin 3, {ζ | 2 / 5 < ‖ζ - 26 / 5 * slotDir k‖} := by
    ext
    simp [threeHoledDisc]
  rw [this]
  exact (isOpen_lt continuous_norm continuous_const).inter (isOpen_iInter_of_finite fun k =>
    isOpen_lt continuous_const (by fun_prop))

/-- The disc with three holes is connected. -/
theorem isConnected_threeHoledDisc : IsConnected threeHoledDisc := by
  have hn : ∀ k : Fin 3, ‖26 / 5 * slotDir k‖ = 26 / 5 := fun k => by
    rw [norm_mul, norm_slotDir]
    norm_num
  refine ⟨⟨0, by simp, fun k => by rw [zero_sub, norm_neg, hn]; norm_num⟩, ?_⟩
  -- removing one disc
  have key : ∀ (W : Set ℂ) (k : Fin 3), IsOpen W → IsPreconnected W →
      closedBall (26 / 5 * slotDir k) (2 / 5) ⊆ W →
        IsPreconnected (W \ closedBall (26 / 5 * slotDir k) (2 / 5)) := fun W k hW hc h => by
    have e : (fun ζ : ℂ => 26 / 5 * slotDir k + (2 / 5 : ℝ) • ζ) '' closedBall 0 1 =
        closedBall (26 / 5 * slotDir k) (2 / 5) := by
      rw [← image_image (fun ζ => 26 / 5 * slotDir k + ζ), image_smul, smul_unitClosedBall,
        Real.norm_of_nonneg (by norm_num), image_add_left, preimage_add_closedBall]
      simp
    rw [← e] at h ⊢
    refine Manifold.isPreconnected_sdiff_image_closedBall hW hc (by fun_prop)
      (fun a _ b _ h => ?_) h
    simpa using h
  have hsub : ∀ k : Fin 3, closedBall (26 / 5 * slotDir k) (2 / 5) ⊆ ball 0 10 := fun k =>
    closedBall_subset_ball' (by rw [dist_zero_right, hn]; norm_num)
  have hdis : ∀ j k : Fin 3, j ≠ k → Disjoint (closedBall (26 / 5 * slotDir j) (2 / 5))
      (closedBall (26 / 5 * slotDir k) (2 / 5)) := fun j k h => closedBall_disjoint_closedBall (by
    have h1 := one_le_norm_slotDir_sub h
    rw [dist_eq_norm, ← mul_sub, norm_mul, show ‖(26 / 5 : ℂ)‖ = 26 / 5 by norm_num]
    linarith)
  have hV : threeHoledDisc = ((ball 0 10 \ closedBall (26 / 5 * slotDir 0) (2 / 5)) \
      closedBall (26 / 5 * slotDir 1) (2 / 5)) \ closedBall (26 / 5 * slotDir 2) (2 / 5) := by
    ext ζ
    simp [threeHoledDisc, Fin.forall_fin_succ, dist_eq_norm, and_assoc]
  rw [hV]
  refine key _ 2 ((isOpen_ball.sdiff isClosed_closedBall).sdiff isClosed_closedBall) (key _ 1
    (isOpen_ball.sdiff isClosed_closedBall) (key _ 0 isOpen_ball (convex_ball 0 10).isPreconnected
      (hsub 0)) ?_) ?_
  · exact subset_sdiff.2 ⟨hsub 1, hdis 1 0 (by decide)⟩
  · exact subset_sdiff.2 ⟨subset_sdiff.2 ⟨hsub 2, hdis 2 0 (by decide)⟩, hdis 2 1 (by decide)⟩

variable {g : ℕ}

theorem holeProfile_pos_of_mem {ζ : ℂ} (h : ζ ∈ threeHoledDisc) :
    0 < holeProfile g (scaling g ζ) := by
  rw [holeProfile_pos_iff]
  refine ⟨h.1.trans (by unfold discRadius; have := g.cast_nonneg (α := ℝ); linarith), fun i => ?_⟩
  by_cases hi : (i : ℕ) < 3
  · have := h.2 ⟨i, hi⟩
    rwa [← holeCentre_coe, ← dist_eq_norm] at this
  · have h1 := norm_holeCentre_of_le (not_lt.1 hi)
    have h2 := norm_sub_norm_le (holeCentre i) ζ
    have h3 : (3 : ℝ) ≤ (i : ℕ) := by exact_mod_cast not_lt.1 hi
    have h4 := h.1
    rw [dist_comm, dist_eq_norm]
    linarith

/-- The ray from the first hole to the outer circle. -/
theorem holeProfile_nonneg_of_ray {x : ℝ} (h1 : 28 / 5 ≤ x) (h2 : x ≤ discRadius g) :
    0 ≤ holeProfile g (scaling g x) := by
  rw [holeProfile_nonneg_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  refine ⟨h2, fun i => ?_⟩
  have key : ∀ z : ℂ, z.re ≤ 26 / 5 → 2 / 5 ≤ dist (x : ℂ) z := fun z hz => by
    have := Complex.re_le_norm ((x : ℂ) - z)
    rw [Complex.sub_re, Complex.ofReal_re] at this
    rw [dist_eq_norm]
    linarith
  refine key _ ?_
  by_cases hi : (i : ℕ) < 3
  · exact (Complex.re_le_norm _).trans (norm_holeCentre_coe ⟨i, hi⟩).le
  · rw [holeCentre_of_le (not_lt.1 hi), Complex.ofReal_re]
    have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    linarith

/-- The profile is positive near the origin. -/
theorem holeProfile_pos_of_mem_ball {w : EuclideanSpace ℝ (Fin 2)}
    (h : w ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (discRadius g)⁻¹) : 0 < holeProfile g w := by
  obtain ⟨ζ, rfl⟩ := (scaling g).surjective w
  have h0 := discRadius_pos g
  rw [mem_ball_zero_iff, norm_scaling, ← one_div, div_lt_div_iff_of_pos_right h0] at h
  rw [holeProfile_pos_iff]
  refine ⟨h.trans (by unfold discRadius; have := g.cast_nonneg (α := ℝ); linarith), fun i => ?_⟩
  have h1 := norm_holeCentre_ge i
  have h2 := norm_sub_norm_le (holeCentre i) ζ
  rw [dist_comm, dist_eq_norm]
  linarith

theorem univBall_mem_ball (g : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    univBall (0 : EuclideanSpace ℝ (Fin 2)) (discRadius g)⁻¹ x ∈
      ball (0 : EuclideanSpace ℝ (Fin 2)) (discRadius g)⁻¹ := by
  have h := (univBall (0 : EuclideanSpace ℝ (Fin 2)) (discRadius g)⁻¹).map_source (x := x) (by simp)
  rwa [univBall_target _ (inv_pos.2 (discRadius_pos g))] at h

/-- A disc in the lower sheet, over the middle of the disc with holes. -/
def lowerDisc (g : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : doubleSet (holeProfile g) :=
  sheetPoint (s := -1) (by norm_num) ⟨univBall 0 (discRadius g)⁻¹ x,
    (holeProfile_pos_of_mem_ball (univBall_mem_ball g x)).le⟩

theorem isOpenEmbedding_lowerDisc (g : ℕ) : IsOpenEmbedding (lowerDisc g) := by
  have h : IsOpenEmbedding fun x => (⟨univBall 0 (discRadius g)⁻¹ x,
      holeProfile_pos_of_mem_ball (univBall_mem_ball g x)⟩ : {w // 0 < holeProfile g w}) :=
    .of_comp _ (isOpen_lt continuous_const (continuous_roundProfile _ _)).isOpenEmbedding_subtypeVal
      ((univBall _ _).isOpenEmbedding (univBall_source _ _))
  exact (isOpenEmbedding_sheetPoint (continuous_roundProfile _ _) (by norm_num)).comp h

/-- The disc lies below the plane, over points close to the origin. -/
theorem of_mem_lowerDisc {q : doubleSet (holeProfile g)}
    (hq : q ∈ lowerDisc g '' ball 0 1) : (q : EuclideanSpace ℝ (Fin 3)) 2 < 0 ∧
      ‖(scaling g).symm (doubleBase q)‖ < 1 := by
  obtain ⟨x, -, rfl⟩ := hq
  constructor
  · show -1 * √(holeProfile g _) < 0
    have := Real.sqrt_pos.2 (holeProfile_pos_of_mem_ball (univBall_mem_ball g x))
    linarith
  · have h := univBall_mem_ball g x
    rw [lowerDisc, doubleBase_sheetPoint]
    obtain ⟨ζ, hζ⟩ := (scaling g).surjective (univBall 0 (discRadius g)⁻¹ x)
    simp only [← hζ, Homeomorph.symm_apply_apply]
    rwa [← hζ, mem_ball_zero_iff, norm_scaling, ← one_div,
      div_lt_div_iff_of_pos_right (discRadius_pos g)] at h

/-- The double without the disc. -/
theorem isOfType_compl_lowerDisc (g : ℕ) :
    IsOfType ↥(lowerDisc g '' ball 0 1)ᶜ g 1 0 := by
  obtain ⟨h1, h2, h3⟩ := holeProfile_cond g
  obtain ⟨E⟩ : Nonempty (doubleSet (holeProfile g) ≃ₜ standard g) :=
    nonempty_homeomorph_doubleSet_roundProfile _ _ h1 h2 h3
  have hU : (⋃ _ : Fin 1, E ∘ lowerDisc g '' ball 0 1) ∪
      ((∅ : Finset (standard g)) : Set (standard g)) = E '' (lowerDisc g '' ball 0 1) := by
    rw [iUnion_const, Finset.coe_empty, union_empty, image_comp]
  refine ⟨fun _ => E ∘ lowerDisc g, ∅,
    fun _ => E.isOpenEmbedding.comp (isOpenEmbedding_lowerDisc g),
    fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => by simp, rfl,
    ⟨E.subtype fun q => ?_⟩⟩
  rw [hU]
  exact not_congr E.injective.mem_set_image.symm

/-- A point of the upper sheet is not on the disc. -/
theorem sheetPoint_one_notMem (w : {w | 0 ≤ holeProfile g w}) :
    sheetPoint (one_mul 1) w ∉ lowerDisc g '' ball 0 1 := fun h => by
  have h1 : 1 * √(holeProfile g w) < 0 := (of_mem_lowerDisc h).1
  have := Real.sqrt_nonneg (holeProfile g w)
  linarith

/-- The points of the ray from the first hole to the outer circle. -/
def rayPoint (g : ℕ) (s : unitInterval) : ℝ := 28 / 5 + s * (discRadius g - 28 / 5)

theorem rayPoint_mem (g : ℕ) (s : unitInterval) :
    28 / 5 ≤ rayPoint g s ∧ rayPoint g s ≤ discRadius g := by
  have h0 : 28 / 5 < discRadius g := by
    unfold discRadius
    have := g.cast_nonneg (α := ℝ)
    linarith
  have h1 := s.2.1
  have h2 := s.2.2
  constructor <;> unfold rayPoint <;> nlinarith

/-- A point of the lower sheet on the ray is not on the disc. -/
theorem sheetPoint_neg_one_notMem (s : unitInterval)
    (h : 0 ≤ holeProfile g (scaling g (rayPoint g s))) :
    sheetPoint (s := -1) (by norm_num) ⟨scaling g (rayPoint g s), h⟩ ∉ lowerDisc g '' ball 0 1 := by
  intro h
  have h1 := (of_mem_lowerDisc h).2
  have h2 := (rayPoint_mem g s).1
  rw [doubleBase_sheetPoint, Homeomorph.symm_apply_apply, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)] at h1
  linarith

open Classical in
/-- **A planar part of the surface** with three independent holes. -/
theorem exists_planarPart (hg : 3 ≤ g) :
    ∃ (e : ℂ → standardSurface g) (r : C(standardSurface g, ℂ)) (b c : standardSurface g)
      (u : Path b c) (v : Path c b),
      IsOpenEmbedding (threeHoledDisc.domRestrict e) ∧ (∀ ζ ∈ threeHoledDisc, r (e ζ) = ζ) ∧
      (∀ q (k : Fin 3), 2 / 5 ≤ ‖r q - 26 / 5 * slotDir k‖) ∧
      (∀ s, r (u s) = rayPoint g s) ∧ (∀ s, r (u s) ∈ threeHoledDisc → u s = e (r (u s))) ∧
      (∀ s, r (v s) = rayPoint g (unitInterval.symm s)) ∧ ∀ s, v s ∉ e '' threeHoledDisc := by
  obtain ⟨F⟩ := nonempty_homeomorph_of_isOfType (isOfType_compl_lowerDisc g)
    (isOfType_standardSurface g)
  have hΦ : Continuous (holeProfile g) := continuous_roundProfile _ _
  have hray : ∀ s, 0 ≤ holeProfile g (scaling g (rayPoint g s)) := fun s =>
    holeProfile_nonneg_of_ray (rayPoint_mem g s).1 (rayPoint_mem g s).2
  let up : {w | 0 ≤ holeProfile g w} → standardSurface g := fun w => F ⟨_, sheetPoint_one_notMem w⟩
  have hup : Continuous up :=
    F.continuous.comp ((continuous_sheetPoint hΦ _).subtype_mk _)
  let low : unitInterval → standardSurface g := fun s =>
    F ⟨_, sheetPoint_neg_one_notMem s (hray s)⟩
  have hrc : Continuous fun s => (⟨scaling g (rayPoint g s), hray s⟩ : {w | 0 ≤ holeProfile g w}) :=
    ((scaling g).continuous.comp (by unfold rayPoint; fun_prop)).subtype_mk _
  have hlow : Continuous low :=
    F.continuous.comp (((continuous_sheetPoint hΦ _).comp hrc).subtype_mk _)
  -- the two sheets meet at the ends of the ray
  have hend : ∀ s, s = 0 ∨ s = 1 → low s = up ⟨scaling g (rayPoint g s), hray s⟩ := fun s hs => by
    have h0 : holeProfile g (scaling g (rayPoint g s)) = 0 := by
      refine le_antisymm (not_lt.1 fun h => ?_) (hray s)
      rw [holeProfile_pos_iff] at h
      rcases hs with rfl | rfl
      · have h1 := h.2 ⟨0, by omega⟩
        have h2 := holeCentre_coe 0
        have h3 : slotDir 0 = 1 := by simp [slotDir_eq_cases]
        rw [Fin.val_zero, h3] at h2
        norm_num [rayPoint, h2, dist_eq_norm] at h1
      · have h1 := h.1
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [(rayPoint_mem g 1).1])] at h1
        norm_num [rayPoint] at h1
    refine congrArg F (Subtype.ext (Subtype.ext ?_))
    show point₃ _ _ _ = point₃ _ _ _
    simp only [h0, Real.sqrt_zero, mul_zero]
  let r : C(standardSurface g, ℂ) := ⟨fun q => (scaling g).symm (doubleBase (F.symm q).1),
    (scaling g).symm.continuous.comp (continuous_subtype_val.comp (continuous_doubleBase.comp
      (continuous_subtype_val.comp F.symm.continuous)))⟩
  have hrup : ∀ ζ (h : 0 ≤ holeProfile g (scaling g ζ)), r (up ⟨_, h⟩) = ζ := fun ζ h => by
    show (scaling g).symm (doubleBase (F.symm (F _)).1) = ζ
    rw [F.symm_apply_apply, doubleBase_sheetPoint, Homeomorph.symm_apply_apply]
  have hrlow : ∀ s, r (low s) = rayPoint g s := fun s => by
    show (scaling g).symm (doubleBase (F.symm (F _)).1) = _
    rw [F.symm_apply_apply, doubleBase_sheetPoint, Homeomorph.symm_apply_apply]
  let e : ℂ → standardSurface g := fun ζ => if h : 0 ≤ holeProfile g (scaling g ζ) then up ⟨_, h⟩
    else up ⟨_, hray 0⟩
  have he : ∀ ζ (h : 0 ≤ holeProfile g (scaling g ζ)), e ζ = up ⟨_, h⟩ := fun ζ h => dif_pos h
  let u : Path (up ⟨_, hray 0⟩) (up ⟨_, hray 1⟩) :=
    ⟨⟨fun s => up ⟨_, hray s⟩, hup.comp hrc⟩, rfl, rfl⟩
  let v : Path (up ⟨_, hray 1⟩) (up ⟨_, hray 0⟩) :=
    ⟨⟨fun s => low (unitInterval.symm s), hlow.comp unitInterval.continuous_symm⟩,
      by simp [hend], by simp [hend]⟩
  refine ⟨e, r, _, _, u, v, ?_, fun ζ hζ => ?_, fun q k => ?_, fun s => hrup _ _, fun s hs => ?_,
    fun s => hrlow _, ?_⟩
  · have h1 : IsOpenEmbedding fun ζ : threeHoledDisc =>
        sheetPoint (one_mul 1) ⟨scaling g ζ, (holeProfile_pos_of_mem ζ.2).le⟩ := by
      have h2 : IsOpenEmbedding fun ζ : threeHoledDisc =>
          (⟨scaling g ζ, holeProfile_pos_of_mem ζ.2⟩ : {w // 0 < holeProfile g w}) :=
        .of_comp _ (isOpen_lt continuous_const hΦ).isOpenEmbedding_subtypeVal
          ((scaling g).isOpenEmbedding.comp isOpen_threeHoledDisc.isOpenEmbedding_subtypeVal)
      exact (isOpenEmbedding_sheetPoint hΦ (one_mul 1)).comp h2
    have h3 : IsOpenEmbedding (codRestrict _ (lowerDisc g '' ball 0 1)ᶜ fun ζ : threeHoledDisc =>
        sheetPoint_one_notMem ⟨scaling g ζ, (holeProfile_pos_of_mem ζ.2).le⟩) := by
      refine ⟨h1.isEmbedding.codRestrict _ _, ?_⟩
      convert h1.isOpen_range.preimage continuous_subtype_val
      ext q
      simp [Subtype.ext_iff]
    have h4 : threeHoledDisc.domRestrict e = fun ζ : threeHoledDisc =>
      up ⟨scaling g ζ, (holeProfile_pos_of_mem ζ.2).le⟩ := funext fun ζ => he _ _
    rw [h4]
    exact F.isOpenEmbedding.comp h3
  · rw [he _ (holeProfile_pos_of_mem hζ).le, hrup]
  · have h1 : 0 ≤ holeProfile g (scaling g (r q)) := by
      show 0 ≤ holeProfile g (scaling g ((scaling g).symm _))
      rw [Homeomorph.apply_symm_apply]
      exact (doubleBase (F.symm q).1).2
    have h2 := ((holeProfile_nonneg_iff g _).1 h1).2 ⟨k, by omega⟩
    rwa [holeCentre_coe, dist_eq_norm] at h2
  · have h1 : r (u s) = rayPoint g s := hrup _ _
    rw [h1, he _ (hray s)]
    rfl
  · rintro s ⟨ζ, hζ, h⟩
    have h1 := congrArg (fun q => ((F.symm q).1 : EuclideanSpace ℝ (Fin 3)) 2) h
    have h2 : 0 < √(holeProfile g (scaling g ζ)) := Real.sqrt_pos.2 (holeProfile_pos_of_mem hζ)
    have h3 := Real.sqrt_nonneg (holeProfile g (scaling g (rayPoint g (unitInterval.symm s))))
    simp only [he _ (holeProfile_pos_of_mem hζ).le] at h1
    simp only [up, F.symm_apply_apply] at h1
    have h4 : 1 * √(holeProfile g (scaling g ζ)) =
        -1 * √(holeProfile g (scaling g (rayPoint g (unitInterval.symm s)))) :=
      h1.trans (congrArg (fun q => (q.1 : EuclideanSpace ℝ (Fin 3)) 2) (F.symm_apply_apply _))
    linarith

end Holes

end FurtherTheory.HomologyCylinders

end
