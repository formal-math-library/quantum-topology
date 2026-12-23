/-
Simply connected covers of parts of a torus with a hole.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.HandleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Surface
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Covers of a torus with a hole

The torus without a disc about the origin is covered by the plane without the discs about the
Gaussian integers.  The parts over two annuli and over their intersection, a square without its
corners, are contractible.

## Main definitions

* `FurtherProofs.InstantonKnot.piercedPlane`: the plane without the discs.
* `FurtherProofs.InstantonKnot.annulusPlane`, `FurtherProofs.InstantonKnot.squarePlane`: the
  parts.
* `FurtherProofs.InstantonKnot.coverMap`: the projection of such a part, times another plane, to
  the product of the torus with a hole and another torus.

## Main results

* `FurtherProofs.InstantonKnot.contractibleSpace_annulusPlane`,
  `FurtherProofs.InstantonKnot.contractibleSpace_squarePlane`
* `FurtherProofs.InstantonKnot.isLocalHomeomorph_coverMap`
* `FurtherProofs.InstantonKnot.Sheet.eq_of_coverMap_eq`: periodic functions over an annulus.
-/

open scoped Manifold ContDiff
open Set Manifold Metric HeegaardFloer FurtherProofs.PropertyP
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A set is contractible if each of its points is joined to one point by two segments in it which
depend continuously on the point. -/
theorem contractibleSpace_of_segment {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Set V} {c : V} {ρ : V → V} (hρ : Continuous ρ) (h : ∀ z ∈ W, segment ℝ z (ρ z) ⊆ W)
    (h' : ∀ z ∈ W, segment ℝ (ρ z) c ⊆ W) (hW : W.Nonempty) : ContractibleSpace W := by
  have hl (a b : V) (s : unitInterval) : AffineMap.lineMap a b (s : ℝ) ∈ segment ℝ a b := by
    rw [segment_eq_image_lineMap]
    exact ⟨s, s.2, rfl⟩
  have hρW (z : W) : ρ z ∈ W := h z z.2 (right_mem_segment ℝ _ _)
  obtain ⟨w, hw⟩ := hW
  have hc : c ∈ W := h' w hw (right_mem_segment ℝ _ _)
  let r : C(W, W) := ⟨fun z => ⟨ρ z, hρW z⟩, by fun_prop⟩
  have h1 : (ContinuousMap.id W).Homotopic r := ⟨{
    toFun p := ⟨AffineMap.lineMap (p.2 : V) (ρ p.2) (p.1 : ℝ), h _ p.2.2 (hl _ _ _)⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      simp only [AffineMap.lineMap_apply_module]
      fun_prop
    map_zero_left z := Subtype.ext (by simp)
    map_one_left z := Subtype.ext (by simp [r]) }⟩
  have h2 : r.Homotopic (.const W ⟨c, hc⟩) := ⟨{
    toFun p := ⟨AffineMap.lineMap (ρ p.2) c (p.1 : ℝ), h' _ p.2.2 (hl _ _ _)⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      simp only [AffineMap.lineMap_apply_module]
      fun_prop
    map_zero_left z := Subtype.ext (by simp [r])
    map_one_left z := Subtype.ext (by simp) }⟩
  exact (contractible_iff_id_nullhomotopic W).2 ⟨⟨c, hc⟩, h1.trans h2⟩

/-- The plane without the discs about the Gaussian integers covers the torus with a hole. -/
def piercedPlane : Set ℂ := torusMap ⁻¹' holedSurface originCoordinates 0

theorem mem_piercedPlane {z : ℂ} :
    z ∈ piercedPlane ↔ ∀ m n : ℤ, 1 / 16 < (z.re - m) ^ 2 + (z.im - n) ^ 2 := by
  have h1 (w : ℂ) : w ∈ closedBall (0 : ℂ) 1 ↔ w.re ^ 2 + w.im ^ 2 ≤ 1 := by
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg w), Complex.sq_norm,
      Complex.normSq_apply, sq, sq]
  constructor
  · intro hz m n
    by_contra! h2
    refine hz ⟨4 * (z - ⟨m, n⟩), (h1 _).2 ?_, ?_⟩
    · rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        Complex.sub_re, Complex.sub_im]
      nlinarith
    · show originCoord.symm _ = _
      rw [originCoord_symm, mul_div_cancel_left₀ _ (by norm_num)]
      exact torusMap_eq_iff.2 ⟨m, n, (sub_add_cancel _ _).symm⟩
  · rintro h2 ⟨w, hw, hwz⟩
    obtain ⟨m, n, rfl⟩ := torusMap_eq_iff.1 ((originCoord_symm w).symm.trans hwz)
    have h3 := h2 m n
    rw [show w / 4 = ((1 / 4 : ℝ) : ℂ) * w by push_cast; ring, Complex.add_re, Complex.add_im,
      add_sub_cancel_right, add_sub_cancel_right, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul] at h3
    have h4 := (h1 w).1 hw
    nlinarith

theorem isOpen_piercedPlane : IsOpen piercedPlane :=
  (holedSurface originCoordinates 0).isOpen.preimage
    (AngleTorus.continuous_proj.comp (continuous_const.mul continuous_id))

/-- The part of the plane without the discs where the coordinate `i` is between zero and one. -/
def annulusPlane (i : Fin 2) : Set ℂ := {z ∈ piercedPlane | ![z.re, z.im] i ∈ Ioo (0 : ℝ) 1}

/-- The part over one square. -/
def squarePlane : Set ℂ := annulusPlane 0 ∩ annulusPlane 1

theorem isOpen_annulusPlane (i : Fin 2) : IsOpen (annulusPlane i) := by
  refine isOpen_piercedPlane.inter (isOpen_Ioo.preimage ?_)
  revert i
  exact Fin.forall_fin_two.2 ⟨Complex.continuous_re, Complex.continuous_im⟩

/-- Moving a coordinate to the middle between the discs. -/
private theorem lt_of_combination {x y a b : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (h : ∀ m n : ℤ, 1 / 16 < (x - m) ^ 2 + (y - n) ^ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (m n : ℤ) : 1 / 16 < (a * x + b * (1 / 2) - m) ^ 2 + (y - n) ^ 2 := by
  obtain ⟨hx0, hx1⟩ := hx
  have h1 := h m n
  obtain rfl : a = 1 - b := by linarith
  rcases le_or_gt m 0 with hm | hm
  · have hm' : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    rcases le_total x (1 / 2) with h2 | h2
    · nlinarith [mul_nonneg hb (sub_nonneg.2 h2)]
    · nlinarith [mul_nonneg ha (sub_nonneg.2 h2), sq_nonneg (y - n)]
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rcases le_total x (1 / 2) with h2 | h2
    · nlinarith [mul_nonneg ha (sub_nonneg.2 h2), sq_nonneg (y - n)]
    · nlinarith [mul_nonneg hb (sub_nonneg.2 h2)]

/-- The points whose coordinate `i` is `1 / 2` are not in the discs. -/
private theorem lt_half_sub_sq (m : ℤ) (r : ℝ) : 1 / 16 < (1 / 2 - m : ℝ) ^ 2 + r ^ 2 := by
  rcases le_or_gt m 0 with hm | hm
  · have hm' : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    nlinarith [sq_nonneg r]
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [sq_nonneg r]

/-- The point in the middle of the square. -/
private def center : ℂ := ⟨1 / 2, 1 / 2⟩

private theorem center_mem : center ∈ squarePlane := by
  have h : center ∈ piercedPlane := mem_piercedPlane.2 fun m n => lt_half_sub_sq m _
  exact ⟨⟨h, by norm_num [center]⟩, h, by norm_num [center]⟩

private theorem combination_mem {x a b : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : a * x + b * (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
  convex_Ioo 0 1 hx (by norm_num) ha hb hab

/-- The parts over the annuli are contracted to the middle line and to its center. -/
private theorem contractible_aux {W : Set ℂ} {ρ : ℂ → ℂ} (hρ : Continuous ρ)
    (h : ∀ z ∈ W, segment ℝ z (ρ z) ⊆ W) (h' : ∀ z ∈ W, segment ℝ (ρ z) center ⊆ W)
    (hW : center ∈ W) :
    ContractibleSpace {p : ℂ × EuclideanSpace ℝ (Fin 2) | p.1 ∈ W} := by
  refine contractibleSpace_of_segment (c := (center, 0)) (ρ := fun p => (ρ p.1, p.2))
    (by fun_prop) ?_ ?_ ⟨(center, 0), hW⟩
  · rintro p hp _ ⟨a, b, ha, hb, hab, rfl⟩
    exact h _ hp ⟨a, b, ha, hb, hab, rfl⟩
  · rintro p hp _ ⟨a, b, ha, hb, hab, rfl⟩
    exact h' _ hp ⟨a, b, ha, hb, hab, rfl⟩

/-- The projection to the middle line of an annulus. -/
private def middle (i : Fin 2) (z : ℂ) : ℂ :=
  ![⟨1 / 2, z.im⟩, ⟨z.re, 1 / 2⟩] i

private theorem continuous_middle (i : Fin 2) : Continuous (middle i) := by
  have h {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g) :
      Continuous fun z => (⟨f z, g z⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
  revert i
  exact Fin.forall_fin_two.2 ⟨h continuous_const Complex.continuous_im,
    h Complex.continuous_re continuous_const⟩

private theorem segment_middle_subset (i : Fin 2) {z : ℂ} (hz : z ∈ annulusPlane i) :
    segment ℝ z (middle i z) ⊆ annulusPlane i := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  obtain ⟨hz, hi⟩ := hz
  rw [mem_piercedPlane] at hz
  revert i
  refine Fin.forall_fin_two.2 ⟨fun hi => ?_, fun hi => ?_⟩
  · have h1 : a • z + b • middle 0 z = ⟨a * z.re + b * (1 / 2), z.im⟩ := by
      refine Complex.ext (by simp [middle]) ?_
      simp [middle, ← add_mul, hab]
    rw [h1]
    exact ⟨mem_piercedPlane.2 fun m n => lt_of_combination hi hz ha hb hab m n,
      combination_mem hi ha hb hab⟩
  · have h1 : a • z + b • middle 1 z = ⟨z.re, a * z.im + b * (1 / 2)⟩ := by
      refine Complex.ext ?_ (by simp [middle])
      simp [middle, ← add_mul, hab]
    rw [h1]
    refine ⟨mem_piercedPlane.2 fun m n => ?_, combination_mem hi ha hb hab⟩
    rw [add_comm]
    exact lt_of_combination hi (fun m n => (hz n m).trans_eq (add_comm _ _)) ha hb hab n m

private theorem segment_center_subset (i : Fin 2) (z : ℂ) :
    segment ℝ (middle i z) center ⊆ annulusPlane i := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have h0 : a * (1 / 2) + b * (1 / 2) = 1 / 2 := by rw [← add_mul, hab, one_mul]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have h1 : (a • middle 0 z + b • center).re = 1 / 2 := by simpa [middle, center] using h0
    exact ⟨mem_piercedPlane.2 fun m n => h1 ▸ lt_half_sub_sq m _, by
      show (_ : ℂ).re ∈ _
      rw [h1]
      norm_num⟩
  · have h1 : (a • middle 1 z + b • center).im = 1 / 2 := by simpa [middle, center] using h0
    refine ⟨mem_piercedPlane.2 fun m n => ?_, by
      show (_ : ℂ).im ∈ _
      rw [h1]
      norm_num⟩
    rw [h1, add_comm]
    exact lt_half_sub_sq n _

instance contractibleSpace_annulusPlane (i : Fin 2) :
    ContractibleSpace {p : ℂ × EuclideanSpace ℝ (Fin 2) | p.1 ∈ annulusPlane i} :=
  contractible_aux (continuous_middle i) (fun _ => segment_middle_subset i)
    (fun z _ => segment_center_subset i z) (by
      revert i
      exact Fin.forall_fin_two.2 center_mem)

instance contractibleSpace_squarePlane :
    ContractibleSpace {p : ℂ × EuclideanSpace ℝ (Fin 2) | p.1 ∈ squarePlane} := by
  have h : Convex ℝ (Complex.imLm ⁻¹' Ioo 0 1) := (convex_Ioo 0 1).linear_preimage _
  have hW {w : ℂ} (hw : w ∈ annulusPlane 0) (hw' : w.im ∈ Ioo (0 : ℝ) 1) : w ∈ squarePlane :=
    ⟨hw, hw.1, hw'⟩
  have hm {z : ℂ} (hz : z ∈ squarePlane) : middle 0 z ∈ Complex.imLm ⁻¹' Ioo 0 1 := hz.2.2
  have hc : center ∈ Complex.imLm ⁻¹' Ioo 0 1 := center_mem.2.2
  exact contractible_aux (continuous_middle 0)
    (fun z hz w hw => hW (segment_middle_subset 0 hz.1 hw)
      (h.segment_subset (x := z) hz.2.2 (hm hz) hw))
    (fun z hz w hw => hW (segment_center_subset 0 z hw) (h.segment_subset (hm hz) hc hw))
    center_mem

/-- The product of a part of the plane without the discs and another plane. -/
abbrev Sheet (W : Set ℂ) : Type := {p : ℂ × EuclideanSpace ℝ (Fin 2) | p.1 ∈ W}

variable {W : Set ℂ}

/-- The projection to the product of the torus with a hole and another torus. -/
def coverMap (hW : W ⊆ piercedPlane) (p : Sheet W) :
    holedSurface originCoordinates 0 × FlatTorus 2 :=
  (⟨torusMap p.1.1, hW p.2⟩, FlatTorus.proj p.1.2)

theorem continuous_coverMap (hW : W ⊆ piercedPlane) : Continuous (coverMap hW) :=
  ((isLocalDiffeomorph_torusMap.isLocalHomeomorph.continuous.comp
    (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
      (FlatTorus.isLocalHomeomorph_proj.continuous.comp
        (continuous_snd.comp continuous_subtype_val))

theorem isLocalHomeomorph_coverMap (hW : W ⊆ piercedPlane) (hWo : IsOpen W) :
    IsLocalHomeomorph (coverMap hW) := by
  have h1 : IsLocalHomeomorph fun p : ℂ × EuclideanSpace ℝ (Fin 2) =>
      (torusMap p.1, FlatTorus.proj p.2) := fun p => by
    obtain ⟨e, he, h⟩ := isLocalDiffeomorph_torusMap.isLocalHomeomorph p.1
    obtain ⟨e', he', h'⟩ := FlatTorus.isLocalHomeomorph_proj p.2
    exact ⟨e.prod e', ⟨he, he'⟩, by rw [h, h']; rfl⟩
  have h2 : IsLocalHomeomorph fun q : holedSurface originCoordinates 0 × FlatTorus 2 =>
      ((q.1 : AngleTorus), q.2) :=
    ((holedSurface originCoordinates 0).isOpen.isOpenEmbedding_subtypeVal.prodMap
      .id).isLocalHomeomorph
  exact .of_comp
    (h1.comp (hWo.preimage continuous_fst).isOpenEmbedding_subtypeVal.isLocalHomeomorph) h2
      (continuous_coverMap hW)

theorem mem_range_coverMap {hW : W ⊆ piercedPlane}
    {q : holedSurface originCoordinates 0 × FlatTorus 2} :
    q ∈ range (coverMap hW) ↔ ∃ z ∈ W, torusMap z = q.1 := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.1.1, p.2, rfl⟩
  · rintro ⟨z, hz, h⟩
    obtain ⟨y, hy⟩ := FlatTorus.proj_surjective q.2
    exact ⟨⟨(z, y), hz⟩, Prod.ext (Subtype.ext h) hy⟩

theorem coverMap_eq_iff {hW : W ⊆ piercedPlane} {p q : Sheet W} :
    coverMap hW p = coverMap hW q ↔ ∃ (m n : ℤ) (k : Fin 2 → ℤ),
      q.1 = p.1 + (⟨m, n⟩, WithLp.toLp 2 fun i => (k i : ℝ)) := by
  rw [coverMap, coverMap, Prod.ext_iff, Subtype.ext_iff, torusMap_eq_iff,
    FlatTorus.proj_eq_proj_iff]
  constructor
  · rintro ⟨⟨m, n, h⟩, h'⟩
    choose k hk using h'
    refine ⟨m, n, k, Prod.ext h (PiLp.ext fun i => ?_)⟩
    exact sub_eq_iff_eq_add'.1 (hk i)
  · rintro ⟨m, n, k, h⟩
    exact ⟨⟨m, n, congrArg Prod.fst h⟩, fun i => ⟨k i, by simp [h]⟩⟩

/-- Each point of the torus with a hole has coordinates in the unit square. -/
theorem exists_torusMap_eq_of_mem (x : holedSurface originCoordinates 0) :
    ∃ z, torusMap z = x ∧ z ∈ piercedPlane ∧ z.re ∈ Ico (0 : ℝ) 1 ∧ z.im ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨z, hz⟩ := torusMap_surjective x
  have h1 : torusMap ⟨Int.fract z.re, Int.fract z.im⟩ = x := by
    rw [← hz]
    exact torusMap_eq_iff.2 ⟨⌊z.re⌋, ⌊z.im⌋, Complex.ext (by simp) (by simp)⟩
  exact ⟨_, h1, (h1 ▸ x.2 : torusMap _ ∈ holedSurface originCoordinates 0),
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem annulusPlane_subset (i : Fin 2) : annulusPlane i ⊆ piercedPlane := fun _ hz => hz.1

theorem squarePlane_subset : squarePlane ⊆ piercedPlane := fun _ hz => hz.1.1

/-- The two annuli cover the torus with a hole. -/
theorem range_coverMap_union : range (coverMap (annulusPlane_subset 0)) ∪
    range (coverMap (annulusPlane_subset 1)) = univ := by
  refine eq_univ_of_forall fun q => ?_
  obtain ⟨z, hz, hz', h0, h1⟩ := exists_torusMap_eq_of_mem q.1
  rcases h0.1.eq_or_lt with h2 | h2
  · refine .inr (mem_range_coverMap.2 ⟨z, ⟨hz', ?_⟩, hz⟩)
    refine ⟨h1.1.lt_of_ne fun h3 => ?_, h1.2⟩
    have h4 := mem_piercedPlane.1 hz' 0 0
    rw [← h2, ← h3] at h4
    norm_num at h4
  · exact .inl (mem_range_coverMap.2 ⟨z, ⟨hz', h2, h0.2⟩, hz⟩)

/-- The two annuli meet in one square. -/
theorem range_coverMap_inter : range (coverMap squarePlane_subset) =
    range (coverMap (annulusPlane_subset 0)) ∩ range (coverMap (annulusPlane_subset 1)) := by
  ext q
  simp only [mem_inter_iff, mem_range_coverMap]
  constructor
  · rintro ⟨z, hz, h⟩
    exact ⟨⟨z, hz.1, h⟩, z, hz.2, h⟩
  · rintro ⟨⟨z, hz, h⟩, w, hw, h'⟩
    obtain ⟨m, n, rfl⟩ := torusMap_eq_iff.1 (h.trans h'.symm)
    have h1 : torusMap (z + ⟨0, n⟩) = q.1 := by
      rw [← h]
      exact (torusMap_eq_iff.2 ⟨0, n, by simp⟩).symm
    have h2 : z + ⟨0, n⟩ ∈ piercedPlane :=
      (h1 ▸ q.1.2 : torusMap _ ∈ holedSurface originCoordinates 0)
    refine ⟨_, ⟨⟨h2, ?_⟩, h2, ?_⟩, h1⟩
    · simpa using hz.2
    · simpa using hw.2

/-- The translation by `a`. -/
def Sheet.shift (a : ℂ × EuclideanSpace ℝ (Fin 2)) (h : ∀ z ∈ W, z + a.1 ∈ W) (p : Sheet W) :
    Sheet W := ⟨p.1 + a, h _ p.2⟩

/-- Functions which a translation fixes are periodic. -/
theorem Sheet.eq_of_shift {α : Type*} {u : Sheet W → α} {a : ℂ × EuclideanSpace ℝ (Fin 2)}
    {h : ∀ z ∈ W, z + a.1 ∈ W} (hu : ∀ p, u (shift a h p) = u p) (n : ℤ) {p q : Sheet W}
    (hq : q.1 = p.1 + n • a) : u q = u p := by
  have key (n : ℕ) : ∀ p q : Sheet W, q.1 = p.1 + n • a → u q = u p := by
    induction n with
    | zero =>
      intro p q hq
      rw [show q = p from Subtype.ext (hq.trans (by simp))]
    | succ n ih =>
      intro p q hq
      rw [← hu p]
      exact ih _ _ (hq.trans (by rw [succ_nsmul', ← add_assoc]; rfl))
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact key k p q (by rw [hq, natCast_zsmul])
  · exact (key k q p (by rw [hq, neg_smul, natCast_zsmul, neg_add_cancel_right])).symm

/-- The translations by the periods of the torus. -/
def Sheet.torusShift (j : Fin 2) : Sheet W → Sheet W :=
  shift (0, EuclideanSpace.single j 1) fun z hz => by rwa [add_zero]

theorem mem_annulusPlane_add (i : Fin 2) {z : ℂ} (hz : z ∈ annulusPlane i) :
    z + ![Complex.I, 1] i ∈ annulusPlane i := by
  obtain ⟨h, h'⟩ := hz
  revert i
  refine Fin.forall_fin_two.2 ⟨fun h' => ⟨?_, by simpa using h'⟩, fun h' => ⟨?_, by simpa using h'⟩⟩
  · refine mem_piercedPlane.2 fun m n => (mem_piercedPlane.1 h m (n - 1)).trans_eq ?_
    simp
    ring
  · refine mem_piercedPlane.2 fun m n => (mem_piercedPlane.1 h (m - 1) n).trans_eq ?_
    simp
    ring

/-- The translation along an annulus. -/
def Sheet.annulusShift (i : Fin 2) : Sheet (annulusPlane i) → Sheet (annulusPlane i) :=
  shift (![Complex.I, 1] i, 0) fun _ => mem_annulusPlane_add i

theorem Sheet.continuous_shift (a : ℂ × EuclideanSpace ℝ (Fin 2)) (h : ∀ z ∈ W, z + a.1 ∈ W) :
    Continuous (shift a h) :=
  (continuous_subtype_val.add continuous_const).subtype_mk _

theorem coverMap_torusShift {hW : W ⊆ piercedPlane} (j : Fin 2) (p : Sheet W) :
    coverMap hW (Sheet.torusShift j p) = coverMap hW p := by
  refine (coverMap_eq_iff.2 ⟨0, 0, Pi.single j 1, congrArg (p.1 + ·) (Prod.ext
    (Complex.ext (by simp) (by simp)) (PiLp.ext fun i => ?_))⟩).symm
  simp [Pi.single_apply]

theorem coverMap_annulusShift (i : Fin 2) (p : Sheet (annulusPlane i)) :
    coverMap (annulusPlane_subset i) (Sheet.annulusShift i p) =
      coverMap (annulusPlane_subset i) p := by
  have h : ∀ i : Fin 2, ![Complex.I, 1] i = ⟨(![0, 1] i : ℤ), (![1, 0] i : ℤ)⟩ :=
    Fin.forall_fin_two.2 ⟨Complex.ext (by simp) (by simp), Complex.ext (by simp) (by simp)⟩
  exact (coverMap_eq_iff.2 ⟨_, _, 0, congrArg (p.1 + ·) (Prod.ext (h i) (PiLp.ext (by simp)))⟩).symm

/-- Points over one point of an annulus. -/
private theorem eq_smul_period (i : Fin 2) {z w : ℂ} (hz : ![z.re, z.im] i ∈ Ioo (0 : ℝ) 1)
    (hw : ![w.re, w.im] i ∈ Ioo (0 : ℝ) 1) {m n : ℤ} (h : w = z + ⟨m, n⟩) :
    (⟨m, n⟩ : ℂ) = ![n, m] i • ![Complex.I, 1] i := by
  have key {x y : ℝ} {m : ℤ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (h : y = x + m) :
      m = 0 := by
    have h4 : (-1 : ℝ) < m := by linarith [hx.2, hy.1]
    have h5 : (m : ℝ) < 1 := by linarith [hx.1, hy.2]
    have h6 : -1 < m := by exact_mod_cast h4
    have h7 : m < 1 := by exact_mod_cast h5
    omega
  revert i
  refine Fin.forall_fin_two.2 ⟨fun hz hw => ?_, fun hz hw => ?_⟩
  · rw [key hz hw (congrArg Complex.re h)]
    exact Complex.ext (by simp) (by simp)
  · rw [key hz hw (congrArg Complex.im h)]
    exact Complex.ext (by simp) (by simp)

/-- **Periodic functions** over an annulus come from the product with the torus. -/
theorem Sheet.eq_of_coverMap_eq {α : Type*} {i : Fin 2} {u : Sheet (annulusPlane i) → α}
    (h : ∀ j p, u (torusShift j p) = u p) (h' : ∀ p, u (annulusShift i p) = u p)
    {p q : Sheet (annulusPlane i)}
    (hpq : coverMap (annulusPlane_subset i) p = coverMap (annulusPlane_subset i) q) :
    u p = u q := by
  obtain ⟨m, n, k, hk⟩ := coverMap_eq_iff.1 hpq
  have h1 : q.1.1 = p.1.1 + ![n, m] i • ![Complex.I, 1] i := by
    rw [← eq_smul_period i p.2.2 q.2.2 (congrArg Prod.fst hk)]
    exact congrArg Prod.fst hk
  have h2 : q.1.2 = p.1.2 + k 0 • EuclideanSpace.single 0 1 + k 1 • EuclideanSpace.single 1 1 := by
    refine (congrArg Prod.snd hk).trans (PiLp.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;> simp
  let p₁ : Sheet (annulusPlane i) := ⟨(q.1.1, p.1.2), q.2⟩
  let p₂ : Sheet (annulusPlane i) := ⟨(q.1.1, p.1.2 + k 0 • EuclideanSpace.single 0 1), q.2⟩
  have h3 : u p₁ = u p := eq_of_shift h' (![n, m] i) (Prod.ext h1 (by simp [p₁]))
  have h4 : u p₂ = u p₁ := eq_of_shift (h 0) (k 0) (by simp [p₁, p₂])
  have h5 : u q = u p₂ := eq_of_shift (h 1) (k 1) (Prod.ext (by simp [p₂]) h2)
  rw [h5, h4, h3]

end FurtherProofs.InstantonKnot
