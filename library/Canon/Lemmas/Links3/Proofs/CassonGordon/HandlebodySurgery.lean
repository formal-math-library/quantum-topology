import Canon.Lemmas.CassonGordon.Filling.HandlebodyFilling
import Canon.Lemmas.Links3.Proofs.CassonGordon.HandlebodyTube
import Canon.Lemmas.Manifold3.DehnSurgery
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Filling.Proofs.HandlebodyFilling

/-!
# The refilled handlebody is a Dehn surgery

The proofs glue the open standard handlebody without its cores to tubes about the cores, by an
integral matrix for each core.  The result is the official Dehn surgery on the cores of the open
handlebody; the coefficients are the entries of the first rows of the matrices, up to signs.

## Main results

* `Published3.Links.HandlebodySurgery.IsRefilling.isDehnSurgery`
* `Published3.Links.HandlebodySurgery.isDehnSurgery_gluing`
* `Published3.Links.HandlebodySurgery.isDehnSurgery_remainingGluing`
-/

open Set Topology Surface.StandardModel Knot.CassonGordon.Filling Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.HandlebodySurgery

variable {g : ℕ} {δ : ℝ}

/-- The regluing carries the points of a punctured tube to it, and no others. -/
theorem tubeMap_mem_punctured_iff (h : IsThinRadius g δ) (P : Fin g → Matrix (Fin 2) (Fin 2) ℤ)
    {q : E3} (hq : q ∈ seamSet g δ) (i : Fin g) :
    tubeMap δ P q ∈ punctured i δ ↔ q ∈ punctured i δ := by
  rcases hq with hq | ⟨j, hj⟩
  · rw [tubeMap_of_lt hq.2]
  · rw [tubeMap_of_mem h hj]
    have h1 := reglue_mem (h.le_coreRadius j) (P j) hj
    constructor
    · intro h2
      rwa [h.eq_of_mem h2 h1]
    · intro h2
      rwa [h.eq_of_mem h2 hj]

/-- The regluing keeps the distance from a core in the tube about it. -/
theorem norm_toCore_tubeMap (h : IsThinRadius g δ) (P : Fin g → Matrix (Fin 2) (Fin 2) ℤ) {q : E3}
    {i : Fin g} (hq : q ∈ punctured i δ) : ‖toCore i (tubeMap δ P q)‖ = ‖toCore i q‖ := by
  rw [tubeMap_of_mem h hq, norm_toCore_reglue (h.le_coreRadius i) (P i) hq]

/-- The closed solid torus of radius `δ / 2` about a core. -/
def solidTorus (δ : ℝ) (i : Fin g) (x : Metric.closedBall (0 : ℂ) 1 × Circle) : E3 :=
  torusPoint i x.2 (((δ / 2 : ℝ) : ℂ) * x.1)

/-- The distances of the points of the solid torus from its core. -/
theorem norm_half_mul (hδ : 0 < δ) (w : ℂ) : ‖((δ / 2 : ℝ) : ℂ) * w‖ = δ / 2 * ‖w‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- The points of the solid torus are close to its core. -/
theorem norm_half_mul_le (hδ : 0 < δ) (w : Metric.closedBall (0 : ℂ) 1) :
    ‖((δ / 2 : ℝ) : ℂ) * w‖ ≤ δ / 2 := by
  rw [norm_half_mul hδ]
  exact mul_le_of_le_one_right (by positivity) (mem_closedBall_zero_iff.1 w.2)

/-- The position of a point of the solid torus in the meridian disc. -/
theorem toCore_solidTorus (h : IsThinRadius g δ) (i : Fin g)
    (x : Metric.closedBall (0 : ℂ) 1 × Circle) :
    toCore i (solidTorus δ i x) = ((δ / 2 : ℝ) : ℂ) * x.1 :=
  toCore_torusPoint i (Circle.norm_coe _)
    ((norm_half_mul_le h.1 x.1).trans_lt (by linarith [h.le_coreRadius i, h.1]))

/-- The distance of a point of the solid torus from its core. -/
theorem norm_toCore_solidTorus (h : IsThinRadius g δ) (i : Fin g)
    (x : Metric.closedBall (0 : ℂ) 1 × Circle) :
    ‖toCore i (solidTorus δ i x)‖ = δ / 2 * ‖(x.1 : ℂ)‖ := by
  rw [toCore_solidTorus h, norm_half_mul h.1]

/-- The solid torus is thin. -/
theorem norm_toCore_solidTorus_le (h : IsThinRadius g δ) (i : Fin g)
    (x : Metric.closedBall (0 : ℂ) 1 × Circle) : ‖toCore i (solidTorus δ i x)‖ ≤ δ / 2 := by
  rw [toCore_solidTorus h]
  exact norm_half_mul_le h.1 _

/-- The solid torus is parametrised continuously. -/
theorem continuous_solidTorus (i : Fin g) : Continuous (solidTorus δ i) := by
  have h1 : Continuous fun x : Metric.closedBall (0 : ℂ) 1 × Circle =>
      ((x.2 : ℂ), ((δ / 2 : ℝ) : ℂ) * x.1) := by fun_prop
  exact ((contDiff_torusPoint i (n := 0)).continuous.comp h1 :)

/-- The solid torus is embedded. -/
theorem injective_solidTorus (h : IsThinRadius g δ) (i : Fin g) :
    Function.Injective (solidTorus δ i) := by
  intro x y h1
  have h2 := congrArg (toCore i) h1
  rw [toCore_solidTorus h, toCore_solidTorus h] at h2
  have h3 : (x.1 : ℂ) = y.1 :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (half_pos h.1).ne') h2
  have h4 := congrArg (toAxis i) h1
  rw [solidTorus, solidTorus, toAxis_torusPoint, toAxis_torusPoint, h3] at h4
  have hr : 0 < coreRadius g + (((δ / 2 : ℝ) : ℂ) * y.1).re := by
    have := (Complex.abs_re_le_norm _).trans (norm_half_mul_le h.1 y.1)
    linarith [neg_abs_le (((δ / 2 : ℝ) : ℂ) * y.1).re, h.le_coreRadius i, h.1]
  exact Prod.ext (Subtype.ext h3)
    (Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h4))

/-- The points close to a core lie on the solid torus about it. -/
theorem exists_solidTorus_eq (h : IsThinRadius g δ) (i : Fin g) {q : E3}
    (hq : ‖toCore i q‖ ≤ δ / 2) : ∃ x, solidTorus δ i x = q := by
  have hδ := half_pos h.1
  refine ⟨(⟨toCore i q / ((δ / 2 : ℝ) : ℂ), ?_⟩, angle i q), ?_⟩
  · rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hδ.le,
      div_le_one hδ]
    exact hq
  · refine Eq.trans ?_ (torusPoint_toCore i q)
    exact congrArg (torusPoint i _) (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hδ.ne'))

/-- The points of the exterior are not close to a core. -/
theorem half_le_of_mem_exterior (h : IsThinRadius g δ) (x : (coreTube h).exterior) (i : Fin g) :
    δ / 2 ≤ ‖toCore i x.1.1‖ :=
  not_lt.1 fun hi => x.2 ((mem_openTube_iff h _).2 ⟨i, hi⟩)

variable {A B : TopologicalSpace.Opens E3} {P : Fin g → Matrix (Fin 2) (Fin 2) ℤ}

/-- The gluing `D` refills the cores by the matrices `P`: it glues the open handlebody without the
cores to the tubes about the cores, together with the seam, by the regluing of the seam. -/
structure IsRefilling (δ : ℝ) (P : Fin g → Matrix (Fin 2) (Fin 2) ℤ)
    (D : Manifold.OpenGluing A B) : Prop where
  /-- The first piece is the open handlebody without the cores. -/
  mem_left : ∀ q, q ∈ A ↔ defect g q < 0 ∧ ∀ i : Fin g, toCore i q ≠ 0
  /-- The second piece consists of the seam and the tubes. -/
  mem_right : ∀ q, q ∈ B ↔ q ∈ seamSet g δ ∨ ∃ i : Fin g, ‖toCore i q‖ < δ
  /-- The pieces are glued along the seam. -/
  mem_seam : ∀ x, x ∈ D.U ↔ x.1 ∈ seamSet g δ
  /-- They are glued by the regluing. -/
  coe_σ : ∀ x ∈ D.U, (D.σ x).1 = tubeMap δ P x.1

namespace IsRefilling

variable {D : Manifold.OpenGluing A B} (hD : IsRefilling δ P D) (h : IsThinRadius g δ)

include hD h

/-- The distance from the core of a tube is the same in both pieces. -/
theorem norm_toCore_eq {x : A} {y : B} (hxy : D.inl x = D.inr y) {i : Fin g}
    (hy : ‖toCore i y.1‖ < δ) : ‖toCore i x.1‖ = ‖toCore i y.1‖ := by
  obtain ⟨hxU, rfl⟩ := D.inl_eq_inr_iff.1 hxy
  have hs := (hD.mem_seam x).1 hxU
  rw [hD.coe_σ x hxU] at hy ⊢
  have h1 : tubeMap δ P x.1 ∈ punctured i δ :=
    ⟨norm_pos_iff.2 (toCore_ne_zero_of_mem_seamSet h (tubeMap_mem h hs) i), hy⟩
  exact (norm_toCore_tubeMap h P ((tubeMap_mem_punctured_iff h P hs i).1 h1)).symm

/-- The new solid tori lie in the second piece. -/
theorem solidTorus_mem (i : Fin g) (x : Metric.closedBall (0 : ℂ) 1 × Circle) :
    solidTorus δ i x ∈ B :=
  (hD.mem_right _).2 (Or.inr ⟨i, (norm_toCore_solidTorus_le h i x).trans_lt (half_lt_self h.1)⟩)

/-- The exterior lies in the first piece. -/
theorem exterior_mem (x : (coreTube h).exterior) : x.1.1 ∈ A :=
  (hD.mem_left _).2 ⟨x.1.2, fun i h0 => by
    have := half_le_of_mem_exterior h x i
    rw [h0, norm_zero] at this
    linarith [h.1]⟩

/-- The exterior in the refilled handlebody. -/
def fromExterior (x : (coreTube h).exterior) : D.Space := D.inl ⟨x.1.1, hD.exterior_mem h x⟩

/-- The new solid tori in the refilled handlebody. -/
def fromSolidTorus (i : Fin g) (x : Metric.closedBall (0 : ℂ) 1 × Circle) : D.Space :=
  D.inr ⟨solidTorus δ i x, hD.solidTorus_mem h i x⟩

/-- The new solid tori are parametrised continuously. -/
theorem continuous_fromSolidTorus (i : Fin g) : Continuous (hD.fromSolidTorus h i) :=
  D.continuous_inr.comp ((continuous_solidTorus i).subtype_mk _)

/-- The new solid tori are embedded. -/
theorem injective_fromSolidTorus (i : Fin g) : Function.Injective (hD.fromSolidTorus h i) :=
  fun _ _ hxy => injective_solidTorus h i (congrArg Subtype.val (D.inr_injective hxy))

/-- The points of the first piece close to a core lie in the new solid torus. -/
theorem exists_fromSolidTorus_eq (x : A) {i : Fin g} (hx : ‖toCore i x.1‖ ≤ δ / 2) :
    ∃ y, hD.fromSolidTorus h i y = D.inl x := by
  have hp : x.1 ∈ punctured i δ :=
    ⟨norm_pos_iff.2 (((hD.mem_left _).1 x.2).2 i), hx.trans_lt (half_lt_self h.1)⟩
  have hxU : x ∈ D.U := (hD.mem_seam x).2 (Or.inr ⟨i, hp⟩)
  have hn : ‖toCore i (D.σ x).1‖ = ‖toCore i x.1‖ := by
    rw [hD.coe_σ x hxU, norm_toCore_tubeMap h P hp]
  obtain ⟨y, hy⟩ := exists_solidTorus_eq h i (hn.trans_le hx)
  exact ⟨y, (D.inl_eq_inr_iff.2 ⟨hxU, Subtype.ext hy.symm⟩).symm⟩

/-- Where the exterior meets a new solid torus. -/
theorem range_inter_range (i : Fin g) :
    range (hD.fromExterior h) ∩ range (hD.fromSolidTorus h i) =
      hD.fromExterior h '' (Subtype.val ⁻¹' (coreTube h).boundaryTorus i) := by
  ext z
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    refine ⟨x, (mem_boundaryTorus_iff h i _).2
      (le_antisymm ?_ (half_le_of_mem_exterior h x i)), rfl⟩
    exact (hD.norm_toCore_eq h hy.symm
      ((norm_toCore_solidTorus_le h i y).trans_lt (half_lt_self h.1))).trans_le
        (norm_toCore_solidTorus_le h i y)
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, hD.exists_fromSolidTorus_eq h ⟨x.1.1, hD.exterior_mem h x⟩
      ((mem_boundaryTorus_iff h i _).1 hx).le⟩

/-- The points of the seam lie in both pieces. -/
theorem exists_inl_eq (hP : ∀ i, IsUnit (P i).det) (y : B) (hy : y.1 ∈ seamSet g δ) :
    ∃ x : A, D.inl x = D.inr y := by
  have hs := tubeMap_mem (P := fun i => (P i)⁻¹) h hy
  have hA : tubeMap δ (fun i => (P i)⁻¹) y.1 ∈ A :=
    (hD.mem_left _).2 ⟨defect_neg_of_mem_seamSet h hs, toCore_ne_zero_of_mem_seamSet h hs⟩
  have hU : (⟨_, hA⟩ : A) ∈ D.U := (hD.mem_seam _).2 hs
  refine ⟨⟨_, hA⟩, D.inl_eq_inr_iff.2 ⟨hU, Subtype.ext ?_⟩⟩
  rw [hD.coe_σ _ hU]
  exact tubeMap_tubeMap_inv h hP hy

/-- The boundary of a new solid torus. -/
theorem image_boundary (hP : ∀ i, IsUnit (P i).det) (i : Fin g) :
    hD.fromSolidTorus h i '' {x | ‖(x.1 : ℂ)‖ = 1} =
      hD.fromExterior h '' (Subtype.val ⁻¹' (coreTube h).boundaryTorus i) := by
  have hδ := half_pos h.1
  have hlt : ∀ y, ‖toCore i (solidTorus δ i y)‖ < δ := fun y =>
    (norm_toCore_solidTorus_le h i y).trans_lt (half_lt_self h.1)
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hn : ‖toCore i (solidTorus δ i y)‖ = δ / 2 := by
      rw [norm_toCore_solidTorus h, show ‖(y.1 : ℂ)‖ = 1 from hy, mul_one]
    obtain ⟨x, hx⟩ := hD.exists_inl_eq h hP ⟨_, hD.solidTorus_mem h i y⟩
      (Or.inr ⟨i, by rw [hn]; exact hδ, hlt y⟩)
    have hx' : ‖toCore i x.1‖ = δ / 2 := (hD.norm_toCore_eq h hx (hlt y)).trans hn
    have hdef := ((hD.mem_left _).1 x.2).1
    have hT : (⟨x.1, hdef⟩ : openHandlebody g) ∈ (coreTube h).boundaryTorus i :=
      (mem_boundaryTorus_iff h i _).2 hx'
    refine ⟨⟨⟨x.1, hdef⟩, fun ho => ?_⟩, hT, hx⟩
    obtain ⟨k, hk⟩ := (mem_openTube_iff h _).1 ho
    rcases eq_or_ne i k with rfl | hik
    · exact hk.ne hx'
    · have := h.lt_norm_toCore hik (hx'.le.trans (half_le_self h.1.le))
      exact hk.not_gt ((half_lt_self h.1).trans this)
  · rintro ⟨x, hx, rfl⟩
    have hx' := (mem_boundaryTorus_iff h i _).1 hx
    obtain ⟨y, hy⟩ := hD.exists_fromSolidTorus_eq h ⟨x.1.1, hD.exterior_mem h x⟩ hx'.le
    refine ⟨y, ?_, hy⟩
    have h1 := hD.norm_toCore_eq h hy.symm (hlt y)
    rw [hx', norm_toCore_solidTorus h] at h1
    exact (mul_eq_left₀ hδ.ne').1 h1.symm

/-- The exterior and the new solid tori cover the refilled handlebody. -/
theorem range_union (hP : ∀ i, IsUnit (P i).det) :
    range (hD.fromExterior h) ∪ ⋃ i, range (hD.fromSolidTorus h i) = univ := by
  refine eq_univ_of_forall fun z => ?_
  have hleft : ∀ x : A,
      D.inl x ∈ range (hD.fromExterior h) ∪ ⋃ i, range (hD.fromSolidTorus h i) := by
    intro x
    by_cases hx : ∃ i : Fin g, ‖toCore i x.1‖ < δ / 2
    · obtain ⟨i, hi⟩ := hx
      exact Or.inr (mem_iUnion.2 ⟨i, hD.exists_fromSolidTorus_eq h x hi.le⟩)
    · have hdef := ((hD.mem_left _).1 x.2).1
      exact Or.inl ⟨⟨⟨x.1, hdef⟩, fun ho => hx ((mem_openTube_iff h _).1 ho)⟩, rfl⟩
  obtain ⟨x | y, rfl⟩ := D.surjective_proj z
  · exact hleft x
  · change D.inr y ∈ _
    by_cases hy : y.1 ∈ seamSet g δ
    · obtain ⟨x, hx⟩ := hD.exists_inl_eq h hP y hy
      exact hx ▸ hleft x
    · obtain ⟨i, hi⟩ := ((hD.mem_right _).1 y.2).resolve_left hy
      have h0 : ‖toCore i y.1‖ = 0 := by
        by_contra h0
        exact hy (Or.inr ⟨i, lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0), hi⟩)
      obtain ⟨x, hx⟩ := exists_solidTorus_eq h i (h0.trans_le (half_pos h.1).le)
      exact Or.inr (mem_iUnion.2 ⟨i, x, congrArg D.inr (Subtype.ext hx)⟩)

/-- The new solid tori are disjoint. -/
theorem disjoint_range {i k : Fin g} (hik : i ≠ k) :
    Disjoint (range (hD.fromSolidTorus h i)) (range (hD.fromSolidTorus h k)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have h1 : solidTorus δ k y = solidTorus δ i x := congrArg Subtype.val (D.inr_injective hy)
  have h2 := h.lt_norm_toCore hik
    ((norm_toCore_solidTorus_le h i x).trans (half_le_self h.1.le))
  rw [← h1] at h2
  exact h2.not_ge ((norm_toCore_solidTorus_le h k y).trans (half_le_self h.1.le))

/-- The exterior is a closed subspace of the refilled handlebody. -/
theorem isClosedEmbedding_fromExterior (hP : ∀ i, IsUnit (P i).det) :
    IsClosedEmbedding (hD.fromExterior h) := by
  have h1 : IsEmbedding fun x : (coreTube h).exterior => x.1.1 :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have he : IsEmbedding (hD.fromExterior h) :=
    D.isOpenEmbedding_inl.isEmbedding.comp (h1.codRestrict A (hD.exterior_mem h))
  refine ⟨he, ?_⟩
  have ho : IsOpen (D.inr '' {y | ∃ i : Fin g, ‖toCore i y.1‖ < δ / 2}) := by
    refine D.isOpenEmbedding_inr.isOpenMap _ ?_
    rw [ofPred_exists]
    exact isOpen_iUnion fun i => isOpen_lt
      ((continuous_toCore i).comp continuous_subtype_val).norm continuous_const
  convert ho.isClosed_compl using 1
  ext z
  constructor
  · rintro ⟨x, rfl⟩ ⟨y, ⟨i, hy⟩, hxy⟩
    have h1 := hD.norm_toCore_eq h hxy.symm (hy.trans (half_lt_self h.1))
    exact (half_le_of_mem_exterior h x i).not_gt (h1.trans_lt hy)
  · intro hz
    rcases (hD.range_union h hP).ge (mem_univ z) with hz' | hz'
    · exact hz'
    · obtain ⟨i, y, rfl⟩ := mem_iUnion.1 hz'
      have hy : ‖(y.1 : ℂ)‖ = 1 := by
        refine le_antisymm (mem_closedBall_zero_iff.1 y.1.2) (not_lt.1 fun hlt => hz ?_)
        refine ⟨_, ⟨i, ?_⟩, rfl⟩
        rw [norm_toCore_solidTorus h]
        exact mul_lt_of_lt_one_right (half_pos h.1) hlt
      obtain ⟨x, -, hx⟩ := (hD.image_boundary h hP i).subset ⟨y, hy, rfl⟩
      exact ⟨x, hx⟩

/-- The meridians of the new solid tori. -/
theorem fromSolidTorus_meridian (hP : ∀ i, IsUnit (P i).det) (i : Fin g) (u : Circle)
    (x : (coreTube h).exterior)
    (hx : x.1 = tubeCurve (coreTube h) i ((P i).det * P i 0 0) (-((P i).det * P i 0 1)) u) :
    hD.fromSolidTorus h i (solidTorusMeridian u) = hD.fromExterior h x := by
  have hδ := half_pos h.1
  have hsq : (P i).det * (P i).det = 1 := by
    obtain ⟨e, he⟩ := hP i
    rw [← he, ← Units.val_mul, Int.units_mul_self, Units.val_one]
  set p := (P i).det * P i 0 0 with hp
  set q := -((P i).det * P i 0 1) with hq
  -- the point in the old tube
  have hx' : x.1.1 = torusPoint i (u ^ q : Circle) (((δ / 2 : ℝ) : ℂ) * (u ^ p : Circle)) := by
    rw [hx, tubeCurve, coe_coreTube, tubeFun, contract_of_norm_eq_one h.1 (Circle.norm_coe _)]
    have h1 : Circle.exp (q * Complex.arg (u : ℂ)) = u ^ q := by
      rw [← zsmul_eq_mul, Circle.exp_zsmul, Circle.exp_arg]
    rw [h1]
  have hn : ‖((δ / 2 : ℝ) : ℂ) * (u ^ p : Circle)‖ = δ / 2 := by
    rw [norm_half_mul h.1, Circle.norm_coe, mul_one]
  have hlt : δ / 2 < coreRadius g := by linarith [h.le_coreRadius i, h.1]
  have hcore : toCore i x.1.1 = ((δ / 2 : ℝ) : ℂ) * (u ^ p : Circle) := by
    rw [hx']
    exact toCore_torusPoint i (Circle.norm_coe _) (hn.trans_lt hlt)
  have hmem : x.1.1 ∈ punctured i δ := by
    change 0 < ‖_‖ ∧ ‖_‖ < δ
    rw [hcore, hn]
    exact ⟨hδ, half_lt_self h.1⟩
  have hU : (⟨x.1.1, hD.exterior_mem h x⟩ : A) ∈ D.U := (hD.mem_seam _).2 (Or.inr ⟨i, hmem⟩)
  have hmer : meridian i x.1.1 = u ^ p := by
    rw [meridian, hcore, Complex.circleArg_ofReal_mul_coe hδ]
  have hang : angle i x.1.1 = u ^ q := by
    rw [angle, hx', toAxis_torusPoint]
    refine Complex.circleArg_ofReal_mul_coe ?_ _
    have := (Complex.abs_re_le_norm _).trans_lt (hn.trans_lt hlt)
    linarith [neg_abs_le (((δ / 2 : ℝ) : ℂ) * (u ^ p : Circle)).re]
  refine (D.inl_eq_inr_iff.2 ⟨hU, Subtype.ext ?_⟩).symm
  rw [hD.coe_σ _ hU]
  change tubeMap δ P x.1.1 = torusPoint i ((1 : Circle) : ℂ) (((δ / 2 : ℝ) : ℂ) * (u : ℂ))
  rw [tubeMap_of_mem h hmem, reglue, hang, hmer, hcore, hn, ← zpow_mul, ← zpow_mul, ← zpow_mul,
    ← zpow_mul, ← zpow_add, ← zpow_add]
  have e1 : q * P i 0 0 + p * P i 0 1 = 0 := by rw [hp, hq]; ring
  have e2 : q * P i 1 0 + p * P i 1 1 = 1 := by
    rw [← hsq, hp, hq, Matrix.det_fin_two]
    ring
  rw [e1, e2, zpow_zero, zpow_one]

/-- **Refilling the cores is Dehn surgery.**  The coefficients are `± P i 0 0` and `∓ P i 0 1`. -/
theorem isDehnSurgery [T2Space D.Space] (hP : ∀ i, IsUnit (P i).det) :
    IsDehnSurgery (coreTube h) (fun i => (P i).det * P i 0 0) (fun i => -((P i).det * P i 0 1))
      D.Space := by
  refine IsDehnSurgeryVia.isDehnSurgery (j := hD.fromExterior h) (g := hD.fromSolidTorus h)
    ⟨fun i u => ⟨tubeCurve (coreTube h) i _ _ u, tubeCurve_mem_exterior _ _ _ _ _⟩,
      fun i u => rfl, hD.isClosedEmbedding_fromExterior h hP,
      fun i => (hD.continuous_fromSolidTorus h i).isClosedEmbedding
        (hD.injective_fromSolidTorus h i),
      fun i k hik => hD.disjoint_range h hik, hD.range_union h hP, hD.range_inter_range h,
      hD.image_boundary h hP, fun i u => hD.fromSolidTorus_meridian h hP i u _ rfl⟩

end IsRefilling

/-- **The refilled handlebody** of the proofs is the official Dehn surgery on the cores of the open
standard handlebody, with the coefficients `± P i 0 0` and `∓ P i 0 1` at the `i`-th core. -/
theorem isDehnSurgery_gluing (h : IsThinRadius g δ) (P : Fin g → Matrix (Fin 2) (Fin 2) ℤ)
    (hP : ∀ i, IsUnit (P i).det) (q₀ : seamSet g δ) :
    IsDehnSurgery (coreTube h) (fun i => (P i).det * P i 0 0) (fun i => -((P i).det * P i 0 1))
      (gluing h P hP q₀).Space := by
  have := t2Space_gluing h P hP q₀
  refine IsRefilling.isDehnSurgery ⟨fun q => Iff.rfl, fun q => Iff.rfl, fun x => Iff.rfl,
    fun x hx => coe_gluing_σ h P hP q₀ hx⟩ h hP

/-- The copy of this gluing in the proofs on rational surgery is the same Dehn surgery. -/
theorem isDehnSurgery_remainingGluing (h : IsThinRadius g δ)
    (P : Fin g → Matrix (Fin 2) (Fin 2) ℤ) (hP : ∀ i, IsUnit (P i).det) (q₀ : seamSet g δ) :
    IsDehnSurgery (coreTube h) (fun i => (P i).det * P i 0 0) (fun i => -((P i).det * P i 0 1))
      (FurtherProofs.RationalSurgery.Knot.CassonGordon.Filling.gluing h P hP q₀).Space := by
  have := FurtherProofs.RationalSurgery.Knot.CassonGordon.Filling.t2Space_gluing h P hP q₀
  refine IsRefilling.isDehnSurgery ⟨fun q => Iff.rfl, fun q => Iff.rfl, fun x => Iff.rfl,
    fun x hx => FurtherProofs.RationalSurgery.Knot.CassonGordon.Filling.coe_gluing_σ h P hP q₀
      hx⟩ h hP

end Published3.Links.HandlebodySurgery
