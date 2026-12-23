/-
Closures with another auxiliary surface.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Duals
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Canon.Lemmas.Sutured.ClosureSurface
import Canon.Sutured.KnotExterior

/-!
# Closures with another auxiliary surface

A closure in which the two sides of the sutured manifold have one image is changed outside the
sutured manifold: the rest becomes the product of the circle with any surface of positive genus.

## Main definitions and results

* `InstantonKnot.IsInsertion`: what the new manifold is made of.
* `InstantonKnot.IsInsertion.closure`: the new closure.
* `InstantonKnot.IsInsertion.isSeifertCapping_closure`: capped Seifert surfaces.
-/

open scoped Manifold ContDiff
open Set Topology Module
open FurtherProofs.PropertyP (IsCircleMap)
open Sutured Sutured.SuturedManifold

noncomputable section

namespace FurtherProofs.InstantonKnot

section Height

variable {t : ℝ}

/-- The two ends of the interval go to one point of the circle. -/
theorem circleExp_pi_mul (ht : t = 1 ∨ t = -1) :
    Circle.exp (Real.pi * t) = Circle.exp Real.pi := by
  rcases ht with rfl | rfl
  · rw [mul_one]
  · exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩

/-- Off one end different heights go to different points of the circle. -/
theorem injOn_circleExp_pi_mul (ht : t = 1 ∨ t = -1) :
    InjOn (fun s : Icc (-1 : ℝ) 1 => Circle.exp (Real.pi * s)) {s | (s : ℝ) ≠ t} := by
  intro s hs s' hs' k
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 k
  have hn' : (s : ℝ) = s' + 2 * n := mul_left_cancel₀ Real.pi_ne_zero (by linear_combination hn)
  have h1 := s.2
  have h2 := s'.2
  rcases lt_trichotomy n 0 with h0 | rfl | h0
  · have h3 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
    have h4 : (s : ℝ) = -1 := by linarith [h1.1, h2.2]
    have h5 : (s' : ℝ) = 1 := by linarith [h1.1, h2.2]
    rcases ht with rfl | rfl
    exacts [absurd h5 hs', absurd h4 hs]
  · exact Subtype.ext (by simpa using hn')
  · have h3 : (1 : ℝ) ≤ n := by exact_mod_cast h0
    have h4 : (s : ℝ) = 1 := by linarith [h1.2, h2.1]
    have h5 : (s' : ℝ) = -1 := by linarith [h1.2, h2.1]
    rcases ht with rfl | rfl
    exacts [absurd h4 hs, absurd h5 hs']

/-- Every point of the circle has a height. -/
theorem exists_circleExp_pi_mul (b : Circle) :
    ∃ s : Icc (-1 : ℝ) 1, Circle.exp (Real.pi * s) = b := by
  have h1 := Complex.arg_mem_Ioc (b : ℂ)
  refine ⟨⟨Complex.arg b / Real.pi, ?_, ?_⟩, ?_⟩
  · rw [le_div_iff₀ Real.pi_pos]
    linarith [h1.1]
  · rw [div_le_one Real.pi_pos]
    exact h1.2
  · exact (congrArg Circle.exp (mul_div_cancel₀ _ Real.pi_ne_zero)).trans (Circle.exp_arg b)

end Height

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}
  {Y Z : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  {oY : Manifold.Orientation (𝓡 3) Y} {E : Type} [TopologicalSpace E]

/-- The manifold `Z` is made of the image of the sutured manifold in the closure `C`, which the map
`i` takes over with a neighbourhood `U`, and of the product of the circle with the surface `E`, by
the map `G`.  The map `η` is dual to the surface. -/
structure IsInsertion (C : γ.Closure oY) (oZ : Manifold.Orientation (𝓡 3) Z) (U : Set Y)
    (i : Y → Z) (e : Fin γ.numAnnuli → C(Circle, E)) (G : Circle × E → Z) (η : Z → ℂ) :
    Prop where
  image_rPlus : C.inclM '' γ.rPlus = C.inclM '' γ.rMinus
  mem_of_dual : ∀ x, C.dual (C.inclM x) = 1 → C.inclM x ∈ C.inclM '' γ.rPlus
  range_subset : range C.inclM ⊆ U
  isOpen : IsOpen U
  injOn : InjOn i U
  isLocalDiffeomorphAt : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ i y
  preservesAt : ∀ y ∈ U, oY.PreservesAt oZ i y
  isEmbedding_edge : ∀ k, IsEmbedding (e k)
  disjoint_edge : Pairwise fun j k => Disjoint (range (e j)) (range (e k))
  boundary_eq : TopManifold.boundary 2 E = ⋃ k, range (e k)
  continuous : Continuous G
  injective : Function.Injective G
  apply_edge : ∀ k z, ∀ t ∈ Icc (-1 : ℝ) 1,
    G (Circle.exp (Real.pi * t), e k z) = i (C.inclM (γ.collar k (z, t)))
  cover : i '' range C.inclM ∪ range G = univ
  meet : ∀ x b y, i (C.inclM x) = G (b, y) → y ∈ TopManifold.boundary 2 E
  isCircleMap : IsCircleMap η
  regular : ∀ z, η z = 1 → Manifold.angularForm (𝓡 3) η z ≠ 0
  dual_apply : ∀ y ∈ U, η (i y) = C.dual y
  dual_product : ∀ b y, η (G (b, y)) = -b

variable {C : γ.Closure oY} {oZ : Manifold.Orientation (𝓡 3) Z} {U : Set Y} {i : Y → Z}
  {e : Fin γ.numAnnuli → C(Circle, E)} {G : Circle × E → Z} {η : Z → ℂ} {g : ℕ}

namespace IsInsertion

variable (h : IsInsertion C oZ U i e G η)
include h

theorem inclM_eq_iff {x y : M} : i (C.inclM x) = i (C.inclM y) ↔ C.inclM x = C.inclM y :=
  h.injOn.eq_iff (h.range_subset ⟨x, rfl⟩) (h.range_subset ⟨y, rfl⟩)

/-- The pieces meet in the annuli. -/
theorem exists_edge {x : M} {t : Icc (-1 : ℝ) 1} {y : E}
    (k : i (C.inclM x) = G (Circle.exp (Real.pi * t), y)) :
    ∃ j z, y = e j z ∧ C.inclM x = C.inclM (γ.collar j (z, t)) := by
  have hy := h.meet _ _ _ k
  rw [h.boundary_eq, mem_iUnion] at hy
  obtain ⟨j, z, rfl⟩ := hy
  exact ⟨j, z, rfl, h.inclM_eq_iff.1 (k.trans (h.apply_edge j z t t.2))⟩

/-- The differential of the map of the sutured manifold. -/
theorem mfderiv_comp_inclM {x : M} (hx : x ∉ γ.corners) :
    MDifferentiableAt (𝓡∂ 3) (𝓡 3) C.inclM x ∧ ∀ v, mfderiv (𝓡∂ 3) (𝓡 3) (i ∘ C.inclM) x v =
      mfderiv (𝓡 3) (𝓡 3) i (C.inclM x) (mfderiv (𝓡∂ 3) (𝓡 3) C.inclM x v) := by
  have h1 : MDifferentiableAt (𝓡∂ 3) (𝓡 3) C.inclM x := by
    by_contra h1
    obtain ⟨b, b', -, -, hb⟩ := C.positive x hx
    have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
      ⟨⟨0, by rw [finrank_euclideanSpace_fin]; norm_num⟩⟩
    refine b'.ne_zero (Classical.arbitrary _) ?_
    rw [hb, mfderiv_zero_of_not_mdifferentiableAt h1]
    rfl
  refine ⟨h1, fun v => ?_⟩
  rw [mfderiv_comp x ((h.isLocalDiffeomorphAt _ (h.range_subset ⟨x, rfl⟩)).mdifferentiableAt
    (by simp)) h1]
  rfl

/-- The map of the product of the interval with the surface. -/
def inclT : C(Icc (-1 : ℝ) 1 × E, Z) :=
  ⟨fun p => G (Circle.exp (Real.pi * p.1), p.2), h.continuous.comp (by fun_prop)⟩

/-- The ends of the product have one image. -/
theorem image_inclT {t : ℝ} (ht : t = 1 ∨ t = -1) (V : Set E) :
    h.inclT '' {p | (p.1 : ℝ) = t ∧ p.2 ∈ V} = G '' ({Circle.exp Real.pi} ×ˢ V) := by
  ext z
  constructor
  · rintro ⟨p, ⟨hp, hV⟩, rfl⟩
    exact ⟨_, ⟨by rw [mem_singleton_iff, hp, circleExp_pi_mul ht], hV⟩, rfl⟩
  · rintro ⟨⟨b, y⟩, ⟨rfl, hV⟩, rfl⟩
    refine ⟨(⟨t, ?_⟩, y), ⟨rfl, hV⟩, congrArg (fun b => G (b, y)) (circleExp_pi_mul ht)⟩
    rcases ht with rfl | rfl <;> norm_num

theorem image_inclT_univ {t : ℝ} (ht : t = 1 ∨ t = -1) :
    h.inclT '' {p | (p.1 : ℝ) = t} = G '' ({Circle.exp Real.pi} ×ˢ univ) := by
  simpa using h.image_inclT ht univ

/-- **The closure with the surface `E`.** -/
def closure (hE : Surface.IsOfType E g γ.numAnnuli 0) : γ.Closure oZ where
  T := E
  genusT := g
  isOfType := hE
  edge := e
  edge_isEmbedding := h.isEmbedding_edge
  edge_disjoint := h.disjoint_edge
  boundary_eq := h.boundary_eq
  inclM := ⟨i ∘ C.inclM, continuous_iff_continuousAt.2 fun x =>
    ((h.isLocalDiffeomorphAt _ (h.range_subset ⟨x, rfl⟩)).contMDiffAt.continuousAt).comp
      (C.inclM.continuous.continuousAt)⟩
  inclT := h.inclT
  glue j z t := h.apply_edge j z t t.2
  cover := by
    rw [← h.cover, ContinuousMap.coe_mk, range_comp]
    refine congrArg (i '' range C.inclM ∪ ·) (Subset.antisymm ?_ ?_)
    · rintro _ ⟨p, rfl⟩
      exact ⟨(Circle.exp (Real.pi * p.1), p.2), rfl⟩
    · rintro _ ⟨⟨b, y⟩, rfl⟩
      obtain ⟨s, rfl⟩ := exists_circleExp_pi_mul b
      exact ⟨(s, y), rfl⟩
  injOn_inclM_plus x hx y hy k := C.injOn_inclM_plus hx hy (h.inclM_eq_iff.1 k)
  injOn_inclM_minus x hx y hy k := C.injOn_inclM_minus hx hy (h.inclM_eq_iff.1 k)
  injOn_inclT_plus p hp q hq k := by
    obtain ⟨k1, k2⟩ := Prod.ext_iff.1 (h.injective k)
    exact Prod.ext (injOn_circleExp_pi_mul (.inr rfl) hp hq k1) k2
  injOn_inclT_minus p hp q hq k := by
    obtain ⟨k1, k2⟩ := Prod.ext_iff.1 (h.injective k)
    exact Prod.ext (injOn_circleExp_pi_mul (.inl rfl) hp hq k1) k2
  meet_plus x hx t ht y k := by
    obtain ⟨j, z, hy, hz⟩ := h.exists_edge k
    refine ⟨j, z, hy, C.injOn_inclM_plus hx (fun h1 => ht ?_) hz⟩
    exact le_antisymm ((γ.mem_rMinus_iff j _).1 h1) t.2.1
  meet_minus x hx t ht y k := by
    obtain ⟨j, z, hy, hz⟩ := h.exists_edge k
    refine ⟨j, z, hy, C.injOn_inclM_minus hx (fun h1 => ht ?_) hz⟩
    exact le_antisymm t.2.2 ((γ.mem_rPlus_iff j _).1 h1)
  top_eq_bottom := by
    rw [h.image_inclT_univ (.inl rfl), h.image_inclT_univ (.inr rfl), ContinuousMap.coe_mk,
      image_comp, image_comp, h.image_rPlus]
  contMDiffOn_inclM x hx := (h.isLocalDiffeomorphAt _ (h.range_subset ⟨x, rfl⟩)).contMDiffAt
    |>.comp_contMDiffWithinAt x (C.contMDiffOn_inclM x hx)
  positive x hx := by
    obtain ⟨b, b', hb, hb', hbb⟩ := C.positive x hx
    obtain ⟨A, hA, hAo⟩ := h.preservesAt _ (h.range_subset ⟨x, rfl⟩)
    refine ⟨b, b'.map A, hb, ?_, fun j => ?_⟩
    · rw [Basis.orientation_map, hb']
      exact (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo
    · rw [Basis.map_apply, hA, hbb]
      exact ((h.mfderiv_comp_inclM hx).2 _).symm
  dual := η
  contMDiff_dual := h.isCircleMap.contMDiff
  norm_dual := h.isCircleMap.norm_eq_one
  dual_eq_one z := by
    rw [h.image_inclT_univ (.inl rfl), ContinuousMap.coe_mk, image_comp]
    rcases h.cover.ge (mem_univ z) with ⟨_, ⟨x, rfl⟩, rfl⟩ | ⟨⟨b, y⟩, rfl⟩
    · rw [h.dual_apply _ (h.range_subset ⟨x, rfl⟩)]
      refine ⟨fun k => .inl ⟨_, h.mem_of_dual x k, rfl⟩, ?_⟩
      rintro (⟨_, ⟨x', hx', rfl⟩, k⟩ | ⟨⟨b, y⟩, ⟨rfl, -⟩, k⟩)
      · rw [← h.inclM_eq_iff.1 k]
        exact (C.dual_eq_one _).2 (.inl ⟨x', hx', rfl⟩)
      · rw [← h.dual_apply _ (h.range_subset ⟨x, rfl⟩), ← k, h.dual_product]
        simp
    · have h1 : -(b : ℂ) = 1 ↔ b = Circle.exp Real.pi := by
        rw [neg_eq_iff_eq_neg, Circle.ext_iff, Circle.coe_exp, Complex.exp_pi_mul_I]
      refine ⟨fun k => .inr ⟨(b, y), ⟨h1.1 (h.dual_product b y ▸ k), mem_univ _⟩, rfl⟩, ?_⟩
      rintro (⟨_, ⟨x, hx, rfl⟩, k⟩ | ⟨⟨b', y'⟩, ⟨rfl, -⟩, k⟩)
      · rw [← k, h.dual_apply _ (h.range_subset ⟨x, rfl⟩)]
        exact (C.dual_eq_one _).2 (.inl ⟨x, hx, rfl⟩)
      · rw [h.dual_product, h1]
        exact (congrArg Prod.fst (h.injective k)).symm
  dual_regular := h.regular
  dual_outward x hx ν hν := by
    have h1 : x ∉ γ.corners := fun h1 => hx.2 <| by
      obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 h1
      refine mem_iUnion.2 ⟨j, p, ?_, rfl⟩
      rcases hp with h | h <;> simp [h]
    have h2 := h.range_subset ⟨x, rfl⟩
    have h3 : η ∘ i =ᶠ[𝓝 (C.inclM x)] C.dual :=
      Filter.eventually_of_mem (h.isOpen.mem_nhds h2) h.dual_apply
    have h4 := GaugeAnalysis.KnotClosure.angularForm_comp
      ((h.isCircleMap.contMDiff (i (C.inclM x))).mdifferentiableAt (by simp))
      ((h.isLocalDiffeomorphAt _ h2).mdifferentiableAt (by simp))
      (mfderiv (𝓡∂ 3) (𝓡 3) C.inclM x ν)
    have h5 : Manifold.angularForm (𝓡 3) (η ∘ i) (C.inclM x) =
        Manifold.angularForm (𝓡 3) C.dual (C.inclM x) := by
      unfold Manifold.angularForm
      rw [h3.mfderiv_eq, h3.self_of_nhds]
    rw [h5, ← (h.mfderiv_comp_inclM h1).2] at h4
    exact (C.dual_outward x hx ν hν).trans_eq h4

/-- **Capped Seifert surfaces** of the closure. -/
theorem isSeifertCapping_closure (hE : Surface.IsOfType E g γ.numAnnuli 0) {W : Type*}
    [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 3) ∞ W]
    {oW : Manifold.Orientation (𝓡 3) W} {K : Knot.Link (𝓡 3) W 1} {j : M → W} {F : Set W}
    {θ : Y → ℂ} (hC : C.IsSeifertCapping K j F θ oW) (hF : ∀ x, θ (C.inclM x) = 1 → j x ∈ F)
    {τ : Z → ℂ} (hτ : IsCircleMap τ) (hreg : ∀ z, τ z = 1 → Manifold.angularForm (𝓡 3) τ z ≠ 0)
    (hU : ∀ y ∈ U, τ (i y) = θ y) {a : C(unitInterval, E)} (ha : IsEmbedding a)
    (ha' : ∀ s, a s ∈ TopManifold.boundary 2 E ↔ s = 0 ∨ s = 1)
    (ha'' : ∃ j k, j ≠ k ∧ a 0 ∈ range (e j) ∧ a 1 ∈ range (e k))
    (hG : ∀ b y, τ (G (b, y)) = 1 ↔ y ∈ range a) :
    (h.closure hE).IsSeifertCapping K j F τ oW := by
  obtain ⟨T, a₀, hT, hF', -, ⟨-, -, h1, -⟩, hθ⟩ := hC
  have h2 : ∀ x, τ ((h.closure hE).inclM x) = θ (C.inclM x) :=
    fun x => hU _ (h.range_subset ⟨x, rfl⟩)
  refine ⟨T, a, hT, hF', ⟨ha, ha', ha''⟩,
    ⟨hτ.contMDiff, hτ.norm_eq_one, fun z => ⟨fun hz => ?_, ?_⟩, hreg⟩, (funext h2).symm ▸ hθ⟩
  · rcases h.cover.ge (mem_univ z) with ⟨_, ⟨x, rfl⟩, rfl⟩ | ⟨⟨b, y⟩, rfl⟩
    · exact .inl ⟨x, hF x ((h2 x).symm.trans hz), rfl⟩
    · obtain ⟨s, rfl⟩ := exists_circleExp_pi_mul b
      exact .inr ⟨(s, y), (hG _ y).1 hz, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact (h2 x).trans ((h1 _).2 (.inl ⟨x, hx, rfl⟩))
    · exact (hG _ _).2 hp

end IsInsertion

end FurtherProofs.InstantonKnot
