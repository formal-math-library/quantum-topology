/-
A functor that bends the segment of the square.
-/
import Canon.Lemmas.Links3.Khovanov.SquareFlow
import Canon.Lemmas.StatementNotions.FlowCategory.Laws
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# A functor that bends the segment of the square

The longest morphisms of the flow category of the square form a segment, with the times from `-1` to
`1`.  The functor that cubes the times is a smooth homeomorphism on every space of morphisms, but
its derivative vanishes in the middle of the segment.

* `Published3.CubedSquare.cubed`: this functor.
-/

open CategoryTheory Finset StatementNotions StatementNotions.FlowCategory
open scoped ContDiff

namespace Published3.CubedSquare

/-- The map of the plane that cubes the difference of the coordinates and keeps their sum. -/
noncomputable def cubing (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  p + (((p 0 - p 1) ^ 3 - (p 0 - p 1)) / 2) • ![1, -1]

/-- The first coordinate of the image. -/
theorem cubing_zero (p : Fin 2 → ℝ) :
    cubing p 0 = p 0 + ((p 0 - p 1) ^ 3 - (p 0 - p 1)) / 2 := by
  simp [cubing]

/-- The second coordinate of the image. -/
theorem cubing_one (p : Fin 2 → ℝ) :
    cubing p 1 = p 1 - ((p 0 - p 1) ^ 3 - (p 0 - p 1)) / 2 := by
  simp [cubing, sub_eq_add_neg]

/-- The map cubes the difference of the coordinates. -/
theorem cubing_sub (p : Fin 2 → ℝ) : cubing p 0 - cubing p 1 = (p 0 - p 1) ^ 3 := by
  rw [cubing_zero, cubing_one]
  ring

/-- The map keeps the sum of the coordinates. -/
theorem cubing_add (p : Fin 2 → ℝ) : cubing p 0 + cubing p 1 = p 0 + p 1 := by
  rw [cubing_zero, cubing_one]
  ring

/-- Two points of the plane with the same sum and the same difference are equal. -/
theorem ext_add_sub {p q : Fin 2 → ℝ} (h : p 0 + p 1 = q 0 + q 1) (h' : p 0 - p 1 = q 0 - q 1) :
    p = q := by
  refine funext fun i => ?_
  fin_cases i
  · exact (by linarith : p 0 = q 0)
  · exact (by linarith : p 1 = q 1)

/-- Cubing is strictly monotone. -/
theorem strictMono_pow_three : StrictMono fun t : ℝ => t ^ 3 :=
  Odd.strictMono_pow (by decide)

/-- The map is injective. -/
theorem cubing_injective : Function.Injective cubing := fun p q h => by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  refine ext_add_sub ?_ (strictMono_pow_three.injective ?_)
  · exact (cubing_add p).symm.trans ((congrArg₂ (· + ·) h0 h1).trans (cubing_add q))
  · exact (cubing_sub p).symm.trans ((congrArg₂ (· - ·) h0 h1).trans (cubing_sub q))

/-- The map is smooth. -/
theorem contDiff_cubing : ContDiff ℝ ∞ cubing := by
  unfold cubing
  fun_prop

/-- The map fixes the points whose difference is its own cube. -/
theorem cubing_eq_self {p : Fin 2 → ℝ} (h : (p 0 - p 1) ^ 3 = p 0 - p 1) : cubing p = p := by
  rw [cubing, h, sub_self, zero_div, zero_smul, add_zero]

/-- The permutohedron on both coordinates is a segment. -/
theorem mem_permutohedron_univ {p : Fin 2 → ℝ} :
    p ∈ permutohedron univ ↔ p 0 + p 1 = 3 ∧ p 0 - p 1 ∈ Set.Icc (-1) 1 := by
  refine ⟨fun h => ?_, fun ⟨h, h1, h2⟩ =>
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, ?_, fun T _ => ?_⟩⟩
  · have h0 := SquareFlow.add_eq_three h
    have h1 := SquareFlow.one_le_apply h 0
    have h2 := SquareFlow.one_le_apply h 1
    exact ⟨h0, by linarith, by linarith⟩
  · rw [Fin.sum_univ_two, card_univ, Fintype.card_fin, h]
    norm_num
  · have hT : T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = univ := by
      revert T
      decide
    rcases hT with rfl | rfl | rfl | rfl
    · simp
    · simp
      linarith
    · simp
      linarith
    · rw [Fin.sum_univ_two, card_univ, Fintype.card_fin, h]
      norm_num

/-- The smaller permutohedra are points that the map fixes. -/
theorem sub_pow_three {S : Finset (Fin 2)} (hS : S ≠ univ) {p : Fin 2 → ℝ}
    (hp : p ∈ permutohedron S) : (p 0 - p 1) ^ 3 = p 0 - p 1 := by
  have h : ∀ S : Finset (Fin 2), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = univ := by decide
  have h1 := hp.2.1
  rcases h S with rfl | rfl | rfl | h
  · rw [hp.1 0 (by decide), hp.1 1 (by decide)]
    norm_num
  · rw [sum_singleton, card_singleton] at h1
    rw [h1, hp.1 1 (by decide)]
    norm_num
  · rw [sum_singleton, card_singleton] at h1
    rw [h1, hp.1 0 (by decide)]
    norm_num
  · exact absurd h hS

/-- The map is a bijection from every permutohedron to itself. -/
theorem bijOn_cubing (S : Finset (Fin 2)) :
    Set.BijOn cubing (permutohedron S) (permutohedron S) := by
  by_cases hS : S = univ
  · subst hS
    refine ⟨fun p hp => ?_, cubing_injective.injOn, fun q hq => ?_⟩
    · rw [mem_permutohedron_univ] at hp ⊢
      rw [cubing_add, cubing_sub]
      have h := strictMono_pow_three.monotone
      exact ⟨hp.1, (h hp.2.1).trans_eq' (by norm_num), (h hp.2.2).trans_eq (by norm_num)⟩
    · rw [mem_permutohedron_univ] at hq
      obtain ⟨s, hs, h⟩ : q 0 - q 1 ∈ (fun s : ℝ => s ^ 3) '' Set.Icc (-1) 1 :=
        intermediate_value_Icc (by norm_num) (by fun_prop)
          ⟨hq.2.1.trans_eq' (by norm_num), hq.2.2.trans_eq (by norm_num)⟩
      have h0 : (![(3 + s) / 2, (3 - s) / 2] : Fin 2 → ℝ) 0 = (3 + s) / 2 := rfl
      have h1 : (![(3 + s) / 2, (3 - s) / 2] : Fin 2 → ℝ) 1 = (3 - s) / 2 := rfl
      refine ⟨![(3 + s) / 2, (3 - s) / 2], mem_permutohedron_univ.2 ?_, ext_add_sub ?_ ?_⟩
      · rw [h0, h1]
        exact ⟨by ring, by convert hs using 1; ring⟩
      · rw [cubing_add, h0, h1, hq.1]
        ring
      · rw [cubing_sub, h0, h1, ← h]
        ring
  · exact (Set.bijOn_id _).congr fun p hp => (cubing_eq_self (sub_pow_three hS hp)).symm

variable {x y z : CubeFlowCategory.{0} 2}

/-- The morphism with the cubed time. -/
noncomputable def cubedMap (f : x ⟶ y) : x ⟶ y :=
  (f.1, ⟨cubing f.2, (bijOn_cubing _).mapsTo f.2.2⟩)

/-- Only the morphisms inside the segment change. -/
theorem cubedMap_eq_self (f : x ⟶ y) (h : (f.2.1 0 - f.2.1 1) ^ 3 = f.2.1 0 - f.2.1 1) :
    cubedMap f = f :=
  Prod.ext rfl (Subtype.ext (cubing_eq_self h))

/-- The morphisms outside the segment do not change. -/
theorem cubedMap_eq_self_of_ne (f : x ⟶ y) (h : ¬ (x.vertex.weight = 2 ∧ y.vertex.weight = 0)) :
    cubedMap f = f := by
  refine cubedMap_eq_self f (sub_pow_three (fun hS => h ?_) f.2.2)
  have h1 := card_dropped_add_weight f.1.1
  have h2 := x.vertex.weight_le
  rw [hS, card_univ, Fintype.card_fin] at h1
  omega

/-- Cubing the times is compatible with the composition. -/
theorem cubedMap_comp (f : x ⟶ y) (g : y ⟶ z) : cubedMap (f ≫ g) = cubedMap f ≫ cubedMap g := by
  have h0 (x : CubeFlowCategory.{0} 2) : cubedMap (𝟙 x) = 𝟙 x :=
    cubedMap_eq_self_of_ne _ fun h => by omega
  rcases eq_id_or_weight_lt f with hf | hf
  · cases hf
    rw [Category.id_comp, h0, Category.id_comp]
  rcases eq_id_or_weight_lt g with hg | hg
  · cases hg
    rw [Category.comp_id, h0, Category.comp_id]
  have hx := x.vertex.weight_le
  have hx' : x.vertex.weight = 2 := by omega
  obtain ⟨h1, h2⟩ := SquareFlow.time_comp f g hx' (by omega) (by omega)
  rw [cubedMap_eq_self_of_ne f (by omega), cubedMap_eq_self_of_ne g (by omega)]
  refine cubedMap_eq_self _ ?_
  rw [← SquareFlow.time_eq _ hx', h1]
  rcases (abs_eq zero_le_one).1 h2 with h | h <;> rw [h] <;> norm_num

/-- The functor that cubes the times. -/
noncomputable def cubed : CubeFlowCategory.{0} 2 ⥤ CubeFlowCategory.{0} 2 where
  obj x := x
  map := cubedMap
  map_id _ := cubedMap_eq_self_of_ne _ fun h => by omega
  map_comp := cubedMap_comp

/-- The functor is bijective on every space of morphisms. -/
theorem bijective_cubedMap (x y : CubeFlowCategory.{0} 2) :
    Function.Bijective fun f : x ⟶ y => cubedMap f := by
  refine ⟨fun f g h => Prod.ext (congrArg Prod.fst h :) (Subtype.ext (cubing_injective
    (congrArg (fun f : x ⟶ y => f.2.1) h :))), fun g => ?_⟩
  obtain ⟨p, hp, h⟩ := (bijOn_cubing _).surjOn g.2.2
  exact ⟨(g.1, ⟨p, hp⟩), Prod.ext rfl (Subtype.ext h)⟩

/-- The functor is a covering map on every space of morphisms. -/
theorem isCoveringMap_cubedMap (x y : CubeFlowCategory.{0} 2) :
    IsCoveringMap fun f : x ⟶ y => cubedMap f := by
  have : T2Space (x ⟶ y) :=
    inferInstanceAs (T2Space (x.Sheet y × permutohedron (dropped x.vertex y.vertex)))
  have h : Continuous fun f : x ⟶ y => cubedMap f :=
    continuous_fst.prodMk ((contDiff_cubing.continuous.comp
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  exact isLocalHomeomorph_iff_isCoveringMap.1 (isHomeomorph_iff_continuous_bijective.2
    ⟨h, bijective_cubedMap x y⟩).isOpenEmbedding.isLocalHomeomorph

/-- The functor respects the faces. -/
theorem exists_comp_eq (f : x ⟶ y) (g : x ⟶ z) (h : z ⟶ y) (e : g ≫ h = cubedMap f) :
    ∃ (k : x ⟶ z) (l : z ⟶ y), k ≫ l = f := by
  obtain ⟨k, rfl⟩ := (bijective_cubedMap x z).2 g
  obtain ⟨l, rfl⟩ := (bijective_cubedMap z y).2 h
  exact ⟨k, l, (bijective_cubedMap x y).1 ((cubedMap_comp k l).trans e)⟩

/-- The derivative of the map vanishes on the diagonal in the directions along the segment. -/
theorem fderiv_cubing {p τ : Fin 2 → ℝ} (hp : p 0 = p 1) (hτ : τ 1 = -τ 0) :
    fderiv ℝ cubing p τ = 0 := by
  have h0 : HasFDerivAt (fun p : Fin 2 → ℝ => p 0 - p 1)
      ((ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj 1) p :=
    (hasFDerivAt_apply 0 p).sub (hasFDerivAt_apply 1 p)
  have h : HasFDerivAt cubing _ p := (hasFDerivAt_id p).add
    ((((h0.pow 3).sub h0).mul_const (2⁻¹ : ℝ)).smul_const (![1, -1] : Fin 2 → ℝ))
  rw [h.fderiv]
  refine funext fun i => ?_
  fin_cases i <;> simp [hp, hτ] <;> ring

end Published3.CubedSquare
