/-
A flip inside a pentagon, as a layering.
-/
import Canon.Lemmas.FurtherTheory.ThreeDIndex.PillowFilling

/-!
# A layering of a pentagon

In the pentagon `-1, 0, 1, 2, ∞` a flip changes the diagonal of the quadrilateral `0, 1, 2, ∞` and
leaves the triangle `-1, 0, ∞`.  In the ball of five tetrahedra, with these corners by the names of
the vertices, the tetrahedron `0` performs it.

## Main results

* `FurtherTheory.PillowBall.isLayered_pentagon`: the layering, which keeps a triangle.
-/

noncomputable section

open Set Hyperbolic TuraevViro TuraevViro.GluedTetrahedra
open scoped Manifold OnePoint
open Complex OnePoint

namespace FurtherTheory.PillowBall

/-- The corners given to a lift. -/
abbrev cornerVertices (L : triangulation.Lift DoubledBall.hyperbolicStructure) :
    Fin 4 → OnePoint ℂ :=
  pentagon L.tet

/-- The five corners are distinct. -/
theorem injective_corners : Function.Injective corners := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp [corners, Complex.ext_iff] <;> norm_num

/-- The five corners in the Klein model. -/
theorem kleinPoint_corners : kleinPoint ∘ corners =
    ![![-1, 0, 0], ![0, 0, -1], ![1, 0, 0], ![4 / 5, 0, 3 / 5], ![0, 0, 1]] := by
  funext a
  fin_cases a <;> ext j <;> fin_cases j <;> simp [corners, kleinPoint, idealPointMatrix] <;>
    norm_num

/-- A side carries the corners other than those of its two tetrahedra. -/
theorem sideVertices_corners (t : Fin 5) (a : Fin 4) :
    sideVertices cornerVertices (pillowLift t, a) = corners '' {k | k ≠ t ∧ k ≠ name t a} := by
  have h : ∀ k, (∃ b, b ≠ a ∧ name t b = k) ↔ k ≠ t ∧ k ≠ name t a := by
    revert t a
    decide +kernel
  ext p
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨name t b, (h _).1 ⟨b, hb, rfl⟩, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨b, hb, e⟩ := (h k).2 hk
    exact ⟨b, hb, congrArg corners e⟩

/-- Each side is glued to the side of the same face in the neighbouring tetrahedron. -/
theorem isGluedSide_corners (t : Fin 5) (a : Fin 4) :
    IsGluedSide cornerVertices (pillowLift t, a)
      (pillowLift (name t a), place (name t a) t) := by
  refine ⟨⟨(congrArg Prod.fst (neighbourSide_triangulation t a)).symm,
      fun x y hx hy => liftMap_eq t a x y hx hy⟩,
    congrArg Prod.snd (neighbourSide_triangulation t a), ?_⟩
  rw [sideVertices_corners, sideVertices_corners, name_place _ _ (name_ne t a).symm]
  simp only [and_comm]

/-- A triangle and a triangle beyond a line through one of its vertices meet in that vertex. -/
theorem inter_subset_singleton {E : Type*} [AddCommGroup E] [Module ℝ E] {A B C : E} {T : Set E}
    (f : E →ₗ[ℝ] ℝ) (hT : ∀ x ∈ T, f x ≤ 0) (hA : f A = 0) (hB : 0 < f B) (hC : 0 < f C) :
    convexHull ℝ T ∩ convexHull ℝ ({A, B, C} : Set E) ⊆ {A} := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨a, b, c, ha, hb, hc, habc, rfl⟩ := exists_of_mem_triangle hx'
  have hle : f (a • A + b • B + c • C) ≤ 0 :=
    convexHull_min hT (convex_halfSpace_le (r := (0 : ℝ)) f.isLinear) hx
  simp only [map_add, _root_.map_smul, smul_eq_mul, hA, mul_zero, zero_add] at hle
  have hb' : 0 ≤ b * f B := mul_nonneg hb hB.le
  have hc' : 0 ≤ c * f C := mul_nonneg hc hC.le
  obtain rfl : b = 0 := by nlinarith
  obtain rfl : c = 0 := by nlinarith
  obtain rfl : a = 1 := by linarith
  simp

/-- The triangles cut from the pentagon by the diagonal `0, ∞` and by one of those of the
quadrilateral cover it and meet in common faces. -/
theorem pentagon_cover (j j' : Fin 5) (h : (j, j') = (2, 4) ∨ (j, j') = (1, 3)) :
    let K := fun S : Set (Fin 5) => convexHull ℝ ((kleinPoint ∘ corners) '' S)
    K {k | k ≠ 0 ∧ k ≠ j} ∪ (K {k | k ≠ 0 ∧ k ≠ j'} ∪ K {0, 1, 4}) = K univ ∧
      K {k | k ≠ 0 ∧ k ≠ j} ∩ K {k | k ≠ 0 ∧ k ≠ j'} ⊆
        K ({k | k ≠ 0 ∧ k ≠ j} ∩ {k | k ≠ 0 ∧ k ≠ j'}) ∧
      K {0, 1, 4} ∩ K {k | k ≠ 0 ∧ k ≠ j} ⊆ K ({0, 1, 4} ∩ {k | k ≠ 0 ∧ k ≠ j}) ∧
      K {0, 1, 4} ∩ K {k | k ≠ 0 ∧ k ≠ j'} ⊆ K ({0, 1, 4} ∩ {k | k ≠ 0 ∧ k ≠ j'}) := by
  intro K
  let P : Fin 3 → ℝ := ![-1, 0, 0]
  let A : Fin 3 → ℝ := ![0, 0, -1]
  let B : Fin 3 → ℝ := ![1, 0, 0]
  let C : Fin 3 → ℝ := ![4 / 5, 0, 3 / 5]
  let D : Fin 3 → ℝ := ![0, 0, 1]
  have hK : ∀ S, K S = convexHull ℝ ((![P, A, B, C, D] : Fin 5 → Fin 3 → ℝ) '' S) := fun S => by
    simp only [K, kleinPoint_corners, P, A, B, C, D]
  let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
  have hT : ∀ x ∈ ({P, A, D} : Set _), f x ≤ 0 := by
    rintro x (rfl | rfl | rfl) <;> simp [f, P, A, D]
  have huniv : (univ : Set (Fin 5)) = {0, 1, 2, 3, 4} := by ext k; fin_cases k <;> simp
  have s1 : {k : Fin 5 | k ≠ 0 ∧ k ≠ 1} = {2, 3, 4} := by ext k; fin_cases k <;> simp
  have s2 : {k : Fin 5 | k ≠ 0 ∧ k ≠ 2} = {1, 3, 4} := by ext k; fin_cases k <;> simp
  have s3 : {k : Fin 5 | k ≠ 0 ∧ k ≠ 3} = {1, 2, 4} := by ext k; fin_cases k <;> simp
  have s4 : {k : Fin 5 | k ≠ 0 ∧ k ≠ 4} = {1, 2, 3} := by ext k; fin_cases k <;> simp
  -- the pentagon in quadrilaterals
  have q₁ : convexHull ℝ ({A, B, C} : Set _) ∪ convexHull ℝ ({A, C, D} : Set _) =
      convexHull ℝ ({A, B, C, D} : Set _) :=
    convexHull_quad (r := 1 / 6) (p := 2 / 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by ext j; fin_cases j <;> simp [A, B, C, D] <;> norm_num)
  have q₂ : convexHull ℝ ({A, C, D} : Set _) ∪ convexHull ℝ ({A, D, P} : Set _) =
      convexHull ℝ ({A, C, D, P} : Set _) :=
    convexHull_quad (r := 1 / 3) (p := 5 / 9) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by ext j; fin_cases j <;> simp [A, C, D, P] <;> norm_num)
  have q₃ : convexHull ℝ ({A, B, C} : Set _) ∪ convexHull ℝ ({A, C, P} : Set _) =
      convexHull ℝ ({A, B, C, P} : Set _) :=
    convexHull_quad (r := 3 / 8) (p := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by ext j; fin_cases j <;> simp [A, B, C, P] <;> norm_num)
  have hcover : convexHull ℝ ({P, A, B, C, D} : Set _) =
      convexHull ℝ ({A, B, C, D} : Set _) ∪ convexHull ℝ ({P, A, D} : Set _) := by
    refine subset_antisymm ?_ (union_subset
      (convexHull_mono (subset_insert _ _))
      (convexHull_mono (by rintro x (rfl | rfl | rfl) <;> simp)))
    have e : convexHull ℝ ({P, A, B, C, D} : Set _) =
        convexJoin ℝ {P} (convexHull ℝ ({A, B, C, D} : Set _)) :=
      convexHull_insert (insert_nonempty _ _)
    rw [e, ← q₁, convexJoin_union_right, ← convexHull_insert (insert_nonempty _ _),
      ← convexHull_insert (insert_nonempty _ _)]
    have e₁ : ({P, A, B, C} : Set (Fin 3 → ℝ)) = {A, B, C, P} := by ext; simp; tauto
    have e₂ : ({P, A, C, D} : Set (Fin 3 → ℝ)) = {A, C, D, P} := by ext; simp; tauto
    have e₃ : ({A, D, P} : Set (Fin 3 → ℝ)) = {P, A, D} := by ext; simp; tauto
    have e₄ : convexHull ℝ ({A, C, P} : Set _) ⊆ convexHull ℝ ({A, C, D, P} : Set _) :=
      convexHull_mono (by rintro x (rfl | rfl | rfl) <;> simp)
    rw [← q₂, e₃] at e₄
    rw [e₁, e₂, ← q₂, ← q₃, e₃]
    rintro x ((hx | hx) | (hx | hx))
    exacts [.inl (.inl hx), (e₄ hx).imp .inr id, .inl (.inr hx), .inr hx]
  have q₀ : convexHull ℝ ({B, C, D} : Set _) ∪ convexHull ℝ ({B, D, A} : Set _) =
      convexHull ℝ ({B, C, D, A} : Set _) :=
    convexHull_quad (r := 2 / 3) (p := 5 / 6) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by ext j; fin_cases j <;> simp [A, B, C, D] <;> norm_num)
  have eP : ({A, D, P} : Set (Fin 3 → ℝ)) = {P, A, D} := by ext; simp; tauto
  rcases h with h | h <;> cases h
  · -- the diagonal `0, 2`
    have i₁ : ({1, 3, 4} : Set (Fin 5)) ∩ {1, 2, 3} = {1, 3} := by ext k; fin_cases k <;> simp
    have i₂ : ({0, 1, 4} : Set (Fin 5)) ∩ {1, 3, 4} = {1, 4} := by ext k; fin_cases k <;> simp
    have i₃ : ({0, 1, 4} : Set (Fin 5)) ∩ {1, 2, 3} = {1} := by ext k; fin_cases k <;> simp
    simp only [s2, s4, hK, huniv, i₁, i₂, i₃, image_insert_eq, image_singleton,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hcover, ← q₁, ← union_assoc]
      congr 1
      exact union_comm _ _
    · rw [inter_comm]
      refine convexHull_quad_inter (2 • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 -
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) ?_ ?_ ?_
      all_goals simp [A, B, C, D]
      all_goals norm_num
    · rw [inter_comm, ← eP]
      refine (Subset.trans ?_
        (convexHull_quad_inter (A := A) (B := C) (C := D) (D := P) f ?_ ?_ ?_))
      · rfl
      all_goals simp [f, A, C, D, P]
    · refine (inter_subset_singleton f hT ?_ ?_ ?_).trans (subset_convexHull ℝ _)
      all_goals simp [f, A, B, C]
  · -- the diagonal `1, ∞`
    have i₁ : ({2, 3, 4} : Set (Fin 5)) ∩ {1, 2, 4} = {2, 4} := by ext k; fin_cases k <;> simp
    have i₂ : ({0, 1, 4} : Set (Fin 5)) ∩ {2, 3, 4} = {4} := by ext k; fin_cases k <;> simp
    have i₃ : ({0, 1, 4} : Set (Fin 5)) ∩ {1, 2, 4} = {1, 4} := by ext k; fin_cases k <;> simp
    simp only [s1, s3, hK, huniv, i₁, i₂, i₃, image_insert_eq, image_singleton,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have eA : ({B, D, A} : Set (Fin 3 → ℝ)) = {A, B, D} := by ext; simp; tauto
    have eQ : ({B, C, D, A} : Set (Fin 3 → ℝ)) = {A, B, C, D} := by ext; simp; tauto
    rw [eA, eQ] at q₀
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hcover, ← q₀, union_assoc]
    · rw [← eA]
      refine convexHull_quad_inter (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 +
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) ?_ ?_ ?_
      all_goals simp [A, B, C, D]
      all_goals norm_num
    · rw [show ({B, C, D} : Set (Fin 3 → ℝ)) = {D, B, C} by ext; simp; tauto]
      refine (inter_subset_singleton f hT ?_ ?_ ?_).trans (subset_convexHull ℝ _)
      all_goals simp [f, B, C, D]
    · rw [inter_comm, ← eP]
      refine Subset.trans ?_ (convexHull_quad_inter (A := A) (B := B) (C := D) (D := P) f ?_ ?_ ?_)
      · rfl
      all_goals simp [f, A, B, D, P]

/-- Three sides triangulate the pentagon when their triangles cover it and meet in common faces. -/
theorem isPolygonTriangulation_three
    {s₁ s₂ s₃ : triangulation.Lift DoubledBall.hyperbolicStructure × Fin 4} {S₁ S₂ S₃ : Set (Fin 5)}
    (h₁ : sideVertices cornerVertices s₁ = corners '' S₁)
    (h₂ : sideVertices cornerVertices s₂ = corners '' S₂)
    (h₃ : sideVertices cornerVertices s₃ = corners '' S₃)
    (hc : S₁.ncard = 3 ∧ S₂.ncard = 3 ∧ S₃.ncard = 3) (hne : S₁ ≠ S₂ ∧ S₁ ≠ S₃ ∧ S₂ ≠ S₃)
    (h : let K := fun S : Set (Fin 5) => convexHull ℝ ((kleinPoint ∘ corners) '' S)
      K S₁ ∪ (K S₂ ∪ K S₃) = K univ ∧ K S₁ ∩ K S₂ ⊆ K (S₁ ∩ S₂) ∧
        K S₃ ∩ K S₁ ⊆ K (S₃ ∩ S₁) ∧ K S₃ ∩ K S₂ ⊆ K (S₃ ∩ S₂)) :
    IsPolygonTriangulation cornerVertices (range corners) {s₁, s₂, s₃} := by
  obtain ⟨hU, h12, h31, h32⟩ := h
  have hinj := injective_corners
  have hn : ∀ S : Set (Fin 5), (corners '' S).ncard = S.ncard := fun S =>
    ncard_image_of_injective _ hinj
  have hK : ∀ S : Set (Fin 5), kleinPoint '' (corners '' S) = (kleinPoint ∘ corners) '' S :=
    fun S => (image_comp _ _ _).symm
  have hKi : ∀ S S' : Set (Fin 5), kleinPoint '' (corners '' S ∩ corners '' S') =
      (kleinPoint ∘ corners) '' (S ∩ S') := fun S S' => by rw [← image_inter hinj, hK]
  have hne' : corners '' S₁ ≠ corners '' S₂ ∧ corners '' S₁ ≠ corners '' S₃ ∧
      corners '' S₂ ≠ corners '' S₃ := by
    simpa only [ne_eq, hinj.image_injective.eq_iff] using hne
  refine ⟨by rw [ncard_range_of_injective hinj, Nat.card_fin]; norm_num, ?_, ?_, ?_, ?_⟩
  · rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) he <;> simp only [h₁, h₂, h₃] at he
    exacts [rfl, absurd he hne'.1, absurd he hne'.2.1, absurd he.symm hne'.1, rfl,
      absurd he hne'.2.2, absurd he.symm hne'.2.1, absurd he.symm hne'.2.2, rfl]
  · rintro x (rfl | rfl | rfl) <;> simp only [h₁, h₂, h₃] <;>
      refine ⟨image_subset_range _ _, (hn _).trans ?_⟩
    exacts [hc.1, hc.2.1, hc.2.2]
  · rw [biUnion_insert, biUnion_insert, biUnion_singleton, h₁, h₂, h₃, ← image_univ, hK, hK, hK,
      hK]
    exact hU
  · rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) <;>
      simp only [h₁, h₂, h₃, hKi, hK, inter_self, subset_rfl]
    · exact h12
    · rw [inter_comm, inter_comm _ S₃]
      exact h31
    · rw [inter_comm, inter_comm _ S₁]
      exact h12
    · rw [inter_comm, inter_comm _ S₃]
      exact h32
    · exact h31
    · exact h32

/-- Three sides on those triangles triangulate the pentagon. -/
theorem isPolygonTriangulation_pentagon
    {s₁ s₂ s₃ : triangulation.Lift DoubledBall.hyperbolicStructure × Fin 4} {j j' : Fin 5}
    (h : (j, j') = (2, 4) ∨ (j, j') = (1, 3))
    (h₁ : sideVertices cornerVertices s₁ = corners '' {k | k ≠ 0 ∧ k ≠ j})
    (h₂ : sideVertices cornerVertices s₂ = corners '' {k | k ≠ 0 ∧ k ≠ j'})
    (h₃ : sideVertices cornerVertices s₃ = corners '' {0, 1, 4}) :
    IsPolygonTriangulation cornerVertices (range corners) {s₁, s₂, s₃} := by
  have hc : ∀ i : Fin 5, i ≠ 0 → {k : Fin 5 | k ≠ 0 ∧ k ≠ i}.ncard = 3 := fun i hi => by
    rw [show {k : Fin 5 | k ≠ 0 ∧ k ≠ i} = ({0, i} : Set (Fin 5))ᶜ by ext; simp,
      ncard_compl, ncard_pair hi.symm, Nat.card_fin]
  refine isPolygonTriangulation_three h₁ h₂ h₃
    ⟨hc j (by rcases h with h | h <;> cases h <;> decide),
      hc j' (by rcases h with h | h <;> cases h <;> decide),
      ncard_eq_three.2 ⟨0, 1, 4, by decide, by decide, by decide, rfl⟩⟩
    ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ (pentagon_cover j j' h)
  · rcases h with h | h <;> cases h
    · simpa using (Set.ext_iff.1 e 2)
    · simpa using (Set.ext_iff.1 e 1)
  · simpa using (Set.ext_iff.1 e 0)
  · simpa using (Set.ext_iff.1 e 0)

/-- **A flip inside the pentagon** is a layering by one tetrahedron; the third triangle stays, and
is glued to the other face as it is. -/
theorem isLayered_pentagon :
    IsLayered cornerVertices (range corners)
      {(pillowLift 2, 0), (pillowLift 4, 0), (pillowLift 2, 2)} [pillowLift 0]
      {(pillowLift 1, 0), (pillowLift 3, 0), (pillowLift 3, 3)} := by
  have e : ∀ t a j, ({k : Fin 5 | k ≠ t ∧ k ≠ name t a} = {k | k ≠ 0 ∧ k ≠ j}) →
      sideVertices cornerVertices (pillowLift t, a) = corners '' {k | k ≠ 0 ∧ k ≠ j} :=
    fun t a j h => by rw [sideVertices_corners, h]
  have third : ∀ t a, (∀ k : Fin 5, (k ≠ t ∧ k ≠ name t a) ↔ (k = 0 ∨ k = 1 ∨ k = 4)) →
      sideVertices cornerVertices (pillowLift t, a) = corners '' {0, 1, 4} := fun t a h => by
    rw [sideVertices_corners]
    congr 1
    ext k
    simpa using h k
  refine IsLayered.cons (s := (pillowLift 2, 0)) (s' := (pillowLift 4, 0)) (a := 1) (a' := 3)
    (isPolygonTriangulation_pentagon (.inl rfl)
      (e 2 0 2 (by ext k; fin_cases k <;> simp [name]))
      (e 4 0 4 (by ext k; fin_cases k <;> simp [name]))
      (third 2 2 (by decide)))
    (mem_insert _ _) (mem_insert_of_mem _ (mem_insert _ _)) (by decide)
    (isGluedSide_corners 2 0) (isGluedSide_corners 4 0) ?_
  have hne : pillowLift 2 ≠ pillowLift 4 := fun h => by
    have := congrArg Lift.tet h
    revert this
    decide
  rw [show (({(pillowLift 2, 0), (pillowLift 4, 0), (pillowLift 2, 2)} : Set _) \
      {(pillowLift 2, 0), (pillowLift 4, 0)}) ∪
      {x : _ × Fin 4 | x.1 = pillowLift 0 ∧ x.2 ≠ 1 ∧ x.2 ≠ 3} =
      {(pillowLift 0, 0), (pillowLift 0, 2), (pillowLift 2, 2)} by
    ext ⟨K, b⟩
    fin_cases b <;> simp [hne]
    tauto]
  refine IsLayered.nil
    (isPolygonTriangulation_pentagon (.inr rfl)
      (e 0 0 1 (by ext k; fin_cases k <;> simp [name]))
      (e 0 2 3 (by ext k; fin_cases k <;> simp [name]))
      (third 2 2 (by decide)))
    (isPolygonTriangulation_pentagon (.inr rfl)
      (e 1 0 1 (by ext k; fin_cases k <;> simp [name]))
      (e 3 0 3 (by ext k; fin_cases k <;> simp [name]))
      (third 3 3 (by decide))) ?_
  rintro x (rfl | rfl | rfl)
  exacts [⟨_, Or.inl rfl, isGluedSide_corners 0 0⟩, ⟨_, Or.inr (.inl rfl), isGluedSide_corners 0 2⟩,
    ⟨_, Or.inr (.inr rfl), isGluedSide_corners 2 2⟩]

end FurtherTheory.PillowBall

end
