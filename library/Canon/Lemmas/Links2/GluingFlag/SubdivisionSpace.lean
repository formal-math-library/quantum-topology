/-
The barycentric subdivision of a gluing of tetrahedra has the same space.
-/
import Canon.Published2.GluingFlag.Subdivision
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The space of the barycentric subdivision of a gluing

The affine maps of the small tetrahedra onto their places in the large ones give a homeomorphism
from the space of the barycentric subdivision to the space of the gluing.
-/

noncomputable section

namespace Published2.GluingFlag

universe u

open Equiv Topology

variable {τ : Type u} {g : TetrahedralGluing τ}

/-- The coordinates, in decreasing order, of the point of a tetrahedron that has coordinates `x` in
a small tetrahedron of the barycentric subdivision. -/
def sortedPoint (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0 + x 1 / 2 + x 2 / 3 + x 3 / 4, x 1 / 2 + x 2 / 3 + x 3 / 4, x 2 / 3 + x 3 / 4, x 3 / 4]

theorem sortedPoint_mem {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    sortedPoint x ∈ stdSimplex ℝ (Fin 4) := by
  have h0 := hx.1 0
  have h1 := hx.1 1
  have h2 := hx.1 2
  have h3 := hx.1 3
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k <;> simp [sortedPoint] <;> positivity
  · rw [← hx.2]
    simp [sortedPoint, Fin.sum_univ_four]
    ring

theorem sortedPoint_antitone {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    Antitone (sortedPoint x) := by
  have h0 := hx.1 0
  have h1 := hx.1 1
  have h2 := hx.1 2
  refine Fin.antitone_iff_succ_le.2 fun i => ?_
  fin_cases i <;> simp [sortedPoint] <;> linarith

theorem sortedPoint_injective : Function.Injective sortedPoint := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [sortedPoint, Matrix.cons_val] at h0 h1 h2 h3
  funext i
  fin_cases i <;> simp <;> linarith

theorem exists_sortedPoint {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4)) (h : Antitone y) :
    ∃ x ∈ stdSimplex ℝ (Fin 4), sortedPoint x = y := by
  have h0 := h (show (0 : Fin 4) ≤ 1 by decide)
  have h1 := h (show (1 : Fin 4) ≤ 2 by decide)
  have h2 := h (show (2 : Fin 4) ≤ 3 by decide)
  have h3 := hy.1 3
  refine ⟨![y 0 - y 1, 2 * (y 1 - y 2), 3 * (y 2 - y 3), 4 * y 3], ⟨fun k => ?_, ?_⟩, ?_⟩
  · fin_cases k <;> simp <;> linarith
  · rw [← hy.2]
    simp [Fin.sum_univ_four]
    ring
  · funext k
    fin_cases k <;> simp [sortedPoint]

theorem sortedPoint_eq_iff (x : Fin 4 → ℝ) {j : Fin 4} (hj : j ≠ 3) :
    sortedPoint x j = sortedPoint x (j + 1) ↔ x j = 0 := by
  fin_cases j
  · simp [sortedPoint, add_assoc]
  · simp [sortedPoint, add_assoc]
  · simp [sortedPoint, add_assoc]
  · exact absurd rfl hj

theorem sortedPoint_three (x : Fin 4 → ℝ) : sortedPoint x 3 = 0 ↔ x 3 = 0 := by
  simp [sortedPoint]

/-- The point of a tetrahedron that has coordinates `x` in the small tetrahedron of an ordering of
the vertices. -/
def pointOf (σ : Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun c => sortedPoint x.1 (σ⁻¹ c), fun _ => (sortedPoint_mem x.2).1 _,
    (Equiv.sum_comp σ⁻¹ (sortedPoint x.1)).trans (sortedPoint_mem x.2).2⟩

theorem pointOf_apply (σ : Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) (k : Fin 4) :
    (pointOf σ x).1 (σ k) = sortedPoint x.1 k :=
  congrArg (sortedPoint x.1) (σ.symm_apply_apply k)

theorem pointOf_comp (σ : Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) :
    (pointOf σ x).1 ∘ σ = sortedPoint x.1 :=
  funext (pointOf_apply σ x)

theorem pointOf_eq_iff {σ : Perm (Fin 4)} {x y : stdSimplex ℝ (Fin 4)} :
    pointOf σ x = y ↔ sortedPoint x.1 = y.1 ∘ σ := by
  rw [← pointOf_comp σ x, σ.surjective.injective_comp_right.eq_iff, Subtype.ext_iff]

theorem continuous_pointOf (σ : Perm (Fin 4)) : Continuous (pointOf σ) := by
  have h : Continuous sortedPoint := by
    unfold sortedPoint
    fun_prop
  exact Continuous.subtype_mk
    (continuous_pi fun c => (continuous_apply _).comp (h.comp continuous_subtype_val)) _

/-- Every point of a tetrahedron lies in a small tetrahedron. -/
theorem exists_pointOf (y : stdSimplex ℝ (Fin 4)) : ∃ σ x, pointOf σ x = y := by
  have hσ : Antitone (y.1 ∘ Tuple.sort (-y.1)) := fun i j h =>
    neg_le_neg_iff.1 (Tuple.monotone_sort (-y.1) h)
  obtain ⟨x, hx, h⟩ := exists_sortedPoint (y := y.1 ∘ Tuple.sort (-y.1))
    ⟨fun _ => y.2.1 _, (Equiv.sum_comp _ y.1).trans y.2.2⟩ hσ
  exact ⟨Tuple.sort (-y.1), ⟨x, hx⟩, pointOf_eq_iff.2 h⟩

/-- Two vertices at which a point has the same coordinate can be exchanged. -/
theorem pointOf_mul_swap (σ : Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) {i k : Fin 4}
    (h : sortedPoint x.1 i = sortedPoint x.1 k) : pointOf (σ * swap i k) x = pointOf σ x := by
  rw [pointOf_eq_iff]
  funext l
  change _ = (pointOf σ x).1 (σ (swap i k l))
  rw [pointOf_apply]
  rcases eq_or_ne l i with rfl | hi
  · rw [swap_apply_left, h]
  rcases eq_or_ne l k with rfl | hk
  · rw [swap_apply_right, h]
  rw [swap_apply_of_ne_of_ne hi hk]

/-- A point opposite the vertex `j` of a small tetrahedron is glued to the same point of the
neighbour. -/
theorem mk_adjacent {j : Fin 4} (F : Flag τ) (x : stdSimplex ℝ (Fin 4)) (h : x.1 j = 0) :
    (Quot.mk _ ⟨F, x⟩ : (barycentricSubdivision g).space) = Quot.mk _ ⟨adjacent g j F, x⟩ :=
  Quot.sound ⟨j, h, rfl, fun _ => rfl⟩

/-- The small tetrahedra of one tetrahedron that contain a point are glued there. -/
theorem mk_eq_of_comp (t : τ) (σ : Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) :
    ∀ π : Perm (Fin 4), sortedPoint x.1 ∘ π = sortedPoint x.1 →
      (Quot.mk _ ⟨(t, σ * π), x⟩ : (barycentricSubdivision g).space) = Quot.mk _ ⟨(t, σ), x⟩ := by
  intro π
  induction π using perm_induction with
  | one => exact fun _ => by rw [mul_one]
  | swap π j hj hlt ih =>
    intro h
    have hle : sortedPoint x.1 j = sortedPoint x.1 (j + 1) := by
      refine le_antisymm ?_ (sortedPoint_antitone x.2 ?_)
      · rw [← congrFun h j, ← congrFun h (j + 1)]
        exact sortedPoint_antitone x.2 hlt.le
      · have : ∀ j : Fin 4, j ≠ 3 → j ≤ j + 1 := by decide
        exact this j hj
    rw [mk_adjacent _ x ((sortedPoint_eq_iff x.1 hj).1 hle), adjacent_of_ne hj]
    dsimp only
    rw [mul_assoc]
    refine ih (funext fun k => ?_)
    change sortedPoint x.1 (π (swap j (j + 1) k)) = _
    rw [← Function.comp_apply (f := sortedPoint x.1) (g := π), h]
    rcases eq_or_ne k j with rfl | hk
    · rw [swap_apply_left, hle]
    rcases eq_or_ne k (j + 1) with rfl | hk'
    · rw [swap_apply_right, hle]
    rw [swap_apply_of_ne_of_ne hk hk']

/-- Points of small tetrahedra that are the same point of a tetrahedron are glued. -/
theorem mk_eq_of_pointOf_eq (t : τ) {σ σ' : Perm (Fin 4)} {x x' : stdSimplex ℝ (Fin 4)}
    (h : pointOf σ x = pointOf σ' x') :
    (Quot.mk _ ⟨(t, σ), x⟩ : (barycentricSubdivision g).space) = Quot.mk _ ⟨(t, σ'), x'⟩ := by
  have hx : sortedPoint x.1 = sortedPoint x'.1 := by
    have h1 := pointOf_comp σ x
    have h2 := pointOf_comp σ' x'
    rw [h] at h1
    rw [← h1, ← h2]
    refine Tuple.unique_antitone ?_ ?_
    · rw [h1]
      exact sortedPoint_antitone x.2
    · rw [h2]
      exact sortedPoint_antitone x'.2
  obtain rfl : x = x' := Subtype.ext (sortedPoint_injective hx)
  obtain ⟨π, rfl⟩ : ∃ π, σ = σ' * π := ⟨σ'⁻¹ * σ, by simp⟩
  refine mk_eq_of_comp t σ' x π ?_
  calc sortedPoint x.1 ∘ π = ((pointOf σ' x).1 ∘ σ') ∘ π := by rw [pointOf_comp]
    _ = (pointOf (σ' * π) x).1 ∘ (σ' * π) := by rw [h]; rfl
    _ = sortedPoint x.1 := pointOf_comp _ x

/-- The point of the large tetrahedra that a point of the small tetrahedra is. -/
def largePoint (p : Σ _ : Flag τ, stdSimplex ℝ (Fin 4)) : Σ _ : τ, stdSimplex ℝ (Fin 4) :=
  ⟨p.1.1, pointOf p.1.2 p.2⟩

/-- Points of the small tetrahedra that are glued are glued as points of the large ones. -/
theorem mk_largePoint_eq {p q : Σ _ : Flag τ, stdSimplex ℝ (Fin 4)}
    (h : (barycentricSubdivision g).Glued p q) :
    (Quot.mk _ (largePoint p) : g.space) = Quot.mk _ (largePoint q) := by
  obtain ⟨F, x⟩ := p
  obtain ⟨F', x'⟩ := q
  obtain ⟨j, hj, rfl, hx⟩ := h
  obtain rfl : x' = x := Subtype.ext (funext hx)
  change (Quot.mk _ _ : g.space) = Quot.mk _ (largePoint ⟨adjacent g j F, x'⟩)
  by_cases h3 : j = 3
  · subst h3
    refine Quot.sound ⟨F.2 3, (pointOf_apply F.2 x' 3).trans ((sortedPoint_three _).2 hj), rfl,
      fun c => ?_⟩
    obtain ⟨k, rfl⟩ := F.2.surjective c
    exact (pointOf_apply (g.vertexMap (F.1, F.2 3) * F.2) x' k).trans (pointOf_apply F.2 x' k).symm
  · have h := pointOf_mul_swap F.2 x' ((sortedPoint_eq_iff _ h3).2 hj)
    rw [adjacent_of_ne h3]
    simp only [largePoint, h]

/-- Points of the small tetrahedra that are glued as points of the large ones are glued. -/
theorem mk_eq_of_largePoint {p q : Σ _ : Flag τ, stdSimplex ℝ (Fin 4)}
    (h : (Quot.mk _ (largePoint p) : g.space) = Quot.mk _ (largePoint q)) :
    (Quot.mk _ p : (barycentricSubdivision g).space) = Quot.mk _ q := by
  choose σ x hx using exists_pointOf
  let θ : (Σ _ : τ, stdSimplex ℝ (Fin 4)) → (barycentricSubdivision g).space := fun y =>
    Quot.mk _ ⟨(y.1, σ y.2), x y.2⟩
  have hθ : ∀ p, θ (largePoint p) = Quot.mk _ p := fun p => mk_eq_of_pointOf_eq p.1.1 (hx _)
  have hg : ∀ y z, g.Glued y z → θ y = θ z := by
    rintro ⟨t, y⟩ ⟨t', z⟩ ⟨a, ha, rfl, hz⟩
    -- a small tetrahedron at the triangle opposite `a` contains the point
    obtain ⟨ρ, w, rfl, rfl⟩ : ∃ ρ w, pointOf ρ w = y ∧ ρ 3 = a := by
      obtain ⟨ρ, w, rfl⟩ := exists_pointOf y
      obtain ⟨i, rfl⟩ := ρ.surjective a
      have hi : sortedPoint w.1 i = 0 := (pointOf_apply ρ w i).symm.trans ha
      refine ⟨ρ * swap i 3, w, pointOf_mul_swap ρ w ?_, congrArg ρ (swap_apply_right i 3)⟩
      refine hi.trans (le_antisymm ((sortedPoint_mem w.2).1 3) ?_)
      exact (sortedPoint_antitone w.2 (Fin.le_last i)).trans_eq hi
    have hw : w.1 3 = 0 := (sortedPoint_three _).1 ((pointOf_apply ρ w 3).symm.trans ha)
    refine (hθ ⟨(t, ρ), w⟩).trans ((mk_adjacent (t, ρ) w hw).trans ((hθ _).symm.trans ?_))
    refine congrArg (fun z => θ ⟨(g.partner (t, ρ 3)).1, z⟩) (Subtype.ext (funext fun c => ?_))
    obtain ⟨k, rfl⟩ := (g.vertexMap (t, ρ 3) * ρ).surjective c
    refine (pointOf_apply (g.vertexMap (t, ρ 3) * ρ) w k).trans ?_
    exact (pointOf_apply ρ w k).symm.trans (hz (ρ k)).symm
  rw [← hθ p, ← hθ q]
  exact congrArg (Quot.lift θ hg) h

/-- The large tetrahedra have the quotient topology of the small ones. -/
theorem isQuotientMap_largePoint :
    IsQuotientMap (largePoint : (Σ _ : Flag τ, stdSimplex ℝ (Fin 4)) → _) := by
  have hc : Continuous (largePoint : (Σ _ : Flag τ, stdSimplex ℝ (Fin 4)) → _) :=
    continuous_sigma fun F => Continuous.comp (g := Sigma.mk F.1) continuous_sigmaMk
      (continuous_pointOf F.2)
  refine isQuotientMap_iff_isClosed.2 ⟨?_, fun s => ⟨fun h => h.preimage hc, fun h => ?_⟩⟩
  · rintro ⟨t, y⟩
    obtain ⟨σ, x, rfl⟩ := exists_pointOf y
    exact ⟨⟨(t, σ), x⟩, rfl⟩
  · refine isClosed_sigma_iff.2 fun t => ?_
    have : Sigma.mk t ⁻¹' s = ⋃ σ, pointOf σ '' {x | largePoint ⟨(t, σ), x⟩ ∈ s} := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage]
      constructor
      · intro hy
        obtain ⟨σ, x, rfl⟩ := exists_pointOf y
        exact ⟨σ, x, hy, rfl⟩
      · rintro ⟨σ, x, hx, rfl⟩
        exact hx
    rw [this]
    exact isClosed_iUnion_of_finite fun σ =>
      ((isClosed_sigma_iff.1 h (t, σ)).isCompact.image (continuous_pointOf σ)).isClosed

variable (g) in
/-- The homeomorphism from the space of the barycentric subdivision to the space of a gluing. -/
def subdivisionHomeo : (barycentricSubdivision g).space ≃ₜ g.space :=
  IsHomeomorph.homeomorph
    (Quot.lift (fun p => Quot.mk g.Glued (largePoint p)) fun _ _ => mk_largePoint_eq) <|
    isHomeomorph_iff_isQuotientMap_injective.2
      ⟨.of_comp_isQuotientMap isQuotientMap_quot_mk
        (isQuotientMap_quot_mk.comp isQuotientMap_largePoint),
      Quot.ind fun _ => Quot.ind fun _ => mk_eq_of_largePoint⟩

/-- The vertices numbered `0` of the small tetrahedra are the vertices of the large ones. -/
theorem subdivisionHomeo_vertex_zero (F : Flag τ) :
    subdivisionHomeo g ((barycentricSubdivision g).vertex F 0) = g.vertex F.1 (F.2 0) := by
  refine congrArg (fun y => (Quot.mk _ ⟨F.1, y⟩ : g.space)) (pointOf_eq_iff.2 (funext fun k => ?_))
  fin_cases k <;> simp [sortedPoint]

end Published2.GluingFlag
