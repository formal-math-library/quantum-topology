/-
The ribbon diagram dual to the boundary of the 4-simplex.
-/
import Canon.DGGPR.DecoratedCobordism
import Canon.Lemmas.FurtherTheory.DualSphere.Embedding
import Canon.RibbonGraph.Monoidal

/-!
# The ribbon diagram dual to the boundary of the 4-simplex

The 3-sphere, triangulated by the boundary of the 4-simplex, has five tetrahedra and ten
triangles.  This file draws a coupon in every tetrahedron and a ribbon through every triangle.

## Main definitions

* `FurtherTheory.DualSphere.graph`: the ribbon graph.
* `FurtherTheory.DualSphere.ridge`: the triangles that the ribbons cross.
* `FurtherTheory.DualSphere.diagram T f`: the diagram, with ribbons of colour `T` and coupons of
  colours `f`.
* `FurtherTheory.DualSphere.graphIn`: a diagram without ends as a graph in a bordism.
-/

open scoped Manifold ContDiff
open RibbonGraphB Set CategoryTheory MonoidalCategory

noncomputable section

universe v u

namespace FurtherTheory.DualSphere

/-- The vertices opposite to the tetrahedra where a ribbon starts (`false`) and ends (`true`). -/
def ends (r : Fin 10) (e : Bool) : Fin 5 :=
  if e then (![2, 4, 3, 4, 0, 0, 1, 1, 2, 3] : Fin 10 → Fin 5) r
  else (![0, 0, 1, 2, 1, 3, 2, 4, 3, 4] : Fin 10 → Fin 5) r

/-- The ribbons at the top and at the bottom base of a coupon, from left to right. -/
def ports (c : Fin 5) (top : Bool) : List (Fin 10) :=
  if top then (![[0, 1], [2, 4], [6, 3], [8, 5], [7, 9]] : Fin 5 → List (Fin 10)) c
  else (![[5, 4], [6, 7], [8, 0], [2, 9], [3, 1]] : Fin 5 → List (Fin 10)) c

/-- The ribbon graph with a coupon for every tetrahedron and a ribbon for every triangle of the
boundary of the 4-simplex. -/
def graph : RibbonGraphB where
  ribbons := 10
  coupons := 5
  dir _ := true
  annular _ := false
  legs c top := (ports c top).map fun r => (r, !top)
  legs_nodup := by decide
  legs_disjoint := by
    intro c top c' top' h
    rw [List.disjoint_left]
    revert c top c' top' h
    decide
  annular_not_leg _ _ _ _ h := absurd h (by decide)

theorem ends_ne (r : Fin 10) (e : Bool) : ends r e ≠ ends r (!e) := by
  revert r e
  decide

theorem mem_ports (r : Fin 10) (e : Bool) : r ∈ ports (ends r e) (!e) := by
  revert r e
  decide

theorem upSign_ends (r : Fin 10) (e : Bool) :
    (-1) ^ (ends r e : ℕ) * upSign (ends r e) (ends r (!e)) = if e then 1 else -1 := by
  revert r e
  decide

/-- The triangles of the boundary of the 4-simplex, by the ribbons that cross them. -/
def ridge : Fin 10 ≃ (TriangulationB.simplexBoundaryB 3).Simplex 2 :=
  Equiv.ofBijective (fun r => ⟨(Finset.univ.erase (ends r false)).erase (ends r true),
    (by decide : ∀ r, ((Finset.univ.erase (ends r false)).erase (ends r true)).Nonempty ∧
      (Finset.univ.erase (ends r false)).erase (ends r true) ≠ Finset.univ) r,
    (by decide : ∀ r, ((Finset.univ.erase (ends r false)).erase (ends r true)).card = 3) r⟩)
    ⟨fun r r' h => (by decide : ∀ r r', (Finset.univ.erase (ends r false)).erase (ends r true) =
      (Finset.univ.erase (ends r' false)).erase (ends r' true) → r = r') r r'
        (congrArg Subtype.val h),
    fun s => ((by decide : ∀ s : Finset (Fin 5), s.card = 3 →
      ∃ r, (Finset.univ.erase (ends r false)).erase (ends r true) = s) s.1 s.2.2).imp
        fun _ h => Subtype.ext h⟩

/-- The curve of weights of a ribbon. -/
def curve (r : Fin 10) : ℝ → Fin 5 → ℝ := leg (ends r false) (ends r true)

/-- The halves of the ribbons, starting at their coupons. -/
theorem exists_half (r : Fin 10) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ (e : Bool) (v : ℝ), v ∈ Icc (0 : ℝ) (1 / 2) ∧ s = (if e then 1 - v else v) ∧
      curve r s = leg (ends r e) (ends r (!e)) v := by
  rcases le_total s (1 / 2) with h | h
  · exact ⟨false, s, ⟨hs.1, h⟩, rfl, rfl⟩
  · exact ⟨true, 1 - s, ⟨by linarith [hs.2], by linarith⟩, by simp, (leg_one_sub _ _ _).symm⟩

/-- The ribbons are attached to the bases of the coupons. -/
theorem isLegAt_curve {r : Fin 10} {c : Fin 5} {top : Bool} {x : ℝ} (hc : ends r (!top) = c)
    (hx : x = 1 / 2 - rightSign c (ends r top) / 4) :
    IsLegAt (fun s => draw (curve r s))
      (fun s => fderiv ℝ draw (curve r s) fun j => tilt (ends r false) (ends r true) j)
      (fun q => draw (square c q)) (!top) top x := by
  subst hc
  have hne := ends_ne r (!top)
  have hu := upSign_ends r (!top)
  rw [Bool.not_not] at hne hu
  refine isLegAt_draw hne (funext fun u => ?_) ?_ hx ?_
  · cases top
    · exact congrArg draw (leg_one_sub _ _ _).symm
    · rfl
  · cases top
    · simp only [Bool.not_false, level, if_true, tilt_comm (ends r false)]
      rw [curve, ← leg_one_sub (ends r true), sub_self]
    · rfl
  · have : (-1 : ℝ) ^ (ends r (!top) : ℕ) * upSign (ends r (!top)) (ends r top) =
        if !top then 1 else -1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hu
    rw [this]
    cases top <;> simp [outward]

theorem deriv_draw_curve (r : Fin 10) (s : ℝ) : deriv (fun s => draw (curve r s)) s =
    fderiv ℝ draw (curve r s) (legVelocity (ends r false) (ends r true) s) :=
  ((contDiff_draw.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_leg_pi _ _ s)).deriv

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

theorem baseColour_graph (T : C) (c : Fin 5) (top : Bool) :
    graph.baseColour (fun _ => T) c top = T ⊗ T := by
  fin_cases c <;> cases top <;> rfl

/-- The ribbon diagram dual to the boundary of the 4-simplex, with ribbons of colour `T` and the
colours `f` of the coupons. -/
def diagram (T : C) (f : Fin 5 → (T ⊗ T ⟶ T ⊗ T)) :
    Diagram (Boundary.empty : Boundary C) Boundary.empty where
  graph := graph
  colouring :=
    { ribbon := fun _ => T
      coupon := fun c => eqToHom (baseColour_graph T c false) ≫ f c ≫
        eqToHom (baseColour_graph T c true).symm }
  strand r s := draw (curve r s)
  framing r s := fderiv ℝ draw (curve r s) fun j => tilt (ends r false) (ends r true) j
  plaque c q := draw (square c q)
  boundary_covered top a ha := by cases top <;> exact ha.elim
  plaque_upward c q hq := square_upward c hq
  strand_contDiff r := contDiff_draw.comp (contDiff_leg _ _)
  framing_contDiff r := ((contDiff_draw.fderiv_right (by simp)).comp (contDiff_leg _ _)).clm_apply
    contDiff_const
  plaque_contDiff c := contDiff_draw.comp (contDiff_square c)
  framing_independent r s hs := by
    refine LinearIndependent.pair_iff.2 fun a b h => ?_
    have hd : deriv (fun s => draw (curve r s)) s =
        fderiv ℝ draw (curve r s) (legVelocity (ends r false) (ends r true) s) :=
      ((contDiff_draw.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_leg_pi _ _ s)).deriv
    rw [hd, ← map_smul, ← map_smul, ← map_add] at h
    exact eq_zero_of_fderiv_draw_leg (ends_ne r false) hs h
  plaque_immersion c q hq := injective_fderiv_draw_square c hq
  annular_periodic r hr := absurd hr Bool.false_ne_true
  strand_injective r r' s s' hs hs' h := by
    obtain ⟨e, v, hv, rfl, hl⟩ := exists_half r hs
    obtain ⟨e', v', hv', rfl, hl'⟩ := exists_half r' hs'
    rw [hl, hl'] at h
    rcases eq_of_draw_leg_eq (ends_ne r e) (ends_ne r' e') hv hv' h with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · obtain ⟨rfl, rfl⟩ := (by decide : ∀ r r' e e', ends r e = ends r' e' →
        ends r (!e) = ends r' (!e') → r = r' ∧ e = e') r r' e e' h1 h2
      exact ⟨rfl, Or.inl (by rw [h3])⟩
    · obtain ⟨rfl, rfl⟩ := (by decide : ∀ r r' e e', ends r e = ends r' (!e') →
        ends r (!e) = ends r' e' → r = r' ∧ e = !e') r r' e e' h3 h4
      exact ⟨rfl, Or.inl (by rw [h1, h2]; cases e' <;> norm_num)⟩
  plaque_injective c c' q q' hq hq' h := eq_of_draw_square_eq hq hq' h
  strand_plaque r c s q hs hq h := by
    obtain ⟨e, v, hv, rfl, hl⟩ := exists_half r hs
    rw [hl] at h
    obtain ⟨rfl, rfl, h2⟩ := eq_of_draw_leg_eq_square (ends_ne r e) hv hq h
    have hu : (-1 : ℝ) ^ (ends r e : ℕ) * upSign (ends r e) (ends r (!e)) =
        if e then 1 else -1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (upSign_ends r e)
    refine ⟨e, !e, List.mem_map.2 ⟨r, mem_ports r e, by rw [Bool.not_not]; rfl⟩, ?_, ?_⟩
    · cases e <;> simp [level]
    · rw [h2, hu]
      cases e <;> norm_num [level]
  legs_attached c top := by
    obtain ⟨r, r', hp, h1, h2, h3, h4⟩ := (by decide : ∀ c top, ∃ r r', ports c top = [r, r'] ∧
      ends r (!top) = c ∧ ends r' (!top) = c ∧ rightSign c (ends r top) = 1 ∧
        rightSign c (ends r' top) = -1) c top
    refine ⟨[1 / 4, 3 / 4], ?_, ?_, ?_⟩
    · rw [List.sortedLT_iff_pairwise]
      norm_num
    · simp
      norm_num
    · show List.Forall₂ _ ((ports c top).map fun r => (r, !top)) _
      rw [hp]
      exact .cons (isLegAt_curve h1 (by rw [h3]; norm_num))
        (.cons (isLegAt_curve h2 (by rw [h4]; norm_num)) .nil)
  strand_mem_openCube r s hs _ := (isDrawn_leg (ends_ne r false) hs).2
  plaque_mem_openCube c q hq := (isDrawn_square c hq).2
  free_end b hb := (hb.2 (ends b.1 b.2) (!b.2) (List.mem_map.2 ⟨b.1, mem_ports b.1 b.2, by
    rw [Bool.not_not]; rfl⟩)).elim

theorem mk_coupon_diagram (T : C) (f : Fin 5 → (T ⊗ T ⟶ T ⊗ T)) (c : Fin 5) :
    Arrow.mk ((diagram T f).colouring.coupon c) = Arrow.mk (f c) := by
  have key : ∀ {X Y X' Y' : C} (h : X' = X) (h' : Y = Y') (g : X ⟶ Y),
      Arrow.mk (eqToHom h ≫ g ≫ eqToHom h') = Arrow.mk g := by
    rintro X Y _ _ rfl rfl g
    simp
  exact key _ _ _

/-- A drawing without ends, put into a bordism by an embedding of the whole of space. -/
def graphIn {S S' : DGGPR.DecoratedSurface C} (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    {W : BordismB S.surface S'.surface} (G : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    {φ : ℝ × ℝ × ℝ → W.carrier} (h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ)
    (h2 : Function.Injective φ)
    (h3 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      W.orientation φ) : DGGPR.CobordismGraph (S := S) (S' := S') W where
  bottom := Boundary.empty
  top := Boundary.empty
  diagram := G
  nhd := univ
  chart _ := φ
  isOpen_nhd := isOpen_univ
  support_subset_nhd := subset_univ _
  contMDiffOn_chart _ := h1.contMDiffOn
  injOn_chart _ := h2.injOn
  preservesAt_chart _ p _ := h3 p
  bottom_end a ha := (Set.notMem_empty a ha).elim
  marks_bottom p hp := by rw [hS] at hp; exact (Set.notMem_empty p hp).elim
  top_end a ha := (Set.notMem_empty a ha).elim
  marks_top p hp := by rw [hS'] at hp; exact (Set.notMem_empty p hp).elim

end FurtherTheory.DualSphere
