/-
A coupon with arbitrary legs in the cube, and the rows of its legs.
-/
import Canon.Lemmas.RibbonDiagram.RowComparison
import Canon.Lemmas.RibbonGraph.Eval.Drawing.CouponDrawing
import Canon.RibbonGraph.Deformation

/-!
# A coupon with legs in the cube

The ribbons attached to a coupon of a coloured ribbon graph form two rows of signed colours, one
below the coupon and one above it, and the colour of the coupon is a morphism between the objects
of these rows.

The drawing of a coupon (`RibbonDiagramB.couponDrawing`) has flat legs in the plane of the coupon.
Here the legs are arbitrary framed curves in the cube that join the coupon to the points of two
rows on the bottom and the top face, and the coupon is an arbitrary square. Such legs and squares
that depend smoothly on a time are deformed into each other through ribbon diagrams.

## Main definitions

* `FurtherNotions.CouponCube.legRow`: the row of the legs at a base of the coupon.
* `FurtherNotions.CouponCube.legBase`: the base of a ribbon that an entry of the rows stands for.
* `FurtherNotions.CouponCube.IsPicture`: curves, framings and a square that form such a diagram.
* `FurtherNotions.CouponCube.IsPicture.diagram`: the diagram.

## Main results

* `FurtherNotions.CouponCube.IsPicture.isDeformableTo`: pictures joined by a smooth family are
  deformable into each other.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonDiagramB Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace FurtherNotions.CouponCube

/-! ### The rows of the legs -/

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {Γ : RibbonGraphB} (x : Γ.Colouring C) (c : Fin Γ.coupons)

/-- The row of the legs at a base of a coupon: their colours, with the sign `+` for the legs that
are directed upwards there. -/
def legRow (top : Bool) : FreeMonoidalCategory (C × Bool) :=
  listRow ((Γ.legs c top).map fun b => (x.ribbon b.1, Γ.upward b !top))

/-- The row has an entry for every leg. -/
theorem length_legRow (top : Bool) :
    (ends (legRow x c top)).length = (Γ.legs c top).length := by
  rw [legRow, ends_listRow, List.length_map]

/-- The base of a ribbon that an entry of the rows stands for. -/
def legBase : Leg (legRow x c false) (legRow x c true) → Fin Γ.ribbons × Bool
  | Sum.inl j => (Γ.legs c false).get (j.cast (length_legRow x c false))
  | Sum.inr j => (Γ.legs c true).get (j.cast (length_legRow x c true))

/-- The entries of the lower row are attached to the bottom base of the coupon, those of the upper
row to its top base. -/
theorem legBase_mem (p : Leg (legRow x c false) (legRow x c true)) :
    legBase x c p ∈ Γ.legs c !p.isLeft := by
  rcases p with j | j <;> exact List.get_mem _ _

/-- Different entries stand for different bases. -/
theorem legBase_injective : Function.Injective (legBase x c) := by
  have h : ∀ p q, legBase x c p = legBase x c q → p.isLeft = q.isLeft := fun p q e => by
    by_contra hne
    exact Γ.legs_disjoint c _ c _ (fun h => hne (Bool.not_inj (congrArg Prod.snd h)))
      (legBase_mem x c p) (e ▸ legBase_mem x c q)
  rintro (i | i) (j | j) e
  · exact congrArg Sum.inl (Fin.cast_injective _
      ((List.nodup_iff_injective_get.1 (Γ.legs_nodup c false)) e))
  · exact absurd (h _ _ e) (by simp)
  · exact absurd (h _ _ e) (by simp)
  · exact congrArg Sum.inr (Fin.cast_injective _
      ((List.nodup_iff_injective_get.1 (Γ.legs_nodup c true)) e))

/-- Every leg of the coupon is an entry of the rows. -/
theorem exists_legBase {b : Fin Γ.ribbons × Bool} {top : Bool} (h : b ∈ Γ.legs c top) :
    ∃ p, legBase x c p = b := by
  obtain ⟨i, rfl⟩ := List.get_of_mem h
  cases top
  · exact ⟨Sum.inl (i.cast (length_legRow x c false).symm), rfl⟩
  · exact ⟨Sum.inr (i.cast (length_legRow x c true).symm), rfl⟩

/-- The entries of the row of the legs. -/
theorem rowEnd_legRow (top : Bool) (j : Fin (ends (legRow x c top)).length) :
    rowEnd (legRow x c top) j =
      (x.ribbon ((Γ.legs c top).get (j.cast (length_legRow x c top))).1,
        Γ.upward ((Γ.legs c top).get (j.cast (length_legRow x c top))) !top) := by
  simp only [rowEnd, legRow, ends_listRow, List.getElem_map, List.get_eq_getElem]
  rfl

/-- The colour of an entry is that of its ribbon. -/
theorem legCol_eq (p : Leg (legRow x c false) (legRow x c true)) :
    legCol p = x.ribbon (legBase x c p).1 := by
  rcases p with j | j
  · exact congrArg Prod.fst (rowEnd_legRow x c false j)
  · exact congrArg Prod.fst (rowEnd_legRow x c true j)

/-- The sign of an entry says whether its ribbon is directed upwards at the coupon. -/
theorem legDir_eq (p : Leg (legRow x c false) (legRow x c true)) :
    legDir p = Γ.upward (legBase x c p) p.isLeft := by
  rcases p with j | j
  · exact congrArg Prod.snd (rowEnd_legRow x c false j)
  · exact congrArg Prod.snd (rowEnd_legRow x c true j)

/-- The object of the row of the legs is the object that the base of the coupon carries. -/
theorem tensorList_endObjs_legRow (top : Bool) :
    tensorList (endObjs (legRow x c top)) = Γ.baseColour x.ribbon c top := by
  rw [endObjs_eq_map, legRow, ends_listRow, List.map_map]
  refine congrArg tensorList (List.map_congr_left fun b _ => ?_)
  show signedObj (x.ribbon b.1, Γ.upward b !top) = Γ.legColour x.ribbon (!top) b
  rw [legColour]
  cases Γ.upward b !top <;> rfl

/-- The second coordinate of the point of the face over which an entry of the rows lies. -/
def legPlace : Leg (legRow x c false) (legRow x c true) → ℝ
  | Sum.inl j => rowY _ j
  | Sum.inr j => rowY _ j

/-- The places of the legs lie strictly between `0` and `1`. -/
theorem legPlace_mem (p : Leg (legRow x c false) (legRow x c true)) :
    legPlace x c p ∈ Set.Ioo (0 : ℝ) 1 := by
  rcases p with j | j <;> exact rowY_mem _ j

end

/-! ### Pictures -/

section

variable {C : Type u} {X Y : FreeMonoidalCategory (C × Bool)}

/-- The curves `γ p` with framings `ν p`, one for every entry of the rows `X` and `Y`, and the
square `κ` form a ribbon diagram of the cube with one coupon: the curves of `X` run from the bottom
face up to the bottom base of the square, and those of `Y` from its top base up to the top face. -/
structure IsPicture (γ ν : Leg X Y → ℝ → ℝ × ℝ × ℝ) (κ : ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff_curve : ∀ p, ContDiff ℝ ∞ (γ p)
  contDiff_frame : ∀ p, ContDiff ℝ ∞ (ν p)
  contDiff_square : ContDiff ℝ ∞ κ
  upward : ∀ q ∈ unitSquare, 0 < (fderiv ℝ κ q (0, 1)).2.2
  immersion : ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ κ q)
  injOn : InjOn κ unitSquare
  square_mem : ∀ q ∈ unitSquare, κ q ∈ openCube
  independent : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![deriv (γ p) s, ν p s]
  injective : ∀ p p', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, γ p s = γ p' s' → p = p' ∧ s = s'
  curve_square : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, γ p s = κ q →
    s = level p.isLeft ∧ q.2 = level !p.isLeft
  curve_mem : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, s ≠ level !p.isLeft → γ p s ∈ openCube
  free_low : ∀ j, IsVerticalEnd (γ (Sum.inl j)) (ν (Sum.inl j)) false false (1 / 2, rowY X j) (1, 0)
  free_high : ∀ j, IsVerticalEnd (γ (Sum.inr j)) (ν (Sum.inr j)) true true (1 / 2, rowY Y j) (1, 0)
  attached_low : ∃ x : Fin (ends X).length → ℝ, StrictMono x ∧ ∀ j, x j ∈ Ioo (0 : ℝ) 1 ∧
    IsLegAt (γ (Sum.inl j)) (ν (Sum.inl j)) κ true false (x j)
  attached_high : ∃ x : Fin (ends Y).length → ℝ, StrictMono x ∧ ∀ j, x j ∈ Ioo (0 : ℝ) 1 ∧
    IsLegAt (γ (Sum.inr j)) (ν (Sum.inr j)) κ false true (x j)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {γ ν : Leg X Y → ℝ → ℝ × ℝ × ℝ} {κ : ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The colouring of the graph of one coupon with legs. -/
def colouring (φ : tensorList (endObjs X) ⟶ tensorList (endObjs Y)) :
    (couponGraph X Y).Colouring C where
  ribbon r := legCol ((legEquivFin X Y).symm r)
  coupon c := eqToHom (couponGraph_baseColour X Y c false) ≫ φ ≫
    eqToHom (couponGraph_baseColour X Y c true).symm

/-- The ribbon diagram of the cube that a picture is, its coupon being coloured by `φ`. -/
def IsPicture.diagram (h : IsPicture γ ν κ) (φ : tensorList (endObjs X) ⟶ tensorList (endObjs Y)) :
    Diagram (boundary X) (boundary Y) where
  graph := couponGraph X Y
  colouring := colouring φ
  strand r := γ ((legEquivFin X Y).symm r)
  framing r := ν ((legEquivFin X Y).symm r)
  plaque _ := κ
  boundary_covered := by
    intro top a ha
    cases top
    · obtain ⟨j, rfl⟩ := (mem_boundary_pts_iff X).1 ha
      refine ⟨(legEquivFin X Y (Sum.inl j), false), ⟨rfl, fun c top hm => ?_⟩, ?_⟩
      · exact free_notMem_legList (Sum.inl j) top ((mem_couponGraph_legs X Y).1 hm)
      · show γ ((legEquivFin X Y).symm (legEquivFin X Y (Sum.inl j))) (level false) = _
        rw [Equiv.symm_apply_apply]
        exact (h.free_low j).1
    · obtain ⟨j, rfl⟩ := (mem_boundary_pts_iff Y).1 ha
      refine ⟨(legEquivFin X Y (Sum.inr j), true), ⟨rfl, fun c top hm => ?_⟩, ?_⟩
      · exact free_notMem_legList (Sum.inr j) top ((mem_couponGraph_legs X Y).1 hm)
      · show γ ((legEquivFin X Y).symm (legEquivFin X Y (Sum.inr j))) (level true) = _
        rw [Equiv.symm_apply_apply]
        exact (h.free_high j).1
  plaque_upward _ := h.upward
  strand_contDiff _ := h.contDiff_curve _
  framing_contDiff _ := h.contDiff_frame _
  plaque_contDiff _ := h.contDiff_square
  framing_independent _ := h.independent _
  plaque_immersion _ := h.immersion
  annular_periodic _ hr := absurd hr Bool.false_ne_true
  strand_injective r r' s s' hs hs' e := by
    obtain ⟨h1, h2⟩ := h.injective _ _ s hs s' hs' e
    exact ⟨(legEquivFin X Y).symm.injective h1, Or.inl h2⟩
  plaque_injective c c' q q' hq hq' e :=
    ⟨Subsingleton.elim (α := Fin 1) c c', h.injOn hq hq' e⟩
  strand_plaque r c s q hs hq e := by
    obtain ⟨h1, h2⟩ := h.curve_square _ s hs q hq e
    refine ⟨((legEquivFin X Y).symm r).isLeft, !((legEquivFin X Y).symm r).isLeft, ?_, h1, h2⟩
    rw [← (legEquivFin X Y).apply_symm_apply r]
    refine (mem_couponGraph_legs X Y).2 ?_
    rw [mem_legList_iff, Equiv.symm_apply_apply]
    rcases (legEquivFin X Y).symm r with j | j
    · exact Or.inl ⟨rfl, j, rfl⟩
    · exact Or.inr ⟨rfl, j, rfl⟩
  legs_attached c top := by
    cases top
    · obtain ⟨x, hx, hleg⟩ := h.attached_low
      refine ⟨List.ofFn x, ?_, ?_, ?_⟩
      · rw [List.sortedLT_iff_pairwise, List.pairwise_ofFn]
        exact fun i j hij => hx hij
      · intro y hy
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
        exact (hleg j).1
      · show List.Forall₂ _ ((legList X Y false).map fun z => (legEquivFin X Y z.1, z.2)) _
        refine List.forall₂_map_left_iff.2 (forall₂_ofFn fun j => ?_)
        show IsLegAt (γ ((legEquivFin X Y).symm (legEquivFin X Y (Sum.inl j))))
          (ν ((legEquivFin X Y).symm (legEquivFin X Y (Sum.inl j)))) κ true false (x j)
        rw [Equiv.symm_apply_apply]
        exact (hleg j).2
    · obtain ⟨x, hx, hleg⟩ := h.attached_high
      refine ⟨List.ofFn x, ?_, ?_, ?_⟩
      · rw [List.sortedLT_iff_pairwise, List.pairwise_ofFn]
        exact fun i j hij => hx hij
      · intro y hy
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
        exact (hleg j).1
      · show List.Forall₂ _ ((legList X Y true).map fun z => (legEquivFin X Y z.1, z.2)) _
        refine List.forall₂_map_left_iff.2 (forall₂_ofFn fun j => ?_)
        show IsLegAt (γ ((legEquivFin X Y).symm (legEquivFin X Y (Sum.inr j))))
          (ν ((legEquivFin X Y).symm (legEquivFin X Y (Sum.inr j)))) κ false true (x j)
        rw [Equiv.symm_apply_apply]
        exact (hleg j).2
  strand_mem_openCube r s hs hfree := by
    obtain ⟨p, rfl⟩ := (legEquivFin X Y).surjective r
    simp only [Equiv.symm_apply_apply]
    exact h.curve_mem p s hs (hfree _ ⟨rfl, fun c top hm =>
      free_notMem_legList p top ((mem_couponGraph_legs X Y).1 hm)⟩)
  plaque_mem_openCube _ := h.square_mem
  free_end b hb := by
    obtain ⟨r, e⟩ := b
    obtain ⟨p, rfl⟩ := (legEquivFin X Y).surjective r
    have hm : ∀ top, (p, e) ∉ legList X Y top := fun top hm =>
      hb.2 (0 : Fin 1) top ((mem_couponGraph_legs X Y).2 hm)
    simp only [Equiv.symm_apply_apply]
    rcases p with j | j
    · cases e
      · refine ⟨false, _, (mem_boundary_pts_iff X).2 ⟨j, rfl⟩, ?_, ?_, h.free_low j⟩
        · show legCol ((legEquivFin X Y).symm (legEquivFin X Y (Sum.inl j))) = _
          rw [Equiv.symm_apply_apply]
          rfl
        · show (rowEnd X j).2 =
            ((false == legDir ((legEquivFin X Y).symm (legEquivFin X Y (Sum.inl j)))) == false)
          rw [Equiv.symm_apply_apply]
          show (rowEnd X j).2 = ((false == (rowEnd X j).2) == false)
          cases (rowEnd X j).2 <;> rfl
      · exact absurd (mem_legList_iff.2 (Or.inl ⟨rfl, j, rfl⟩)) (hm false)
    · cases e
      · exact absurd (mem_legList_iff.2 (Or.inr ⟨rfl, j, rfl⟩)) (hm true)
      · refine ⟨true, _, (mem_boundary_pts_iff Y).2 ⟨j, rfl⟩, ?_, ?_, h.free_high j⟩
        · show legCol ((legEquivFin X Y).symm (legEquivFin X Y (Sum.inr j))) = _
          rw [Equiv.symm_apply_apply]
          rfl
        · show (rowEnd Y j).2 =
            ((true == legDir ((legEquivFin X Y).symm (legEquivFin X Y (Sum.inr j)))) == true)
          rw [Equiv.symm_apply_apply]
          show (rowEnd Y j).2 = ((true == (rowEnd Y j).2) == true)
          cases (rowEnd Y j).2 <;> rfl

/-- The ribbons in the figure of a picture, leg by leg. -/
theorem IsPicture.mem_figure_fst_iff (h : IsPicture γ ν κ)
    (φ : tensorList (endObjs X) ⟶ tensorList (endObjs Y))
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (h.diagram φ).figure.1 ↔ ∃ p : Leg X Y, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ),
      ∃ b > (0 : ℝ), ∃ c : ℝ, z = (γ p s, (a * outward (legDir p)) • deriv (γ p) s,
        b • ν p s + c • deriv (γ p) s, legCol p) := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨(legEquivFin X Y).symm r, hr⟩
  · rintro ⟨p, hp⟩
    obtain ⟨r, rfl⟩ := (legEquivFin X Y).symm.surjective p
    exact ⟨r, hp⟩

/-- The coupon in the figure of a picture. -/
theorem IsPicture.figure_snd (h : IsPicture γ ν κ)
    (φ : tensorList (endObjs X) ⟶ tensorList (endObjs Y)) :
    (h.diagram φ).figure.2 = {(unitSquare.domRestrict κ, Arrow.mk φ)} := by
  have : Nonempty (Fin 1) := ⟨0⟩
  refine (congrArg range ?_).trans (range_const (ι := Fin 1))
  funext c
  exact Prod.ext rfl (Assembly.arrow_mk_eqToHom _ _ _)

/-- **Pictures joined by a smooth family** are deformable into each other. -/
theorem IsPicture.isDeformableTo {γ ν : Leg X Y → ℝ × ℝ → ℝ × ℝ × ℝ}
    {κ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hγ : ∀ p, ContDiffOn ℝ ∞ (γ p) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hν : ∀ p, ContDiffOn ℝ ∞ (ν p) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hκ : ContDiffOn ℝ ∞ κ (Icc (0 : ℝ) 1 ×ˢ univ))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, IsPicture (fun p s => γ p (t, s)) (fun p s => ν p (t, s))
      fun q => κ (t, q))
    (φ : tensorList (endObjs X) ⟶ tensorList (endObjs Y)) :
    ((h 0 (left_mem_Icc.2 zero_le_one)).diagram φ).IsDeformableTo
      ((h 1 (right_mem_Icc.2 zero_le_one)).diagram φ) :=
  Relation.EqvGen.rel _ _ (Or.inr ⟨fun r => γ ((legEquivFin X Y).symm r),
    fun r => ν ((legEquivFin X Y).symm r), fun _ => κ, fun _ => hγ _, fun _ => hν _, fun _ => hκ,
    fun t ht => ⟨(h t ht).diagram φ, rfl⟩, rfl, rfl⟩)

end

end FurtherNotions.CouponCube

end
