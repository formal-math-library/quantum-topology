/-
Some ribbons of a diagram with other colours.
-/
import Canon.Lemmas.RibbonGraph.ColouredPart
import Canon.Lemmas.RibbonGraph.MovingPoints

/-!
# Parts of diagrams

Some ribbons of a diagram in one category, with all coupons, are a diagram in any other category,
for colours of the ribbons and morphisms between the products of the colours of the legs that
remain.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_partDiagram`.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u v' u'

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} (D : Diagram A B)
  {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [RightRigidCategory C']

/-- The object at a base of the coupon `c` if only the ribbons with a colour in `col` are kept. -/
def partColour (col : Fin D.graph.ribbons → Option C') (c : Fin D.graph.coupons) (top : Bool) :
    C' :=
  tensorList ((D.graph.legs c top).filterMap fun b =>
    (col b.1).map fun X => D.graph.legColour (fun _ => X) (!top) b)

/-- Any ribbons of a diagram may be kept, with the legs that they leave on the coupons. -/
theorem exists_restriction (P : Finset (Fin D.graph.ribbons)) :
    ∃ K : D.Restriction, range K.ι = P := by
  let e := P.orderEmbOfFin rfl
  have he : range e = P := P.range_orderEmbOfFin rfl
  have hl (l : List (Fin D.graph.ribbons × Bool)) :
      ∃ l' : List (Fin P.card × Bool), l'.map (Prod.map e id) = l.filter fun b => b.1 ∈ P := by
    refine (range_list_map _).symm.subset fun b hb => ?_
    obtain ⟨i, hi⟩ := he.symm.subset (of_decide_eq_true (List.mem_filter.1 hb).2)
    exact ⟨(i, b.2), Prod.ext hi rfl⟩
  choose legs hlegs using fun c top => hl (D.graph.legs c top)
  refine ⟨⟨P.card, e, e.injective, legs, fun c top => hlegs c top ▸ List.filter_sublist, ?_⟩,
    he⟩
  intro c top b hb
  obtain ⟨b', hb', h⟩ := List.mem_map.1 ((hlegs c top).symm ▸ List.mem_filter.2
    ⟨hb, decide_eq_true (he.subset (mem_range_self b.1))⟩)
  exact e.injective.prodMap Function.injective_id h ▸ hb'

open Classical in
/-- The diagram `D'` consists of the ribbons `r ρ` of the diagram `D` and of all its coupons, up to
the colours. -/
structure IsPart {A' B' : Boundary C'} (D' : Diagram A' B')
    (r : Fin D'.graph.ribbons → Fin D.graph.ribbons)
    (q : Fin D'.graph.coupons ≃ Fin D.graph.coupons) : Prop where
  /-- Different ribbons are different ones. -/
  injective : Function.Injective r
  /-- The ribbons have their directions. -/
  dir : ∀ ρ, D'.graph.dir ρ = D.graph.dir (r ρ)
  /-- The ribbons have their places. -/
  strand : ∀ ρ, D'.strand ρ = D.strand (r ρ)
  /-- The ribbons have their framings. -/
  framing : ∀ ρ, D'.framing ρ = D.framing (r ρ)
  /-- The coupons have their places. -/
  plaque : ∀ c, D'.plaque c = D.plaque (q c)
  /-- The coupons have the legs that remain. -/
  legs : ∀ c top, (D'.graph.legs c top).map (Prod.map r id) =
    (D.graph.legs (q c) top).filter fun b => b.1 ∈ range r

variable {D}

open Classical in
/-- The legs that remain in a restriction. -/
theorem map_legs_eq_filter (K : D.Restriction) (c : Fin D.graph.coupons) (top : Bool) :
    (K.legs c top).map (Prod.map K.ι id) =
      (D.graph.legs c top).filter fun b => b.1 ∈ range K.ι := by
  have h := (K.legs_sublist c top).filter fun b => b.1 ∈ range K.ι
  rw [List.filter_eq_self.2 fun b hb => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hb
    simp] at h
  refine h.eq_of_length_le (((D.graph.legs_nodup c top).filter _).subperm fun b hb => ?_).length_le
  obtain ⟨hb, hb'⟩ := List.mem_filter.1 hb
  obtain ⟨i, hi⟩ := of_decide_eq_true hb'
  exact List.mem_map.2 ⟨(i, b.2), K.mem_legs (hi ▸ hb), Prod.ext hi rfl⟩

/-- The object at a base of a coupon is that of the legs that remain. -/
theorem baseColour_eq_partColour (K : D.Restriction) {col : Fin D.graph.ribbons → Option C'}
    {X : Fin K.num → C'} (hX : ∀ i, col (K.ι i) = some (X i))
    (hK : range K.ι = {ρ | (col ρ).isSome}) (c : Fin D.graph.coupons) (top : Bool) :
    K.graph.baseColour X c top = partColour D col c top := by
  have h : ((D.graph.legs c top).filterMap fun b =>
      (col b.1).map fun X => D.graph.legColour (fun _ => X) (!top) b) =
        ((K.legs c top).map (Prod.map K.ι id)).filterMap fun b =>
          (col b.1).map fun X => D.graph.legColour (fun _ => X) (!top) b := by
    rw [map_legs_eq_filter, List.filterMap_filter]
    congr 1
    funext b
    have hb : b.1 ∈ range K.ι ↔ (col b.1).isSome := by rw [hK]; rfl
    cases h : col b.1 <;> simp [hb, h]
  refine congrArg tensorList (Eq.symm ?_)
  rw [h, List.filterMap_map, ← List.filterMap_eq_map]
  congr 1
  funext b
  simp only [Function.comp_apply, Prod.map_fst, hX, Option.map_some]
  rfl

/-- **Some ribbons of a diagram, with other colours, are a diagram.** -/
theorem exists_partDiagram (col : Fin D.graph.ribbons → Option C')
    (f : ∀ c, partColour D col c false ⟶ partColour D col c true) {A' B' : Boundary C'}
    (hpts : ∀ top, (if top then B' else A').pts = {a | ∃ a₀ ∈ (if top then B else A).pts, ∃ b,
      D.graph.IsFree b ∧ D.strand b.1 (level b.2) = (a₀.1.1, a₀.1.2, level top) ∧
        ∃ X ∈ col b.1, a = (a₀.1, a₀.2.1, X, a₀.2.2.2)}) :
    ∃ (D' : Diagram A' B') (r : _) (q : _), IsPart D D' r q ∧
      range r = {ρ | (col ρ).isSome} ∧ (∀ ρ, D'.colouring.ribbon ρ ∈ col (r ρ)) ∧
      ∀ c, Arrow.mk (D'.colouring.coupon c) = Arrow.mk (f (q c)) := by
  obtain ⟨K, hP⟩ := exists_restriction D (Finset.univ.filter fun ρ => (col ρ).isSome)
  have hP' : range K.ι = {ρ | (col ρ).isSome} := hP.trans (by simp)
  choose X hX using fun i => Option.isSome_iff_exists.1 (hP'.subset (mem_range_self i))
  have hbase := baseColour_eq_partColour K hX hP'
  have hface (top : Bool) : (if top then B' else A') = K.colouredFace X top := by
    refine Boundary.eq_of_pts_eq ((hpts top).trans (ext fun a => exists_congr fun a₀ =>
      and_congr_right fun ha₀ => ⟨?_, ?_⟩))
    · rintro ⟨⟨ρ, e⟩, -, hs, Y, hY, rfl⟩
      obtain ⟨i, rfl⟩ := hP'.symm.subset (show (col ρ).isSome by simp [Option.mem_def.1 hY])
      exact ⟨i, e, hs, by rw [Option.some_injective _ ((hX i).symm.trans hY)]⟩
    · rintro ⟨i, e, hs, rfl⟩
      obtain ⟨⟨ρ, e'⟩, hb, hρ⟩ := D.boundary_covered top a₀ ha₀
      obtain ⟨rfl, -⟩ := D.strand_injective ρ (K.ι i) _ _ (level_mem_Icc e') (level_mem_Icc e)
        (hρ.trans hs.symm)
      exact ⟨_, hb, hρ, X i, hX i, rfl⟩
  obtain rfl : A' = _ := hface false
  obtain rfl : B' = _ := hface true
  have harrow : ∀ {X Y X' Y' : C'} (h : X = X') (h' : Y = Y') (g : X' ⟶ Y'),
      Arrow.mk (eqToHom h ≫ g ≫ eqToHom h'.symm) = Arrow.mk g := by
    rintro X Y _ _ rfl rfl g
    simp
  exact ⟨K.colouredDiagram X fun c => eqToHom (hbase c false) ≫ f c ≫ eqToHom (hbase c true).symm,
    K.ι, Equiv.refl _, ⟨K.ι_injective, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      map_legs_eq_filter K⟩, hP', hX, fun c => harrow (hbase c false) (hbase c true) (f c)⟩

end FurtherTheorems.GeneralisedOrbifolds

end
