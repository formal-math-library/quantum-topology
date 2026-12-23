/-
The rows at the coupons of a graph some of whose ribbons are missing.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.DiagramFamily
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.GraphFrame
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.LegsBothSides
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.PartDiagram

/-!
# Coupons with missing legs

The ribbons of a graph get colours of another category, but for some that are left out.  At the
coupons a unit stands for a missing leg, so that the others keep their places.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.colouredPoints`: the points of the ribbons with a colour.
* `FurtherTheorems.GeneralisedOrbifolds.partRow`: the row at a base of a coupon.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.mem_boundary_optRow`
* `FurtherTheorems.GeneralisedOrbifolds.exists_couponBall`: the column of a coupon shows a diagram that
  deforms to the drawing of a coupon.
-/

open CategoryTheory DGGPR.Spanning MonoidalCategory RibbonGraphB Set SkeinStructure.GraphBasis
open RibbonDiagramB (ends listRow places rowEnd rowY)
open scoped ContDiff

noncomputable section

universe v u v' u'

namespace FurtherTheorems.GeneralisedOrbifolds

/-- The row of a list of entries, with units for the missing ones. -/
def optRow {K : Type*} : List (Option (K × Bool)) → FreeMonoidalCategory (K × Bool)
  | [] => .unit
  | [a] => a.elim FreeMonoidalCategory.unit FreeMonoidalCategory.of
  | a :: b :: l =>
    (a.elim FreeMonoidalCategory.unit FreeMonoidalCategory.of).tensor (optRow (b :: l))

section

variable {K : Type*}

/-- The row of a list with missing entries has the entries of the list, at their places. -/
theorem zip_optRow : ∀ l : List (Option (K × Bool)),
    ((places (optRow l)).zip (ends (optRow l))).map (Prod.map id some) =
      ((places (listRow (List.replicate l.length ((), true)))).zip l).filter fun z => z.2.isSome
  | [] => rfl
  | [none] => rfl
  | [some _] => rfl
  | a :: b :: l => by
    have h := zip_optRow (b :: l)
    have h' (M : List (Block × K × Bool)) (N : List (Block × Option (K × Bool)))
        (h : M.map (Prod.map id some) = N.filter fun z => z.2.isSome) :
        (M.map (Prod.map Block.rHalf.comp id)).map (Prod.map id some) =
          (N.map (Prod.map Block.rHalf.comp id)).filter fun z => z.2.isSome := by
      rw [List.filter_map, show (fun z : Block × Option (K × Bool) => z.2.isSome) ∘
        Prod.map Block.rHalf.comp id = fun z => z.2.isSome from rfl, ← h, List.map_map,
        List.map_map]
      rfl
    have h₁ := (congrArg (List.map (Prod.map id some)) List.zip_map_left).trans
      ((h' _ _ h).trans (congrArg (List.filter fun z : Block × Option (K × Bool) => z.2.isSome)
        List.zip_map_left.symm))
    cases a
    · exact h₁
    · exact congrArg (_ :: ·) h₁

/-- The entries of the row of a list with missing entries. -/
theorem ends_optRow : ∀ l : List (Option (K × Bool)), ends (optRow l) = l.reduceOption
  | [] => rfl
  | [none] => rfl
  | [some _] => rfl
  | none :: b :: l => ends_optRow (b :: l)
  | some a :: b :: l => congrArg (a :: ·) (ends_optRow (b :: l))

/-- The places of a row follow each other. -/
theorem strictMono_legPlace {n : ℕ} : StrictMono (legPlace n) := fun _ _ h =>
  RibbonDiagramB.strictMono_rowY _ h

/-- The places depend only on the number of entries. -/
theorem legPlace_cast {n n' : ℕ} (h : n = n') (i : Fin n) :
    legPlace n i = legPlace n' (i.cast h) := by
  subst h
  rfl

/-- The entries of the row of a list with missing entries are at the places of the list. -/
theorem exists_index_optRow (l : List (Option (K × Bool))) :
    ∃ ι : Fin (ends (optRow l)).length → Fin l.length, StrictMono ι ∧
      (∀ j, l.get (ι j) = some (rowEnd (optRow l) j) ∧
        rowY (optRow l) j = legPlace l.length (ι j)) ∧ ∀ i, (l.get i).isSome → i ∈ range ι := by
  let P := places (listRow (List.replicate l.length ((), true)))
  let Z := ((places (optRow l)).zip (ends (optRow l))).map (Prod.map id some)
  have hP : P.length = l.length := by
    rw [RibbonDiagramB.length_places, RibbonDiagramB.ends_listRow, List.length_replicate]
  have e₁ : (ends (optRow l)).length = Z.length := by
    simp [Z, RibbonDiagramB.length_places]
  have e₂ : (P.zip l).length = l.length := by rw [List.length_zip, hP, min_self]
  have h : Z = (P.zip l).filter fun z => z.2.isSome := zip_optRow l
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.1
    (h ▸ List.filter_sublist : List.Sublist Z (P.zip l))
  have hf' (k : Fin (P.zip l).length) :
      (P.zip l).get k = (P.get (k.cast (e₂.trans hP.symm)), l.get (k.cast e₂)) := by
    simp
  have hZ (j : Fin (ends (optRow l)).length) : Z.get (j.cast e₁) =
      ((places (optRow l)).get (j.cast (RibbonDiagramB.length_places _).symm),
        some (rowEnd (optRow l) j)) := by
    simp [Z, rowEnd]
  have key (j : Fin (ends (optRow l)).length) := (hZ j).symm.trans ((hf _).trans (hf' _))
  refine ⟨fun j => (f (j.cast e₁)).cast e₂, fun i j hij => f.strictMono (show i.cast e₁ < j.cast e₁
    from hij), fun j => ⟨(congrArg Prod.snd (key j)).symm, ?_⟩, fun i hi => ?_⟩
  · exact congrArg (fun m : Block => (m.app (1 / 2, 1 / 2)).2) (congrArg Prod.fst (key j))
  · obtain ⟨k, hk⟩ := List.get_of_mem (h.symm ▸ List.mem_filter.2
      ⟨(P.zip l).get_mem (i.cast e₂.symm), by simpa using hi⟩ : (P.zip l).get (i.cast e₂.symm) ∈ Z)
    have h₁ : legPlace l.length ((f k).cast e₂) = legPlace l.length i :=
      congrArg (fun m : Block => (m.app (1 / 2, 1 / 2)).2) (congrArg Prod.fst
        ((hf' _).symm.trans ((hf k).symm.trans (hk.trans (hf' _)))))
    exact ⟨k.cast e₁.symm, strictMono_legPlace.injective h₁⟩

/-- The points of the row of a list with missing entries are at the places of all entries. -/
theorem mem_boundary_optRow {l : List (Option (K × Bool))} {a : (ℝ × ℝ) × (ℝ × ℝ) × K × Bool} :
    a ∈ (RibbonDiagramB.boundary (optRow l)).pts ↔
      ∃ i : Fin l.length, ∃ x ∈ l.get i, a = ((1 / 2, legPlace l.length i), (1, 0), x.1, x.2) := by
  obtain ⟨ι, -, h, h'⟩ := exists_index_optRow l
  rw [RibbonDiagramB.mem_boundary_pts_iff]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨ι j, _, (h j).1, by rw [(h j).2]⟩
  · rintro ⟨i, x, hx, rfl⟩
    obtain ⟨j, rfl⟩ := h' i (Option.isSome_iff_exists.2 ⟨x, hx⟩)
    obtain rfl : rowEnd (optRow l) j = x := Option.some_injective _ ((h j).1.symm.trans hx)
    exact ⟨j, by rw [(h j).2]⟩

end

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} (D : Diagram A B)
  {C' : Type u'}

/-- The points of the ribbons with a colour in `col`. -/
def colouredPoints (col : Fin D.graph.ribbons → Option C') :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C') :=
  {z | ∃ r, (z.1, z.2.1, z.2.2.1, r) ∈ ribbonPoints D ∧ z.2.2.2 ∈ col r}

/-- The row at a base of a coupon, with units for the legs without colour. -/
def partRow (col : Fin D.graph.ribbons → Option C') (c : Fin D.graph.coupons) (top : Bool) :
    FreeMonoidalCategory (C' × Bool) :=
  optRow ((D.graph.legs c top).map fun b => (col b.1).map fun X => (X, D.graph.upward b !top))

variable {D} in
/-- The points of the row of a coupon are at the places of the legs with a colour. -/
theorem exists_index_partRow (col : Fin D.graph.ribbons → Option C') (c : Fin D.graph.coupons)
    (top : Bool) : ∃ ι : Fin (ends (partRow D col c top)).length → Fin (D.graph.legs c top).length,
      StrictMono ι ∧ (∀ j, col ((D.graph.legs c top).get (ι j)).1 =
        some (rowEnd (partRow D col c top) j).1 ∧
        D.graph.upward ((D.graph.legs c top).get (ι j)) (!top) =
          (rowEnd (partRow D col c top) j).2 ∧
        rowY (partRow D col c top) j = legPlace (D.graph.legs c top).length (ι j)) ∧
      ∀ i, (col ((D.graph.legs c top).get i).1).isSome → i ∈ range ι := by
  obtain ⟨ι, hι, h, h'⟩ := exists_index_optRow
    ((D.graph.legs c top).map fun b => (col b.1).map fun X => (X, D.graph.upward b !top))
  have hn := List.length_map (as := D.graph.legs c top) fun b =>
    (col b.1).map fun X => (X, D.graph.upward b !top)
  refine ⟨fun j => (ι j).cast hn, hι, fun j => ?_, fun i hi => ?_⟩
  · obtain ⟨h₁, h₂⟩ := h j
    have h₃ : (col ((D.graph.legs c top).get ((ι j).cast hn)).1).map
        (fun X => (X, D.graph.upward ((D.graph.legs c top).get ((ι j).cast hn)) !top)) =
          some (rowEnd (partRow D col c top) j) := (List.getElem_map _).symm.trans h₁
    obtain ⟨X, hX, h₄⟩ := Option.map_eq_some_iff.1 h₃
    exact ⟨hX.trans (congrArg (fun a => some a.1) h₄), congrArg Prod.snd h₄,
      h₂.trans (legPlace_cast hn _)⟩
  · obtain ⟨j, hj⟩ := h' (i.cast hn.symm) (by simpa using hi)
    exact ⟨j, congrArg (Fin.cast hn) hj⟩

variable [Category.{v'} C'] [MonoidalCategory C'] [RightRigidCategory C'] {D}
  {O : Set (ℝ × ℝ × ℝ)}

/-- **The column of a coupon shows a diagram of a coupon.**  For colours of the ribbons and a
morphism `e` between the rows of the coupon there is a morphism `f` for the coupon of the graph, so
that its column shows a diagram deformable to the drawing of `e`. -/
theorem exists_couponBall (K : CouponColumns D O) (col : Fin D.graph.ribbons → Option C')
    (c : Fin D.graph.coupons)
    (e : RibbonDiagramB.obj (partRow D col c false) ⟶ RibbonDiagramB.obj (partRow D col c true)) :
    ∃ (f : partColour D col c false ⟶ partColour D col c true)
      (D' G' : Diagram (RibbonDiagramB.boundary (partRow D col c false))
        (RibbonDiagramB.boundary (partRow D col c true))),
      D'.IsDeformableTo G' ∧ G'.figure = (RibbonDiagramB.coupon _ _ e).figure ∧
      (diagramColumnFigure D').map (K.region c) =
        ({z ∈ colouredPoints D col | z.1 ∈ K.region c '' columnSlab},
          {(unitSquare.domRestrict (D.plaque c), Arrow.mk f)}) := by
  let X := partRow D col c false
  let Y := partRow D col c true
  have hι (top : Bool) :
      ∃ ι : Fin (ends (faceRow X Y top)).length → Fin (D.graph.legs c top).length,
        StrictMono ι ∧ (∀ j,
          col ((D.graph.legs c top).get (ι j)).1 = some (rowEnd (faceRow X Y top) j).1 ∧
          D.graph.upward ((D.graph.legs c top).get (ι j)) (!top) =
            (rowEnd (faceRow X Y top) j).2 ∧
          rowY (faceRow X Y top) j = legPlace (D.graph.legs c top).length (ι j)) ∧
        ∀ i, (col ((D.graph.legs c top).get i).1).isSome → i ∈ range ι := by
    cases top
    exacts [exists_index_partRow col c false, exists_index_partRow col c true]
  choose ι hι hrow hι' using hι
  obtain ⟨F, G, hdef, hfig, hF⟩ := exists_couponLegs X Y e
    (a := fun top j => K.legFst c top (ι top j)) (b := fun top j => K.legSnd c top (ι top j))
    (σ := fun top j => K.legSlope c top (ι top j)) (fun top j => K.leg_smooth c top _)
    (fun top j => K.leg_attached c top _) (fun top j z hz => K.leg_mem c top _ z hz.1)
    (fun top z hz => (K.leg_order c top z hz.1).comp (hι top)) K.δ_pos (fun top j z hz => by
      obtain ⟨h₁, h₂, h₃⟩ := K.leg_straight c top (ι top j) z hz.1
      exact ⟨h₁, h₂.trans (hrow top j).2.2.symm, h₃⟩)
  have hcol (top : Bool) : partColour D col c top =
      tensorList (RibbonDiagramB.endObjs (partRow D col c top)) := by
    rw [RibbonDiagramB.endObjs_eq_map, partRow, ends_optRow, List.reduceOption, List.filterMap_map,
      List.map_filterMap, partColour]
    refine congrArg tensorList (congrArg (List.filterMap · _) (funext fun b => ?_))
    cases h : col b.1 with
    | none => simp [h]
    | some X =>
      simp only [h, Option.map_some, Function.comp_apply, id_eq, legColour]
      cases D.graph.upward b !top <;> rfl
  refine ⟨eqToHom (hcol false) ≫ ((RibbonDiagramB.rowIso X).hom ≫ e ≫
    (RibbonDiagramB.rowIso Y).inv) ≫ eqToHom (hcol true).symm, F, G, hdef, hfig, Prod.ext ?_ ?_⟩
  · have hW : (diagramColumnFigure F).1 = {w | ∃ top j, ∃ z ∈ legHeights top ∩ Ioo (-1) 2,
        ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ,
          w = ((K.legFst c top (ι top j) z, K.legSnd c top (ι top j) z, z),
            (x * outward (rowEnd (faceRow X Y top) j).2) • ((deriv (K.legFst c top (ι top j)) z,
              deriv (K.legSnd c top (ι top j)) z, 1) : ℝ × ℝ × ℝ),
            y • ((1, K.legSlope c top (ι top j) z, 0) : ℝ × ℝ × ℝ) +
              k • ((deriv (K.legFst c top (ι top j)) z,
                deriv (K.legSnd c top (ι top j)) z, 1) : ℝ × ℝ × ℝ),
            (rowEnd (faceRow X Y top) j).1)} := by
      have hd (a : ℝ) (p : ℝ × ℝ × ℝ) :
          fderiv ℝ (shift a) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
        have e : shift a = fun q => q + (0, 0, a) := funext fun q => by simp [shift, Prod.ext_iff]
        rw [e, fderiv_add_const, fderiv_fun_id]
      have hst (top : Bool) (j) {z : ℝ} (hz : z ∈ endHeights K.δ top) :
          K.legFst c top (ι top j) z = 1 / 2 ∧
            K.legSnd c top (ι top j) z = rowY (faceRow X Y top) j ∧
            K.legSlope c top (ι top j) z = 0 ∧ deriv (K.legFst c top (ι top j)) z = 0 ∧
            deriv (K.legSnd c top (ι top j)) z = 0 := by
        have hU : UniqueDiffOn ℝ (endHeights K.δ top) := by
          cases top <;> exact uniqueDiffOn_Icc (by linarith [K.δ_pos, K.δ_lt])
        have key {f : ℝ → ℝ} {a : ℝ} (hf : ContDiff ℝ ∞ f)
            (h : ∀ w ∈ endHeights K.δ top, f w = a) : deriv f z = 0 :=
          (hU z hz).eq_deriv _ ((hf.differentiable (by simp)) z).hasDerivAt.hasDerivWithinAt
            ((hasDerivWithinAt_const z _ a).congr h (h z hz))
        obtain ⟨h₁, h₂, h₃⟩ := K.leg_straight c top (ι top j) z hz
        exact ⟨h₁, h₂.trans (hrow top j).2.2.symm, h₃,
          key (K.leg_smooth c top _).1 fun w hw => (K.leg_straight c top _ w hw).1,
          key (K.leg_smooth c top _).2.1 fun w hw => (K.leg_straight c top _ w hw).2.1⟩
      ext w
      constructor
      · rintro ⟨(hw | hw) | hw, hs⟩
        · obtain ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, k, rfl⟩, rfl⟩ := hw
          obtain ⟨j, rfl⟩ := (RibbonDiagramB.mem_boundary_pts_iff _).1 ha
          have ht₁ : -1 < t + -1 := hs.2.1
          obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := hst false j (z := t + -1)
            ⟨ht₁.le, by linarith [ht.2, K.δ_pos]⟩
          refine ⟨false, j, t + -1, ⟨⟨ht₁.le, by linarith [ht.2]⟩, ht₁, by linarith [ht.2]⟩, x, hx,
            y, hy, k, ?_⟩
          rw [e₁, e₂, e₃, e₄, e₅]
          simp [shift, hd, faceRow]
        · rw [hF] at hw
          obtain ⟨top, j, z, hz, h⟩ := hw
          exact ⟨top, j, z, ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩, h⟩
        · obtain ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, k, rfl⟩, rfl⟩ := hw
          obtain ⟨j, rfl⟩ := (RibbonDiagramB.mem_boundary_pts_iff _).1 ha
          have ht₁ : t + 1 < 2 := hs.2.2
          obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := hst true j (z := t + 1)
            ⟨by linarith [ht.1, K.δ_pos], ht₁.le⟩
          refine ⟨true, j, t + 1, ⟨⟨by linarith [ht.1], ht₁.le⟩, by linarith [ht.1], ht₁⟩, x, hx,
            y, hy, k, ?_⟩
          rw [e₁, e₂, e₃, e₄, e₅]
          simp [shift, hd, faceRow]
      · rintro ⟨top, j, z, hz, x, hx, y, hy, k, rfl⟩
        have hm := K.leg_mem c top (ι top j) z hz.1
        refine ⟨?_, ⟨Ioo_subset_Icc_self hm.1, Ioo_subset_Icc_self hm.2⟩, hz.2⟩
        by_cases h : z ∈ Icc 0 1
        · exact .inl (.inr (hF ▸ ⟨top, j, z, ⟨hz.1, h⟩, x, hx, y, hy, k, rfl⟩))
        cases top
        · have hz₁ : z < 0 := lt_of_not_ge fun h' => h ⟨h', hz.1.2.trans (by norm_num)⟩
          obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := hst false j (z := z) ⟨hz.1.1, by linarith [K.δ_pos]⟩
          refine .inl (.inl ⟨_, ⟨_, (RibbonDiagramB.mem_boundary_pts_iff _).2 ⟨j, rfl⟩, z + 1,
            ⟨by linarith [hz.2.1], by linarith⟩, x, hx, y, hy, k, rfl⟩, ?_⟩)
          rw [e₁, e₂, e₃, e₄, e₅]
          simp [shift, hd, faceRow]
        · have hz₁ : 1 < z := lt_of_not_ge fun h' => h ⟨le_trans (by norm_num) hz.1.1, h'⟩
          obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := hst true j (z := z) ⟨by linarith [K.δ_pos], hz.1.2⟩
          refine .inr ⟨_, ⟨_, (RibbonDiagramB.mem_boundary_pts_iff _).2 ⟨j, rfl⟩, z - 1,
            ⟨by linarith, by linarith [hz.2.2]⟩, x, hx, y, hy, k, rfl⟩, ?_⟩
          rw [e₁, e₂, e₃, e₄, e₅]
          simp [shift, hd, faceRow]
    show _ '' (diagramColumnFigure F).1 = _
    rw [hW]
    ext w
    constructor
    · rintro ⟨_, ⟨top, j, z, hz, x, hx, y, hy, k, rfl⟩, rfl⟩
      have h := (K.leg_shape c).symm.subset ⟨_, ⟨top, ι top j, z, hz, x, hx, y, hy, k, rfl⟩, rfl⟩
      refine ⟨⟨_, ?_, (hrow top j).1⟩, h.2⟩
      rw [← (hrow top j).2.1]
      exact h.1
    · rintro ⟨⟨r, hr, hw⟩, hw'⟩
      obtain ⟨_, ⟨top, i, z, hz, x, hx, y, hy, k, rfl⟩, h⟩ := (K.leg_shape c).subset ⟨hr, hw'⟩
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₂
      obtain ⟨h₃, rfl⟩ := Prod.ext_iff.1 h₃
      obtain ⟨j, rfl⟩ := hι' top i (Option.isSome_iff_exists.2 ⟨_, hw⟩)
      refine ⟨_, ⟨top, j, z, hz, x, hx, y, hy, k, rfl⟩, Prod.ext h₁ (Prod.ext ?_ (Prod.ext h₃
        (Option.some_injective _ ((hrow top j).1.symm.trans hw))))⟩
      rw [← (hrow top j).2.1]
      exact h₂
  · show _ '' (diagramColumnFigure F).2 = _
    rw [show (diagramColumnFigure F).2 = F.figure.2 from rfl, hF, image_singleton]
    refine congrArg _ (Prod.ext (funext fun q => K.plaque_eq c q q.2) ?_)
    exact (Assembly.arrow_mk_eqToHom _ _ _).symm

end FurtherTheorems.GeneralisedOrbifolds

end
