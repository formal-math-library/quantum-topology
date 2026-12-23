/-
The value of a diagram made of one coupon in the plane of the centres with straight ribbons on
both of its bases.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.LegBlend

/-!
# Coupons with straight legs

A diagram between centred boundaries made of one coupon in the plane of the centres, whose sides
are horizontal and vertical, and of vertical ribbons from its bases to the points of the two
faces, all framed towards the viewer, has as value the colour of its coupon, whatever the
profiles of the coupon and of the ribbons are: it is deformable into the stack of a slide, a
drawn coupon and a slide.

## Main results

* `LatticeConjectures.Skein.arrow_presentedVal_of_straightCoupon`: the value is the colour of the
  coupon, as an arrow.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

open RibbonGraphB
open RibbonGraphB.Diagram

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

section Shape

variable {A B : Boundary V} (D : Diagram A B)

/-- The free end of a ribbon between a face and a base of an upright coupon lies on that face. -/
theorem exists_point_of_straight {r : Fin D.graph.ribbons} {σ : Bool} {c : Fin D.graph.coupons}
    {h : ℝ → ℝ} {ρ η : ℝ → ℝ} {y : ℝ} (hh : StrictMonoOn h (Icc 0 1))
    (hstrand : ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = (1 / 2, y, h s))
    (hplaque : ∀ q ∈ unitSquare, D.plaque c q = (1 / 2, ρ q.1, η q.2))
    (hbase : η (level σ) = h (level (!σ))) (hfree : D.graph.IsFree (r, σ)) :
    ∃ a ∈ (if σ then B else A).pts, D.colouring.ribbon r = a.2.2.1 ∧ a.2.2.2 = D.graph.dir r ∧
      D.strand r (level σ) = (a.1.1, a.1.2, level σ) := by
  obtain ⟨top, a, ha, hcol, hdir, hend⟩ := D.free_end (r, σ) hfree
  have hz : h (level σ) = level top := by
    have := hend.1
    rw [hstrand _ (level_mem_Icc σ)] at this
    exact congrArg (fun z => z.2.2) this
  have hq : ((0 : ℝ), level σ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, level_mem_Icc σ⟩
  have hin := D.plaque_mem_openCube c _ hq
  rw [hplaque _ hq] at hin
  have hlt : h 0 < h 1 := hh (by norm_num) (by norm_num) zero_lt_one
  obtain rfl : top = σ := by
    cases top <;> cases σ <;> simp only [level, Bool.not_true, Bool.not_false, if_true, if_false,
      Bool.false_eq_true] at hz hbase hin ⊢
    · linarith [hin.2.1]
    · linarith [hin.2.2]
  refine ⟨a, ha, hcol, ?_, hend.1⟩
  rw [hdir]
  cases top <;> simp [RibbonGraphB.upward]

/-- A ribbon between a face and a base of an upright coupon has no other end on the coupon. -/
theorem end_notMem_legs_of_straight {r : Fin D.graph.ribbons} {σ : Bool} {c : Fin D.graph.coupons}
    {h : ℝ → ℝ} {ρ η : ℝ → ℝ} {y : ℝ} (hh : StrictMonoOn h (Icc 0 1))
    (hstrand : ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = (1 / 2, y, h s))
    (hplaque : ∀ q ∈ unitSquare, D.plaque c q = (1 / 2, ρ q.1, η q.2))
    (hbase : η (level σ) = h (level (!σ))) (top : Bool) : (r, σ) ∉ D.graph.legs c top := by
  intro hmem
  obtain ⟨xs, -, hIoo, hF⟩ := D.legs_attached c top
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hmem
  have hlen := hF.length_eq
  have hx := (List.forall₂_iff_get.1 hF).2 i hi (hlen ▸ hi)
  simp only [List.get_eq_getElem, he] at hx
  obtain ⟨hpt, -, -⟩ := hx
  have hm := hIoo _ (List.getElem_mem (hlen ▸ hi))
  rw [hstrand _ (level_mem_Icc σ),
    hplaque _ ⟨⟨hm.1.le, hm.2.le⟩, level_mem_Icc top⟩] at hpt
  have h1 : h (level σ) = η (level top) := congrArg (fun z => z.2.2) hpt
  have hlt : h 0 < h 1 := hh (by norm_num) (by norm_num) zero_lt_one
  have hη : η 0 < η 1 :=
    strictMonoOn_of_plaque_upright D hplaque (by norm_num) (by norm_num) zero_lt_one
  cases top <;> cases σ <;> simp only [level, Bool.not_true, Bool.not_false, if_true, if_false,
    Bool.false_eq_true] at h1 hbase <;> linarith

/-- A leg of an upright coupon with straight ribbons sits on its base. -/
theorem exists_leg_place {c : Fin D.graph.coupons} {y : Fin D.graph.ribbons → ℝ}
    {h : Fin D.graph.ribbons → ℝ → ℝ} {ρ η : ℝ → ℝ}
    (hstrand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = (1 / 2, y r, h r s))
    (hplaque : ∀ q ∈ unitSquare, D.plaque c q = (1 / 2, ρ q.1, η q.2)) (top : Bool) :
    ∃ xs : List ℝ, xs.SortedLT ∧ List.Forall₂
      (fun b x => x ∈ Ioo (0 : ℝ) 1 ∧ h b.1 (level b.2) = η (level top) ∧ y b.1 = ρ x)
      (D.graph.legs c top) xs := by
  obtain ⟨xs, hsort, hIoo, hF⟩ := D.legs_attached c top
  refine ⟨xs, hsort, List.forall₂_iff_get.2 ⟨hF.length_eq, fun i hi hi' => ?_⟩⟩
  have hm := hIoo _ (List.getElem_mem hi')
  have hpt := ((List.forall₂_iff_get.1 hF).2 i hi hi').1
  simp only [List.get_eq_getElem] at hpt ⊢
  rw [hstrand _ _ (level_mem_Icc _), hplaque _ ⟨⟨hm.1.le, hm.2.le⟩, level_mem_Icc top⟩] at hpt
  exact ⟨hm, congrArg (fun z => z.2.2) hpt, congrArg (fun z => z.2.1) hpt⟩

/-- The legs of a base of an upright coupon with straight ribbons are ordered as their places. -/
theorem pairwise_legs_place_lt {c : Fin D.graph.coupons} {y : Fin D.graph.ribbons → ℝ}
    {h : Fin D.graph.ribbons → ℝ → ℝ} {ρ η : ℝ → ℝ}
    (hstrand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = (1 / 2, y r, h r s))
    (hρ : StrictMonoOn ρ (Icc 0 1))
    (hplaque : ∀ q ∈ unitSquare, D.plaque c q = (1 / 2, ρ q.1, η q.2)) (top : Bool) :
    (D.graph.legs c top).Pairwise (fun b b' => y b.1 < y b'.1) := by
  obtain ⟨xs, hsort, hF⟩ := exists_leg_place D hstrand hplaque top
  refine List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_
  have hlen := hF.length_eq
  have hx := (List.forall₂_iff_get.1 hF).2
  obtain ⟨mi, -, ei⟩ := hx i hi (hlen ▸ hi)
  obtain ⟨mj, -, ej⟩ := hx j hj (hlen ▸ hj)
  simp only [List.get_eq_getElem] at ei ej mi mj
  rw [ei, ej]
  exact hρ (Ioo_subset_Icc_self mi) (Ioo_subset_Icc_self mj)
    ((List.sortedLT_iff_pairwise.1 hsort).rel_get_of_lt
      (a := ⟨i, hlen ▸ hi⟩) (b := ⟨j, hlen ▸ hj⟩) hij)

/-- Each ribbon of a coupon with straight legs has a side: it runs from the base of this side,
where it has a place, to a free end. -/
theorem exists_side_of_straight {c : Fin D.graph.coupons} (hc : ∀ c', c' = c)
    (hleg : ∀ r, (r, false) ∈ D.graph.legs c true ∨ (r, true) ∈ D.graph.legs c false)
    {y : Fin D.graph.ribbons → ℝ} {h : Fin D.graph.ribbons → ℝ → ℝ} {ρ η : ℝ → ℝ}
    (hh : ∀ r, StrictMonoOn (h r) (Icc 0 1))
    (hstrand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = (1 / 2, y r, h r s))
    (hplaque : ∀ q ∈ unitSquare, D.plaque c q = (1 / 2, ρ q.1, η q.2)) :
    ∃ σ : Fin D.graph.ribbons → Bool,
      (∀ r top, (r, !top) ∈ D.graph.legs c top ↔ σ r = top) ∧
      (∀ top b, b ∈ D.graph.legs c top → b = (b.1, !top)) ∧
      ∀ r, D.graph.IsFree (r, σ r) ∧ η (level (σ r)) = h r (level (!σ r)) ∧
        ∃ x ∈ Ioo (0 : ℝ) 1, ρ x = y r := by
  classical
  let σ : Fin D.graph.ribbons → Bool := fun r => decide ((r, false) ∈ D.graph.legs c true)
  have hσ : ∀ r, (r, !σ r) ∈ D.graph.legs c (σ r) := by
    intro r
    by_cases hr : (r, false) ∈ D.graph.legs c true
    · simp [σ, hr]
    · simpa [σ, hr] using (hleg r).resolve_left hr
  have hroot : ∀ r, η (level (σ r)) = h r (level (!σ r)) ∧ ∃ x ∈ Ioo (0 : ℝ) 1, ρ x = y r := by
    intro r
    obtain ⟨xs, -, hF⟩ := exists_leg_place D hstrand hplaque (σ r)
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 (hσ r)
    obtain ⟨hm, e1, e2⟩ := (List.forall₂_iff_get.1 hF).2 i hi (hF.length_eq ▸ hi)
    simp only [List.get_eq_getElem, he] at e1 e2 hm
    exact ⟨e1.symm, _, hm, e2.symm⟩
  have hout : ∀ r top, (r, σ r) ∉ D.graph.legs c top := fun r =>
    end_notMem_legs_of_straight D (hh r) (hstrand r) hplaque (hroot r).1
  have hend : ∀ top b, b ∈ D.graph.legs c top → b = (b.1, !top) ∧ σ b.1 = top := by
    rintro top ⟨r, e⟩ hb
    have he : e = !σ r := by
      by_contra hne
      obtain rfl : e = σ r := by revert hne; cases e <;> cases σ r <;> simp
      exact hout r top hb
    subst he
    have ht : σ r = top := by
      by_contra hne
      exact D.graph.legs_disjoint c (σ r) c top (by simpa using hne) (hσ r) hb
    exact ⟨by rw [ht], ht⟩
  refine ⟨σ, fun r top => ⟨fun hb => (hend top _ hb).2, fun ht => ht ▸ hσ r⟩,
    fun top b hb => (hend top b hb).1,
    fun r => ⟨⟨?_, fun c' top => hc c' ▸ hout r top⟩, hroot r⟩⟩
  by_contra hr
  exact D.graph.annular_not_leg r _ c _ (by simpa using hr) (hσ r)

/-- Each base of a coupon with straight legs carries the points of its face in their order. -/
theorem exists_points_of_straight {c : Fin D.graph.coupons} {σ : Fin D.graph.ribbons → Bool}
    (hiff : ∀ r top, (r, !top) ∈ D.graph.legs c top ↔ σ r = top)
    (hend : ∀ top b, b ∈ D.graph.legs c top → b = (b.1, !top))
    {y : Fin D.graph.ribbons → ℝ} {h : Fin D.graph.ribbons → ℝ → ℝ} {ρ η : ℝ → ℝ}
    (hh : ∀ r, StrictMonoOn (h r) (Icc 0 1))
    (hstrand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = (1 / 2, y r, h r s))
    (hρ : StrictMonoOn ρ (Icc 0 1))
    (hplaque : ∀ q ∈ unitSquare, D.plaque c q = (1 / 2, ρ q.1, η q.2))
    (hr : ∀ r, D.graph.IsFree (r, σ r) ∧ η (level (σ r)) = h r (level (!σ r))) :
    (∀ r, h r (level (σ r)) = level (σ r)) ∧
      ∃ p : Fin D.graph.ribbons → (ℝ × ℝ) × (ℝ × ℝ) × V × Bool,
        (∀ r, p r ∈ (if σ r then B else A).pts ∧ (p r).1 = (1 / 2, y r) ∧
          D.colouring.ribbon r = (p r).2.2.1 ∧ (p r).2.2.2 = D.graph.dir r) ∧
        ∀ top, (D.graph.legs c top).map (fun b => p b.1) =
          (if top then B else A).pointList := by
  choose p hp hcol hdir hpend using fun r =>
    exists_point_of_straight D (hh r) (hstrand r) hplaque (hr r).2 (hr r).1
  have hpos : ∀ r, (p r).1 = (1 / 2, y r) := by
    intro r
    have he := hpend r
    rw [hstrand r _ (level_mem_Icc _)] at he
    exact Prod.ext (congrArg (fun z => z.1) he).symm (congrArg (fun z => z.2.1) he).symm
  have hside : ∀ top b, b ∈ D.graph.legs c top → σ b.1 = top := fun top b hb =>
    (hiff _ _).1 (by rw [← hend top b hb]; exact hb)
  refine ⟨fun r => ?_, p, fun r => ⟨hp r, hpos r, hcol r, hdir r⟩,
    fun top => Boundary.eq_pointList _ ?_ fun a => ⟨?_, ?_⟩⟩
  · have he := hpend r
    rw [hstrand r _ (level_mem_Icc _)] at he
    exact congrArg (fun z => z.2.2) he
  · rw [List.pairwise_map]
    exact (pairwise_legs_place_lt D hstrand hρ hplaque top).imp fun {b b'} hlt =>
      Or.inl (by rw [hpos, hpos]; exact hlt)
  · intro ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    rw [← hside top b hb]
    exact hp b.1
  · intro ha
    obtain ⟨⟨r, e⟩, hb, he⟩ := D.boundary_covered top a ha
    obtain rfl : e = σ r := by
      by_contra hne
      have : e = !σ r := by revert hne; cases e <;> cases σ r <;> simp
      exact hb.2 c _ (this ▸ (hiff r _).2 rfl)
    change D.strand r (level (σ r)) = _ at he
    rw [hpend r] at he
    have ht : σ r = top := level_injective (congrArg (fun z => z.2.2) he)
    refine List.mem_map.2 ⟨(r, !top), (hiff r top).2 ht,
      Boundary.position_injective _ (p r) (ht ▸ hp r) a ha ?_⟩
    exact Prod.ext (congrArg (fun z => z.1) he) (congrArg (fun z => z.2.1) he)

/-- The colour carried by a base of a coupon with straight legs is the value of its face. -/
theorem baseColour_of_straight {c : Fin D.graph.coupons}
    (p : Fin D.graph.ribbons → (ℝ × ℝ) × (ℝ × ℝ) × V × Bool)
    (hp : ∀ r, D.colouring.ribbon r = (p r).2.2.1 ∧ (p r).2.2.2 = D.graph.dir r) (top : Bool)
    (hend : ∀ b ∈ D.graph.legs c top, b = (b.1, !top))
    (hlist : (D.graph.legs c top).map (fun b => p b.1) = (if top then B else A).pointList) :
    D.graph.baseColour D.colouring.ribbon c top = (if top then B else A).evalObj := by
  unfold RibbonGraphB.baseColour
  rw [Boundary.evalObj, ← hlist, List.map_map]
  refine congrArg tensorList (List.map_congr_left fun b hb => ?_)
  obtain ⟨h1, h2⟩ := hp b.1
  have hup : D.graph.upward b (!top) = D.graph.dir b.1 := by
    rw [hend b hb]
    cases top <;> simp [RibbonGraphB.upward]
  simp only [Function.comp_apply, Boundary.ptObj, RibbonGraphB.legColour, hup, h2]
  rcases Bool.eq_false_or_eq_true (D.graph.dir b.1) with e | e <;> simp only [e, ↓reduceIte,
    Bool.false_eq_true]
  · exact h1
  · exact congrArg (fun X : V => Xᘁ) h1

/-- The figure of a diagram whose ribbons run along paths between the faces and the heights of
the bases of a stack consists of the pieces of the paths and of the coupons. -/
theorem figure_eq_of_graphs {E : Diagram A B} {σ : Fin D.graph.ribbons → Bool}
    {P : Fin D.graph.ribbons → ℝ → ℝ} (hP : ∀ r, ContDiff ℝ ∞ (P r)) {κ : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hE : E.shape = ⟨D.graph, D.colouring,
      fun r s => (1 / 2, P r (stackLegHeight (σ r) s), stackLegHeight (σ r) s),
      fun _ _ => (1, 0, 0), fun _ => κ⟩) :
    E.figure = (⨆ r, curveFigureOn (Icc (if σ r then baseHeight (σ r) else 0)
          (if σ r then 1 else baseHeight (σ r))) (fun z => ((1 / 2 : ℝ), P r z, z))
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (D.graph.dir r))
        (D.colouring.ribbon r)) ⊔
      (∅, range fun c => (unitSquare.domRestrict κ, Arrow.mk (D.colouring.coupon c))) := by
  rw [← ofShape_eq E _ hE]
  have hone : ∀ r, curveFigure (fun s => ((1 / 2 : ℝ), P r (stackLegHeight (σ r) s),
      stackLegHeight (σ r) s)) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (D.graph.dir r))
      (D.colouring.ribbon r) = curveFigureOn (Icc (if σ r then baseHeight (σ r) else 0)
        (if σ r then 1 else baseHeight (σ r))) (fun z => ((1 / 2 : ℝ), P r z, z))
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (D.graph.dir r))
        (D.colouring.ribbon r) := by
    intro r
    have hγ : Differentiable ℝ fun z => ((1 / 2 : ℝ), P r z, z) :=
      (contDiff_const.prodMk ((hP r).prodMk contDiff_id)).differentiable (n := ∞) (by simp)
    unfold stackLegHeight
    rcases Bool.eq_false_or_eq_true (σ r) with hs | hs <;> rw [hs]
    · simp only [if_true]
      exact curveFigure_eq_curveFigureOn_of_affine (Γ := fun z => ((1 / 2 : ℝ), P r z, z))
        (k := 1 - 5 / 12) (m := 5 / 12) (by norm_num) (by norm_num [baseHeight]) (by norm_num)
        (hγ.comp ((differentiable_id.const_mul _).const_add _)) hγ
        (fun s _ => by simp [add_comm]) _ _ _
    · simp only [Bool.false_eq_true, if_false]
      exact curveFigure_eq_curveFigureOn_of_affine (Γ := fun z => ((1 / 2 : ℝ), P r z, z))
        (k := 1 / 3) (m := 0) (by norm_num) rfl (by norm_num [baseHeight])
        (hγ.comp (differentiable_id.const_mul _)) hγ (fun s _ => by simp) _ _ _
  refine Prod.ext ?_ ?_
  · change {z | ∃ r : Fin D.graph.ribbons, z ∈ (curveFigure (fun s => ((1 / 2 : ℝ),
        P r (stackLegHeight (σ r) s), stackLegHeight (σ r) s))
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
        (outward (D.graph.dir r)) (D.colouring.ribbon r)).1} = _ ∪ ∅
    simp only [hone, Prod.fst_iSup, iSup_eq_iUnion, union_empty]
    ext z
    simp only [mem_ofPred_eq, mem_iUnion]
  · change range (fun c => (unitSquare.domRestrict κ, Arrow.mk (D.colouring.coupon c))) = _ ∪ _
    simp [Prod.snd_iSup]

end Shape

variable {A B : Boundary V}
variable [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}

/-- **The value of a coupon with straight legs is the colour of the coupon.** The diagram has one
coupon in the plane of the centres with horizontal and vertical sides; every ribbon runs straight
upwards, framed towards the viewer, from the bottom to its bottom base or from its top base to
the top. -/
theorem arrow_presentedVal_of_straightCoupon (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred)
    (hB : B.IsCentred) (D : Diagram A B) {c : Fin D.graph.coupons} (hc : ∀ c', c' = c)
    (hleg : ∀ r, (r, false) ∈ D.graph.legs c true ∨ (r, true) ∈ D.graph.legs c false)
    {y : Fin D.graph.ribbons → ℝ} {h : Fin D.graph.ribbons → ℝ → ℝ} {ρ η : ℝ → ℝ}
    (hh : ∀ r, StrictMonoOn (h r) (Icc 0 1))
    (hstrand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = (1 / 2, y r, h r s))
    (hframing : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.framing r s = (1, 0, 0))
    (hρ : StrictMonoOn ρ (Icc 0 1))
    (hplaque : ∀ q ∈ unitSquare, D.plaque c q = (1 / 2, ρ q.1, η q.2)) :
    Arrow.mk (D.presentedVal hθ hA hB) = Arrow.mk (D.colouring.coupon c) := by
  obtain ⟨σ, hiff, hend, hr⟩ := exists_side_of_straight D hc hleg hh hstrand hplaque
  obtain ⟨hface, p, hp, hlist⟩ := exists_points_of_straight D hiff hend hh hstrand hρ hplaque
    fun r => ⟨(hr r).1, (hr r).2.1⟩
  have hsrc : D.graph.baseColour D.colouring.ribbon c false = A.evalObj :=
    baseColour_of_straight D p (fun r => (hp r).2.2) false (hend false) (hlist false)
  have htgt : D.graph.baseColour D.colouring.ribbon c true = B.evalObj :=
    baseColour_of_straight D p (fun r => (hp r).2.2) true (hend true) (hlist true)
  set f := eqToHom hsrc.symm ≫ D.colouring.coupon c ≫ eqToHom htgt with hf
  have harrow : Arrow.mk f = Arrow.mk (D.colouring.coupon c) := by
    have key : ∀ {X Y X' Y' : V} (g : X ⟶ Y) (a : X' = X) (b : Y = Y'),
        Arrow.mk (eqToHom a ≫ g ≫ eqToHom b) = Arrow.mk g := by
      intro X Y X' Y' g a b
      subst a b
      simp
    exact key _ _ _
  obtain ⟨S, q, hval, hq, hmono, hSfig⟩ := exists_coupon_stack hθ hA hB f
  choose j hj using fun r => List.get_of_mem (Boundary.mem_pointList _ |>.2 (hp r).1)
  have hjy : ∀ r, ((if σ r then B else A).pointList.get (j r)).1.2 = y r := fun r => by
    rw [hj r, (hp r).2.1]
  have hcent : ∀ top : Bool, (if top then B else A).IsCentred := fun top => by
    cases top <;> assumption
  have hord : ∀ (t t' : Bool), t = t' → ∀ (i : Fin (if t then B else A).pointList.length)
      (i' : Fin (if t' then B else A).pointList.length),
      ((if t then B else A).pointList.get i).1.2 < ((if t' then B else A).pointList.get i').1.2 →
      ∀ z, q t i z < q t' i' z := by
    rintro t _ rfl i i' hlt z
    refine hmono t z (lt_of_not_ge fun hle => ?_)
    rcases hle.eq_or_lt with rfl | hlt'
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt ((hcent t).get_pointList_lt hlt')
  have hD : IsStraightCoupon D c σ y h ρ η :=
    ⟨hc, hiff, hend, hh, hstrand, hframing, hρ, hplaque,
      fun r => ⟨(hr r).1, (hr r).2.1, hface r, (hr r).2.2⟩,
      pairwise_legs_place_lt D hstrand hρ hplaque,
      fun r => ⟨p r, (hp r).1, (hp r).2.1, (hcent _ _ (hp r).1).2, (hp r).2.2⟩⟩
  obtain ⟨E, hdef, hshape⟩ := hD.exists_isDeformableTo_graphs
    (P := fun r => q (σ r) (j r))
    ⟨fun r => (hq _ _).1, fun r => (hq _ _).2.1,
      fun r z hz => ((hq _ _).2.2.1 z hz).trans (hjy r), fun r => (hq _ _).2.2.2,
      fun r r' he hlt => hord _ _ he (j r) (j r') (by rw [hjy, hjy]; exact hlt)⟩
  set Φ : ∀ top : Bool, Fin (if top then B else A).pointList.length → Figure V := fun top i =>
    curveFigureOn (Icc (if top then baseHeight top else 0) (if top then 1 else baseHeight top))
      (fun z => ((1 / 2 : ℝ), q top i z, z)) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      (outward ((if top then B else A).pointList.get i).2.2.2)
      ((if top then B else A).pointList.get i).2.2.1 with hΦ
  have hsurj : ∀ top i, ∃ r, Φ top i = Φ (σ r) (j r) := by
    intro top i
    have hi : (if top then B else A).pointList.get i ∈
        (D.graph.legs c top).map fun b => p b.1 := by
      rw [hlist]
      exact List.get_mem _ _
    obtain ⟨b, hb, hbi⟩ := List.mem_map.1 hi
    have ht : σ b.1 = top := (hiff _ _).1 (by rw [← hend top b hb]; exact hb)
    subst ht
    refine ⟨b.1, congrArg (Φ _) ?_⟩
    apply (hcent _).get_pointList_injective
    rw [← hbi, hj]
  have hfig : E.figure = S.figure := by
    rw [figure_eq_of_graphs D (fun r => (hq _ _).1) hshape, hSfig]
    refine congrArg₂ _ (le_antisymm (iSup_le fun r => le_iSup₂_of_le (σ r) (j r) (le_of_eq ?_))
      (iSup₂_le fun top i => ?_)) ?_
    · rw [hj r, (hp r).2.2.1, (hp r).2.2.2]
    · obtain ⟨r, e⟩ := hsurj top i
      refine le_iSup_of_le r (le_of_eq (e.trans ?_))
      simp only [hΦ]
      rw [hj r, (hp r).2.2.1, (hp r).2.2.2]
    · have : Nonempty (Fin D.graph.coupons) := ⟨c⟩
      refine Prod.ext rfl ((congrArg Set.range (funext fun c' => ?_)).trans range_const)
      rw [hc c', harrow]
  rw [hdef.presentedVal_eq hθ hA hB, presentedVal_eq_of_figure_eq hθ hA hB hfig, hval, harrow]

end LatticeConjectures.Skein

end
