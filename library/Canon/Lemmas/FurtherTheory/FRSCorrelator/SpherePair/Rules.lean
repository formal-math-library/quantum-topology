/-
The network of the round sphere with two bulk insertions follows the rules.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.Cycle
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SpherePair.Network

/-!
# The rules at the network of the sphere with two bulk insertions

Each pole has one pair and one field, the middle of the pair enters the field, the other ribbons
end at the two edges and only the columns start freely.  The shadow is that of the sketch of the
sphere, whose faces are discs.

## Main results

* `FurtherTheory.FRSCorrelator.isAssembled_pairNetwork`: the network is assembled.
* `FurtherTheory.FRSCorrelator.hasCellDecomposition_pairNetwork`: its faces are discs.
-/

open CategoryTheory MonoidalCategory MonObj Set RibbonGraphB
open DefectTQFT DefectTQFT.FRS DefectTQFT.FRS.SphereSketch DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

/-- The legs of a coupon at their places. -/
theorem getElem?_legs_iff {m : Fin pairGraph.coupons} {top : Bool} {i : ℕ}
    {n : Fin pairGraph.ribbons} {e : Bool} : (pairGraph.legs m top)[i]? = some (n, e) ↔
      e = !top ∧ (baseRow (plateNo.symm m).1 top)[i]? = some (ribbonNo.symm n) := by
  have key : ∀ (L : List Ribbon) (n : Fin (Fintype.card Ribbon)),
      (L.map fun x => (ribbonNo x, !top))[i]? = some (n, e) ↔
        e = !top ∧ L[i]? = some (ribbonNo.symm n) := by
    intro L n
    rw [List.getElem?_map, Option.map_eq_some_iff]
    constructor
    · rintro ⟨x, hx, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨rfl, by rwa [Equiv.symm_apply_apply]⟩
    · rintro ⟨rfl, h⟩
      exact ⟨_, h, Prod.ext (Equiv.apply_symm_apply _ n) rfl⟩
  exact key _ n

theorem arrow_eqToHom {D : Type*} [Category D] {a a' b b' : D} (p : a' = a) (f : a ⟶ b)
    (q : b = b') : Arrow.mk (eqToHom p ≫ f ≫ eqToHom q) = Arrow.mk f := by
  subst p q
  simp

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {l r : Bool → C}
  (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A) (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b))

theorem kind_eq_pair_iff {m : Fin (pairNetwork φ hφ).graph.coupons} {b : Bool} :
    (pairNetwork φ hφ).kind m = .pair b ↔ (plateNo.symm m).1 = .pair b := by
  show plateKind φ hφ (plateNo.symm m) = _ ↔ _
  obtain ⟨u | u | u | u, hR⟩ := plateNo.symm m
  · exact absurd rfl (hR u)
  all_goals simp [plateKind]
  exact ⟨fun h => CouponKind.pair.inj h, fun h => h ▸ rfl⟩

theorem kind_eq_bulkField_iff {m : Fin (pairNetwork φ hφ).graph.coupons} {b : Bool} :
    (pairNetwork φ hφ).kind m = .bulkField b ↔ (plateNo.symm m).1 = .field b := by
  show plateKind φ hφ (plateNo.symm m) = _ ↔ _
  obtain ⟨u | u | u | u, hR⟩ := plateNo.symm m
  · exact absurd rfl (hR u)
  all_goals simp [plateKind]
  exact ⟨fun h => CouponKind.bulkField.inj h, fun h => h ▸ rfl⟩

theorem exists_plateNo {R : Rect} (h : ∀ u, R ≠ .cap u) :
    ∃ m : Fin pairGraph.coupons, (plateNo.symm m).1 = R :=
  ⟨plateNo ⟨R, h⟩, by rw [Equiv.symm_apply_apply]⟩

/-- The vertical ribbons are the columns. -/
theorem isVertical_iff {p above : Bool} {n : Fin (pairNetwork φ hφ).graph.ribbons} :
    (pairNetwork φ hφ).IsVertical p above n ↔ ribbonNo.symm n = .column p above := by
  constructor
  · rintro ⟨m, hm, hl⟩
    obtain ⟨-, hl⟩ := getElem?_legs_iff.1 hl
    rw [(kind_eq_bulkField_iff φ hφ).1 hm] at hl
    cases above <;> simpa [baseRow, Rect.below, eq_comm] using hl
  · intro h
    obtain ⟨m, hm⟩ := exists_plateNo (R := .field p) fun _ => by simp
    refine ⟨m, (kind_eq_bulkField_iff φ hφ).2 hm, getElem?_legs_iff.2 ⟨rfl, ?_⟩⟩
    rw [hm, h]
    cases above <;> simp [baseRow, Rect.below]

/-- The ribbons in the slice are the others. -/
theorem isPlanar_iff {n : Fin (pairNetwork φ hφ).graph.ribbons} :
    (pairNetwork φ hφ).IsPlanar n ↔ ∀ b e, ribbonNo.symm n ≠ .column b e :=
  ⟨fun h b e he => h b e ((isVertical_iff φ hφ).2 he),
    fun h b e he => h b e ((isVertical_iff φ hφ).1 he)⟩

/-- The coupons have the shapes of their kinds. -/
theorem hasShape_pairNetwork (m : Fin (pairNetwork φ hφ).graph.coupons) :
    (pairNetwork φ hφ).HasShape m := by
  have hcol : ∀ top, ((baseRow (plateNo.symm m).1 top).map ribbonNo).map
      (fun n => ribbonColour A l r (ribbonNo.symm n)) =
      (baseRow (plateNo.symm m).1 top).map (ribbonColour A l r) := fun top =>
    List.map_map.trans (List.map_congr_left fun x _ =>
      congrArg (ribbonColour A l r) (Equiv.symm_apply_apply _ x))
  refine ⟨(baseRow (plateNo.symm m).1 false).map ribbonNo,
    (baseRow (plateNo.symm m).1 true).map ribbonNo, ⟨Eq.trans ?_ List.map_map.symm,
      Eq.trans ?_ List.map_map.symm⟩, (hcol false).trans ?_, (hcol true).trans ?_, ?_⟩
  · rfl
  · rfl
  · show _ = (plateKind φ hφ (plateNo.symm m)).bottom
    obtain ⟨u | u | u | u, hR⟩ := plateNo.symm m
    · exact absurd rfl (hR u)
    · rfl
    · rfl
    · cases u <;> rfl
  · show _ = (plateKind φ hφ (plateNo.symm m)).top
    obtain ⟨u | u | u | u, hR⟩ := plateNo.symm m
    · exact absurd rfl (hR u)
    all_goals rfl
  · show Arrow.mk (eqToHom _ ≫ plateMorphism φ (plateNo.symm m) ≫ eqToHom _) =
      (plateKind φ hφ (plateNo.symm m)).morphism
    refine (arrow_eqToHom _ _ _).trans ?_
    obtain ⟨u | u | u | u, hR⟩ := plateNo.symm m
    · exact absurd rfl (hR u)
    · rfl
    · rfl
    · cases u <;> rfl

/-- The ribbons which enter an edge end there. -/
theorem endsAtEdge {n : Fin (pairNetwork φ hφ).graph.ribbons} {i : Bool}
    (h : ribbonNo.symm n ∈ (Rect.edge i).below) : (pairNetwork φ hφ).EndsAtEdge n := by
  obtain ⟨m, hm⟩ := exists_plateNo (R := .edge i) fun _ => by simp
  refine ⟨m, ?_, mem_legs_iff.2 ⟨rfl, by rw [hm]; exact h⟩⟩
  show plateKind φ hφ (plateNo.symm m) = _
  generalize plateNo.symm m = c at hm
  obtain ⟨c, hc⟩ := c
  subst hm
  rfl

/-- Every ribbon enters a rectangle, and all but the columns leave one. -/
theorem exists_mem_baseRow (x : Ribbon) (top : Bool)
    (hx : top = true → ∀ b e, x ≠ .column b e) : ∃ c : Plate, x ∈ baseRow c.1 top := by
  revert x top
  decide

/-- **The network follows the rules of assembly.** -/
theorem isAssembled_pairNetwork : (pairNetwork φ hφ).IsAssembled := by
  refine ⟨hasShape_pairNetwork φ hφ, fun b => ?_, fun b => ?_, fun b => b.elim,
    fun m i n hn => ?_, fun n e => ?_⟩
  · obtain ⟨m, hm⟩ := exists_plateNo (R := .field b) fun _ => by simp
    exact ⟨m, (kind_eq_bulkField_iff φ hφ).2 hm, fun m' hm' => plateNo.symm.injective
      (Subtype.ext (((kind_eq_bulkField_iff φ hφ).1 hm').trans hm.symm))⟩
  · obtain ⟨m, hm⟩ := exists_plateNo (R := .pair b) fun _ => by simp
    exact ⟨m, (kind_eq_pair_iff φ hφ).2 hm, fun m' hm' => plateNo.symm.injective
      (Subtype.ext (((kind_eq_pair_iff φ hφ).1 hm').trans hm.symm))⟩
  · obtain ⟨-, hn⟩ := getElem?_legs_iff.1 hn
    have hk : (pairNetwork φ hφ).kind m = plateKind φ hφ (plateNo.symm m) := rfl
    unfold Network.HasTarget
    rw [hk]
    generalize plateNo.symm m = c at hn
    obtain ⟨u | u | u | u, hR⟩ := c
    · exact absurd rfl (hR u)
    · rcases i with _ | _ | i
      · have hx : ribbonNo.symm n = .middle u := by simpa [baseRow, Rect.above, eq_comm] using hn
        obtain ⟨m', hm'⟩ := exists_plateNo (R := .field u) fun _ => by simp
        refine ⟨m', (kind_eq_bulkField_iff φ hφ).2 hm', getElem?_legs_iff.2 ⟨rfl, ?_⟩⟩
        rw [hm', hx]
        rfl
      · have hx : ribbonNo.symm n = .leg u := by simpa [baseRow, Rect.above, eq_comm] using hn
        exact endsAtEdge φ hφ (i := u) (by rw [hx]; cases u <;> simp [Rect.below])
      · simp [baseRow, Rect.above] at hn
    · rcases i with _ | i
      · have hx : ribbonNo.symm n = .out u := by simpa [baseRow, Rect.above, eq_comm] using hn
        exact endsAtEdge φ hφ (i := !u) (by rw [hx]; cases u <;> simp [Rect.below])
      · simp [baseRow, Rect.above] at hn
    · simp [baseRow, Rect.above] at hn
  · constructor
    · rintro ⟨-, hno⟩
      by_contra h
      obtain ⟨c, hc⟩ := exists_mem_baseRow (ribbonNo.symm n) (!e) (fun he b e' hx =>
        h ⟨by simpa using he, .inl ⟨b, e', (isVertical_iff φ hφ).2 hx⟩⟩)
      exact hno (plateNo c) (!e) (mem_legs_iff.2 ⟨by simp, by rwa [Equiv.symm_apply_apply]⟩)
    · rintro ⟨rfl, ⟨b, above, hv⟩ | ⟨b, -⟩⟩
      · refine ⟨rfl, fun m top hm => ?_⟩
        obtain ⟨he, hx⟩ := mem_legs_iff.1 hm
        obtain rfl : top = true := by simpa using he
        rw [(isVertical_iff φ hφ).1 hv] at hx
        generalize plateNo.symm m = c at hx
        obtain ⟨u | u | u | u, hR⟩ := c
        · exact hR u rfl
        all_goals simp [baseRow, Rect.above] at hx
      · exact b.elim

theorem image_rectSquare (c : Rect) : rectSquare c '' unitSquare = box c := by
  obtain ⟨-, h1, -, h2⟩ := c.sides_mem
  refine Subset.antisymm (image_subset_iff.2 fun q hq => rectSquare_mem c hq) fun p hp => ?_
  refine ⟨((p.1 - c.sides.1.1) / (c.sides.1.2 - c.sides.1.1),
    (p.2 - c.sides.2.1) / (c.sides.2.2 - c.sides.2.1)), ⟨?_, ?_⟩, ?_⟩
  · exact ⟨div_nonneg (sub_nonneg.2 hp.1.1) (sub_pos.2 h1).le,
      (div_le_one (sub_pos.2 h1)).2 (sub_le_sub_right hp.1.2 _)⟩
  · exact ⟨div_nonneg (sub_nonneg.2 hp.2.1) (sub_pos.2 h2).le,
      (div_le_one (sub_pos.2 h2)).2 (sub_le_sub_right hp.2.2 _)⟩
  · refine Prod.ext ?_ ?_ <;> simp only [rectSquare]
    · rw [mul_div_cancel₀ _ (sub_pos.2 h1).ne']
      ring
    · rw [mul_div_cancel₀ _ (sub_pos.2 h2).ne']
      ring

theorem image_ribbonCurve {x : Ribbon} (hx : ∀ b a, x ≠ .column b a) :
    (fun s => (lay (ribbonCurve x s)).1) '' Icc (0 : ℝ) 1 =
      worldPt '' ((fun Z => (x.place Z, Z)) '' Icc x.ends.1 x.ends.2) := by
  have hl : risen x '' Icc (0 : ℝ) 1 = Icc x.ends.1 x.ends.2 := by
    show (fun s => x.ends.1 + (x.ends.2 - x.ends.1) * s) '' _ = _
    rw [← image_image (fun y => x.ends.1 + y) (fun s => (x.ends.2 - x.ends.1) * s),
      image_mul_left_Icc (sub_pos.2 x.ends_lt).le zero_le_one, image_const_add_Icc]
    simp
  rw [← hl, image_image, image_image]
  exact image_congr fun s _ => by rw [ribbonCurve_slice hx, lay]

/-- The shadow is the figure of the sketch. -/
theorem shadow_pairNetwork : (pairNetwork φ hφ).shadow = worldPt '' figure := by
  have hsq : ∀ m, (pairNetwork φ hφ).plaque m '' unitSquare =
      worldPt '' box (plateNo.symm m).1 := fun m => by
    rw [← image_rectSquare, ← image_comp]
    rfl
  refine Subset.antisymm (union_subset (iUnion_subset fun m => ?_) (iUnion₂_subset fun n hn => ?_))
    ?_
  · rw [hsq]
    exact image_mono fun _ hy => Or.inl (mem_iUnion.2 ⟨plateNo.symm m, hy⟩)
  · have hn' := (isPlanar_iff φ hφ).1 hn
    refine (image_ribbonCurve hn').le.trans ?_
    exact image_mono fun _ hy => Or.inr (mem_iUnion.2 ⟨⟨_, hn'⟩, hy⟩)
  · rw [figure, image_union, image_iUnion, image_iUnion]
    refine union_subset (iUnion_subset fun R => ?_) (iUnion_subset fun x => ?_)
    · obtain ⟨m, hm⟩ := exists_plateNo R.2
      rw [← hm, ← hsq m]
      exact fun _ hy => Or.inl (mem_iUnion.2 ⟨m, hy⟩)
    · have hn : ∀ b e, ribbonNo.symm (ribbonNo x.1) ≠ .column b e := by
        rw [Equiv.symm_apply_apply]
        exact x.2
      refine (image_ribbonCurve x.2).ge.trans fun _ hy => Or.inr (mem_iUnion₂.2
        ⟨ribbonNo x.1, (isPlanar_iff φ hφ).2 hn, ?_⟩)
      show _ ∈ (fun s => (lay (ribbonCurve (ribbonNo.symm (ribbonNo x.1)) s)).1) '' _
      rwa [Equiv.symm_apply_apply]

/-- **The shadow is a cell decomposition of the sphere.** -/
theorem hasCellDecomposition_pairNetwork : (pairNetwork φ hφ).HasCellDecomposition := by
  have hb : (𝓡∂ 2).boundary Sheet = ∅ :=
    eq_empty_iff_forall_notMem.2 notMem_boundary_sheet
  have hno : ∀ m, ¬((∃ y, (pairNetwork φ hφ).kind m = .boundaryVertex y) ∨
      ∃ b, (pairNetwork φ hφ).kind m = .boundaryField b) := by
    rintro m (⟨y, -⟩ | ⟨b, -⟩)
    exacts [notMem_boundary_sheet y.1 y.2.1, b.elim]
  refine ⟨fun _ => 2, id, ⟨⟨contMDiff_const, fun _ => two_pos.le,
      fun x => iff_of_false two_ne_zero (notMem_boundary_sheet x),
      fun x hx => absurd hx (notMem_boundary_sheet x)⟩,
    fun _ h => absurd h (by norm_num), fun _ _ => rfl, fun _ h => absurd h (by norm_num), ?_⟩,
    ⟨fun _ h => absurd h (by norm_num), fun n ⟨m, hm, _⟩ => absurd hm (hno m),
      fun m hm => absurd hm (hno m), fun b => b.elim,
      fun _ h => absurd h.2 (by norm_num)⟩, fun x hx _ => ?_⟩
  · have e : {x : Sheet | (2 : ℝ) ≤ 1} = ∅ := by norm_num
    show BijOn _ {x : Sheet | (2 : ℝ) ≤ 1} ((𝓡∂ 2).boundary Sheet ×ˢ Icc (0 : ℝ) 1)
    rw [e, hb, empty_prod]
    exact bijOn_empty _
  · rw [shadow_pairNetwork] at hx ⊢
    exact planeFaces_figure x hx

end FurtherTheory.FRSCorrelator

end
