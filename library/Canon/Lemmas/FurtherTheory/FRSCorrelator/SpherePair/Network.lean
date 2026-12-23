/-
The network of the round sphere with two bulk insertions, drawn over the plane.
-/
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SpherePair.Curves
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk

/-!
# The network of the sphere with two bulk insertions

The ribbons and rectangles over the plane, read in the round sphere times the line, are a network:
a pair and a field at each pole, two edges, six ribbons in the slice and four columns.

## Main definitions

* `FurtherTheory.FRSCorrelator.pairGraph`: the ribbon graph.
* `FurtherTheory.FRSCorrelator.pairNetwork`: the network.
* `FurtherTheory.FRSCorrelator.pairDrawing`: its drawing over the plane.
-/

open CategoryTheory MonoidalCategory MonObj Set RibbonGraphB Filter
open DefectTQFT DefectTQFT.FRS DefectTQFT.FRS.SphereSketch DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

/-- The rectangles of the network. -/
abbrev Plate : Type := {c : Rect // ∀ u, c ≠ .cap u}

/-- The numbers of the ribbons. -/
def ribbonNo : Ribbon ≃ Fin (Fintype.card Ribbon) :=
  Fintype.equivFin _

/-- The numbers of the rectangles. -/
def plateNo : Plate ≃ Fin (Fintype.card Plate) :=
  Fintype.equivFin _

/-- The ribbons at a base of a rectangle. -/
def baseRow (c : Rect) (top : Bool) : List Ribbon :=
  cond top c.above c.below

theorem nodup_baseRow (c : Rect) (top : Bool) : (baseRow c top).Nodup := by
  cases top
  · exact (c.below_sorted.imp fun h e => (e ▸ h).ne rfl)
  · exact (c.above_sorted.imp fun h e => (e ▸ h).ne rfl)

theorem baseRow_unique {c c' : Rect} {top : Bool} {x : Ribbon} (h : x ∈ baseRow c top)
    (h' : x ∈ baseRow c' top) : c = c' := by
  revert c c' top x
  decide

/-- **The ribbon graph of the sphere with two bulk insertions.** -/
def pairGraph : RibbonGraphB where
  ribbons := Fintype.card Ribbon
  coupons := Fintype.card Plate
  dir _ := true
  annular _ := false
  legs m top := (baseRow (plateNo.symm m).1 top).map fun x => (ribbonNo x, !top)
  legs_nodup m top := (nodup_baseRow _ top).map fun _ _ h => ribbonNo.injective (Prod.mk.inj h).1
  legs_disjoint m top m' top' hne z hz hz' := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    obtain ⟨x', hx', he⟩ := List.mem_map.1 hz'
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    obtain rfl : top' = top := by simpa using h2
    obtain rfl := ribbonNo.injective h1
    exact hne (Prod.ext (plateNo.symm.injective (Subtype.ext (baseRow_unique hx hx'))) rfl)
  annular_not_leg _ _ _ _ h := absurd h Bool.false_ne_true

/-- A ribbon is attached to a base of a coupon exactly when it is in its row. -/
theorem mem_legs_iff {m : Fin pairGraph.coupons} {top : Bool} {n : Fin pairGraph.ribbons}
    {e : Bool} : (n, e) ∈ pairGraph.legs m top ↔
      e = !top ∧ ribbonNo.symm n ∈ baseRow (plateNo.symm m).1 top := by
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := List.mem_map.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨rfl, by rwa [Equiv.symm_apply_apply]⟩
  · rintro ⟨rfl, h⟩
    exact List.mem_map.2 ⟨_, h, Prod.ext (Equiv.apply_symm_apply _ n) rfl⟩

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {l r : Bool → C}
  (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A) (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b))

/-- The colours of the ribbons: those of the insertions for the columns, the algebra else. -/
def ribbonColour (A : C) (l r : Bool → C) : Ribbon → C
  | .column b true => l b
  | .column b false => r b
  | _ => A

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [FrobeniusObj A] in
theorem baseColour_pairGraph (m : Fin pairGraph.coupons) (top : Bool) :
    pairGraph.baseColour (fun n => ribbonColour A l r (ribbonNo.symm n)) m top =
      tensorList ((baseRow (plateNo.symm m).1 top).map (ribbonColour A l r)) := by
  refine congrArg tensorList (List.map_map.trans (List.map_congr_left fun x _ => ?_))
  cases top <;> simp [legColour, upward, pairGraph]

/-- The kind of a rectangle. -/
def plateKind : Plate → CouponKind (spherePair φ hφ)
  | ⟨.pair b, _⟩ => .pair b
  | ⟨.field b, _⟩ => .bulkField b
  | _ => .edge

/-- The morphism of a rectangle. -/
def plateMorphism : ∀ c : Plate, tensorList ((baseRow c.1 false).map (ribbonColour A l r)) ⟶
    tensorList ((baseRow c.1 true).map (ribbonColour A l r))
  | ⟨.cap u, h⟩ => absurd rfl (h u)
  | ⟨.pair _, _⟩ => pairMorphism A
  | ⟨.field b, _⟩ => (α_ (l b) A (r b)).inv ≫ φ b
  | ⟨.edge true, _⟩ => edgeMorphism A
  | ⟨.edge false, _⟩ => edgeMorphism A

/-- The framings of the ribbons in the sheet times the line. -/
def laidNormal (x : Ribbon) (s : ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) lay (ribbonCurve x s) (ribbonNormal x s)

theorem contMDiff_laidNormal (x : Ribbon) :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).tangent ∞ (fun s => (⟨lay (ribbonCurve x s),
      laidNormal x s⟩ : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Sheet × ℝ))) := by
  have h : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞ (fun s => (⟨ribbonCurve x s,
      ribbonNormal x s⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))) univ :=
    Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.2
      ⟨(contDiff_ribbonCurve x).contMDiff.contMDiffOn,
        (contDiff_ribbonNormal x).contMDiff.contMDiffOn⟩
  have ht : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).tangent ∞
      (tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) lay) :=
    contMDiff_lay.contMDiff_tangentMap (m := ∞) (by simp)
  exact (ht.comp (contMDiffOn_univ.1 h)).congr fun s => rfl

/-- They are nowhere tangent to the ribbons. -/
theorem independent_laidNormal (x : Ribbon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![curveVelocity (lay ∘ ribbonCurve x) s, laidNormal x s] := by
  let L : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) lay (ribbonCurve x s)
  have h := (independent_ribbon x s).map' L.toLinearMap
    (LinearMap.ker_eq_bot.2 (injective_mfderiv_lay _))
  rw [curveVelocity_lay (contDiff_ribbonCurve x) hs]
  have e : L.toLinearMap ∘ ![deriv (ribbonCurve x) s, ribbonNormal x s] =
      ![L (deriv (ribbonCurve x) s), L (ribbonNormal x s)] := by
    funext i
    fin_cases i <;> rfl
  rwa [e] at h

/-- The squares are positive in the sheet. -/
theorem isPositivePair_rectSquare (c : Rect) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    IsPositivePair sheetOrientation (worldPt (rectSquare c q))
      (squareDeriv (worldPt ∘ rectSquare c) q (1, 0))
      (squareDeriv (worldPt ∘ rectSquare c) q (0, 1)) := by
  obtain ⟨-, hw, -, hh⟩ := c.sides_mem
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair sheetOrientation (worldPt (rectSquare c q))
  have h := (hσ _ _).1 (isPositivePair_worldPt (rectSquare c q))
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt (rectSquare c q)
  refine (hσ _ _).2 ?_
  rw [squareDeriv_worldPt_comp (contDiff_rectSquare c) hq,
    squareDeriv_worldPt_comp (contDiff_rectSquare c) hq, fderiv_rectSquare, fderiv_rectSquare]
  show 0 < σ * area (L _) (L _)
  rw [show ((c.sides.1.2 - c.sides.1.1) * 1, (c.sides.2.2 - c.sides.2.1) * 0) =
      (c.sides.1.2 - c.sides.1.1) • ((1, 0) : ℝ × ℝ) by simp,
    show ((c.sides.1.2 - c.sides.1.1) * 0, (c.sides.2.2 - c.sides.2.1) * 1) =
      (c.sides.2.2 - c.sides.2.1) • ((0, 1) : ℝ × ℝ) by simp, map_smul, map_smul]
  have h' : 0 < σ * area (L (1, 0)) (L (0, 1)) := h
  simp only [area, PiLp.smul_apply, smul_eq_mul] at h' ⊢
  nlinarith [mul_pos (mul_pos (sub_pos.2 hw) (sub_pos.2 hh)) h']

/-- The place of a ribbon on a base, as a fraction. -/
def basePlace (c : Rect) (top : Bool) (x : Ribbon) : ℝ :=
  (x.place (cond top c.sides.2.2 c.sides.2.1) - c.sides.1.1) / (c.sides.1.2 - c.sides.1.1)

theorem basePlace_mem {c : Rect} {top : Bool} {x : Ribbon} (hx : x ∈ baseRow c top) :
    basePlace c top x ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨-, hw, -, -⟩ := c.sides_mem
  have h : x.place (cond top c.sides.2.2 c.sides.2.1) ∈ Ioo c.sides.1.1 c.sides.1.2 := by
    cases top
    exacts [(c.finish_below x hx).2, (c.start_above x hx).2]
  exact ⟨div_pos (sub_pos.2 h.1) (sub_pos.2 hw), (div_lt_one (sub_pos.2 hw)).2 (by linarith [h.2])⟩

/-- **The ribbons are attached to their rectangles.** -/
theorem isAttachedAt_rectSquare {c : Rect} (hc : ∀ u, c ≠ .cap u) {top : Bool} {x : Ribbon}
    (hx : x ∈ baseRow c top) : IsAttachedAt (lay ∘ ribbonCurve x) (laidNormal x)
      (worldPt ∘ rectSquare c) (!top) top (basePlace c top x) := by
  obtain ⟨-, hw, -, hh⟩ := c.sides_mem
  have hW : 0 < c.sides.1.2 - c.sides.1.1 := sub_pos.2 hw
  have hH : 0 < c.sides.2.2 - c.sides.2.1 := sub_pos.2 hh
  obtain ⟨hcurve, ⟨v, w, hw0, hvel⟩, hnormal⟩ := ribbon_at_base hx hc
  have hq : (basePlace c top x, RibbonGraphB.level top) ∈ unitSquare :=
    ⟨Ioo_subset_Icc_self (basePlace_mem hx), by cases top <;> simp [RibbonGraphB.level]⟩
  have hs : RibbonGraphB.level (!top) ∈ Icc (0 : ℝ) 1 := by cases top <;> simp [RibbonGraphB.level]
  have hsq : rectSquare c (basePlace c top x, RibbonGraphB.level top) =
      (x.place (cond top c.sides.2.2 c.sides.2.1), cond top c.sides.2.2 c.sides.2.1) := by
    refine Prod.ext ?_ ?_
    · show c.sides.1.1 + (c.sides.1.2 - c.sides.1.1) * (_ / _) = _
      rw [mul_div_cancel₀ _ hW.ne']
      ring
    · cases top <;> simp [rectSquare, RibbonGraphB.level]
  refine ⟨?_, ⟨-outward (!top) * v / (c.sides.1.2 - c.sides.1.1),
    w / (c.sides.2.2 - c.sides.2.1), div_pos hw0 hH, ?_⟩, ?_⟩
  · show lay (ribbonCurve x _) = (worldPt (rectSquare c _), 0)
    rw [hcurve, hsq, lay]
  · rw [curveVelocity_lay (contDiff_ribbonCurve x) hs,
      squareDeriv_worldPt_comp (contDiff_rectSquare c) hq,
      squareDeriv_worldPt_comp (contDiff_rectSquare c) hq, fderiv_rectSquare, fderiv_rectSquare]
    erw [mfderiv_lay, hvel, hcurve, hsq]
    let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt
      (x.place (cond top c.sides.2.2 c.sides.2.1), cond top c.sides.2.2 c.sides.2.1)
    refine Prod.ext ?_ (mul_zero _)
    show (-outward (!top)) • L (v, w) =
      (-outward (!top) * v / (c.sides.1.2 - c.sides.1.1)) •
          L ((c.sides.1.2 - c.sides.1.1) * 1, (c.sides.2.2 - c.sides.2.1) * 0) +
        (w / (c.sides.2.2 - c.sides.2.1) * outward top) •
          L ((c.sides.1.2 - c.sides.1.1) * 0, (c.sides.2.2 - c.sides.2.1) * 1)
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add]
    refine congrArg L (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      field_simp
      ring
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      field_simp
      cases top <;> simp [outward]
  · rw [laidNormal, hnormal]
    erw [mfderiv_lay]
    exact Prod.ext (map_zero _) rfl

/-- **The network of the sphere with two bulk insertions.** -/
def pairNetwork : Network (spherePair φ hφ) where
  graph := pairGraph
  colouring :=
    { ribbon := fun n => ribbonColour A l r (ribbonNo.symm n)
      coupon := fun m => eqToHom (baseColour_pairGraph m false) ≫ plateMorphism φ (plateNo.symm m) ≫
        eqToHom (baseColour_pairGraph m true).symm }
  kind m := plateKind φ hφ (plateNo.symm m)
  strand n := lay ∘ ribbonCurve (ribbonNo.symm n)
  framing n := laidNormal (ribbonNo.symm n)
  plaque m := worldPt ∘ rectSquare (plateNo.symm m).1
  dir_eq _ := rfl
  annular_eq _ := rfl
  strand_contMDiffOn n :=
    (contMDiff_lay.comp (contDiff_ribbonCurve (ribbonNo.symm n)).contMDiff).contMDiffOn
  framing_continuousOn n := (contMDiff_laidNormal (ribbonNo.symm n)).continuous.continuousOn
  framing_independent n _ hs := independent_laidNormal (ribbonNo.symm n) hs
  plaque_contMDiffOn m :=
    (contMDiff_worldPt.comp (contDiff_rectSquare (plateNo.symm m).1).contMDiff).contMDiffOn
  plaque_interior _ _ _ := BoundarylessManifold.isInteriorPoint (M := Sheet) (I := 𝓡∂ 2)
  plaque_positive m _ hq := isPositivePair_rectSquare _ hq
  plaque_injective m m' q hq q' hq' e := by
    have he := worldPt_injective e
    obtain rfl : m = m' := plateNo.symm.injective (Subtype.ext (by
      by_contra hne
      have h1 := (rectSquare_mem (plateNo.symm m).1 hq).2
      have h2 := (rectSquare_mem (plateNo.symm m').1 hq').2
      rw [he] at h1
      rcases Rect.sides_disjoint hne with h | h <;> linarith [h1.1, h1.2, h2.1, h2.2]))
    exact ⟨rfl, rectSquare_injective _ he⟩
  strand_injective n n' s hs s' hs' e := by
    obtain ⟨h1, h2⟩ := ribbonCurve_injective hs hs' (lay_injective e)
    exact ⟨ribbonNo.symm.injective h1, h2⟩
  strand_plaque n m s hs q hq e := by
    have h : ribbonCurve (ribbonNo.symm n) s = (0, rectSquare (plateNo.symm m).1 q) :=
      lay_injective e
    obtain ⟨-, -, -, hh⟩ := (plateNo.symm m).1.sides_mem
    rcases ribbonCurve_mem_rect hs (rectSquare_mem _ hq) h with ⟨hm, rfl, he⟩ | ⟨hm, rfl, he⟩
    · refine ⟨true, false, mem_legs_iff.2 ⟨rfl, hm⟩, rfl, ?_⟩
      simp only [rectSquare, add_eq_left, mul_eq_zero] at he
      exact he.resolve_left (sub_ne_zero.2 hh.ne')
    · refine ⟨false, true, mem_legs_iff.2 ⟨rfl, hm⟩, rfl, ?_⟩
      simp only [rectSquare] at he
      exact mul_left_cancel₀ (sub_ne_zero.2 hh.ne') (by simp [RibbonGraphB.level]; linarith)
  legs_attached m top := by
    obtain ⟨-, hw, -, -⟩ := (plateNo.symm m).1.sides_mem
    refine ⟨(baseRow (plateNo.symm m).1 top).map (basePlace (plateNo.symm m).1 top), ?_, ?_, ?_⟩
    · rw [List.sortedLT_iff_pairwise, List.pairwise_map]
      cases top
      · exact (plateNo.symm m).1.below_sorted.imp fun h =>
          (div_lt_div_iff_of_pos_right (sub_pos.2 hw)).2 (sub_lt_sub_right h _)
      · exact (plateNo.symm m).1.above_sorted.imp fun h =>
          (div_lt_div_iff_of_pos_right (sub_pos.2 hw)).2 (sub_lt_sub_right h _)
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      exact basePlace_mem hx
    · refine List.forall₂_map_right_iff.2 (List.forall₂_map_left_iff.2
        (List.forall₂_same.2 fun x hx => ?_))
      rw [Equiv.symm_apply_apply]
      exact isAttachedAt_rectSquare (plateNo.symm m).2 hx

end FurtherTheory.FRSCorrelator

end
