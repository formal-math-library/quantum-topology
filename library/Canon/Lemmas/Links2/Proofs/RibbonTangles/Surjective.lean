/-
Every official ribbon tangle is drawn by a sliced diagram.
-/
import Canon.Lemmas.Links2.Proofs.RibbonTangles.Isotopy

/-!
# Every ribbon tangle has a sliced diagram

A ribbon graph without coupons, an expression in crossings, full twists, cups and caps, is isotopic
to the official ribbon tangle of a sliced diagram without coupons: the crossings and the full twists
of rows are drawn strand by strand.  Together with `isotopicB_tangle_iff` this identifies the
isotopy classes of sliced diagrams without coupons with those of the official ribbon tangles.

## Main results

* `Published2.Links.RibbonTangles.exists_isotopicB_tangle`
-/

universe w' w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace Published2.Links.RibbonTangles

open RibbonDiagramB RibbonDiagramB.OtherBridge
open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory

section Plain

variable {κ : Type w} {K : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}

/-- A strand that passes others has no coupon. -/
theorem map_lift_passRight (a : TangleEnd κ) (o : Bool) : ∀ s : List (TangleEnd κ),
    (passRight a o s).map (Slice.liftNoCoupon (Coupon := K)) = passRight a o s
  | [] => rfl
  | b :: s => by
    simp only [passRight, List.map_cons, map_liftNoCoupon_whisker, map_lift_passRight a o s]
    rfl

/-- A crossing of bundles has no coupon. -/
theorem map_lift_braidWord (o : Bool) : ∀ s t : List (TangleEnd κ),
    (braidWord o s t).map (Slice.liftNoCoupon (Coupon := K)) = braidWord o s t
  | [], _ => rfl
  | a :: s, t => by
    simp only [braidWord, List.map_append, map_liftNoCoupon_whisker, map_lift_braidWord o s t,
      map_lift_passRight]

/-- A full twist of a bundle has no coupon. -/
theorem map_lift_twistWord (s : List (TangleEnd κ)) :
    (twistWord s).map (Slice.liftNoCoupon (Coupon := K)) = twistWord s := by
  simp only [twistWord, List.map_append, map_liftNoCoupon_whisker, map_lift_braidWord,
    map_liftNoCoupon_cupsWord, map_liftNoCoupon_capsWord]

/-- To keep the colours of a word without coupons is to allow coupons. -/
theorem map_mapColours_id (w : List (Slice κ (NoCoupon κ))) :
    w.map (Slice.mapColours (Coupon' := K) _root_.id noBox) = w.map Slice.liftNoCoupon :=
  List.map_congr_left fun x _ => by
    obtain ⟨l, g, r⟩ := x
    cases g with
    | coupon box => exact box.elim
    | _ => simp [Slice.mapColours, Generator.mapColours, Generator.liftNoCoupon]

/-- Diagrams without coupons that are isotopic are so among the diagrams with coupons. -/
theorem equivalent_lift {s t : List (TangleEnd κ)} {e e' : SlicedTangle κ (NoCoupon κ) s t}
    {d d' : SlicedTangle κ K s t} (h : e.Equivalent e')
    (he : e.slices.map Slice.liftNoCoupon = d.slices)
    (he' : e'.slices.map Slice.liftNoCoupon = d'.slices) : d.Equivalent d' := by
  have hs : ∀ s : List (TangleEnd κ), s.map (Prod.map _root_.id _root_.id) = s := fun s => by simp
  exact equivalent_congr (hs s) (hs t) ((map_mapColours_id _).trans he)
    ((map_mapColours_id _).trans he') (h.mapColours (Coupon' := K) _root_.id noBox)

/-- The class of a sliced diagram with coupons is that of a diagram without coupons. -/
def IsPlain {A B : DiagramCategory κ K} (m : A ⟶ B) : Prop :=
  ∃ (e : SlicedTangle κ (NoCoupon κ) A.ends B.ends) (d : SlicedTangle κ K A.ends B.ends),
    e.slices.map Slice.liftNoCoupon = d.slices ∧ homMk d = m

variable {A B A' B' D : DiagramCategory κ K}

/-- A word without coupons has a plain class. -/
theorem isPlain_homMk (d : SlicedTangle κ K A.ends B.ends) {w : List (Slice κ (NoCoupon κ))}
    (h : w.map Slice.liftNoCoupon = d.slices) : IsPlain (homMk (X := A) (Y := B) d) :=
  ⟨⟨w, isPath_lift_iff.1 (h ▸ d.isPath)⟩, d, h, rfl⟩

theorem isPlain_eqToHom (h : A = B) : IsPlain (eqToHom h) := by
  subst h
  exact isPlain_homMk (SlicedTangle.id A.ends) (w := []) rfl

theorem IsPlain.comp {m : A ⟶ B} {n : B ⟶ D} (hm : IsPlain m) (hn : IsPlain n) :
    IsPlain (m ≫ n) := by
  obtain ⟨e, d, h, rfl⟩ := hm
  obtain ⟨e', d', h', rfl⟩ := hn
  exact ⟨e.comp e', d.comp d', by simp [h, h'], rfl⟩

theorem IsPlain.tensor {m : A ⟶ B} {n : A' ⟶ B'} (hm : IsPlain m) (hn : IsPlain n) :
    IsPlain (m ⊗ₘ n) := by
  obtain ⟨e, d, h, rfl⟩ := hm
  obtain ⟨e', d', h', rfl⟩ := hn
  exact ⟨e.tensor e', d.tensor d', by
    simp only [SlicedTangle.tensor, slices_comp, slices_whiskerLeft, slices_whiskerRight,
      List.map_append, map_liftNoCoupon_whisker, h, h'], rfl⟩

/-- The inverse of an isomorphism given by a word without coupons, if it is an isomorphism among the
diagrams without coupons. -/
theorem isPlain_inv (i : A ≅ B)
    (j : (⟨A.ends⟩ : DiagramCategory κ (NoCoupon κ)) ≅ ⟨B.ends⟩)
    {e : SlicedTangle κ (NoCoupon κ) A.ends B.ends} {d : SlicedTangle κ K A.ends B.ends}
    (h : e.slices.map Slice.liftNoCoupon = d.slices)
    (hj : j.hom = homMk (X := ⟨A.ends⟩) (Y := ⟨B.ends⟩) e)
    (hi : i.hom = homMk (X := A) (Y := B) d) :
    IsPlain i.inv := by
  obtain ⟨e', he'⟩ : ∃ e', homMk (X := ⟨B.ends⟩) (Y := ⟨A.ends⟩) e' = j.inv :=
    Quotient.exists_rep j.inv
  let d' : SlicedTangle κ K B.ends A.ends := ⟨e'.slices.map Slice.liftNoCoupon,
    isPath_lift_iff.2 e'.isPath⟩
  refine ⟨e', d', rfl, ?_⟩
  have hid := j.hom_inv_id
  rw [hj, ← he'] at hid
  have hc : homMk (X := A) (Y := B) d ≫ homMk (X := B) (Y := A) d' = 𝟙 A :=
    Quotient.sound (equivalent_lift (Quotient.exact hid) (by simp [SlicedTangle.comp, h, d']) rfl)
  rw [← hi] at hc
  exact (Iso.eq_inv_comp i).2 hc |>.trans (Category.comp_id _)

end Plain

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The sliced diagrams of a ribbon tangle have no coupons. -/
theorem isPlain_value : ∀ {X Y : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C X Y),
    IsTangle E → IsPlain (rowsReading.value E)
  | _, _, .id _, _ => isPlain_eqToHom rfl
  | _, _, .comp f g, h => (isPlain_value f h.1).comp (isPlain_value g h.2)
  | _, _, .tensor f g, h => (isPlain_value f h.1).tensor (isPlain_value g h.2)
  | _, _, .struct s, _ => by
    obtain ⟨h, hs⟩ := exists_project_eq_eqToHom (K := BracketedColour C) s
    show IsPlain ((FreeMonoidalCategory.project lineEnd).map s)
    rw [hs]
    exact isPlain_eqToHom h
  | _, _, .crossing X Y, _ => isPlain_homMk _ (map_lift_braidWord true _ _)
  | _, _, .crossingInv X Y, _ => isPlain_homMk _ (map_lift_braidWord false _ _)
  | _, _, .twist _, _ => isPlain_homMk _ (map_lift_twistWord _)
  | _, _, .twistInv X, _ =>
    isPlain_inv (RibbonCategory.twist (rowsReading.row X)) 
      (RibbonCategory.twist (⟨(rowsReading.row X).ends⟩ : DiagramCategory C (NoCoupon C)))
      (e := ⟨twistWord _, isPath_twistWord _⟩) (d := ⟨twistWord _, isPath_twistWord _⟩)
      (map_lift_twistWord _) rfl rfl
  | _, _, .cup V, _ => isPlain_homMk _ (w := [⟨[], .cup (V, true), []⟩]) rfl
  | _, _, .cap V, _ => isPlain_homMk _ (w := [⟨[], .cap (V, false), []⟩]) rfl

/-- **Every ribbon tangle is drawn by a sliced diagram without coupons**, with the same ends and
with the objects themselves as colours, up to isotopy. -/
theorem exists_isotopicB_tangle {X Y : FreeMonoidalCategory (C × Bool)} {E : RibbonDiagramB C X Y}
    (hE : IsTangle E) : ∃ T : SlicedTangle C (NoCoupon C) (ends X) (ends Y),
      IsotopicB (tangle _root_.id (by simp) (by simp) T) E := by
  obtain ⟨e, d, h, hd⟩ := isPlain_value E hE
  refine ⟨e.copy (ends_lineRow X) (ends_lineRow Y), isotopicB_of_rowsValue_eq ?_⟩
  refine (rowsValue_graph _ _ _ _ _).trans (Eq.trans ?_ hd)
  rw [eqToHom_eq_homMk, eqToHom_eq_homMk]
  exact homMk_eq_of_slices ((List.append_nil _).trans ((map_mapColours_id _).trans h))

end Published2.Links.RibbonTangles
