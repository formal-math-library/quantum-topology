/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.ImageLabels
import Canon.DefectTQFT.HQFT.Surgery.Proofs.ArcImage
import Canon.Lemmas.FurtherTheory.GraphHQFT.CouponBraid
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.Moved

/-!
# Images of graphs read along other tracks

A colouring can be read along any tracks.  If a coloured graph is carried into another one, other
tracks on one of them give tracks on the other such that the graph is still carried into it.

## Main definitions

* `FurtherTheory.GraphHQFT.readAlong`: a colouring read along other tracks.
* `FurtherTheory.GraphHQFT.Moved`: one colouring is the other, read along other tracks.

## Main results

* `FurtherTheory.GraphHQFT.Moved.exists_pushforward`, `Moved.exists_pullback`: other tracks are
  carried along images of graphs.
* `FurtherTheory.GraphHQFT.isTwinRelation_moved`: so surgery theories do not see the tracks.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.SurgeryHQFT HQFT
open FieldTheoryResults FieldTheoryResults.SurgeryHQFT ShortProofs.SurgeryHQFT
open FurtherProofs.HQFTComparison (arcImage exists_arcImage inputs_image outputs_image)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

section ReadAlong

variable [PathConnectedSpace X] {W : HQFT.Cobordism.{0} 2} {Γ : SurgeryHQFT.RibbonGraph W}
  {g : C(↥Γ.supportᶜ, X)} (u : SurgeryHQFT.Colouring S φ Γ g) (A : ∀ a, Path x (g (Γ.arcBase a)))
  (T : ∀ c, Path x (g (Γ.couponBase c))) {b : Γ.Arc → G} {ξ : Fin Γ.coupons → G}
  (hb : ∀ a, φ (FundamentalGroup.Concat.mk ((A a).trans (u.arcTrack a).symm)) = b a)
  (hξ : ∀ c, φ (FundamentalGroup.Concat.mk ((T c).trans (u.couponTrack c).symm)) = ξ c)
  {V : Γ.Arc → C} (κ : ∀ a, V a ≅ (S.action.F (b a)).obj (u.colour a))

omit [PathConnectedSpace X] in
/-- The labels of the inputs along other tracks. -/
theorem ofFn_inputs (b : Γ.Arc → G) (ξ : Fin Γ.coupons → G) (c : Fin Γ.coupons) :
    (List.ofFn fun i => (ξ c * u.inElem c i * (b ⟨c, i⟩)⁻¹, (⟨c, i⟩ : Γ.Arc))) =
      ((u.inputs c).map (moveLabel (ξ c))).map (gaugeLabel b) := by
  rw [SurgeryHQFT.Colouring.inputs, List.map_ofFn, List.map_ofFn]
  rfl

omit [PathConnectedSpace X] in
/-- The labels of the outputs along other tracks. -/
theorem ofFn_outputs (b : Γ.Arc → G) (ξ : Fin Γ.coupons → G) (c : Fin Γ.coupons) :
    (List.ofFn fun j => (ξ c * u.outElem c j * (b (Γ.perm.symm ⟨c, j⟩))⁻¹, Γ.perm.symm ⟨c, j⟩)) =
      ((u.outputs c).map (moveLabel (ξ c))).map (gaugeLabel b) := by
  rw [SurgeryHQFT.Colouring.outputs, List.map_ofFn, List.map_ofFn]
  rfl

/-- **A colouring read along other tracks**, with colours isomorphic to the moved ones. -/
def readAlong : SurgeryHQFT.Colouring S φ Γ g where
  arcTrack := A
  couponTrack := T
  degree a := b a * u.degree a * (b a)⁻¹
  degree_eq a := by
    obtain ⟨γ, hγ⟩ := exists_tethers (x := x)
    refine ⟨_, (armCurve a).map g.continuous, (meridianCurve a).map g.continuous,
      fun s => ⟨(armCurve a s).2, rfl⟩, fun s => ⟨(meridianCurve a s).2, rfl⟩, ?_⟩
    show trackDegree φ g A a = _
    rw [← trackDegree_colouring u γ hγ a, trackDegree_eq g _ γ hγ, trackDegree_eq g _ γ hγ, ← hb,
      pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_symm]
    group
  colour := V
  colour_mem a :=
    have := S.grading.isClosedUnderIsomorphisms (b a * u.degree a * (b a)⁻¹)
    ObjectProperty.prop_of_iso _ (κ a).symm (S.map_component _ _ _ (u.colour_mem a))
  inElem c i := ξ c * u.inElem c i * (b ⟨c, i⟩)⁻¹
  inElem_eq c i := by
    obtain ⟨γ, hγ⟩ := exists_tethers (x := x)
    refine ⟨(inCurve c i).map g.continuous, fun s => ⟨(inCurve c i s).2, rfl⟩, ?_⟩
    show trackIn φ g A T c i = _
    rw [← trackIn_colouring u γ hγ c i, trackIn_eq g _ _ γ hγ, trackIn_eq g _ _ γ hγ, ← hb, ← hξ,
      pathClass_of_loop φ γ hγ, pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans,
      pathClass_symm, pathClass_symm]
    group
  outElem c j := ξ c * u.outElem c j * (b (Γ.perm.symm ⟨c, j⟩))⁻¹
  outElem_eq c j := by
    obtain ⟨γ, hγ⟩ := exists_tethers (x := x)
    refine ⟨_, (outCurve c j).map g.continuous, (arcCurve c j).map g.continuous,
      fun s => ⟨(outCurve c j s).2, rfl⟩, fun s => ⟨(arcCurve c j s).2, rfl⟩, ?_⟩
    show trackOut φ g A T c j = _
    rw [← trackOut_colouring u γ hγ c j, trackOut_eq g _ _ γ hγ c j rfl,
      trackOut_eq g _ _ γ hγ c j rfl, ← hb, ← hξ, pathClass_of_loop φ γ hγ,
      pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans, pathClass_symm, pathClass_symm]
    group
  hom c := (gaugeRowIsoOf S κ (ofFn_inputs u b ξ c)).hom ≫ movedHom S u.colour (ξ c) (u.hom c) ≫
    (gaugeRowIsoOf S κ (ofFn_outputs u b ξ c)).inv

/-- The colouring read along other tracks is the given one. -/
theorem isMoved_readAlong : IsMoved u (readAlong u A T hb hξ κ) b ξ κ where
  arc_eq := hb
  coupon_eq := hξ
  hom_eq c := ⟨ofFn_inputs u b ξ c, ofFn_outputs u b ξ c, by
    have key : ∀ {A B E F : C} (i : A ≅ B) (f : B ⟶ E) (o : F ≅ E),
        (i.hom ≫ f ≫ o.inv) ≫ o.hom = i.hom ≫ f := by simp
    exact key _ _ _⟩

end ReadAlong

section Unit

variable {ι : Type} (V : ι → C)

/-- A morphism moved by the neutral element. -/
theorem movedHom_one {r r' : List (G × ι)} (f : rowObj S V r ⟶ rowObj S V r') :
    movedHom S V 1 f = eqToHom (congrArg (rowObj S V) (map_moveLabel_one r)) ≫ f ≫
      eqToHom (congrArg (rowObj S V) (map_moveLabel_one r')).symm := by
  have hi : (rowMoveIso S V 1 r').inv = S.action.unitIso.hom.app (rowObj S V r') ≫
      eqToHom (congrArg (rowObj S V) (map_moveLabel_one r')).symm := by
    rw [← cancel_epi (rowMoveIso S V 1 r').hom, Iso.hom_inv_id, rowMoveIso_one]
    simp
  rw [movedHom, rowMoveIso_one, hi]
  simp

/-- The comparison of a row with the colours moved by the neutral element. -/
theorem gaugeRowIso_one : ∀ (r : List (G × ι)) (h : r.map (gaugeLabel fun _ => 1) = r),
    (gaugeRowIso S (V := V) (b := fun _ => 1) (fun a => (S.action.unitIso.app (V a)).symm) r).hom =
      eqToHom (congrArg (rowObj S V) h)
  | [], _ => rfl
  | a :: r, h => by
    have hr : r.map (gaugeLabel fun _ => 1) = r := (List.cons.inj h).2
    have ha : a.1 * 1⁻¹ = a.1 := congrArg Prod.fst (List.cons.inj h).1
    have ih := gaugeRowIso_one r hr
    have hm : (gaugeIso S (inv_mul_cancel_right a.1 1) (S.action.unitIso.app (V a.2)).symm).hom =
        eqToHom (congrArg (fun m => (S.action.F m).obj (V a.2)) ha) := by
      simp only [gaugeIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv,
        Iso.app_hom, eqToIso.hom, GroupAction.γ_app_one, Category.assoc, eqToHom_trans]
      rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
      simp
    have key : ∀ {A A' B B' : C} (e : A = A') (e' : B = B') (e'' : A ⊗ B = A' ⊗ B') (f : A ⟶ A')
        (g : B ⟶ B'), f = eqToHom e → g = eqToHom e' → (f ⊗ₘ g) = eqToHom e'' := by
      rintro A _ B _ rfl rfl _ _ _ rfl rfl
      simp
    exact key _ _ _ _ _ hm ih

end Unit

/-- The colouring `u'` is `u`, read along other tracks. -/
def Moved {W : HQFT.Cobordism.{0} 2} {Γ : SurgeryHQFT.RibbonGraph W} {g : C(↥Γ.supportᶜ, X)}
    (u u' : SurgeryHQFT.Colouring S φ Γ g) : Prop :=
  ∃ b ξ κ, IsMoved u u' b ξ κ

/-- A colouring is itself, read along tracks that are homotopic to the old ones. -/
theorem Moved.of_tracks [PathConnectedSpace X] {W : HQFT.Cobordism.{0} 2}
    {Γ : SurgeryHQFT.RibbonGraph W} {g : C(↥Γ.supportᶜ, X)} (u : SurgeryHQFT.Colouring S φ Γ g)
    {A : ∀ a, Path x (g (Γ.arcBase a))} {T : ∀ c, Path x (g (Γ.couponBase c))}
    (hA : ∀ a, (A a).Homotopic (u.arcTrack a)) (hT : ∀ c, (T c).Homotopic (u.couponTrack c))
    (h₁ h₂ h₃) : Moved u { u with
      arcTrack := A, couponTrack := T, degree_eq := h₁, inElem_eq := h₂, outElem_eq := h₃ } := by
  have h1 : ∀ {y : X} {p q : Path x y} (_ : p.Homotopic q),
      φ (FundamentalGroup.Concat.mk (p.trans q.symm)) = 1 := fun {y p q} h => by
    obtain ⟨γ, hγ⟩ := exists_tethers (x := x)
    rw [pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_symm, pathClass_congr φ γ h,
      mul_inv_cancel]
  have hl : ∀ r : List (G × Γ.Arc), r.map (gaugeLabel fun _ => 1) = r := fun r => by
    have h : (gaugeLabel fun _ => 1 : G × Γ.Arc → G × Γ.Arc) = id :=
      funext fun a => Prod.ext (by simp [gaugeLabel]) rfl
    rw [h, List.map_id]
  have hr : ∀ r : List (G × Γ.Arc), r = (r.map (moveLabel 1)).map (gaugeLabel fun _ => 1) :=
    fun r => by rw [hl, map_moveLabel_one]
  have hi : ∀ r : List (G × Γ.Arc), (gaugeRowIsoOf S (V := u.colour)
      (fun a => (S.action.unitIso.app (u.colour a)).symm) (hr r)).hom =
        eqToHom (congrArg (rowObj S u.colour) (map_moveLabel_one r)).symm := fun r => by
    rw [gaugeRowIsoOf, Iso.trans_hom, gaugeRowIso_one u.colour _ (hl _)]
    simp
  refine ⟨fun _ => 1, fun _ => 1, fun a => (S.action.unitIso.app (u.colour a)).symm,
    fun a => h1 (hA a), fun c => h1 (hT c), fun c => ⟨hr _, hr _, ?_⟩⟩
  have key : ∀ {A A' B B' : C} (f : A ⟶ B) (e : A' = A) (e' : B' = B),
      f ≫ eqToHom e'.symm = eqToHom e.symm ≫ eqToHom e ≫ f ≫ eqToHom e'.symm := by simp
  refine (congrArg (u.hom c ≫ ·) (hi (u.outputs c))).trans (Eq.trans ?_
    (congrArg (· ≫ movedHom S u.colour 1 (u.hom c)) (hi (u.inputs c))).symm)
  exact (key (u.hom c) (congrArg (rowObj S u.colour) (map_moveLabel_one (u.inputs c)))
    (congrArg (rowObj S u.colour) (map_moveLabel_one (u.outputs c)))).trans
      (congrArg (_ ≫ ·)
        (movedHom_one (r := u.inputs c) (r' := u.outputs c) u.colour (u.hom c)).symm)

/-- A colouring is itself, read along its tracks. -/
theorem Moved.refl [PathConnectedSpace X] {W : HQFT.Cobordism.{0} 2} {Γ : SurgeryHQFT.RibbonGraph W}
    {g : C(↥Γ.supportᶜ, X)} (u : SurgeryHQFT.Colouring S φ Γ g) : Moved u u :=
  Moved.of_tracks u (fun _ => .refl _) (fun _ => .refl _) u.degree_eq u.inElem_eq u.outElem_eq

section Image

variable {P Q : Filling S φ} {j : P.bare.W → Q.bare.W} (F : P.GraphImage Q j)

/-- Comparisons of rows for the same data are equal. -/
theorem heq_gaugeRowIsoOf {ι : Type} {b b' : ι → G} {V V' U U' : ι → C}
    {κ : ∀ a, V' a ≅ (S.action.F (b a)).obj (V a)} {κ' : ∀ a, U' a ≅ (S.action.F (b' a)).obj (U a)}
    (hb : b = b') (hV : V = U) (hV' : V' = U') (hκ : ∀ a, HEq (κ a) (κ' a))
    {r r' t t' : List (G × ι)} (hr : r = t) (hr' : r' = t') (h : r' = r.map (gaugeLabel b))
    (h' : t' = t.map (gaugeLabel b')) :
    HEq (gaugeRowIsoOf S κ h).hom (gaugeRowIsoOf S κ' h').hom := by
  subst hb hV hV' hr hr'
  obtain rfl : κ = κ' := funext fun a => eq_of_heq (hκ a)
  rfl

/-- Elements between tracks with the same values are equal. -/
theorem mk_trans_symm_congr {y y' : X} {p q : Path x y} {p' q' : Path x y'} (hp : ∀ s, p s = p' s)
    (hq : ∀ s, q s = q' s) : FundamentalGroup.Concat.mk (p.trans q.symm) =
      FundamentalGroup.Concat.mk (p'.trans q'.symm) := by
  obtain rfl : y = y' := p.target.symm.trans ((hp 1).trans p'.target)
  rw [Path.ext (funext hp), Path.ext (funext hq)]

include F in
/-- **A graph read along other tracks is carried** into the one that is read along the same
tracks. -/
theorem exists_graphImage_moved [PathConnectedSpace X] {u : SurgeryHQFT.Colouring S φ P.graph P.map}
    {t : SurgeryHQFT.Colouring S φ Q.graph Q.map} {b : P.graph.Arc → G}
    {ξ : Fin P.graph.coupons → G}
    {κ : ∀ a, u.colour a ≅ (S.action.F (b a)).obj (P.colouring.colour a)} {b' : Q.graph.Arc → G}
    {ξ' : Fin Q.graph.coupons → G}
    {κ' : ∀ a, t.colour a ≅ (S.action.F (b' a)).obj (Q.colouring.colour a)}
    (h : IsMoved P.colouring u b ξ κ) (h' : IsMoved Q.colouring t b' ξ' κ')
    (harc : ∀ a s, t.arcTrack (arcImage F a) s = u.arcTrack a s)
    (hcoupon : ∀ c s, t.couponTrack (F.index c) s = u.couponTrack c s)
    (hcolour : ∀ a, t.colour (arcImage F a) = u.colour a)
    (hκ : ∀ a, HEq (κ' (arcImage F a)) (κ a)) :
    ∃ F' : (withColouring P u).GraphImage (withColouring Q t) j, F'.index = F.index := by
  have hb : ∀ a, b' (arcImage F a) = b a := fun a => by
    rw [← h.arc_eq, ← h'.arc_eq]
    exact congrArg φ (mk_trans_symm_congr (harc a) (F.arcTrack_eq a))
  have hξ : ∀ c, ξ' (F.index c) = ξ c := fun c => by
    rw [← h.coupon_eq, ← h'.coupon_eq]
    exact congrArg φ (mk_trans_symm_congr (hcoupon c) (F.couponTrack_eq c))
  refine ⟨{
    index := F.index
    index_injective := F.index_injective
    size_eq := F.size_eq
    perm_eq := F.perm_eq
    coupon_eq := F.coupon_eq
    arc_eq := F.arc_eq
    map_eq := F.map_eq
    arcTrack_eq := harc
    couponTrack_eq := hcoupon
    colour_eq := hcolour
    hom_eq := fun c => ?_ }, rfl⟩
  let e := arcImage F
  obtain ⟨hin, hout, hc⟩ := h.hom_eq c
  have hm := h'.hom_eq (F.index c)
  rw [hξ c] at hm
  obtain ⟨hin', hout', hc'⟩ := hm
  have hbe : (fun a => b' (e a)) = b := funext hb
  have hV : (fun a => Q.colouring.colour (e a)) = P.colouring.colour := funext F.colour_eq
  have hV' : (fun a => t.colour (e a)) = u.colour := funext hcolour
  have row : ∀ r : List (G × P.graph.Arc),
      (((r.map (Prod.map id e)).map (moveLabel (ξ c))).map (gaugeLabel b')) =
        ((r.map (moveLabel (ξ c))).map (gaugeLabel b)).map (Prod.map id e) := fun r => by
    rw [← hbe]
    simp [Function.comp_def, moveLabel, gaugeLabel]
  have hmove : ∀ r : List (G × P.graph.Arc), (r.map (Prod.map id e)).map (moveLabel (ξ c)) =
      (r.map (moveLabel (ξ c))).map (Prod.map id e) := fun r => by
    simp [Function.comp_def, moveLabel]
  have hin₀ : t.inputs (F.index c) = (u.inputs c).map (Prod.map id e) := by
    rw [hin', inputs_image F, row, hin]
  have hout₀ : t.outputs (F.index c) = (u.outputs c).map (Prod.map id e) := by
    rw [hout', outputs_image F, row, hout]
  have hiso : ∀ {r r' : List (G × Q.graph.Arc)} {s s' : List (G × P.graph.Arc)}
      (_ : r = s.map (Prod.map id e)) (_ : r' = s'.map (Prod.map id e))
      (q : r' = r.map (gaugeLabel b')) (q' : s' = s.map (gaugeLabel b)),
      HEq (gaugeRowIsoOf S κ' q).hom (gaugeRowIsoOf S κ q').hom := by
    intro r r' s s' hr hr' q q'
    exact (heq_gaugeRowIsoOf_rename κ' e hr' hr q (hbe ▸ q')).trans
      (heq_gaugeRowIsoOf hbe hV hV' hκ rfl rfl _ _)
  have key : ∀ {A A' B B' E E' H H' : C} (hA : A = A') (hB : B' = B) (_ : E = E') (_ : H = H')
      {p : A ⟶ B} {p' : A' ⟶ B'} {i : A ≅ E} {i' : A' ≅ E'} {o : B ≅ H} {o' : B' ≅ H'}
      {m : E ⟶ H} {m' : E' ⟶ H'}, HEq i.hom i'.hom → HEq o.hom o'.hom → HEq m m' →
      p ≫ o.hom = i.hom ≫ m → p' ≫ o'.hom = i'.hom ≫ m' →
      p = eqToHom hA ≫ p' ≫ eqToHom hB := by
    rintro A _ B _ E _ H _ rfl rfl rfl rfl p p' i i' o o' m m' hi ho hm h h'
    rw [← eq_of_heq hi, ← eq_of_heq hm, ← h, ← eq_of_heq ho, cancel_mono] at h'
    simp [h']
  have hobj : ∀ {V : Q.graph.Arc → C} {V' : P.graph.Arc → C} (_ : (fun a => V (e a)) = V')
      {r : List (G × Q.graph.Arc)} {r' : List (G × P.graph.Arc)} (_ : r = r'.map (Prod.map id e)),
      rowObj S V r = rowObj S V' r' := by
    rintro V _ rfl _ r' rfl
    exact rowObj_map S V e r'
  have hhom : HEq (Q.colouring.hom (F.index c)) (P.colouring.hom c) := by
    obtain ⟨q, q', hq⟩ := F.hom_eq c
    rw [hq]
    simp
  exact ⟨hobj hV' hin₀, (hobj hV' hout₀).symm, key (hobj hV' hin₀) (hobj hV' hout₀).symm
    (hobj hV (by rw [inputs_image F, hmove])) (hobj hV (by rw [outputs_image F, hmove]))
    (hiso (by rw [inputs_image F, hmove]) hin₀ hin' hin)
    (hiso (by rw [outputs_image F, hmove]) hout₀ hout' hout)
    (heq_movedMap S _ e F.colour_eq _ _ _ (inputs_image F c) (outputs_image F c) _ _ hhom)
    hc' hc⟩

include F in
/-- The map has the same value at the base points of an arc and of its image. -/
theorem map_arcBase_image (a : P.graph.Arc) :
    Q.map (Q.graph.arcBase (arcImage F a)) = P.map (P.graph.arcBase a) := by
  have h := F.arcTrack_eq a 1
  rwa [Path.target, Path.target] at h

include F in
/-- The map has the same value at the base points of a coupon and of its image. -/
theorem map_couponBase_image (c : Fin P.graph.coupons) :
    Q.map (Q.graph.couponBase (F.index c)) = P.map (P.graph.couponBase c) := by
  have h := F.couponTrack_eq c 1
  rwa [Path.target, Path.target] at h

/-- An isomorphism to a moved object, for an equal object. -/
theorem heq_trans_mapIso (a : G) {Y Z Z' : C} (h : Z = Z') (i : Y ≅ (S.action.F a).obj Z) :
    HEq i (i ≪≫ (S.action.F a).mapIso (eqToIso h)) := by
  subst h
  simp

variable [PathConnectedSpace X]

include F in
/-- **Other tracks of a graph give tracks of a graph that is carried into it.** -/
theorem Moved.exists_pullback {t : SurgeryHQFT.Colouring S φ Q.graph Q.map}
    (h : Moved Q.colouring t) :
    ∃ u, Moved P.colouring u ∧
      ∃ F' : (withColouring P u).GraphImage (withColouring Q t) j, F'.index = F.index := by
  obtain ⟨b, ξ, κ, h⟩ := h
  let A : ∀ a, Path x (P.map (P.graph.arcBase a)) := fun a =>
    (t.arcTrack (arcImage F a)).cast rfl (map_arcBase_image F a).symm
  let T : ∀ c, Path x (P.map (P.graph.couponBase c)) := fun c =>
    (t.couponTrack (F.index c)).cast rfl (map_couponBase_image F c).symm
  have hA : ∀ a, φ (FundamentalGroup.Concat.mk ((A a).trans (P.colouring.arcTrack a).symm)) =
      b (arcImage F a) := fun a => by
    rw [← h.arc_eq]
    exact congrArg φ (mk_trans_symm_congr (fun _ => rfl) fun s => (F.arcTrack_eq a s).symm)
  have hT : ∀ c, φ (FundamentalGroup.Concat.mk ((T c).trans (P.colouring.couponTrack c).symm)) =
      ξ (F.index c) := fun c => by
    rw [← h.coupon_eq]
    exact congrArg φ (mk_trans_symm_congr (fun _ => rfl) fun s => (F.couponTrack_eq c s).symm)
  exact ⟨readAlong P.colouring A T hA hT fun a =>
      κ (arcImage F a) ≪≫ (S.action.F _).mapIso (eqToIso (F.colour_eq a)),
    ⟨_, _, _, isMoved_readAlong ..⟩, exists_graphImage_moved F (isMoved_readAlong ..) h
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) fun a => heq_trans_mapIso _ _ _⟩

omit F in
/-- **Other tracks of the parts of a graph give tracks of the graph.** -/
theorem Moved.exists_pushforward {ι : Type} {P : ι → Filling S φ} {j : ∀ i, (P i).bare.W → Q.bare.W}
    (F : ∀ i, (P i).GraphImage Q (j i))
    (hF : Function.Bijective fun p : Σ i, Fin (P i).graph.coupons => (F p.1).index p.2)
    {u : ∀ i, SurgeryHQFT.Colouring S φ (P i).graph (P i).map}
    (h : ∀ i, Moved (P i).colouring (u i)) :
    ∃ t, Moved Q.colouring t ∧ ∀ i,
      ∃ F' : (withColouring (P i) (u i)).GraphImage (withColouring Q t) (j i),
        F'.index = (F i).index := by
  choose b ξ κ h using h
  have hF' : Function.Bijective fun p : Σ i, (P i).graph.Arc => arcImage (F p.1) p.2 := by
    refine ⟨?_, fun a => ?_⟩
    · rintro ⟨i, c, l⟩ ⟨i', c', l'⟩ e
      have e' := @hF.1 ⟨i, c⟩ ⟨i', c'⟩ (congrArg Sigma.fst e)
      obtain rfl : i = i' := congrArg Sigma.fst e'
      exact congrArg (Sigma.mk i) (arcImage_injective (F i) e)
    · obtain ⟨⟨i, c⟩, hc⟩ := hF.2 a.1
      obtain ⟨a', ha'⟩ := exists_arcImage (F i) a ⟨c, hc⟩
      exact ⟨⟨i, a'⟩, ha'⟩
  let K := Equiv.ofBijective _ hF
  let E := Equiv.ofBijective _ hF'
  have hE : ∀ a, arcImage (F (E.symm a).1) (E.symm a).2 = a := E.apply_symm_apply
  have hK : ∀ c, (F (K.symm c).1).index (K.symm c).2 = c := K.apply_symm_apply
  let A : ∀ a, Path x (Q.map (Q.graph.arcBase a)) := fun a =>
    ((u (E.symm a).1).arcTrack (E.symm a).2).cast rfl (by
      rw [← map_arcBase_image (F _), hE])
  let T : ∀ c, Path x (Q.map (Q.graph.couponBase c)) := fun c =>
    ((u (K.symm c).1).couponTrack (K.symm c).2).cast rfl (by
      rw [← map_couponBase_image (F _), hK])
  have hA : ∀ a, φ (FundamentalGroup.Concat.mk ((A a).trans (Q.colouring.arcTrack a).symm)) =
      b (E.symm a).1 (E.symm a).2 := fun a => by
    rw [← (h _).arc_eq]
    refine congrArg φ (mk_trans_symm_congr (fun _ => rfl) fun s => ?_)
    rw [← (F _).arcTrack_eq]
    exact congrArg (fun a => Q.colouring.arcTrack a s) (hE a).symm
  have hT : ∀ c, φ (FundamentalGroup.Concat.mk ((T c).trans (Q.colouring.couponTrack c).symm)) =
      ξ (K.symm c).1 (K.symm c).2 := fun c => by
    rw [← (h _).coupon_eq]
    refine congrArg φ (mk_trans_symm_congr (fun _ => rfl) fun s => ?_)
    rw [← (F _).couponTrack_eq]
    exact congrArg (fun c => Q.colouring.couponTrack c s) (hK c).symm
  have hcol : ∀ a, (P (E.symm a).1).colouring.colour (E.symm a).2 = Q.colouring.colour a :=
    fun a => ((F _).colour_eq _).symm.trans (congrArg Q.colouring.colour (hE a))
  refine ⟨readAlong Q.colouring A T hA hT fun a =>
      κ (E.symm a).1 (E.symm a).2 ≪≫ (S.action.F _).mapIso (eqToIso (hcol a)),
    ⟨_, _, _, isMoved_readAlong ..⟩, fun i => ?_⟩
  have hEs : ∀ a, E.symm (arcImage (F i) a) = ⟨i, a⟩ := fun a => E.symm_apply_apply ⟨i, a⟩
  have hKs : ∀ c, K.symm ((F i).index c) = ⟨i, c⟩ := fun c => K.symm_apply_apply ⟨i, c⟩
  refine exists_graphImage_moved (F i) (h i) (isMoved_readAlong ..) (fun a s => ?_) (fun c s => ?_)
    (fun a => ?_) fun a => ?_
  · exact congrArg (fun p : Σ i, (P i).graph.Arc => (u p.1).arcTrack p.2 s) (hEs a)
  · exact congrArg (fun p : Σ i, Fin (P i).graph.coupons => (u p.1).couponTrack p.2 s) (hKs c)
  · exact congrArg (fun p : Σ i, (P i).graph.Arc => (u p.1).colour p.2) (hEs a)
  · refine (heq_trans_mapIso _ _ _).symm.trans ?_
    exact congr_arg_heq (fun p : Σ i, (P i).graph.Arc => κ p.1 p.2) (hEs a)

end Image

/-- **Reading a coloured graph along other tracks** passes to glued fillings, to disjoint unions
and to their parts, and keeps the values of surgery presentations. -/
theorem isTwinRelation_moved [PathConnectedSpace X] [RightRigidCategory C] [PivotalCategoryB C] :
    IsTwinRelation fun (P : Filling S φ) u => Moved P.colouring u where
  refl P := Moved.refl _
  glue {P Q j} F hF u h := by
    obtain ⟨t, ht, h'⟩ := Moved.exists_pushforward (ι := Unit) (fun _ => F)
      ⟨fun a b e => Sigma.ext rfl (heq_of_eq (hF.1 e)), fun c => by
        obtain ⟨c', rfl⟩ := hF.2 c
        exact ⟨⟨(), c'⟩, rfl⟩⟩ fun _ => h
    exact ⟨t, ht, h' ()⟩
  union {P P' Q i j} F F' hF u u' h h' := by
    let R : Bool → Filling S φ := fun b => Bool.rec P' P b
    let m : ∀ b, (R b).bare.W → Q.bare.W := fun b => Bool.rec j i b
    let K : ∀ b, (R b).GraphImage Q (m b) := fun b => Bool.rec F' F b
    let v : ∀ b, SurgeryHQFT.Colouring S φ (R b).graph (R b).map := fun b => Bool.rec u' u b
    have hK : Function.Bijective fun p : Σ b, Fin (R b).graph.coupons => (K p.1).index p.2 := by
      have hd := fun c c' (e : F.index c = F'.index c') =>
        disjoint_left.1 hF.disjoint (mem_range_self c) ⟨c', e.symm⟩
      refine ⟨?_, fun c => ?_⟩
      · rintro ⟨b | b, c⟩ ⟨b' | b', c'⟩ e
        · exact congrArg (Sigma.mk false) (F'.index_injective e)
        · exact (hd _ _ e.symm).elim
        · exact (hd _ _ e).elim
        · exact congrArg (Sigma.mk true) (F.index_injective e)
      · rcases (Set.ext_iff.1 hF.sup_eq_top c).2 trivial with ⟨c, rfl⟩ | ⟨c, rfl⟩
        exacts [⟨⟨true, c⟩, rfl⟩, ⟨⟨false, c⟩, rfl⟩]
    obtain ⟨t, ht, hv⟩ := Moved.exists_pushforward (u := v) K hK fun b => Bool.rec h' h b
    exact ⟨t, ht, hv true, hv false⟩
  part F F' _ t h := by
    obtain ⟨u, hu, hF⟩ := Moved.exists_pullback F h
    obtain ⟨u', hu', hF'⟩ := Moved.exists_pullback F' h
    exact ⟨u, u', hu, hu', hF, hF'⟩
  presentation P u h Q := by
    obtain ⟨b, ξ, κ, h⟩ := h
    exact ⟨h.presentation Q, rfl, h.value_presentation Q⟩

end FurtherTheory.GraphHQFT

end
