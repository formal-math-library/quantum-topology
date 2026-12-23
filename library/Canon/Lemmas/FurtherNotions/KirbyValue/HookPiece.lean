/-
The value of a piece with one coupon, read at any of its legs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.Pieces

/-!
# The number of strands on the left of a coupon

A piece of a planar ribbon graph has one coupon and no horizontal point.  The place of any leg of
the coupon among the ends of the piece tells the number of strands on the left of the coupon.

## Main results

* `FurtherNotions.KirbyValue.planarValue_eq_coupon`: the value of the piece.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TangleB.RibbonCat Autonomous
  Autonomous.WordCat DefectTQFT.FrobeniusNetwork

universe v u

noncomputable section

namespace FurtherNotions.KirbyValue

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {B B' X Y : Boundary C} {T : Diagram X Y} {D : Diagram B B'} {a b : ℝ}

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **A piece with one coupon and without horizontal points**, of which the number of strands on
the left of the coupon is told by any leg. -/
theorem planarValue_eq_coupon (hθ : TensorCat.IsRibbon θ) (h : IsPiece T D a b)
    (hD : D.IsFlat) (hab : a < b)
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc a b →
      (deriv (D.strand r) s).2.2 ≠ 0)
    {c₀ : Fin D.graph.coupons} (hin : ∀ q ∈ unitSquare, (D.plaque c₀ q).2.2 ∈ Ioo a b)
    (honly : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∈ Icc a b → c = c₀)
    (hrect : ∃ l r lo hi : ℝ, l < r ∧ lo < hi ∧
      ∀ q ∈ unitSquare, D.plaque c₀ q = (1 / 2, l + (r - l) * q.1, lo + (hi - lo) * q.2))
    (hX : X.IsCentred) (hY : Y.IsCentred) (top : Bool)
    {xs : List (Fin D.graph.ribbons × ℝ)} (hxs : D.IsCrossingList (if top then b else a) xs)
    (hlist : (if top then Y else X).pointList = xs.map fun p =>
      (((1 / 2 : ℝ), (D.strand p.1 p.2).2.1), ((1 : ℝ), (0 : ℝ)), D.crossEnd p))
    {p₀ : Fin D.graph.ribbons × Bool} {qs ps : List (Fin D.graph.ribbons × Bool)}
    (hp₀ : D.graph.legs c₀ top = qs ++ p₀ :: ps) (L M M' R : List (C × Bool))
    (hleg : ∀ i (h : i < xs.length), (xs[i]).1 = p₀.1 → i = L.length + qs.length)
    (hM : M.length = (D.graph.legs c₀ false).length)
    (hM' : M'.length = (D.graph.legs c₀ true).length)
    (hXw : X.colWord = L ++ (M ++ R)) (hYw : Y.colWord = L ++ (M' ++ R))
    (g : tensorList (M.map signedObj) ⟶ tensorList (M'.map signedObj))
    (hg : Arrow.mk g = Arrow.mk (D.colouring.coupon c₀)) :
    planarValue hθ T hX hY = (castIso signedObj hXw).hom ≫
      listWhiskerLeft signedObj L ((appIso signedObj M R).hom ≫
        ((tensorListIso signedObj M).inv ≫ g ≫ (tensorListIso signedObj M').hom) ▷
          listObj signedObj R ≫ (appIso signedObj M' R).inv) ≫ (castIso signedObj hYw).inv := by
  obtain ⟨T', hfig, hu, h1, hmono', hcp⟩ := h.exists_coupon_rising hD.inCentrePlane hab hmono
    hin honly hrect ⟨top, by rw [hp₀]; simp⟩
  have h' : IsPiece T' D a b := by rw [IsPiece, hfig]; exact h
  obtain ⟨Λ⟩ := exists_couponLanes hu h1 hmono'
  obtain ⟨harr, hlegs⟩ := hcp Λ.coupon
  have hb : Λ.below.length = M.length := by
    rw [hM, ← (hlegs false).length_eq, Λ.legs_false, List.length_map]
  have ha : Λ.above.length = M'.length := by
    rw [hM', ← (hlegs true).length_eq, Λ.legs_true, List.length_map]
  -- the leg tells the number of strands on the left
  have hleft : Λ.lefts.length = L.length := by
    set legs := if top then Λ.above else Λ.below with hlegsdef
    have hF := hlegs top
    rw [show T'.graph.legs Λ.coupon top = legs.map (fun r => (r, !top)) by
      cases top <;> [exact Λ.legs_false; exact Λ.legs_true], hp₀] at hF
    have hk : qs.length < legs.length := by
      have := hF.length_eq
      simp at this
      omega
    have hface : Λ.face top = Λ.lefts ++ (legs ++ Λ.rights) := List.append_assoc _ _ _
    have hlen : (if top then Y else X).colWord.length = (Λ.face top).length := by
      rw [Λ.colWord_face hu hX hY top, List.length_map]
    have hxl : xs.length = (Λ.face top).length := by
      rw [← hlen, Boundary.colWord, List.length_map, hlist, List.length_map]
    have hn : Λ.lefts.length + qs.length < (Λ.face top).length := by
      simp [hface]
      omega
    set ρ := legs[qs.length] with hρ
    have hget : (Λ.face top)[Λ.lefts.length + qs.length] = ρ := by
      simp only [hface]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      simp [hρ]
    obtain ⟨e, he⟩ := (Λ.mem_face_iff top ρ).1 (hget ▸ List.getElem_mem hn)
    obtain ⟨r', hr'⟩ := h'.exists_ribbon hab ρ
    have hpt : (T'.strand ρ (level e)).2 = edgePoints (if top then Y else X) top
        ⟨Λ.lefts.length + qs.length, by rw [hlen]; exact hn⟩ := by
      rw [Λ.strand_eq ρ _ (by cases e <;> simp [level]), he]
      simp [edgePoints, Λ.pointList_face hu hX hY top, hget]
    have hn' : Λ.lefts.length + qs.length < xs.length := by rw [hxl]; exact hn
    refine Nat.add_right_cancel (hleg _ hn'
      ((ribbon_eq_of_edgePoint hab hD top hxs hlist hr' hn' hpt).trans ?_))
    obtain ⟨hs, -⟩ := List.Forall₂.get hF (i := qs.length) (by simpa using hk) (by simp)
    simp only [List.get_eq_getElem, List.getElem_map, ← hρ] at hs
    rw [List.getElem_append_right le_rfl] at hs
    simp only [Nat.sub_self, List.getElem_cons_zero] at hs
    obtain ⟨s', hs', e'⟩ := hr' (level !top) (by cases top <;> simp [level])
    exact (D.strand_injective r' p₀.1 s' (level p₀.2) hs'
      (by cases p₀.2 <;> simp [level]) (scaleHeight_injective hab (e'.symm.trans hs))).1
  have hX' := (Λ.colWord_face_split hu hX hY).1
  have hY' := (Λ.colWord_face_split hu hX hY).2
  obtain ⟨el, e₁⟩ := List.append_inj (hX'.symm.trans hXw) (by simpa using hleft)
  obtain ⟨em, er⟩ := List.append_inj e₁ (by simpa using hb)
  obtain ⟨-, e₂⟩ := List.append_inj (hY'.symm.trans hYw) (by simpa using hleft)
  obtain ⟨en, -⟩ := List.append_inj e₂ (by simpa using ha)
  rw [planarValue, ← Diagram.presentedVal_eq_of_figure_eq hθ hX hY hfig, ← planarValue]
  have key : ∀ {P P' Q Q' : C} (eP : P' = P) (eQ : Q = Q') (f : P ⟶ Q),
      Arrow.mk (eqToHom eP ≫ f ≫ eqToHom eQ) = Arrow.mk f := by
    intro P P' Q Q' eP eQ f
    subst eP eQ
    simp
  have eP := congrArg (fun w : List (C × Bool) => tensorList (w.map signedObj)) em
  have eQ := congrArg (fun w : List (C × Bool) => tensorList (w.map signedObj)) en.symm
  exact (Λ.planarValue_eq hθ hu hX hY hmono' (eqToHom eP ≫ g ≫ eqToHom eQ)
    ((key eP eQ g).trans (hg.trans harr.symm))).trans
      (whiskered_congr _ g el em en er (key eP eQ g) _ _ _ _)

end FurtherNotions.KirbyValue

end
