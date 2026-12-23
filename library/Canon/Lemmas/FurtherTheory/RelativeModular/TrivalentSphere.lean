/-
Trivalent-ambidextrous pairs by the cutting presentations of trivalent graphs on the sphere.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.TrivalentTheta
import Canon.Lemmas.PlaneMaps.SameGraph

/-!
# Trivalent-ambidextrous pairs and trivalent graphs on the sphere

For a trivalent-ambidextrous pair all cutting presentations of a connected trivalent graph on the
sphere give the same number: the cuts of one drawing do, as any two of its points are joined, and a
move between two drawings of the graph keeps the number of some cut. This is the definition of these
pairs in the literature.

## Main results

* `FurtherTheory.IsTrivalentAmbidextrous.cutValue_eq_of_sameGraph`: the number of a connected
  trivalent graph.
* `FurtherTheory.isTrivalentAmbidextrous_iff_sameGraph`: the definition by all these graphs.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w v u

namespace FurtherTheory

open PivotalCategoryB TensorCat GraphCut ModifiedTrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {k : Type w} [Field k] [Preadditive C] [Linear k C]

variable (k) in
/-- The numbers of the cuts of a drawing. -/
def cutValues (d : C → k) (D : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) []) :
    Set k :=
  {N | ∃ P : MarkedDrawing C, P.lower ≫ P.upper = D ∧ P.cutValue k d = N}

variable (d : C → k)

/-- The cut at a point depends only on the morphisms of the parts. -/
theorem cutValue_congr {b a : List (C × Bool)} {e : C × Bool}
    {f f' : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) (b ++ e :: a)}
    {g g' : drawingRow (graphCoupons C) (b ++ e :: a) ⟶ drawingRow (graphCoupons C) []}
    (hf : (denote (graphCoupons C)).map f = (denote (graphCoupons C)).map f')
    (hg : (denote (graphCoupons C)).map g = (denote (graphCoupons C)).map g') :
    (MarkedDrawing.mk b e a f g).cutValue k d = (MarkedDrawing.mk b e a f' g').cutValue k d := by
  refine congrArg (d e.1 * endScalar k ·) ?_
  exact (cutEnd_eq_cutRow _).trans ((congrArg (cutRow b e a) (congrArg₂ (· ≫ ·) hg hf)).trans
    (cutEnd_eq_cutRow (MarkedDrawing.mk b e a f' g')).symm)

/-- A part of a drawing may be replaced by one with the same morphism. -/
theorem exists_mem_cutValues {r s : List (C × Bool)} (h : r ≠ [] ∨ s ≠ [])
    {f : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) r}
    {m m' : drawingRow (graphCoupons C) r ⟶ drawingRow (graphCoupons C) s}
    {g : drawingRow (graphCoupons C) s ⟶ drawingRow (graphCoupons C) []}
    (hm : (denote (graphCoupons C)).map m = (denote (graphCoupons C)).map m') :
    ∃ N ∈ cutValues k d (f ≫ m ≫ g), N ∈ cutValues k d (f ≫ m' ≫ g) := by
  obtain h | h := h
  · obtain ⟨e, a, rfl⟩ := List.exists_cons_of_ne_nil h
    refine ⟨_, ⟨⟨[], e, a, f, m ≫ g⟩, rfl, rfl⟩,
      ⟨⟨[], e, a, f, m' ≫ g⟩, rfl, cutValue_congr d rfl ?_⟩⟩
    exact ((denote _).map_comp m' g).trans ((congrArg (· ≫ _) hm.symm).trans
      ((denote _).map_comp m g).symm)
  · obtain ⟨e, a, rfl⟩ := List.exists_cons_of_ne_nil h
    refine ⟨_, ⟨⟨[], e, a, f ≫ m, g⟩, Category.assoc _ _ _, rfl⟩,
      ⟨⟨[], e, a, f ≫ m', g⟩, Category.assoc _ _ _, cutValue_congr d ?_ rfl⟩⟩
    exact ((denote _).map_comp f m').trans ((congrArg (_ ≫ ·) hm.symm).trans
      ((denote _).map_comp f m).symm)

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] in
private theorem close_aux {X Y Z : C} (i j : X ≅ X) (hi : i = Iso.refl X) (hj : j = Iso.refl X)
    (m : X ⟶ X) (u : X ⟶ Y) (v : Y ⟶ Z) : ((i.hom ≫ m ≫ j.inv) ≫ u) ≫ v = m ≫ u ≫ v := by
  subst hi hj
  simp

/-- A strand closed on the right or on the left is cut to the strand. -/
theorem exists_mem_cutValues_close (x : C) (b : Bool)
    (g : drawingRow (graphCoupons C) [(x, b)] ⟶ drawingRow (graphCoupons C) [(x, b)]) :
    ∃ N ∈ cutValues k d (closeRight (graphCoupons C) x b g),
      N ∈ cutValues k d (closeLeft (graphCoupons C) x b g) := by
  refine ⟨d x * endScalar k ((denote (graphCoupons C)).map g),
    ⟨⟨[], (x, b), [(x, !b)], cupRight _ x b, (rightStrands [(x, !b)]).map g ≫ capRight _ x b⟩, rfl,
      congrArg (d x * endScalar k ·) ?_⟩,
    ⟨⟨[(x, !b)], (x, b), [], cupLeft _ x b, (leftStrands [(x, !b)]).map g ≫ capLeft _ x b⟩, rfl,
      congrArg (d x * endScalar k ·) ?_⟩⟩
  · refine (cutEnd_eq_cutRow _).trans ((cutRow_two (x, b) (x, !b) _).1.trans
      ((congrArg (ptrRight _) ?_).trans ((ptrRight_comp_left _ _ _).trans
        ((congrArg (_ ≫ ·) (rightPartialTrace_capRight_comp_cupRight (K := graphCoupons C)
          x b)).trans (Category.comp_id _)))))
    refine (congrArg (· ≫ _) (((denote (graphCoupons C)).map_comp _ _).trans
      (congrArg (· ≫ _) (denote_map_rightStrands [(x, !b)] g)))).trans ?_
    exact close_aux _ _ (Iso.ext (Category.id_comp _)) (Iso.ext (Category.id_comp _)) _ _ _
  · refine (cutEnd_eq_cutRow _).trans ((cutRow_two (x, !b) (x, b) _).2.trans
      ((congrArg (ptrLeft _) ?_).trans ((ptrLeft_comp_left _ _ _).trans
        ((congrArg (_ ≫ ·) (leftPartialTrace_capLeft_comp_cupLeft (K := graphCoupons C)
          x b)).trans (Category.comp_id _)))))
    refine (congrArg (· ≫ _) (((denote (graphCoupons C)).map_comp _ _).trans
      (congrArg (· ≫ _) (denote_map_leftStrands [(x, !b)] g)))).trans ?_
    exact close_aux _ _ (Iso.ext (Category.id_comp _)) (Iso.ext (Category.id_comp _)) _ _ _

/-- A move of drawings on the sphere keeps the number of some cut, unless the drawings are equal. -/
theorem exists_mem_cutValues_of_sphereMove
    {D D' : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) []}
    (h : SphereMove (graphCoupons C) D D') (hc : IsConnectedDrawing (graphCoupons C) D) :
    (∃ N ∈ cutValues k d D, N ∈ cutValues k d D') ∨ D = D' := by
  obtain ⟨a, a', c, c', g, e, p, q, f, f', rfl, rfl⟩ | ⟨x, b, p, q, f, f', rfl, rfl⟩ |
    ⟨x, b, p, q, f, f', rfl, rfl⟩ | ⟨x, b, l, φ, p, q, f, f', rfl, rfl⟩ | ⟨x, b, g, rfl, rfl⟩ := h
  · by_cases hr : p ++ ((a ++ c) ++ q) ≠ [] ∨ p ++ ((a' ++ c') ++ q) ≠ []
    · exact .inl (exists_mem_cutValues d hr
        (denote_map_amongStrands_congr p q (denote_map_exchange g e)))
    · simp only [ne_eq, List.append_eq_nil_iff, not_or, not_not] at hr
      obtain ⟨⟨rfl, ⟨rfl, rfl⟩, rfl⟩, -, ⟨rfl, rfl⟩, -⟩ := hr
      refine .inr ?_
      let X : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) [] :=
        (rightStrands []).map g
      let Y : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) [] :=
        (leftStrands []).map e
      have h₁ := congrArg (fun t => f ≫ t ≫ f') (amongStrands_comp [] [] X Y)
      have h₂ := congrArg (fun t => f ≫ t ≫ f') (amongStrands_comp [] [] Y X)
      exact h₁.trans ((IsConnectedDrawing.comp_comm (h₁ ▸ hc)).trans h₂.symm)
  · exact .inl (exists_mem_cutValues d (.inl (by simp)) (denote_map_amongStrands_congr p q
      ((denote_map_zigzag x b).trans ((denote _).map_id (drawingRow _ [(x, b)])).symm)))
  · exact .inl (exists_mem_cutValues d (.inl (by simp)) (denote_map_amongStrands_congr p q
      ((denote_map_zagzig x b).trans ((denote _).map_id (drawingRow _ [(x, b)])).symm)))
  · exact .inl (exists_mem_cutValues d (.inr (show p ++ ((l ++ [(x, b)]) ++ q) ≠ [] by simp))
      (denote_map_amongStrands_congr p q (denote_map_vertexLayer _ _).symm))
  · exact .inl (exists_mem_cutValues_close d x b g)

omit [Preadditive C] in
/-- A drawing is trivalent when its vertices on the sphere have three ends. -/
theorem isTrivalent_iff_forall_vertexStars
    {D : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) []} :
    IsTrivalent D ↔ ∀ s ∈ vertexStars (graphCoupons C) D, s.2.2.length = 3 := by
  refine ⟨?_, fun h s hs => by simpa using h _ ⟨s, hs, 0, rfl⟩⟩
  rintro h _ ⟨s, hs, n, rfl⟩
  exact (List.length_rotate _ _).trans (h s hs)

omit [Preadditive C] in
/-- A move on the sphere keeps trivalent drawings. -/
theorem isTrivalent_iff_of_sphereMove
    {D D' : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) []}
    (h : SphereMove (graphCoupons C) D D') : IsTrivalent D ↔ IsTrivalent D' := by
  obtain ⟨φ, -, h⟩ := h.isotopicDrawings
  rw [isTrivalent_iff_forall_vertexStars, isTrivalent_iff_forall_vertexStars, ← h.2,
    Set.forall_mem_image]
  simp

omit [Preadditive C] in
/-- A move on the sphere keeps connected graphs. -/
theorem isPreconnected_picture_iff_of_sphereMove
    {D D' : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) []}
    (h : SphereMove (graphCoupons C) D D') : IsPreconnected (picture (graphCoupons C) D) ↔
      IsPreconnected (picture (graphCoupons C) D') := by
  obtain ⟨φ, -, h⟩ := h.isotopicDrawings
  rw [← OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image, ← φ.isPreconnected_image,
    h.image_picture, OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image]

variable [MonoidalPreadditive C] [MonoidalLinear k C] {A : ObjectProperty C} {d}

/-- A connected trivalent graph with colours in `A` has one number at all points. -/
theorem IsTrivalentAmbidextrous.subsingleton_cutValues (h : IsTrivalentAmbidextrous k A d)
    {D : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) []}
    (hA : ¬HasColoredRow (fun X => ¬A X) D) (ht : IsTrivalent D)
    (hc : IsConnectedDrawing (graphCoupons C) D) : (cutValues k d D).Subsingleton := by
  rintro _ ⟨P, rfl, rfl⟩ _ ⟨P', hP', rfl⟩
  refine h.cutValue_eq (fun r f g hfg e he => ?_)
    (eqvGen_isNextPoint_of_isConnectedDrawing hP'.symm hc ht)
  by_contra hA'
  exact hA ⟨r, f, g, hfg.symm, e, he, hA'⟩

variable (A) in
/-- The numbers of the cuts of a connected trivalent graph with colours in `A`, and no numbers for
the other drawings. -/
def trivalentValues (d : C → k)
    (D : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) []) : Set k :=
  {N | (¬HasColoredRow (fun X => ¬A X) D ∧ IsTrivalent D ∧
    IsPreconnected (picture (graphCoupons C) D)) ∧ N ∈ cutValues k d D}

/-- A move on the sphere keeps the numbers of a connected trivalent graph. -/
theorem IsTrivalentAmbidextrous.trivalentValues_eq (h : IsTrivalentAmbidextrous k A d)
    {D D' : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) []}
    (hD : SphereMove (graphCoupons C) D D') : trivalentValues A d D = trivalentValues A d D' := by
  have h₁ := isTrivalent_iff_of_sphereMove hD
  have h₂ := isPreconnected_picture_iff_of_sphereMove hD
  ext N
  refine (and_congr_right fun ⟨hA, ht, hc⟩ => ?_).trans (and_congr_left' (and_congr
    (not_congr (hasColoredRow_iff_of_sphereMove hD)) (and_congr h₁ h₂)))
  have hc' := isPreconnected_picture_iff.1 hc
  obtain ⟨M, hM, hM'⟩ | rfl := exists_mem_cutValues_of_sphereMove (k := k) d hD hc'
  · rw [(h.subsingleton_cutValues hA ht hc').eq_singleton_of_mem hM,
      (h.subsingleton_cutValues (mt (hasColoredRow_iff_of_sphereMove hD).2 hA) (h₁.1 ht)
        (isPreconnected_picture_iff.1 (h₂.1 hc))).eq_singleton_of_mem hM']
  · rfl

/-- **A connected trivalent graph on the sphere** with colours in `A` has one number, whatever the
drawing and the point at which it is cut. -/
theorem IsTrivalentAmbidextrous.cutValue_eq_of_sameGraph (h : IsTrivalentAmbidextrous k A d)
    {P P' : MarkedDrawing C} (hP : P.IsColouredBy A) (ht : IsTrivalent (P.lower ≫ P.upper))
    (hc : IsPreconnected (picture (graphCoupons C) (P.lower ≫ P.upper)))
    (hPP' : P.SameGraph P') : P.cutValue k d = P'.cutValue k d := by
  have hA : ¬HasColoredRow (fun X => ¬A X) (P.lower ≫ P.upper) := fun ⟨r, f, g, hfg, e, he, hA'⟩ =>
    hA' (hP r f g hfg.symm e he)
  have h₁ : trivalentValues A d (P.lower ≫ P.upper) = trivalentValues A d (P'.lower ≫ P'.upper) :=
    congrArg (Quot.lift (trivalentValues A d) fun _ _ => h.trivalentValues_eq) hPP'
  obtain ⟨⟨hA', ht', hc'⟩, h₂⟩ : P.cutValue k d ∈ trivalentValues A d (P'.lower ≫ P'.upper) :=
    h₁ ▸ ⟨⟨hA, ht, hc⟩, P, rfl, rfl⟩
  exact h.subsingleton_cutValues hA' ht' (isPreconnected_picture_iff.1 hc') h₂ ⟨P', rfl, rfl⟩

/-- **Trivalent-ambidextrous pairs by all graphs.** A pair is trivalent-ambidextrous
(`FurtherTheory.IsTrivalentAmbidextrous`) if and only if its objects are simple, it is closed under
duals, the function is invariant under duals and isomorphisms, and for every connected trivalent
graph on the sphere with colours in the class any two cutting presentations give the same number. -/
theorem isTrivalentAmbidextrous_iff_sameGraph : IsTrivalentAmbidextrous k A d ↔
    (∀ V, A V → IsSimple k V) ∧ (∀ V, A V → A (Vᘁ : C)) ∧ (∀ V, A V → d (Vᘁ : C) = d V) ∧
      (∀ V W, A V → A W → (V ≅ W) → d V = d W) ∧
      ∀ P P' : MarkedDrawing C, P.IsColouredBy A → IsTrivalent (P.lower ≫ P.upper) →
        IsPreconnected (picture (graphCoupons C) (P.lower ≫ P.upper)) → P.SameGraph P' →
          P.cutValue k d = P'.cutValue k d := by
  refine ⟨fun h => ⟨h.isSimple, h.rightDual_mem, h.apply_rightDual, h.apply_eq_of_iso,
    fun P P' => h.cutValue_eq_of_sameGraph⟩, fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨h₁, h₂, h₃, h₄,
    fun V W S hV hW hS f g a b c ha hb hc => ?_⟩⟩
  rw [partialTracePlus_eq_ptrRight] at ha
  rw [partialTraceMinus_eq_ptrLeft] at hb
  exact cut_eq_cut_of_forall_connected h₁ (fun V hV => h₁ _ (h₂ V hV)) (fun P P' hP ht hc hD =>
    h₅ P P' hP ht (isPreconnected_picture_iff.2 hc) (congrArg (Quot.mk _) hD)) hV hW hS f g ha hb hc

end FurtherTheory
