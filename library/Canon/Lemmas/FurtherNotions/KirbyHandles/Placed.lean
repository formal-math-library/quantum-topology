/-
Framed tangles with prescribed end points.
-/
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.FramedNormalForm
import Canon.Lemmas.Tangle.FramedEnds
import Canon.Lemmas.Tangle.ProductClass
import Canon.Lemmas.Tangle.ProductFreeIsotopy
import Canon.Lemmas.Tangle.OneOneTangle
import Canon.Lemmas.Tangle.WidenBox
import Canon.Lemmas.FurtherNotions.KirbyHandles.Draws

/-!
# Framed tangles with prescribed end points

Up to an isotopy that may move its end points, every framed tangle lies in a box of any given width
and height, has vertical ends with the blackboard framing, and meets the two faces in any given
places.  So every undotted tangle draws such a framed tangle.

## Main results

* `FurtherNotions.exists_freeEndIsotopic_places`: framed tangles with given end points.
* `FurtherNotions.KirbyHandles.Undotted.exists_draws_places`: every undotted tangle draws one.
-/

open Set
open scoped ContDiff

namespace FurtherNotions

variable {a c : ℕ}

/-- The places where a tangle meets a face of its box form an increasing list of numbers between
`0` and the width of the box, one for each letter of the word of that face. -/
theorem exists_list_places (T : TangleB a c) (top : Bool) :
    ∃ L : List ℝ, ((0 : ℝ) :: (L ++ [T.width])).Pairwise (· < ·) ∧
      L.length = (T.faceWord top).length ∧
      ∀ x, (x, 0, if top = true then T.height else 0) ∈ T.carrier ↔ x ∈ L := by
  obtain ⟨L, hs, hm, hw⟩ := T.exists_list_faceWord_eq_map_snd top
  refine ⟨L.map Prod.fst, TangleB.pairwise_cons_map_fst_append T.width_pos hs ?_,
    by rw [hw, List.length_map, List.length_map], fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rintro ⟨x, s⟩ hp
    obtain ⟨i, hi⟩ := (hm x s).1 hp
    exact T.fst_mem_Ioo_of_arc_eq hi
  · obtain ⟨i, hi | hi⟩ := T.exists_eq_arc_end_of_mem_carrier hx (by cases top <;> simp)
    · exact List.mem_map.2 ⟨(x, top), (hm x top).2 ⟨i, by rw [if_pos rfl, hi]⟩, rfl⟩
    · exact List.mem_map.2 ⟨(x, !top), (hm x !top).2 ⟨i, by simp [hi]⟩, rfl⟩
  · obtain ⟨⟨x, s⟩, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, hi⟩ := (hm x s).1 hp
    rw [← hi]
    exact Or.inl (mem_iUnion.2 ⟨i, _, by split_ifs <;> simp, rfl⟩)

/-- A map of space that sends levels to levels carries the places where a set meets a level to
the places where its image meets the image of that level. -/
theorem mem_image_level_iff {C : Set (ℝ × ℝ × ℝ)} {L : List ℝ} {h : ℝ}
    (hL : ∀ x, (x, 0, h) ∈ C ↔ x ∈ L) (f : ℝ → ℝ → ℝ) {g : ℝ → ℝ} (hg : Function.Injective g)
    (z : ℝ) : (z, 0, g h) ∈ (fun p : ℝ × ℝ × ℝ => (f p.1 p.2.2, p.2.1, g p.2.2)) '' C ↔
      z ∈ L.map fun x => f x h := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨x, y, k⟩, hp, he⟩
    obtain ⟨rfl, h2⟩ := Prod.mk.inj he
    obtain ⟨rfl, h3⟩ := Prod.mk.inj h2
    obtain rfl := hg h3
    exact ⟨x, (hL x).1 hp, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x, 0, h), (hL x).2 hx, rfl⟩

/-- An increasing diffeomorphism of the line that fixes `0` and `w` extends to a horizontal shear
of the box of width `w` and height `h`: the identity near the bottom face and the given map near
the top face. -/
theorem exists_isXShear_top {w h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} (hf : TangleB.IsIncrDiffeo f)
    (hf0 : f 0 = 0) (hfw : f w = w) :
    ∃ χ : ℝ × ℝ → ℝ, TangleB.IsXShear χ w ∧ (∀ x z, z ≤ h / 3 → χ (x, z) = x) ∧
      ∀ x z, h - h / 3 ≤ z → χ (x, z) = f x := by
  have hρ : ContDiff ℝ ∞ fun z => Real.smoothTransition ((3 * z - h) / h) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)
  refine ⟨_, TangleB.isXShear_lerp TangleB.isIncrDiffeo_id hf rfl rfl hf0 hfw hρ fun z =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun x z hz => ?_,
    fun x z hz => ?_⟩
  · have e : Real.smoothTransition ((3 * z - h) / h) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le)
    simp only [e]
    ring
  · have e : Real.smoothTransition ((3 * z - h) / h) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hh]; linarith)
    simp only [e]
    ring

/-- Every framed tangle is isotopic, by an isotopy that may move its end points, to a framed
tangle in the box of width `w` and height `h` with vertical ends and the blackboard framing near
them, which meets the bottom face exactly in the places `x`. -/
theorem exists_freeEndIsotopic_bottom (T : FramedTangleB a c) {x : List ℝ} {w h : ℝ}
    (hh : 0 < h) (hx : ((0 : ℝ) :: (x ++ [w])).Pairwise (· < ·))
    (hxT : x.length = T.botWord.length) :
    ∃ S : FramedTangleB a c, T.FreeEndIsotopic S ∧ S.width = w ∧ S.height = h ∧
      S.toTangleB.HasVerticalEnds ∧ S.HasBlackboardEnds ∧
      ∀ z, (z, 0, 0) ∈ S.carrier ↔ z ∈ x := by
  obtain ⟨N, hTN, hNv, hNb⟩ := T.exists_fixedEndIsotopic_normal
  have hTN := hTN.isotopic.freeEndIsotopic
  obtain ⟨L, hL, hLl, hLm⟩ := exists_list_places N.toTangleB false
  have hl : (L ++ [N.width]).length = (x ++ [w]).length := by
    rw [List.length_append, List.length_append, hLl, hxT, hTN.botWord_eq]
    rfl
  obtain ⟨f, hf, hf0, hfm⟩ := TangleB.exists_isIncrDiffeo_map_eq _ _ 0 hl hL hx
  obtain ⟨g, hg, hg0, hgh⟩ := TangleB.exists_isIncrDiffeo_apply_eq N.height_pos hh
  rw [List.map_append, List.map_singleton] at hfm
  obtain ⟨hfx, hfw⟩ := List.append_inj' hfm rfl
  have hf0 := hf0 0 le_rfl
  have hg0 := hg0 0 le_rfl
  refine ⟨N.rescale f g hf hg hf0 hg0,
    hTN.trans (N.isRescaling_rescale hf hg _ _).isotopic.freeEndIsotopic, List.singleton_inj.1 hfw,
    hgh, hNv.rescale hf hg hf0 hg0, hNb.rescale hf hg hf0 hg0, fun z => ?_⟩
  have e := mem_image_level_iff hLm (fun x _ => f x) hg.strictMono.injective z
  rw [← TangleB.image_carrier_rescale N.toTangleB hf hg hf0 hg0, if_neg Bool.false_ne_true, hg0,
    hfx] at e
  exact e

/-- **Framed tangles with given end points.**  Every framed tangle is isotopic, by an isotopy that
may move its end points, to a framed tangle in the box of width `w` and height `h` with vertical
ends and the blackboard framing near them, which meets the bottom face exactly in the places `x`
and the top face exactly in the places `y`.  Here `x` and `y` are any increasing lists of numbers
between `0` and `w` of the right lengths. -/
theorem exists_freeEndIsotopic_places (T : FramedTangleB a c) {x y : List ℝ} {w h : ℝ}
    (hh : 0 < h) (hx : ((0 : ℝ) :: (x ++ [w])).Pairwise (· < ·))
    (hy : ((0 : ℝ) :: (y ++ [w])).Pairwise (· < ·)) (hxT : x.length = T.botWord.length)
    (hyT : y.length = T.topWord.length) :
    ∃ S : FramedTangleB a c, T.FreeEndIsotopic S ∧ S.width = w ∧ S.height = h ∧
      S.toTangleB.HasVerticalEnds ∧ S.HasBlackboardEnds ∧
      (∀ z, (z, 0, 0) ∈ S.carrier ↔ z ∈ x) ∧ ∀ z, (z, 0, h) ∈ S.carrier ↔ z ∈ y := by
  obtain ⟨M, hTM, rfl, rfl, hv, hb, hM⟩ := exists_freeEndIsotopic_bottom T hh hx hxT
  obtain ⟨K, hK, hKl, hKm⟩ := exists_list_places M.toTangleB true
  have hl : (K ++ [M.width]).length = (y ++ [M.width]).length := by
    rw [List.length_append, List.length_append, hKl, hyT, hTM.topWord_eq]
    rfl
  obtain ⟨k, hk, hk0, hkm⟩ := TangleB.exists_isIncrDiffeo_map_eq _ _ 0 hl hK hy
  rw [List.map_append, List.map_singleton] at hkm
  obtain ⟨rfl, hkw⟩ := List.append_inj' hkm rfl
  obtain ⟨χ, hχ, hχb, hχt⟩ :=
    exists_isXShear_top hh hk (hk0 0 le_rfl) (List.singleton_inj.1 hkw)
  have hχ0 : ∀ x, χ (x, 0) = x := fun x => hχb x _ (by linarith)
  have hχh : ∀ x, χ (x, M.height) = k x := fun x => hχt x _ (by linarith)
  have hc : (M.xShear χ hχ).carrier =
      (fun p : ℝ × ℝ × ℝ => (χ (p.1, p.2.2), p.2.1, p.2.2)) '' M.carrier := by
    simp only [TangleB.carrier, image_union, image_iUnion, image_image, ← range_comp]
    rfl
  refine ⟨M.xShear χ hχ, hTM.trans (M.freeEndIsotopic_xShear hχ), rfl, rfl,
    hv.xShear hχ (div_pos hh three_pos) (fun x z hz => by rw [hχb x z hz, hχ0])
      fun x z hz => by rw [hχt x z hz, hχh], hb.xShear hχ, fun z => ?_, fun z => ?_⟩
  · rw [hc]
    simpa [hχ0] using mem_image_level_iff hM (fun x z => χ (x, z)) Function.injective_id z
  · rw [hc]
    simpa only [id, if_pos, hχh] using
      mem_image_level_iff hKm (fun x z => χ (x, z)) Function.injective_id z

/-- The elements of a finite set of numbers between `0` and `w`, in increasing order and followed
by `w`. -/
theorem pairwise_cons_sort_append {P : Finset ℝ} {w : ℝ} (hw : 0 < w)
    (hP : ∀ z ∈ P, 0 < z ∧ z < w) :
    ((0 : ℝ) :: (P.sort (· ≤ ·) ++ [w])).Pairwise (· < ·) := by
  simp only [List.pairwise_cons, List.pairwise_append, List.mem_append, List.mem_singleton,
    Finset.mem_sort]
  refine ⟨fun z hz => ?_, P.sortedLT_sort.pairwise, by simp, fun z hz _ h => h ▸ (hP z hz).2⟩
  rcases hz with hz | rfl
  exacts [(hP z hz).1, hw]

namespace KirbyHandles.Undotted

/-- **Every undotted tangle draws a framed tangle with given end points**: one in the box of width
`w` and height `h` with vertical ends and the blackboard framing near them, which meets the bottom
face exactly in `P` and the top face exactly in `Q`. -/
theorem exists_draws_places {A B : Undotted} (T : A ⟶ B) {w h : ℝ} (hw : 0 < w) (hh : 0 < h)
    {P Q : Finset ℝ} (hP : ∀ z ∈ P, 0 < z ∧ z < w) (hQ : ∀ z ∈ Q, 0 < z ∧ z < w)
    (hA : P.card = A.rank) (hB : Q.card = B.rank) :
    ∃ (a c : ℕ) (S : FramedTangleB a c), Draws T S ∧ S.width = w ∧ S.height = h ∧
      S.toTangleB.HasVerticalEnds ∧ S.HasBlackboardEnds ∧
      (∀ z, (z, 0, 0) ∈ S.carrier ↔ z ∈ P) ∧ ∀ z, (z, 0, h) ∈ S.carrier ↔ z ∈ Q := by
  obtain ⟨a, c, R, hR⟩ := exists_draws_of T
  obtain ⟨S, hS, hSw, hSh, hv, hb, hSP, hSQ⟩ := exists_freeEndIsotopic_places R hh
    (pairwise_cons_sort_append hw hP) (pairwise_cons_sort_append hw hQ)
    (by rw [Finset.length_sort, hA, hR.length_botWord])
    (by rw [Finset.length_sort, hB, hR.length_topWord])
  exact ⟨a, c, S, hR.of_freeEndIsotopic hS, hSw, hSh, hv, hb,
    fun z => by rw [hSP, Finset.mem_sort], fun z => by rw [hSQ, Finset.mem_sort]⟩

end KirbyHandles.Undotted

end FurtherNotions
