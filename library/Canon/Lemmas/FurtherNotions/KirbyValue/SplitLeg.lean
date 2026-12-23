/-
Parallel legs that are joined to one leg.
-/
import Canon.Lemmas.FurtherNotions.KirbyStack.Row

/-!
# Legs split into parallel legs

In a strict ribbon category a ribbon whose colour is a product may be split into parallel ribbons by
a coupon with an identity as colour.  A row of vertical ribbons some of which are split has an
identity as value.

## Main definitions

* `FurtherNotions.KirbyValue.splitFigure`: such a row.

## Main results

* `FurtherNotions.KirbyValue.exists_splitRow`: it is a ribbon diagram whose value is an identity.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open FurtherNotions.KirbyPlug (IsStrict)
open FurtherNotions.KirbyStack (part part_part isCentred_part exists_tensorListAppend_eq)
open ShortProofs.SurgeryHQFT (straightFigure exists_straightCoupon)
open scoped Topology

universe v u

noncomputable section

namespace FurtherNotions.KirbyValue

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The heights at which a vertical ribbon over the point `y` of the face `top` runs, when the
ribbons over the strips of `L` end at a coupon between the heights `s` and `t`. -/
def splitTimes (L : List (ℝ × ℝ)) (s t : ℝ) (top : Bool) (y : ℝ) : Set ℝ :=
  {z | z ∈ Icc (0 : ℝ) 1 ∧ ((∃ x ∈ L, y ∈ Ioo x.1 x.2) → if top then t ≤ z else z ≤ s)}

/-- Vertical ribbons from the points of `P` to the points of `Q`.  Over every strip of `L` there is
a coupon between the heights `s` and `t`, and its colour is an identity. -/
def splitFigure (P Q : Boundary V) (L : List (ℝ × ℝ)) (s t : ℝ) : Figure V :=
  ({z | ∃ top : Bool, ∃ a ∈ (if top then Q else P).pts, ∃ h ∈ splitTimes L s t top a.1.2,
      ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ, z = ((a.1.1, a.1.2, h), (0, 0, x * outward a.2.2.2),
        (y * a.2.1.1, y * a.2.1.2, w), a.2.2.1)},
    {w | ∃ x ∈ L, w = (unitSquare.domRestrict fun q =>
      ((1 / 2 : ℝ), x.1 + q.1 * (x.2 - x.1), s + q.2 * (t - s)),
        Arrow.mk (𝟙 (part P (Ioo x.1 x.2)).evalObj))})

variable [IsStrict V] [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ)

include hθ in
/-- Two diagrams on the two sides of a plane whose values are identities, side by side. -/
theorem exists_beside {P Q : Boundary V} (hP : P.IsCentred) (hQ : Q.IsCentred) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) (hne : ∀ top : Bool, ∀ a ∈ (if top then Q else P).pts, a.1.2 ≠ c)
    {D : Diagram (part P (Iio c)) (part Q (Iio c))} {D' : Diagram (part P (Ioi c)) (part Q (Ioi c))}
    (hD : ∀ p ∈ D.support, p.2.1 < c) (hD' : ∀ p ∈ D'.support, c < p.2.1)
    (e : ∃ h, D.presentedVal hθ (isCentred_part hP _) (isCentred_part hQ _) = eqToHom h)
    (e' : ∃ h, D'.presentedVal hθ (isCentred_part hP _) (isCentred_part hQ _) = eqToHom h) :
    ∃ (H : Diagram P Q) (h : P.evalObj = Q.evalObj), H.presentedVal hθ hP hQ = eqToHom h ∧
      H.figure = D.figure ⊔ D'.figure := by
  have hpts : ∀ top : Bool, (if top then Q else P).pts =
      (part (if top then Q else P) (Iio c)).pts ∪ (part (if top then Q else P) (Ioi c)).pts :=
    fun top => by
      ext a
      constructor
      · intro ha
        rcases lt_or_gt_of_ne (hne top a ha) with h | h
        exacts [Or.inl ⟨ha, h⟩, Or.inr ⟨ha, h⟩]
      · rintro (h | h) <;> exact h.1
  obtain ⟨H, hwP, hwQ, hf, hv⟩ := FieldTheoryResults.Orbifold.exists_juxtaposed hθ (isCentred_part hP (Iio c))
    (isCentred_part hQ (Iio c)) (isCentred_part hP (Ioi c)) (isCentred_part hQ (Ioi c)) hP hQ
    (hpts false) (hpts true) hc.1 hc.2 D D' hD hD'
  obtain ⟨h₁, e₁⟩ := exists_tensorListAppend_eq ((part P (Iio c)).pointList.map Boundary.ptObj)
    ((part P (Ioi c)).pointList.map Boundary.ptObj)
  obtain ⟨h₂, e₂⟩ := exists_tensorListAppend_eq ((part Q (Iio c)).pointList.map Boundary.ptObj)
    ((part Q (Ioi c)).pointList.map Boundary.ptObj)
  obtain ⟨h₃, e₃⟩ := e
  obtain ⟨h₄, e₄⟩ := e'
  have key : ∀ {X X' Y Y' : V} (h : X = X') (h' : Y = Y'),
      (eqToHom h ⊗ₘ eqToHom h') = eqToHom (congrArg₂ (· ⊗ ·) h h') := by
    rintro X _ Y _ rfl rfl
    simp
  refine ⟨H, ?_, ?_, hf⟩
  · exact (congrArg tensorList hwP).trans (h₁.symm.trans ((congrArg₂ (· ⊗ ·) h₃ h₄).trans
      (h₂.trans (congrArg tensorList hwQ).symm)))
  · rw [hv, e₁, e₂, e₃, e₄, key]
    simp

omit [IsStrict V] [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] [MonoidalCategory V]
  [RightRigidCategory V] in
/-- The ribbons of a coupon with vertical legs. -/
theorem mem_straightFigure_fst_iff {A B : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    {lo hi s t : ℝ} {u : Arrow V} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V} :
    z ∈ (straightFigure A B lo hi s t u).1 ↔ ∃ top : Bool, ∃ a ∈ (if top then B else A).pts,
      ∃ h ∈ Icc (if top then t else 0) (if top then 1 else s), ∃ x > (0 : ℝ), ∃ y > (0 : ℝ),
        ∃ w : ℝ, z = ((a.1.1, a.1.2, h), (0, 0, x * outward a.2.2.2), (y * a.2.1.1, y * a.2.1.2, w),
          a.2.2.1) := by
  have hd : ∀ y h : ℝ, deriv (fun z : ℝ => ((1 / 2 : ℝ), y, z)) h = (0, 0, 1) := fun y h =>
    ((hasDerivAt_const h (1 / 2 : ℝ)).prodMk
      ((hasDerivAt_const h y).prodMk (hasDerivAt_id h))).deriv
  have hc : ∀ top : Bool, (if top then B else A).IsCentred := fun top => by cases top <;> assumption
  simp only [straightFigure, Prod.fst_sup, Prod.fst_iSup, sup_eq_union, iSup_eq_iUnion, union_empty,
    mem_iUnion]
  refine exists_congr fun top => ⟨?_, ?_⟩
  · rintro ⟨j, h, hh, x, hx, y, hy, w, rfl⟩
    obtain ⟨h1, h2⟩ := hc top _ (Boundary.get_pointList_mem _ j)
    refine ⟨_, Boundary.get_pointList_mem _ j, h, hh, x, hx, y, hy, w, ?_⟩
    rw [hd, h1, h2]
    simp
  · rintro ⟨a, ha, h, hh, x, hx, y, hy, w, rfl⟩
    obtain ⟨h1, h2⟩ := hc top a ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ((Boundary.mem_pointList _).2 ha)
    refine ⟨j, h, hh, x, hx, y, hy, w, ?_⟩
    rw [hd, h1, h2]
    simp

omit [IsStrict V] [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] [MonoidalCategory V]
  [RightRigidCategory V] in
/-- As an arrow, the isomorphism of two equal objects is an identity. -/
theorem arrow_mk_eqToHom {X Y : V} (h : X = Y) : Arrow.mk (eqToHom h) = Arrow.mk (𝟙 X) := by
  subst h
  rfl

omit [IsStrict V] in
include hθ in
/-- Vertical ribbons. -/
theorem exists_lines {P Q : Boundary V} (hP : P.IsCentred) (hQ : Q.IsCentred) (h : P = Q) :
    ∃ D : Diagram P Q, (∃ e, D.presentedVal hθ hP hQ = eqToHom e) ∧ D.figure = P.cylinder := by
  subst h
  exact ⟨P.cylinderDiagram, ⟨rfl, (isCentredEvaluation_presentedVal hθ).vertical hP
    P.isVertical_cylinderDiagram⟩, P.figure_cylinderDiagram⟩

variable {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < 1)

include hθ hs hst ht in
/-- A row that ends with a split ribbon. -/
theorem exists_splitStrip {x : ℝ × ℝ} (hx : 0 < x.1) (hx' : x.1 < x.2) (hx1 : x.2 < 1)
    {P Q : Boundary V} (hP : P.IsCentred) (hQ : Q.IsCentred)
    (hout : ∀ a, a.1.2 ∉ Ioo x.1 x.2 → (a ∈ P.pts ↔ a ∈ Q.pts))
    (hends : ∀ top : Bool, ∀ a ∈ (if top then Q else P).pts, a.1.2 ≠ x.1 ∧ a.1.2 < x.2)
    (hobj : (part P (Ioo x.1 x.2)).evalObj = (part Q (Ioo x.1 x.2)).evalObj) :
    ∃ (T : Diagram P Q) (h : P.evalObj = Q.evalObj), T.presentedVal hθ hP hQ = eqToHom h ∧
      T.figure = splitFigure P Q [x] s t := by
  have hfin : ∀ top : Bool, (if top then Q else P).pts.Finite := fun top => Boundary.finite _
  obtain ⟨c, ⟨hc, hac⟩, hcx⟩ : ∃ c, (0 < c ∧ ∀ top : Bool, ∀ a ∈ (if top then Q else P).pts,
      a.1.2 < x.1 → a.1.2 < c) ∧ c < x.1 := by
    have h1 : ∀ᶠ c in 𝓝[<] x.1, 0 < c := (lt_mem_nhds hx).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ c in 𝓝[<] x.1, ∀ top : Bool, ∀ a ∈ (if top then Q else P).pts,
        a.1.2 < x.1 → a.1.2 < c := by
      refine Filter.eventually_all.2 fun top => (hfin top).eventually_all.2 fun a _ => ?_
      by_cases h : a.1.2 < x.1
      · exact ((lt_mem_nhds h).filter_mono nhdsWithin_le_nhds).mono fun c hc _ => hc
      · exact Filter.Eventually.of_forall fun c h' => absurd h' h
    exact ((h1.and h2).and self_mem_nhdsWithin).exists
  have hstrip : ∀ top : Bool, ∀ a ∈ (if top then Q else P).pts, a.1.2 ∉ Ioo x.1 x.2 →
      a.1.2 < c := fun top a ha h => by
    obtain ⟨h1, h2⟩ := hends top a ha
    exact hac top a ha (lt_of_le_of_ne (not_lt.1 fun h' => h ⟨h', h2⟩) h1)
  have hright : ∀ top : Bool, part (if top then Q else P) (Ioi c) =
      part (if top then Q else P) (Ioo x.1 x.2) := fun top => Boundary.eq_of_pts_eq <| by
    ext a
    refine and_congr_right fun ha => ⟨fun h => ?_, fun h => hcx.trans h.1⟩
    by_contra h'
    exact lt_asymm h (hstrip top a ha h')
  have hleft : part P (Iio c) = part Q (Iio c) := Boundary.eq_of_pts_eq <| by
    ext a
    exact and_congr_left fun h => hout a fun h' => lt_asymm (h.trans hcx) h'.1
  obtain ⟨D, hDv, hDf⟩ := exists_lines hθ (isCentred_part hP (Iio c)) (isCentred_part hQ (Iio c))
    hleft
  have coupon : ∀ {A B : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred),
      A = part P (Ioo x.1 x.2) → B = part Q (Ioo x.1 x.2) →
      ∃ D : Diagram A B, (∃ h, D.presentedVal hθ hA hB = eqToHom h) ∧
        D.figure = straightFigure (part P (Ioo x.1 x.2)) (part Q (Ioo x.1 x.2)) x.1 x.2 s t
          (Arrow.mk (𝟙 (part P (Ioo x.1 x.2)).evalObj)) := by
    rintro _ _ hA hB rfl rfl
    obtain ⟨D, h1, h2⟩ := exists_straightCoupon hθ hA hB hx hx' hx1 (fun a ha => ha.2)
      (fun a ha => ha.2) hs hst ht (eqToHom hobj)
    exact ⟨D, ⟨hobj, h1⟩, by rw [h2, arrow_mk_eqToHom]⟩
  obtain ⟨D', hDv', hDf'⟩ := coupon (isCentred_part hP (Ioi c)) (isCentred_part hQ (Ioi c))
    (hright false) (hright true)
  have hmem := fun z => mem_straightFigure_fst_iff (isCentred_part hP (Ioo x.1 x.2))
    (isCentred_part hQ (Ioo x.1 x.2)) (lo := x.1) (hi := x.2) (s := s) (t := t)
    (u := Arrow.mk (𝟙 (part P (Ioo x.1 x.2)).evalObj)) (z := z)
  have hne : ∀ top : Bool, ∀ a ∈ (if top then Q else P).pts, a.1.2 ≠ c := fun top a ha h => by
    by_cases hax : a.1.2 ∈ Ioo x.1 x.2
    · linarith [hax.1]
    · linarith [hstrip top a ha hax]
  have hD : ∀ p ∈ D.support, p.2.1 < c := fun p hp => by
    obtain ⟨z, hz, rfl⟩ | ⟨w, hw, q, rfl⟩ := D.mem_support_iff_figure.1 hp
    · rw [hDf] at hz
      obtain ⟨a, ha, h, -, x, -, y, -, w, rfl⟩ := hz
      exact ha.2
    · rw [hDf] at hw
      exact absurd hw (notMem_empty _)
  have hD' : ∀ p ∈ D'.support, c < p.2.1 := fun p hp => by
    obtain ⟨z, hz, rfl⟩ | ⟨w, hw, q, rfl⟩ := D'.mem_support_iff_figure.1 hp
    · rw [hDf'] at hz
      obtain ⟨top, a, ha, h, -, x', -, y, -, w, rfl⟩ := (hmem z).1 hz
      have h1 : a.1.2 ∈ Ioo x.1 x.2 := by cases top <;> exact ha.2
      exact hcx.trans h1.1
    · rw [hDf'] at hw
      obtain rfl : w = _ := by simpa [straightFigure, Prod.snd_iSup] using hw
      have h1 := q.2.1.1
      show c < x.1 + q.1.1 * (x.2 - x.1)
      nlinarith
  obtain ⟨H, h, hv, hf⟩ := exists_beside hθ hP hQ ⟨hc, by linarith⟩ hne hD hD' hDv hDv'
  refine ⟨H, h, hv, ?_⟩
  rw [hf, hDf, hDf']
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_
  · rintro (⟨a, ha, h, hh, h'⟩ | hz)
    · exact ⟨false, a, ha.1, h, ⟨hh, fun ⟨y, hy, h1⟩ => by
        obtain rfl := List.mem_singleton.1 hy
        exact absurd (ha.2.trans hcx) (lt_asymm h1.1)⟩, h'⟩
    · obtain ⟨top, a, ha, h, hh, h'⟩ := (hmem z).1 hz
      refine ⟨top, a, ?_, h, ?_, h'⟩
      · cases top <;> exact ha.1
      · cases top
        · exact ⟨⟨hh.1, hh.2.trans (hst.trans ht).le⟩, fun _ => hh.2⟩
        · exact ⟨⟨(hs.trans hst).le.trans hh.1, hh.2⟩, fun _ => hh.1⟩
  · rintro ⟨top, a, ha, h, hh, h'⟩
    by_cases hax : a.1.2 ∈ Ioo x.1 x.2
    · refine Or.inr ((hmem z).2 ⟨top, a, ?_, h, ?_, h'⟩)
      · cases top <;> exact ⟨ha, hax⟩
      · have h1 := hh.2 ⟨x, List.mem_singleton_self x, hax⟩
        cases top
        · exact ⟨hh.1.1, h1⟩
        · exact ⟨h1, hh.1.2⟩
    · refine Or.inl ⟨a, ⟨?_, hstrip top a ha hax⟩, h, hh.1, h'⟩
      cases top
      exacts [ha, (hout a hax).2 ha]
  · ext w
    simp [straightFigure, Prod.snd_iSup, splitFigure, Boundary.cylinder]

omit [IsStrict V] [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- Where a row of split ribbons lies. -/
theorem of_figure_eq_splitFigure {P Q : Boundary V} {D : Diagram P Q} {L : List (ℝ × ℝ)}
    (hL : ∀ x ∈ L, x.1 < x.2) (hD : D.figure = splitFigure P Q L s t) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ D.support) : (∃ top : Bool, ∃ a ∈ (if top then Q else P).pts, p.2.1 = a.1.2) ∨
      ∃ x ∈ L, p.2.1 ∈ Icc x.1 x.2 := by
  obtain ⟨z, hz, rfl⟩ | ⟨w, hw, q, rfl⟩ := D.mem_support_iff_figure.1 hp
  · rw [hD] at hz
    obtain ⟨top, a, ha, h, -, x, -, y, -, w, rfl⟩ := hz
    exact Or.inl ⟨top, a, ha, rfl⟩
  · rw [hD] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    have h1 := q.2.1.1
    have h2 := q.2.1.2
    have h3 := hL x hx
    refine Or.inr ⟨x, hx, ?_, ?_⟩
    · show x.1 ≤ x.1 + q.1.1 * (x.2 - x.1)
      nlinarith
    · show x.1 + q.1.1 * (x.2 - x.1) ≤ x.2
      nlinarith

include hθ hs hst ht in
/-- **A row of split ribbons** is a ribbon diagram whose value is an identity. -/
theorem exists_splitRow (L : List (ℝ × ℝ)) (hL : L.Pairwise fun x y => x.2 < y.1)
    (hmem : ∀ x ∈ L, 0 < x.1 ∧ x.1 < x.2 ∧ x.2 < 1) {P Q : Boundary V} (hP : P.IsCentred)
    (hQ : Q.IsCentred)
    (hout : ∀ a, (∀ x ∈ L, a.1.2 ∉ Ioo x.1 x.2) → (a ∈ P.pts ↔ a ∈ Q.pts))
    (hends : ∀ top : Bool, ∀ a ∈ (if top then Q else P).pts, ∀ x ∈ L, a.1.2 ≠ x.1 ∧ a.1.2 ≠ x.2)
    (hobj : ∀ x ∈ L, (part P (Ioo x.1 x.2)).evalObj = (part Q (Ioo x.1 x.2)).evalObj) :
    ∃ (T : Diagram P Q) (h : P.evalObj = Q.evalObj), T.presentedVal hθ hP hQ = eqToHom h ∧
      T.figure = splitFigure P Q L s t := by
  induction L generalizing P Q with
  | nil =>
    have hPQ : P = Q := Boundary.eq_of_pts_eq (Set.ext fun a => hout a (by simp))
    obtain ⟨D, ⟨h, hv⟩, hf⟩ := exists_lines hθ hP hQ hPQ
    refine ⟨D, h, hv, hf.trans (Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_)⟩
    · rintro ⟨a, ha, h, hh, h'⟩
      exact ⟨false, a, ha, h, ⟨hh, by simp⟩, h'⟩
    · rintro ⟨top, a, ha, h, hh, h'⟩
      refine ⟨a, ?_, h, hh.1, h'⟩
      cases top
      exacts [ha, hPQ ▸ ha]
    · simp [splitFigure, Boundary.cylinder]
  | cons x L ih =>
    rw [List.pairwise_cons] at hL
    obtain ⟨hx, hx', hx1⟩ := hmem x List.mem_cons_self
    have hfin : ∀ top : Bool, (if top then Q else P).pts.Finite := fun top => Boundary.finite _
    obtain ⟨c, ⟨⟨hc1, hcL⟩, hac⟩, hxc⟩ : ∃ c, ((c < 1 ∧ ∀ y ∈ L, c < y.1) ∧ ∀ top : Bool,
        ∀ a ∈ (if top then Q else P).pts, x.2 < a.1.2 → c < a.1.2) ∧ x.2 < c := by
      have key : ∀ {b : ℝ}, x.2 < b → ∀ᶠ c in 𝓝[>] x.2, c < b := fun h =>
        (gt_mem_nhds h).filter_mono nhdsWithin_le_nhds
      have h2 : ∀ᶠ c in 𝓝[>] x.2, ∀ y ∈ L, c < y.1 :=
        (List.finite_toSet L).eventually_all.2 fun y hy => key (hL.1 y hy)
      have h3 : ∀ᶠ c in 𝓝[>] x.2, ∀ top : Bool, ∀ a ∈ (if top then Q else P).pts,
          x.2 < a.1.2 → c < a.1.2 := by
        refine Filter.eventually_all.2 fun top => (hfin top).eventually_all.2 fun a _ => ?_
        by_cases h : x.2 < a.1.2
        · exact (key h).mono fun c hc _ => hc
        · exact Filter.Eventually.of_forall fun c h' => absurd h' h
      exact ((((key hx1).and h2).and h3).and self_mem_nhdsWithin).exists
    have hne : ∀ top : Bool, ∀ a ∈ (if top then Q else P).pts, a.1.2 ≠ c := fun top a ha h =>
      (hac top a ha (h ▸ hxc)).ne' h
    have hpart : ∀ (R : Boundary V) {S S' : Set ℝ}, S' ⊆ S → part (part R S) S' = part R S' :=
      fun R S S' h => by rw [part_part, inter_eq_self_of_subset_right h]
    have hIio : Ioo x.1 x.2 ⊆ Iio c := fun y hy => hy.2.trans hxc
    have hIoi : ∀ y ∈ L, Ioo y.1 y.2 ⊆ Ioi c := fun y hy z hz => (hcL y hy).trans hz.1
    have hdis : ∀ {y : ℝ}, y ∈ Iio c → y ∉ Ioi c := fun h h' => lt_asymm (mem_Iio.1 h) h'
    have hite : ∀ (S : Set ℝ) (top : Bool) {a}, a ∈ (if top then part Q S else part P S).pts →
        a ∈ (if top then Q else P).pts ∧ a.1.2 ∈ S := fun S top a ha => by cases top <;> exact ha
    obtain ⟨D, h, hDv, hDf⟩ := exists_splitStrip hθ hs hst ht hx hx' hx1
      (isCentred_part hP (Iio c)) (isCentred_part hQ (Iio c))
      (fun a ha => and_congr_left fun h => hout a fun y hy => by
        obtain rfl | hy := List.mem_cons.1 hy
        exacts [ha, fun h' => hdis h (hIoi y hy h')])
      (fun top a ha => by
        obtain ⟨h1, h2⟩ := hite _ top ha
        obtain ⟨h3, h4⟩ := hends top a h1 x List.mem_cons_self
        exact ⟨h3, lt_of_le_of_ne (not_lt.1 fun h => lt_asymm h2 (hac top a h1 h)) h4⟩)
      (by rw [hpart P hIio, hpart Q hIio]; exact hobj x List.mem_cons_self)
    obtain ⟨D', h', hDv', hDf'⟩ := ih hL.2 (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
      (isCentred_part hP (Ioi c)) (isCentred_part hQ (Ioi c))
      (fun a ha => and_congr_left fun h => hout a fun y hy => by
        obtain rfl | hy := List.mem_cons.1 hy
        exacts [fun h' => hdis (hIio h') h, ha y hy])
      (fun top a ha y hy => hends top a (hite _ top ha).1 y (List.mem_cons_of_mem _ hy))
      (fun y hy => by
        rw [hpart P (hIoi y hy), hpart Q (hIoi y hy)]
        exact hobj y (List.mem_cons_of_mem _ hy))
    have hDs : ∀ p ∈ D.support, p.2.1 < c := fun p hp => by
      obtain ⟨top, a, ha, e⟩ | ⟨y, hy, h1⟩ := of_figure_eq_splitFigure (by simpa using hx') hDf hp
      · exact e ▸ (hite _ top ha).2
      · obtain rfl := List.mem_singleton.1 hy
        exact h1.2.trans_lt hxc
    have hDs' : ∀ p ∈ D'.support, c < p.2.1 := fun p hp => by
      obtain ⟨top, a, ha, e⟩ | ⟨y, hy, h1⟩ := of_figure_eq_splitFigure
        (fun y hy => (hmem y (List.mem_cons_of_mem _ hy)).2.1) hDf' hp
      · exact e ▸ (hite _ top ha).2
      · exact (hcL y hy).trans_le h1.1
    obtain ⟨H, e, hv, hf⟩ := exists_beside hθ hP hQ ⟨by linarith, hc1⟩ hne hDs hDs' ⟨h, hDv⟩
      ⟨h', hDv'⟩
    refine ⟨H, e, hv, ?_⟩
    rw [hf, hDf, hDf']
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ?_)
    · rintro (⟨top, a, ha, h, hh, h'⟩ | ⟨top, a, ha, h, hh, h'⟩)
      · refine ⟨top, a, (hite _ top ha).1, h, ⟨hh.1, fun ⟨y, hy, h1⟩ => hh.2 ?_⟩, h'⟩
        obtain rfl | hy := List.mem_cons.1 hy
        · exact ⟨y, List.mem_singleton_self y, h1⟩
        · exact absurd (hIoi y hy h1) (hdis (hite _ top ha).2)
      · refine ⟨top, a, (hite _ top ha).1, h, ⟨hh.1, fun ⟨y, hy, h1⟩ => hh.2 ?_⟩, h'⟩
        obtain rfl | hy := List.mem_cons.1 hy
        · exact absurd (hite _ top ha).2 (hdis (hIio h1))
        · exact ⟨y, hy, h1⟩
    · rintro ⟨top, a, ha, h, hh, h'⟩
      rcases lt_or_gt_of_ne (hne top a ha) with h1 | h1
      · refine Or.inl ⟨top, a, ?_, h, ⟨hh.1, fun ⟨y, hy, h2⟩ => hh.2 ⟨y, ?_, h2⟩⟩, h'⟩
        · cases top <;> exact ⟨ha, h1⟩
        · obtain rfl := List.mem_singleton.1 hy
          exact List.mem_cons_self
      · refine Or.inr ⟨top, a, ?_, h, ⟨hh.1, fun ⟨y, hy, h2⟩ => hh.2 ⟨y, ?_, h2⟩⟩, h'⟩
        · cases top <;> exact ⟨ha, h1⟩
        · exact List.mem_cons_of_mem _ hy
    · have h1 : ∀ y ∈ L, part (part P (Ioi c)) (Ioo y.1 y.2) = part P (Ioo y.1 y.2) :=
        fun y hy => hpart P (hIoi y hy)
      constructor
      · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
        · obtain rfl := List.mem_singleton.1 hy
          exact ⟨y, List.mem_cons_self, by rw [hpart P hIio]⟩
        · exact ⟨y, List.mem_cons_of_mem _ hy, by rw [h1 y hy]⟩
      · rintro ⟨y, hy, rfl⟩
        obtain rfl | hy := List.mem_cons.1 hy
        · exact Or.inl ⟨y, List.mem_singleton_self y, by rw [hpart P hIio]⟩
        · exact Or.inr ⟨y, hy, by rw [h1 y hy]⟩

end FurtherNotions.KirbyValue

end
