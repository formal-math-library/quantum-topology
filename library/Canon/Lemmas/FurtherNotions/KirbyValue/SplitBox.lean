/-
Parallel legs of a coupon with vertical legs that are joined to one leg.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.SplitLeg
import Canon.Lemmas.FurtherNotions.KirbyValue.StackedAt

/-!
# Parallel legs of a coupon in a box

In a box a coupon has vertical legs above and below.  Parallel legs may be joined to one leg, whose
colour is the product of their colours.

## Main definitions

* `FurtherNotions.KirbyValue.splitBoxFigure`: the coupon with joined legs.

## Main results

* `FurtherNotions.KirbyValue.exists_splitBox`: its value is the colour of the coupon.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open FurtherNotions.KirbyPlug (IsStrict)
open FurtherNotions.KirbyStack (part)
open ShortProofs.SurgeryHQFT (straightFigure exists_straightCoupon)
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherNotions.KirbyValue

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- A point lies over one of the strips of `L`. -/
def IsOver (L : List (ℝ × ℝ)) (y : ℝ) : Prop :=
  ∃ x ∈ L, y ∈ Ioo x.1 x.2

/-- A coupon of colour `u` over the interval from `lo` to `hi`, between the heights `s` and `t`,
with vertical legs.  The legs below it that lie over the strips of `K` end at coupons with
identities between the heights `s₀` and `t₀`, and those above it that lie over the strips of `L` at
coupons between the heights `s₁` and `t₁`. -/
def splitBoxFigure (A A' B' B : Boundary V) (K L : List (ℝ × ℝ)) (lo hi s₀ t₀ s t s₁ t₁ : ℝ)
    (u : Arrow V) : Figure V :=
  verticalFigure ({p | p.1 ∈ A.pts ∧ IsOver K p.1.1.2 ∧ p.2 ∈ Icc 0 s₀} ∪
      {p | p.1 ∈ A'.pts ∧ (IsOver K p.1.1.2 → t₀ ≤ p.2) ∧ p.2 ∈ Icc 0 s} ∪
      ({p | p.1 ∈ B'.pts ∧ (IsOver L p.1.1.2 → p.2 ≤ s₁) ∧ p.2 ∈ Icc t 1} ∪
      {p | p.1 ∈ B.pts ∧ IsOver L p.1.1.2 ∧ p.2 ∈ Icc t₁ 1})) ⊔
    (∅, (splitFigure A A' K s₀ t₀).2 ∪ {(unitSquare.domRestrict fun q =>
      ((1 / 2 : ℝ), lo + q.1 * (hi - lo), s + q.2 * (t - s)), u)} ∪ (splitFigure B' B L s₁ t₁).2)

omit [MonoidalCategory V] [RightRigidCategory V] in
/-- An affine change of the heights carries vertical ribbons to vertical ribbons. -/
theorem verticalFigure_map_affine (S : Set (((ℝ × ℝ) × (ℝ × ℝ) × V × Bool) × ℝ)) (b : ℝ) {c : ℝ}
    (hc : 0 < c) : (verticalFigure S).map (heightMap fun z => b + c * z) =
      verticalFigure {p | (p.1, (p.2 - b) / c) ∈ S} := by
  have h : ∀ z, HasDerivAt (fun z => b + c * z) c z := fun z => by
    simpa using ((hasDerivAt_id z).const_mul c).const_add b
  rw [verticalFigure_map S (fun z => (h z).differentiableAt) fun z => by rwa [(h z).deriv]]
  congr 1
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have e : (b + c * q.2 - b) / c = q.2 := by
      field_simp
      ring
    exact (congrArg (fun z => (q.1, z) ∈ S) e).mpr hq
  · intro hp
    refine ⟨_, hp, Prod.ext rfl ?_⟩
    show b + c * ((p.2 - b) / c) = p.2
    field_simp
    ring

section

variable {b c x y : ℝ} (hc : 0 < c)

include hc

/-- The coordinate on the interval from `b` to `b + c` keeps the order. -/
theorem div_le_div_sub_iff : (x - b) / c ≤ (y - b) / c ↔ x ≤ y := by
  rw [div_le_div_iff_of_pos_right hc, sub_le_sub_iff_right]

/-- A place has a nonnegative coordinate if and only if it does not lie below `b`. -/
theorem div_sub_nonneg : 0 ≤ (x - b) / c ↔ b ≤ x := by
  rw [le_div_iff₀ hc, zero_mul, sub_nonneg]

/-- A place has a coordinate of at most one if and only if it does not lie above `b + c`. -/
theorem div_sub_le_one : (x - b) / c ≤ 1 ↔ x ≤ b + c := by
  rw [div_le_one hc, sub_le_iff_le_add']

end

/-- A square at other heights. -/
theorem heightMap_comp_square {b c : ℝ} (hc : 0 < c) (lo hi s t : ℝ) :
    (heightMap fun z => b + c * z) ∘ (unitSquare.domRestrict fun q => ((1 / 2 : ℝ),
      lo + q.1 * (hi - lo), (s - b) / c + q.2 * ((t - b) / c - (s - b) / c))) =
        unitSquare.domRestrict fun q => ((1 / 2 : ℝ), lo + q.1 * (hi - lo), s + q.2 * (t - s)) := by
  funext q
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show b + c * ((s - b) / c + q.1.2 * ((t - b) / c - (s - b) / c)) = s + q.1.2 * (t - s)
  field_simp
  ring

/-- A row of split ribbons at other heights. -/
theorem splitFigure_map (P Q : Boundary V) (L : List (ℝ × ℝ)) (s t b : ℝ) {c : ℝ} (hc : 0 < c) :
    (splitFigure P Q L ((s - b) / c) ((t - b) / c)).map (heightMap fun z => b + c * z) =
      verticalFigure ({p | p.1 ∈ P.pts ∧ (IsOver L p.1.1.2 → p.2 ≤ s) ∧ p.2 ∈ Icc b (b + c)} ∪
        {p | p.1 ∈ Q.pts ∧ (IsOver L p.1.1.2 → t ≤ p.2) ∧ p.2 ∈ Icc b (b + c)}) ⊔
          (∅, (splitFigure P Q L s t).2) := by
  have e : splitFigure P Q L ((s - b) / c) ((t - b) / c) = verticalFigure
      ({p | p.1 ∈ P.pts ∧ (IsOver L p.1.1.2 → p.2 ≤ (s - b) / c) ∧ p.2 ∈ Icc 0 1} ∪
        {p | p.1 ∈ Q.pts ∧ (IsOver L p.1.1.2 → (t - b) / c ≤ p.2) ∧ p.2 ∈ Icc 0 1}) ⊔
          (∅, (splitFigure P Q L ((s - b) / c) ((t - b) / c)).2) := by
    refine Prod.ext ?_ (empty_union _).symm
    ext z
    constructor
    · rintro ⟨top, a, ha, h, hh, h'⟩
      cases top
      · exact Or.inl ⟨(a, h), Or.inl ⟨ha, hh.2, hh.1⟩, h'⟩
      · exact Or.inl ⟨(a, h), Or.inr ⟨ha, hh.2, hh.1⟩, h'⟩
    · rintro (⟨⟨a, h⟩, hp | hp, h'⟩ | h)
      · exact ⟨false, a, hp.1, h, ⟨hp.2.2, hp.2.1⟩, h'⟩
      · exact ⟨true, a, hp.1, h, ⟨hp.2.2, hp.2.1⟩, h'⟩
      · exact absurd h (notMem_empty _)
  rw [e, Figure.map_sup, verticalFigure_map_affine _ _ hc]
  refine congrArg₂ _ (congrArg _ ?_) (Prod.ext (image_empty _) ?_)
  · ext p
    simp only [mem_union, mem_ofPred_eq, mem_Icc, div_le_div_sub_iff hc, div_sub_nonneg hc,
      div_sub_le_one hc]
  · ext w
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, Prod.ext (heightMap_comp_square hc _ _ _ _) rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, Prod.ext (heightMap_comp_square hc _ _ _ _) rfl⟩

omit [MonoidalCategory V] [RightRigidCategory V] in
/-- A coupon with vertical legs at other heights. -/
theorem straightFigure_map {A B : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    (lo hi s t : ℝ) (u : Arrow V) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    (straightFigure A B lo hi ((s - b) / c) ((t - b) / c) u).map (heightMap fun z => b + c * z) =
      verticalFigure ({p | p.1 ∈ A.pts ∧ p.2 ∈ Icc b s} ∪ {p | p.1 ∈ B.pts ∧ p.2 ∈ Icc t (b + c)}) ⊔
        (∅, {(unitSquare.domRestrict fun q =>
          ((1 / 2 : ℝ), lo + q.1 * (hi - lo), s + q.2 * (t - s)), u)}) := by
  have e : straightFigure A B lo hi ((s - b) / c) ((t - b) / c) u =
      verticalFigure ({p | p.1 ∈ A.pts ∧ p.2 ∈ Icc 0 ((s - b) / c)} ∪
        {p | p.1 ∈ B.pts ∧ p.2 ∈ Icc ((t - b) / c) 1}) ⊔ (∅, {(unitSquare.domRestrict fun q =>
          ((1 / 2 : ℝ), lo + q.1 * (hi - lo), (s - b) / c + q.2 * ((t - b) / c - (s - b) / c)),
            u)}) := by
    refine Prod.ext ?_ (by simp [straightFigure, Prod.snd_iSup, verticalFigure])
    ext z
    refine (mem_straightFigure_fst_iff hA hB).trans ⟨?_, ?_⟩
    · rintro ⟨top, a, ha, h, hh, h'⟩
      cases top
      · exact Or.inl ⟨(a, h), Or.inl ⟨ha, hh⟩, h'⟩
      · exact Or.inl ⟨(a, h), Or.inr ⟨ha, hh⟩, h'⟩
    · rintro (⟨⟨a, h⟩, hp | hp, h'⟩ | h)
      · exact ⟨false, a, hp.1, h, hp.2, h'⟩
      · exact ⟨true, a, hp.1, h, hp.2, h'⟩
      · exact absurd h (notMem_empty _)
  rw [e, Figure.map_sup, verticalFigure_map_affine _ _ hc]
  refine congrArg₂ _ (congrArg _ ?_) (Prod.ext (image_empty _) ?_)
  · ext p
    simp only [mem_union, mem_ofPred_eq, mem_Icc, div_le_div_sub_iff hc, div_sub_nonneg hc,
      div_sub_le_one hc]
  · exact image_singleton.trans (congrArg _ (Prod.ext (heightMap_comp_square hc _ _ _ _) rfl))

/-- The points of `P` and `Q` differ only over the strips of `L`, and over every strip they have the
same object as value. -/
def IsJoined (P Q : Boundary V) (L : List (ℝ × ℝ)) : Prop :=
  (L.Pairwise fun x y => x.2 < y.1) ∧ (∀ x ∈ L, 0 < x.1 ∧ x.1 < x.2 ∧ x.2 < 1) ∧
    (∀ a, ¬ IsOver L a.1.2 → (a ∈ P.pts ↔ a ∈ Q.pts)) ∧
    (∀ top : Bool, ∀ a ∈ (if top then Q else P).pts, ∀ x ∈ L, a.1.2 ≠ x.1 ∧ a.1.2 ≠ x.2) ∧
    ∀ x ∈ L, (part P (Ioo x.1 x.2)).evalObj = (part Q (Ioo x.1 x.2)).evalObj

variable [IsStrict V] [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}

/-- **Parallel legs of a coupon in a box joined to one leg.** -/
theorem exists_splitBox (hθ : TensorCat.IsRibbon θ) {A A' B' B : Boundary V} (hA : A.IsCentred)
    (hA' : A'.IsCentred) (hB' : B'.IsCentred) (hB : B.IsCentred) {K L : List (ℝ × ℝ)}
    (hK : IsJoined A A' K) (hL : IsJoined B' B L) {lo hi s₀ t₀ s t s₁ t₁ : ℝ}
    (hlo : 0 < lo) (hlohi : lo < hi) (hhi : hi < 1) (hAy : ∀ a ∈ A'.pts, a.1.2 ∈ Ioo lo hi)
    (hBy : ∀ a ∈ B'.pts, a.1.2 ∈ Ioo lo hi) (h0 : 0 < s₀) (h1 : s₀ < t₀) (h2 : t₀ < s)
    (h3 : s < t) (h4 : t < s₁) (h5 : s₁ < t₁) (h6 : t₁ < 1) (f : A.evalObj ⟶ B.evalObj) :
    ∃ F : Diagram A B, F.presentedVal hθ hA hB = f ∧
      F.figure = splitBoxFigure A A' B' B K L lo hi s₀ t₀ s t s₁ t₁ (Arrow.mk f) := by
  obtain ⟨m, hm, hm'⟩ : ∃ m, t₀ < m ∧ m < s := exists_between h2
  obtain ⟨n, hn, hn'⟩ : ∃ n, t < n ∧ n < s₁ := exists_between h4
  have hm0 : 0 < m := by linarith
  have hn1 : 0 < 1 - n := by linarith
  have hmn : 0 < n - m := by linarith
  have hm1 : 0 < 1 - m := by linarith
  obtain ⟨T, e, hTv, hTf⟩ := exists_splitRow hθ (div_pos h0 hm0) (div_lt_div_of_pos_right h1 hm0)
    ((div_lt_one hm0).2 hm) K hK.1 hK.2.1 hA hA'
    (fun a ha => hK.2.2.1 a fun ⟨x, hx, h⟩ => ha x hx h) hK.2.2.2.1 hK.2.2.2.2
  obtain ⟨T', e', hTv', hTf'⟩ := exists_splitRow hθ (s := (s₁ - n) / (1 - n))
    (t := (t₁ - n) / (1 - n)) (div_pos (by linarith) hn1)
    (div_lt_div_of_pos_right (by linarith) hn1) ((div_lt_one hn1).2 (by linarith)) L hL.1 hL.2.1 hB'
    hB (fun a ha => hL.2.2.1 a fun ⟨x, hx, h⟩ => ha x hx h) hL.2.2.2.1 hL.2.2.2.2
  obtain ⟨G, hGv, hGf⟩ := exists_straightCoupon hθ hA' hB' hlo hlohi hhi hAy hBy
    (s₀ := (s - m) / (n - m)) (s₁ := (t - m) / (n - m)) (div_pos (by linarith) hmn)
    (div_lt_div_of_pos_right (by linarith) hmn) ((div_lt_one hmn).2 (by linarith))
    (eqToHom e.symm ≫ f ≫ eqToHom e'.symm)
  obtain ⟨H, hHv, hHf⟩ := exists_stackedAt hθ hA' hB' hB G T' (m := (n - m) / (1 - m))
    ⟨div_pos hmn hm1, (div_lt_one hm1).2 (by linarith)⟩
  obtain ⟨F, hFv, hFf⟩ := exists_stackedAt hθ hA hA' hB T H (m := m) ⟨hm0, by linarith⟩
  refine ⟨F, ?_, ?_⟩
  · rw [hFv, hHv, hTv, hTv', hGv]
    simp
  rw [Assembly.arrow_mk_eqToHom] at hGf
  have hdiff : ∀ {h : ℝ → ℝ}, ContDiff ℝ ∞ h → Differentiable ℝ (heightMap h) := fun h =>
    (contDiff_heightMap h).differentiable (by simp)
  have hcomp : ∀ h h' : ℝ → ℝ, heightMap h ∘ heightMap h' = heightMap fun z => h (h' z) :=
    fun h h' => rfl
  have h7 : ∀ z, m + (1 - m) * ((n - m) / (1 - m) * z) = m + (n - m) * z := fun z => by
    field_simp
  have h8 : ∀ z, m + (1 - m) * ((n - m) / (1 - m) + (1 - (n - m) / (1 - m)) * z) =
      n + (1 - n) * z := fun z => by
    field_simp
    ring
  have h9 := splitFigure_map A A' K s₀ t₀ 0 hm0
  simp only [zero_add, sub_zero] at h9
  rw [hFf, hHf, Figure.map_sup, Figure.map_map (hdiff (by fun_prop)) (hdiff (by fun_prop)),
    Figure.map_map (hdiff (by fun_prop)) (hdiff (by fun_prop)), hcomp, hcomp, funext h7, funext h8,
    hTf, hTf', hGf, h9, splitFigure_map _ _ _ _ _ _ hn1, straightFigure_map hA' hB' _ _ _ _ _ _ hmn,
    add_sub_cancel, add_sub_cancel, sup_sup_sup_comm (verticalFigure _) (∅, {_}),
    sup_sup_sup_comm, ← verticalFigure_union, ← verticalFigure_union]
  refine congrArg₂ _ (congrArg _ (Set.ext fun p => ⟨?_, ?_⟩)) (Prod.ext (by simp) ?_)
  · rintro ((⟨h, h', hp⟩ | ⟨h, h', hp⟩) | (⟨h, hp⟩ | ⟨h, hp⟩) | ⟨h, h', hp⟩ | ⟨h, h', hp⟩)
    · by_cases hK' : IsOver K p.1.1.2
      · exact Or.inl (Or.inl ⟨h, hK', hp.1, h' hK'⟩)
      · exact Or.inl (Or.inr ⟨(hK.2.2.1 _ hK').1 h, fun h => absurd h hK', hp.1, hp.2.trans hm'.le⟩)
    · exact Or.inl (Or.inr ⟨h, h', hp.1, hp.2.trans hm'.le⟩)
    · exact Or.inl (Or.inr ⟨h, fun _ => hm.le.trans hp.1, hm0.le.trans hp.1, hp.2⟩)
    · exact Or.inr (Or.inl ⟨h, fun _ => hp.2.trans hn'.le, hp.1, by linarith [hp.2]⟩)
    · exact Or.inr (Or.inl ⟨h, h', hn.le.trans hp.1, hp.2⟩)
    · by_cases hL' : IsOver L p.1.1.2
      · exact Or.inr (Or.inr ⟨h, hL', h' hL', hp.2⟩)
      · exact Or.inr (Or.inl ⟨(hL.2.2.1 _ hL').2 h, fun h => absurd h hL', hn.le.trans hp.1, hp.2⟩)
  · rintro ((⟨h, h', hp⟩ | ⟨h, h', hp⟩) | ⟨h, h', hp⟩ | ⟨h, h', hp⟩)
    · exact Or.inl (Or.inl ⟨h, fun _ => hp.2, hp.1, by linarith [hp.2]⟩)
    · rcases le_total p.2 m with hpm | hpm
      · exact Or.inl (Or.inr ⟨h, h', hp.1, hpm⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨h, hpm, hp.2⟩))
    · rcases le_total p.2 n with hpn | hpn
      · exact Or.inr (Or.inl (Or.inr ⟨h, hp.1, hpn⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h, h', hpn, hp.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, fun _ => hp.1, by linarith [hp.1], hp.2⟩))
  · simp only [Prod.snd_sup, sup_eq_union, union_assoc]

end FurtherNotions.KirbyValue

end
