/-
Strands of Kirby tangles that are bent over.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.PlainClass
import Canon.Lemmas.FurtherNotions.KirbyHandles.TurnedDraws
import Canon.Lemmas.FurtherNotions.KirbySteps.NestedCaps

/-!
# Bent strands

Vertical lines of the cube that are bent over, one inside the other, are the nested maxima of a
Kirby tangle without dotted unknots, and there is room for them between vertical strands.  Turned by
a half turn they are nested minima.

## Main definitions

* `Kirby.CubeTangle.bentLine`: a vertical line that is bent over.

## Main results

* `Kirby.CubeTangle.exists_nestedCap`: nested maxima between vertical strands.
* `Kirby.CubeTangle.exists_nestedCup`: nested minima between vertical strands.
-/

open CategoryTheory MonoidalCategory Set TangleB
open FurtherNotions.KirbyHandles FurtherNotions.KirbyHandles.Undotted

noncomputable section

namespace Kirby.CubeTangle

open KirbyDiagram

variable {A U N X Y : Finset ℝ} {a b c d : ℕ}

/-- The line over `x`, bent over to the line over `1 - x`. -/
def bentLine (x : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ t ∈ Icc (0 : ℝ) 1,
    p = ((bendMap id (1 / 2) (x, t)).1, 0, (bendMap id (1 / 2) (x, t)).2 / 2)}

/-- A bent line is its own mirror image. -/
theorem mem_bentLine_one_sub {x y z w : ℝ} :
    (1 - y, z, w) ∈ bentLine x ↔ (y, z, w) ∈ bentLine x := by
  have h : ∀ y z w, (y, z, w) ∈ bentLine x → (1 - y, z, w) ∈ bentLine x := by
    rintro _ _ _ ⟨t, ht, e⟩
    obtain ⟨rfl, h⟩ := Prod.mk.inj e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    refine ⟨1 - t, ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, ?_⟩
    simp only [bendMap, id_eq, Curve.smoothStep_one_sub, Curve.smoothHump_one_sub, mul_sub, mul_one,
      Real.cos_pi_sub, Real.sin_pi_sub]
    refine Prod.ext ?_ rfl
    simp only
    ring
  exact ⟨fun h' => by simpa using h _ _ _ h', h _ _ _⟩

/-- The ends of a bent line. -/
theorem mem_bentLine_zero {u x : ℝ} (hu : u < 1 / 2) :
    (x, 0, 0) ∈ bentLine u ↔ x = u ∨ 1 - x = u := by
  constructor
  · rintro ⟨t, ht, e⟩
    obtain ⟨rfl, h⟩ := Prod.mk.inj e
    have h1 := smoothHump_le_bendMap_snd id (p := (u, t)) hu.le
    have h2 : (bendMap id (1 / 2) (u, t)).2 = 0 := by
      have := congrArg Prod.snd h
      simp only at this
      linarith
    obtain rfl | h0 := ht.1.eq_or_lt
    · exact Or.inl (by rw [bendMap_of_le _ _ (by norm_num)]; rfl)
    obtain rfl | h0' := ht.2.eq_or_lt
    · exact Or.inr (by rw [bendMap_of_ge _ _ (by norm_num)]; simp)
    exact absurd (h1.trans_eq h2) (Curve.smoothHump_pos h0 h0').not_ge
  · have h : (u, (0 : ℝ), (0 : ℝ)) ∈ bentLine u :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [bendMap_of_le _ _ (by norm_num)]; simp⟩
    rintro (rfl | rfl)
    · exact h
    · exact mem_bentLine_one_sub.1 h

/-- A bent line does not reach the top of the cube. -/
theorem snd_snd_lt_one_of_mem_bentLine {u : ℝ} (hu : 0 < u ∧ u < 1 / 2) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ bentLine u) : p.2.2 < 1 := by
  obtain ⟨t, -, rfl⟩ := hp
  have := bendMap_snd_le id (p := (u, t)) hu.2.le
  simp only at this ⊢
  linarith [hu.1]

/-- The places `A` on the left of the places `U`, and the places `N` on the right of their mirror
images. -/
structure AreBendPlaces (A U N : Finset ℝ) : Prop where
  left : ∀ x ∈ A, x ∈ Ioo (0 : ℝ) (1 / 2) ∧ ∀ u ∈ U, x < u
  middle : ∀ u ∈ U, u ∈ Ioo (0 : ℝ) (1 / 2)
  right : ∀ x ∈ N, x ∈ Ioo (1 / 2 : ℝ) 1 ∧ ∀ u ∈ U, 1 - u < x

/-- The mirror images of the places. -/
theorem AreBendPlaces.mirror (h : AreBendPlaces A U N) :
    AreBendPlaces (N.image fun x => 1 - x) U (A.image fun x => 1 - x) := by
  refine ⟨fun x hx => ?_, h.middle, fun x hx => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have h1 := h.right y hy
    exact ⟨⟨by linarith [h1.1.2], by linarith [h1.1.1]⟩, fun u hu => by linarith [h1.2 u hu]⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have h1 := h.left y hy
    exact ⟨⟨by linarith [h1.1.2], by linarith [h1.1.1]⟩, fun u hu => by linarith [h1.2 u hu]⟩

/-- Vertical lines over `A` and `N` and the lines over `U`, bent over. -/
def bentLines (A U N : Finset ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1 ∈ A ∨ p.1 ∈ N) ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1} ∪ ⋃ u ∈ U, bentLine u

/-- Bent lines between vertical lines, in a box of height `2`. -/
theorem AreBendPlaces.exists_draws (h : AreBendPlaces A U N) (ha : A.card = a) (hb : N.card = b) :
    ∃ (p q : ℕ) (S : FramedTangleB p q), Draws (bundle a ◁ maxima U.card ▷ bundle b) S ∧
      S.width = 1 ∧ S.height = 2 ∧ S.toTangleB.HasVerticalEnds ∧ S.IsBlackboard ∧
        (fun p => (p.1, p.2.1, p.2.2 / 2)) '' S.carrier = bentLines A U N := by
  subst ha hb
  have hr : ∀ S : Finset ℝ, range (S.orderEmbOfFin rfl) = S := fun S =>
    Finset.range_orderEmbOfFin S rfl
  have hm : ∀ (S : Finset ℝ) i, S.orderEmbOfFin rfl i ∈ S := fun S => S.orderEmbOfFin_mem rfl
  obtain ⟨p, q, S, hS, hw, hh, hv, -, hf⟩ := FurtherNotions.KirbySteps.exists_draws_bent
    (f := fun x => x) isIncrDiffeo_id (C := 1 / 2) (w := 1) (H := 2)
    (A.orderEmbOfFin rfl).strictMono (U.orderEmbOfFin rfl).strictMono
    (N.orderEmbOfFin rfl).strictMono (fun i => (h.middle _ (hm U i)).2)
    (fun i => ⟨(h.left _ (hm A i)).1.1, by linarith [(h.left _ (hm A i)).1.2]⟩)
    (fun i => ⟨(h.middle _ (hm U i)).1, by linarith [(h.middle _ (hm U i)).1]⟩)
    (fun i => ⟨by linarith [(h.right _ (hm N i)).1.1], (h.right _ (hm N i)).1.2⟩)
    (fun i j => (h.left _ (hm A i)).2 _ (hm U j))
    (fun i j => by linarith [(h.left _ (hm A i)).1.2, (h.right _ (hm N j)).1.1])
    (fun i j => by linarith [(h.right _ (hm N j)).2 _ (hm U i)]) one_pos one_lt_two
    (fun i => by linarith [(h.middle _ (hm U i)).1])
  refine ⟨p, q, S, hS, hw, hh, hv, FramedTangleB.isBlackboard_iff_forall_mem_framing.2
    fun q hq => ?_, ?_⟩
  · obtain ⟨p, -, rfl⟩ := hf.subset hq
    rfl
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨ν, hν⟩ := (FurtherNotions.RelativeHandlebody.mem_carrier_iff_exists_framing S).1 hp
    obtain ⟨r, hr', e⟩ := hf.subset hν
    obtain rfl := congrArg Prod.fst e
    obtain ⟨h1, h2⟩ | ⟨i, t, ht, rfl⟩ := hr'
    · rw [hr, hr] at h1
      exact Or.inl ⟨h1, rfl, by simpa using div_nonneg h2.1 two_pos.le, by
        simpa using div_le_one_of_le₀ h2.2 two_pos.le⟩
    · exact Or.inr (mem_biUnion (hm U i) ⟨t, ht, rfl⟩)
  · have key : ∀ r : ℝ × ℝ, r ∈ (range (A.orderEmbOfFin rfl) ∪ range (N.orderEmbOfFin rfl)) ×ˢ
        Icc (0 : ℝ) 2 ∪ {u | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1,
          u = bendMap (fun x => x) (1 / 2) (U.orderEmbOfFin rfl i, t)} →
        (r.1, 0, r.2 / 2) ∈ (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 / 2)) '' S.carrier :=
      fun r hr => ⟨_, (FurtherNotions.RelativeHandlebody.mem_carrier_iff_exists_framing S).2
        ⟨_, hf.superset ⟨r, hr, rfl⟩⟩, rfl⟩
    rintro (⟨h1, h2, h3⟩ | h1)
    · have := key (v.1, 2 * v.2.2) (Or.inl ⟨by rw [hr, hr]; exact h1, by
        simpa using h3.1, by linarith [h3.2]⟩)
      rwa [mul_div_cancel_left₀ _ two_ne_zero, ← h2] at this
    · obtain ⟨u, hu, t, ht, rfl⟩ := mem_iUnion₂.1 h1
      obtain ⟨i, rfl⟩ := (hr U).superset hu
      exact key _ (Or.inr ⟨i, t, ht, rfl⟩)

/-- The lower ends of bent lines between vertical lines. -/
theorem AreBendPlaces.mem_bentLines_zero (h : AreBendPlaces A U N) {x : ℝ} :
    (x, 0, 0) ∈ bentLines A U N ↔ x ∈ A ∨ x ∈ U ∨ 1 - x ∈ U ∨ x ∈ N := by
  have h1 : (x, (0 : ℝ), (0 : ℝ)) ∈ ⋃ u ∈ U, bentLine u ↔ x ∈ U ∨ 1 - x ∈ U := by
    rw [mem_iUnion₂]
    constructor
    · rintro ⟨u, hu, hx⟩
      obtain rfl | rfl := (mem_bentLine_zero (h.middle u hu).2).1 hx
      exacts [Or.inl hu, Or.inr hu]
    · rintro (hx | hx)
      · exact ⟨x, hx, (mem_bentLine_zero (h.middle x hx).2).2 (Or.inl rfl)⟩
      · exact ⟨1 - x, hx, (mem_bentLine_zero (h.middle _ hx).2).2 (Or.inr rfl)⟩
  rw [bentLines, mem_union, h1]
  simp only [mem_ofPred_eq, left_mem_Icc, zero_le_one, and_true]
  tauto

/-- The upper ends of bent lines between vertical lines. -/
theorem AreBendPlaces.mem_bentLines_one (h : AreBendPlaces A U N) {x : ℝ} :
    (x, 0, 1) ∈ bentLines A U N ↔ x ∈ A ∨ x ∈ N := by
  refine ⟨?_, fun hx => Or.inl ⟨hx, rfl, right_mem_Icc.2 zero_le_one⟩⟩
  rintro (hx | hx)
  · exact hx.1
  · obtain ⟨u, hu, hx⟩ := mem_iUnion₂.1 hx
    exact absurd (snd_snd_lt_one_of_mem_bentLine (h.middle u hu) hx) (lt_irrefl _)

/-- A diagram between vertical strands and its undotted tangle. -/
theorem draws_undot_tensor {D : KirbyDiagram c d} {p q : ℕ} {S : FramedTangleB p q}
    (h : Draws (bundle a ◁ undot D ▷ bundle b) S) :
    Draws (undot (((KirbyDiagram.id a).tensor D).tensor (KirbyDiagram.id b))) S := by
  have e : (𝟙 (bundle a) ⊗ₘ undot D) ⊗ₘ 𝟙 (bundle b) =
      (α_ _ _ _).hom ≫ bundle a ◁ undot D ▷ bundle b ≫ (α_ _ _ _).inv := by
    monoidal
  change Draws ((𝟙 (bundle a) ⊗ₘ undot D) ⊗ₘ 𝟙 (bundle b)) S
  rw [e, PROB.Presented.associator_eq, PROB.Presented.associator_eq]
  exact h.conj (congrArg PROB.Presented.mk (Nat.add_assoc _ _ _))
    (congrArg PROB.Presented.mk (Nat.add_assoc _ _ _).symm)

/-- **Nested maxima** between vertical strands. -/
theorem exists_nestedCap (h : AreBendPlaces A U N)
    (hX : ∀ x, x ∈ X ↔ x ∈ A ∨ x ∈ U ∨ 1 - x ∈ U ∨ x ∈ N) (hY : ∀ x, x ∈ Y ↔ x ∈ A ∨ x ∈ N) :
    ∃ K : CubeTangle X Y, K.disks = ∅ ∧
      K.undotted = {p | p.1 ∈ Y ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1} ∪ ⋃ u ∈ U, bentLine u ∧
      HasClass (((KirbyDiagram.id A.card).tensor (nestedCap U.card)).tensor
        (KirbyDiagram.id N.card)) K := by
  obtain ⟨p, q, S, hS, hw, hh, hv, hb, hc⟩ := h.exists_draws rfl rfl
  rw [← undot_nestedCap] at hS
  obtain ⟨X', Y', K, hK, hu⟩ := exists_isPlain_of_draws (draws_undot_tensor hS) hb hv
  simp only [hw, hh, div_one] at hu
  rw [hc] at hu
  obtain rfl : X' = X := by
    ext x
    rw [K.mem_source_iff, hu, h.mem_bentLines_zero, hX]
  obtain rfl : Y' = Y := by
    ext x
    rw [K.mem_target_iff, hu, h.mem_bentLines_one, hY]
  refine ⟨K, hK.1, by simp only [hu, bentLines, hY], hK.hasClass ?_⟩
  exact ((isUndotted_id _).tensor (isUndotted_nestedCap _)).tensor (isUndotted_id _)

/-- The points of a reflected framed tangle. -/
theorem mem_carrier_flip {m n : ℕ} (fx fz : Bool) (S : FramedTangleB m n) {p : ℝ × ℝ × ℝ} :
    p ∈ (S.flip fx fz).carrier ↔ flipPoint fx fz S.width S.height p ∈ S.carrier := by
  rw [FurtherNotions.RelativeHandlebody.mem_carrier_iff_exists_framing, framing_flip,
    FurtherNotions.RelativeHandlebody.mem_carrier_iff_exists_framing]
  constructor
  · rintro ⟨_, ⟨r, ν⟩, hr, e⟩
    obtain ⟨rfl, -⟩ := Prod.mk.inj e
    exact ⟨ν, by rwa [flipPoint_flipPoint]⟩
  · rintro ⟨ν, hν⟩
    exact ⟨_, _, hν, Prod.ext (flipPoint_flipPoint ..) rfl⟩

/-- **Nested minima** between vertical strands. -/
theorem exists_nestedCup (h : AreBendPlaces A U N)
    (hX : ∀ x, x ∈ X ↔ x ∈ A ∨ x ∈ U ∨ 1 - x ∈ U ∨ x ∈ N) (hY : ∀ x, x ∈ Y ↔ x ∈ A ∨ x ∈ N) :
    ∃ K : CubeTangle Y X, K.disks = ∅ ∧
      K.undotted = {p | p.1 ∈ Y ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1} ∪
        ⋃ u ∈ U, (fun p => (p.1, p.2.1, 1 - p.2.2)) '' bentLine u ∧
      HasClass (((KirbyDiagram.id A.card).tensor (nestedCup U.card)).tensor
        (KirbyDiagram.id N.card)) K := by
  have hi : Function.Injective fun x : ℝ => 1 - x := sub_right_injective
  obtain ⟨p, q, S, hS, hw, hh, hv, hb, hc⟩ := h.mirror.exists_draws
    (Finset.card_image_of_injective N hi) (Finset.card_image_of_injective A hi)
  have hT : Draws (bundle A.card ◁ undot (nestedCup U.card) ▷ bundle N.card)
      (S.flip true true) := by
    have h1 := hS.turned
    rw [turned_maxima_between] at h1
    have h2 := h1.conj
      (congrArg PROB.Presented.mk (show A.card + (0 + N.card) = N.card + (0 + A.card) by omega))
      (congrArg PROB.Presented.mk (show N.card + (U.card + U.card + A.card) =
        A.card + (U.card + U.card + N.card) by omega))
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id,
      Category.id_comp] at h2
    rw [undot_nestedCup]
    exact h2
  obtain ⟨Y', X', K, hK, hu⟩ := exists_isPlain_of_draws (draws_undot_tensor hT) (hb.flip true true)
    (hasVerticalEnds_flip hv true true)
  have hm : ∀ x y z, (x, y, z) ∈ K.undotted ↔ (1 - x, y, 1 - z) ∈
      bentLines (N.image fun x => 1 - x) U (A.image fun x => 1 - x) := by
    intro x y z
    rw [hu, ← hc, show (S.flip true true).width = 1 from hw,
      show (S.flip true true).height = 2 from hh]
    constructor
    · rintro ⟨r, hr, e⟩
      obtain ⟨rfl, rfl, rfl⟩ : r.1 = x ∧ r.2.1 = y ∧ r.2.2 / 2 = z := by simpa using e
      exact ⟨_, (mem_carrier_flip true true S).1 hr,
        by simp [flipPoint, flipCoord, hw, hh, sub_div]⟩
    · rintro ⟨r, hr, e⟩
      obtain ⟨e₁, rfl, e₂⟩ : r.1 = 1 - x ∧ r.2.1 = y ∧ r.2.2 / 2 = 1 - z := by simpa using e
      exact ⟨_, (mem_carrier_flip true true S).2 (by rwa [flipPoint_flipPoint]),
        by simp [flipPoint, flipCoord, hw, hh, e₁, sub_div, e₂]⟩
  have hA : ∀ (B : Finset ℝ) x, 1 - x ∈ B.image (fun x => 1 - x) ↔ x ∈ B := fun B x =>
    hi.mem_finset_image
  obtain rfl : Y' = Y := by
    ext x
    rw [K.mem_source_iff, hm, sub_zero, h.mirror.mem_bentLines_one, hA, hA, hY, or_comm]
  obtain rfl : X' = X := by
    ext x
    rw [K.mem_target_iff, hm, sub_self, h.mirror.mem_bentLines_zero, hA, hA, hX, sub_sub_cancel]
    tauto
  refine ⟨K, hK.1, ?_, hK.hasClass ?_⟩
  · ext ⟨x, y, z⟩
    rw [hm, bentLines, mem_union, mem_union, mem_iUnion₂, mem_iUnion₂]
    refine or_congr ?_ (exists₂_congr fun u _ => ?_)
    · simp only [mem_ofPred_eq, hA, hY, or_comm, ← Icc.mem_iff_one_sub_mem]
    · rw [mem_bentLine_one_sub]
      refine ⟨fun h => ⟨_, h, by simp⟩, ?_⟩
      rintro ⟨q, hq, e⟩
      obtain ⟨rfl, rfl, rfl⟩ : q.1 = x ∧ q.2.1 = y ∧ 1 - q.2.2 = z := by simpa using e
      rwa [sub_sub_cancel]
  · exact ((isUndotted_id _).tensor (isUndotted_nestedCup _)).tensor (isUndotted_id _)

end Kirby.CubeTangle

end
