/-
The cap between the innermost legs of a standing 1-handle, and the nested cups in its place, under a
given tangle.
-/
import Canon.Lemmas.FurtherNotions.KirbyErase.ArchTangles
import Canon.Lemmas.FurtherNotions.KirbySteps.DrawnStack

/-!
# The cap and the cups under a tangle

Let an undotted tangle `T` continue the legs of a standing 1-handle but for the innermost ones, and
some other strands on the left.  We draw `T` above the cap between the innermost legs, and above the
nested cups that take the places of the other legs, in such a way that the two drawings agree above
the height `7`.

## Main results

* `FurtherNotions.KirbyErase.exists_capCups`
-/

open Set Filter TangleB CategoryTheory MonoidalCategory
open FurtherNotions.KirbyHandles FurtherNotions.KirbyHandles.Undotted FurtherNotions.KirbySteps
open FurtherNotions.RelativeHandlebody (mem_carrier_iff_exists_framing)
open scoped Topology

noncomputable section

namespace FurtherNotions.KirbyErase

variable {A B A' B' : Undotted} {T : A ⟶ B} {T' : A' ⟶ B'} {x₀ w u : ℝ} {n a c a' c' : ℕ}

/-- A shift in the direction of the first axis moves an upright framing over a set to that over the
shifted set. -/
theorem image_upright (C : Set (ℝ × ℝ)) :
    (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (u, 0, 0), q.2)) '' upright C =
      upright {p | (p.1 - u, p.2) ∈ C} := by
  ext q
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨(p.1 + u, p.2), by simpa using hp, by simp⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨_, hp, rfl⟩, by simp⟩

/-- The upright framing over a union is the union of the upright framings. -/
theorem upright_union (C D : Set (ℝ × ℝ)) : upright (C ∪ D) = upright C ∪ upright D := by
  ext q
  simp only [upright, mem_ofPred_eq, mem_union, or_and_right, exists_or]

/-- Upright strands of height `7` are the upright framing over vertical lines. -/
theorem uprights_eq (X : Set ℝ) : uprights X 7 = upright (lines X) := by
  ext ⟨⟨x, y, z⟩, ν⟩
  constructor
  · rintro ⟨hx, rfl, hz, rfl⟩
    exact ⟨(x, z), ⟨hx, hz⟩, rfl⟩
  · rintro ⟨p, hp, e⟩
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    obtain ⟨rfl, e2⟩ := Prod.mk.inj e1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
    exact ⟨hp.1, rfl, hp.2, rfl⟩

/-- Equal rows of ends may be exchanged. -/
theorem draws_eqToHom {S : FramedTangleB a c} (e : A' = A) (e' : B = B') :
    Draws (eqToHom e ≫ T ≫ eqToHom e') S ↔ Draws T S := by
  subst e e'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The cups beside some lines. -/
theorem exists_cups {X : Finset ℝ} (hA : X.card = A.rank) (h1 : 1 ≤ x₀)
    (hX : ∀ x ∈ X, 0 < x ∧ x < x₀ - 3 / 4) (hw : x₀ + 3 / 4 ≤ w) :
    ∃ (a c : ℕ) (S : FramedTangleB a c), Draws ((ρ_ A).inv ≫ A ◁ minima n) S ∧ S.width = w ∧
      S.height = 7 ∧ S.toTangleB.HasVerticalEnds ∧ S.HasBlackboardEnds ∧
      S.framing = upright (lines X ∪ cups x₀ n) := by
  obtain ⟨_, _, L, hL, hLw, hLh, hLv, hLb, hLf⟩ := exists_draws_lines A (by linarith)
    (show (0 : ℝ) < 7 by norm_num) hX hA
  obtain ⟨C, hCw, hCh, hCv, hCb, hC, hCf⟩ := exists_cupTangle (x₀ := 3 / 4)
    (w := w - (x₀ - 3 / 4)) n (by norm_num) (by linarith)
  obtain ⟨m, k, U, hU, hUw, hUh, hUv, hUb, hUf⟩ := hL.exists_tensor hC (hLh.trans hCh.symm) hLv hLb
    hCv hCb.hasBlackboardEnds
  refine ⟨m, k, U, ?_, by rw [hUw, hLw, hCw]; ring, hUh.trans hLh, hUv, hUb, ?_⟩
  · rw [PROB.Presented.rightUnitor_eq, eqToIso.inv, ← Category.comp_id (_ ◁ _),
      ← eqToHom_refl _ rfl]
    exact (draws_eqToHom _ _).2 (id_tensorHom A (minima n) ▸ hU)
  · rw [hUf, hLf, hCf, uprights_eq, image_upright, ← upright_union, hLw]
    congr 2
    ext p
    simp only [cups, mem_ofPred_eq, show p.1 - (x₀ - 3 / 4) - 3 / 4 = p.1 - x₀ by ring]

/-- A maximum between some strands. -/
theorem draws_innerCap {S : FramedTangleB a c}
    (h : Draws (𝟙 (A ⊗ bundle n) ⊗ₘ (capOne ⊗ₘ 𝟙 (bundle n))) S) : Draws (A ◁ innerCap n) S := by
  have e : A ◁ (bundle n ◁ capOne) ▷ bundle n =
      (A ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv) ≫ (𝟙 (A ⊗ bundle n) ⊗ₘ (capOne ⊗ₘ 𝟙 (bundle n))) ≫
        (α_ _ _ _).hom ≫ A ◁ (α_ _ _ _).inv := by
    monoidal
  rw [innerCap, MonoidalCategory.whiskerLeft_comp, e]
  simp only [PROB.Presented.associator_eq, eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom,
    eqToHom_trans, eqToHom_trans_assoc]
  exact (draws_eqToHom _ _).2 h

/-- The places of the strands on the two sides of the cap. -/
def sides (n : ℕ) : Finset ℝ :=
  (Finset.range n).image (half n)

/-- There are `n` places for the strands on one side of the cap. -/
theorem card_sides (n : ℕ) : (sides n).card = n := by
  rw [sides, Finset.card_image_of_injOn, Finset.card_range]
  intro i _ j _ e
  obtain h | h | h := lt_trichotomy i j
  · exact absurd e (half_lt_half h).ne'
  · exact h
  · exact absurd e (half_lt_half h).ne

/-- A point at the distance of a leg from the middle lies at the place of this leg on the left or on
the right. -/
theorem exists_abs_eq_half_iff {x : ℝ} : (∃ j < n, |x - x₀| = half n j) ↔
    (∃ j < n, x₀ - half n j = x) ∨ ∃ j < n, half n j = x - x₀ := by
  rw [← exists_or]
  refine exists_congr fun j => ?_
  rw [← and_or_left, and_congr_right_iff]
  intro hj
  rw [abs_eq (by linarith [(half_mem hj.le).1]), or_comm]
  exact or_congr ⟨fun h => by linarith, fun h => by linarith⟩ eq_comm

/-- Some number below `3 / 4` lies between the place of the innermost legs and those of the other
legs. -/
theorem exists_between_half (n : ℕ) :
    ∃ μ, half n n < μ ∧ μ < 3 / 4 ∧ ∀ j < n, μ < half n j := by
  have hn : (0 : ℝ) < (n + 1 : ℕ) + 1 := by positivity
  refine ⟨1 / 2 - 3 / 8 * ((n + 1 / 2) / ((n + 1 : ℕ) + 1) - 1 / 2), ?_, ?_, fun j hj => ?_⟩
  · have : ((n : ℝ) + 1 / 2) / ((n + 1 : ℕ) + 1) < (n + 1) / ((n + 1 : ℕ) + 1) := by
      gcongr
      norm_num
    rw [half, RelativeHandlebody.offset]
    linarith
  · linarith [show (0 : ℝ) < (n + 1 / 2) / ((n + 1 : ℕ) + 1) by positivity]
  · have h : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
    have : ((j : ℝ) + 1) / ((n + 1 : ℕ) + 1) < (n + 1 / 2) / ((n + 1 : ℕ) + 1) :=
      div_lt_div_of_pos_right (by linarith) hn
    rw [half, RelativeHandlebody.offset]
    linarith

/-- The cap beside some lines. -/
theorem exists_cap {X : Finset ℝ} (hA : X.card = A.rank) (h1 : 1 ≤ x₀)
    (hX : ∀ x ∈ X, 0 < x ∧ x < x₀ - 3 / 4) (hw : x₀ + 3 / 4 ≤ w) :
    ∃ (a c : ℕ) (S : FramedTangleB a c), Draws (A ◁ innerCap n) S ∧ S.width = w ∧
      S.height = 7 ∧ S.toTangleB.HasVerticalEnds ∧ S.HasBlackboardEnds ∧
      S.framing = upright (lines X ∪ strands x₀ n ∪ cap x₀ n) := by
  obtain ⟨μ, hμ, hμ1, hμn⟩ := exists_between_half n
  have hs : ∀ x ∈ sides n, μ < x ∧ x < 11 / 16 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    have hj := Finset.mem_range.1 hj
    exact ⟨hμn j hj, (half_mem hj.le).2⟩
  have hμ0 := (half_mem (le_refl n)).1
  have h1' : ((sides n).image (x₀ - ·)).card = n := by
    rw [Finset.card_image_of_injective _ sub_right_injective, card_sides]
  have hd : Disjoint X ((sides n).image (x₀ - ·)) := by
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
    linarith [(hX _ hx).2, (hs y hy).2]
  have hL : (X ∪ (sides n).image (x₀ - ·)).card = (A ⊗ bundle n).rank := by
    rw [Finset.card_union_of_disjoint hd, h1', hA]
    rfl
  have hR : ((sides n).image (x₀ + ·)).card = n := by
    rw [Finset.card_image_of_injective _ (add_right_injective x₀), card_sides]
  obtain ⟨C, hCw, hCh, hCv, hCb, hCd, hCf⟩ := exists_capTangle (x₀ := μ) (w := 2 * μ) (n := n) hμ
    (by linarith)
  obtain ⟨m, k, U, hU, hUw, hUh, hUv, hUb, hUf⟩ := hCd.exists_between hCv hCb.hasBlackboardEnds
    (A ⊗ bundle n) (bundle n) (x₀ := x₀ - μ) (w := w) (P := X ∪ (sides n).image (x₀ - ·))
    (P' := (sides n).image (x₀ + ·)) (by linarith) (by linarith) (fun x hx => by
      obtain hx | hx := Finset.mem_union.1 hx
      · exact ⟨(hX x hx).1, by linarith [(hX x hx).2]⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        constructor <;> linarith [hs y hy]) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      constructor <;> linarith [hs y hy]) hL hR
  refine ⟨m, k, U, draws_innerCap hU, hUw, hUh.trans hCh, hUv, hUb, ?_⟩
  rw [hUf, hCh, hCf, uprights_eq, image_upright, ← upright_union]
  congr 1
  ext ⟨x, z⟩
  simp only [lines, strands, cap, sides, mem_union, mem_prod, mem_ofPred_eq, Finset.coe_union,
    Finset.coe_image, mem_image, Finset.coe_range, mem_Iio, exists_exists_and_eq_and,
    exists_abs_eq_half_iff, eq_sub_iff_add_eq', show x - (x₀ - μ) - μ = x - x₀ by ring,
    or_and_right, or_assoc]

/-- A tangle with an upright framing over `C` consists of the points of `C`. -/
theorem mem_carrier_iff_of_framing_eq {S : FramedTangleB a c} {C : Set (ℝ × ℝ)}
    (h : S.framing = upright C) {x z : ℝ} : (x, 0, z) ∈ S.carrier ↔ (x, z) ∈ C := by
  rw [mem_carrier_iff_exists_framing, h]
  constructor
  · rintro ⟨ν, ⟨x', z'⟩, hp, e⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj (congrArg Prod.fst e)
    obtain rfl : x = x' := e1
    obtain rfl : z = z' := congrArg Prod.snd e2
    exact hp
  · exact fun hp => ⟨_, _, hp, rfl⟩

/-- A framed tangle on top of a tangle in the plane of height `7`. -/
theorem exists_above {h : ℝ} {P Q : Finset ℝ} {C : Set (ℝ × ℝ)} {S : FramedTangleB a c}
    {V : Undotted} {T' : B ⟶ V} {S' : FramedTangleB a' c'} (hS : Draws T S) (hSw : S.width = w)
    (hSh : S.height = 7) (hSv : S.toTangleB.HasVerticalEnds) (hSb : S.HasBlackboardEnds)
    (hSf : S.framing = upright C) (hC : ∀ x, (x, 7) ∈ C ↔ x ∈ P) (hC7 : ∀ p ∈ C, p.2 ≤ 7)
    (hh : 7 < h) (hS' : Draws T' S') (hSw' : S'.width = w) (hSh' : S'.height = h - 7)
    (hSv' : S'.toTangleB.HasVerticalEnds) (hSb' : S'.HasBlackboardEnds)
    (hP : ∀ x, (x, 0, 0) ∈ S'.carrier ↔ x ∈ P) (hQ : ∀ x, (x, 0, h - 7) ∈ S'.carrier ↔ x ∈ Q) :
    ∃ (m k : ℕ) (U : FramedTangleB m k), Draws (T ≫ T') U ∧
      (U.width = w ∧ U.height = h ∧ U.toTangleB.HasVerticalEnds ∧ U.HasBlackboardEnds) ∧
      U.framing = upright C ∪ (fun q => (q.1 + (0, 0, 7), q.2)) '' S'.framing ∧
      ∀ x, (x, 0, h) ∈ U.carrier ↔ x ∈ Q := by
  obtain ⟨m, k, U, hU, hUw, hUh, hUv, hUb, hUf⟩ := hS.exists_comp hS' (hSw'.trans hSw.symm)
    (fun x => by rw [hP, hSh, mem_carrier_iff_of_framing_eq hSf, hC]) hSv hSb hSv' hSb'
  rw [hSf, hSh] at hUf
  refine ⟨m, k, U, hU, ⟨hUw.trans hSw, by rw [hUh, hSh, hSh']; ring, hUv, hUb⟩, hUf, fun x => ?_⟩
  rw [← hQ, mem_carrier_iff_exists_framing, mem_carrier_iff_exists_framing, hUf]
  refine exists_congr fun ν => ⟨?_, fun hν => Or.inr ⟨_, hν, by simp⟩⟩
  rintro (⟨p, hp, e⟩ | ⟨q, hq, e⟩)
  · have : h = p.2 := congrArg (fun q => q.1.2.2) e
    linarith [hC7 p hp]
  · have e1 : q = ((x, 0, h - 7), ν) := by
      refine Prod.ext ?_ (Prod.mk.inj e).2
      rw [eq_sub_of_add_eq (Prod.mk.inj e).1]
      simp
    rwa [← e1]

/-- **The cap and the cups under a tangle.** -/
theorem exists_capCups {h : ℝ} (T : A ⊗ legs n ⟶ B) {X Q : Finset ℝ} (hA : X.card = A.rank)
    (hB : Q.card = B.rank) (h1 : 1 ≤ x₀) (hX : ∀ x ∈ X, 0 < x ∧ x < x₀ - 3 / 4)
    (hw : x₀ + 3 / 4 ≤ w) (hQ : ∀ x ∈ Q, 0 < x ∧ x < w) (hh : 7 < h) :
    ∃ (a c a' c' : ℕ) (S : FramedTangleB a c) (S' : FramedTangleB a' c')
      (G : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))),
      Draws (A ◁ innerCap n ≫ T) S ∧ Draws ((ρ_ A).inv ≫ A ◁ minima n ≫ T) S' ∧
      (S.width = w ∧ S.height = h ∧ S.toTangleB.HasVerticalEnds ∧ S.HasBlackboardEnds) ∧
      (S'.width = w ∧ S'.height = h ∧ S'.toTangleB.HasVerticalEnds ∧ S'.HasBlackboardEnds) ∧
      S.framing = upright (lines X ∪ strands x₀ n ∪ cap x₀ n) ∪ G ∧
      S'.framing = upright (lines X ∪ cups x₀ n) ∪ G ∧
      (∀ᶠ r : ℝ in 𝓝 0, ∀ q ∈ G, 7 ≤ (q.1 + r • q.2).2.2) ∧
      (∀ x, (x, 0, h) ∈ S.carrier ↔ x ∈ Q) ∧ ∀ x, (x, 0, h) ∈ S'.carrier ↔ x ∈ Q := by
  obtain ⟨_, _, C, hC, hCw, hCh, hCv, hCb, hCf⟩ := exists_cap (n := n) hA h1 hX hw
  obtain ⟨_, _, C', hC', hCw', hCh', hCv', hCb', hCf'⟩ := exists_cups (n := n) hA h1 hX hw
  have hs : ∀ y ∈ sides n, 5 / 16 < y ∧ y < 11 / 16 := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    exact half_mem (Finset.mem_range.1 hj).le
  obtain ⟨P, hP⟩ : ∃ P, P = X ∪ ((sides n).image (x₀ - ·) ∪ (sides n).image (x₀ + ·)) := ⟨_, rfl⟩
  have hPm : ∀ x, x ∈ P ↔ x ∈ X ∨ ∃ j < n, |x - x₀| = half n j := by
    intro x
    rw [exists_abs_eq_half_iff, hP]
    simp only [sides, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      exists_exists_and_eq_and, eq_sub_iff_add_eq']
  have hd : Disjoint ((sides n).image (x₀ - ·)) ((sides n).image (x₀ + ·)) := by
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', hy', e⟩ := Finset.mem_image.1 hx'
    linarith [(hs y hy).1, (hs y' hy').1]
  have hd' : Disjoint X ((sides n).image (x₀ - ·) ∪ (sides n).image (x₀ + ·)) := by
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    have h2 := (hX x hx).2
    obtain hx' | hx' := Finset.mem_union.1 hx'
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
      linarith [(hs y hy).2]
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
      linarith [(hs y hy).1]
  have hPc : P.card = (A ⊗ legs n).rank := by
    rw [hP, Finset.card_union_of_disjoint hd', Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ sub_right_injective,
      Finset.card_image_of_injective _ (add_right_injective x₀), card_sides, hA]
    rfl
  have hPw : ∀ x ∈ P, 0 < x ∧ x < w := by
    intro x hx
    obtain hx | ⟨j, hj, hx⟩ := (hPm x).1 hx
    · exact ⟨(hX x hx).1, by linarith [(hX x hx).2]⟩
    · have h3 := abs_lt.1 (hx.trans_lt (half_mem hj.le).2)
      constructor <;> linarith
  obtain ⟨_, _, D, hD, hDw, hDh, hDv, hDb, hDP, hDQ⟩ := exists_draws_places T (w := w)
    (h := h - 7) (P := P) (Q := Q) (by linarith) (by linarith) hPw hQ hPc hB
  have h77 : (7 : ℝ) ∈ Icc 0 7 := ⟨by norm_num, le_rfl⟩
  have hl : ∀ Y : Set ℝ, ∀ p ∈ lines Y, p.2 ≤ 7 := fun Y p hp => hp.2.2
  have hc : ∀ p ∈ cap x₀ n, p.2 ≤ 2 := by
    rintro p ⟨-, v, e⟩
    have h2 : p.2 = 2 + -1 * v ^ 2 := congrArg Prod.snd e
    linarith [sq_nonneg v]
  have h2 : ∀ x, (x, 7) ∈ lines X ∪ strands x₀ n ∪ cap x₀ n ↔ x ∈ P := fun x => by
    rw [hPm, mem_union, mem_union, or_iff_left fun h => by linarith [hc _ h]]
    exact or_congr (and_iff_left h77) (and_iff_left h77)
  have h2' : ∀ x, (x, 7) ∈ lines X ∪ cups x₀ n ↔ x ∈ P := fun x => by
    rw [hPm, mem_union, mem_cups_seven_iff]
    exact or_congr (and_iff_left h77) Iff.rfl
  have h3 : ∀ p ∈ lines X ∪ strands x₀ n ∪ cap x₀ n, p.2 ≤ 7 := by
    rintro p ((hp | hp) | hp)
    exacts [hl _ p hp, hl _ p hp, by linarith [hc p hp]]
  have h3' : ∀ p ∈ lines X ∪ cups x₀ n, p.2 ≤ 7 := by
    rintro p (hp | hp)
    exacts [hl _ p hp, hp.1]
  obtain ⟨a, c, S, hS, hS1, hSf, hSt⟩ := exists_above hC hCw hCh hCv hCb hCf h2 h3 hh hD hDw hDh hDv
    hDb hDP hDQ
  obtain ⟨a', c', S', hS', hS1', hSf', hSt'⟩ := exists_above hC' hCw' hCh' hCv' hCb' hCf' h2' h3' hh
    hD hDw hDh hDv hDb hDP hDQ
  rw [Category.assoc] at hS'
  refine ⟨a, c, a', c', S, S', _, hS, hS', hS1, hS1', hSf, hSf', ?_, hSt, hSt'⟩
  obtain ⟨ε, hε, he⟩ := RelativeHandlebody.exists_isThin hDb
  refine Metric.eventually_nhds_iff.2 ⟨ε, hε, fun r hr => ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have h4 := ((he ε hε le_rfl).mem_box !₂[(q.1 + r • q.2).1, (q.1 + r • q.2).2.1,
    (q.1 + r • q.2).2.2] ⟨q, hq, r, by simpa using hr.le, rfl⟩).2.2.2.1
  have e : (q.1 + (0, 0, 7) + r • q.2).2.2 = 7 + (q.1 + r • q.2).2.2 := by
    simp only [Prod.snd_add]
    ring
  rw [e]
  exact le_add_of_nonneg_right h4

end FurtherNotions.KirbyErase

end
