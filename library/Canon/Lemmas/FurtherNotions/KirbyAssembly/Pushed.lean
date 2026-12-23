/-
A tangle on a foot of a standing 1-handle is pushed through the handle.
-/
import Canon.Lemmas.FurtherNotions.KirbyAssembly.Steps
import Canon.Lemmas.FurtherNotions.KirbySteps.PassStep
import Canon.Lemmas.FurtherNotions.KirbySteps.PushLayers

/-!
# Pushing a tangle through a standing handle

An undotted tangle which stands on one foot of the last standing 1-handle alone is pushed through
the handle: it comes out on the other foot, turned by a half turn.  The two normal forms are drawn
by framed tangles in layers, one of which stands over the foot, and the relative 2-handlebodies
built from them are isotopic.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_pushed`: the relative 2-handlebodies built from the two
  drawings are isotopic.
* `FurtherNotions.KirbyHandles.NormalForm.alike_push`: the step between normal forms.
-/

open CategoryTheory MonoidalCategory Set
open FurtherNotions.AdjoinedStates FurtherNotions.KirbySteps FurtherNotions.RelativeHandlebody

namespace FurtherNotions.RelativeHandlebody

variable {a₁ c₁ a₂ c₂ a₃ c₃ : ℕ} {G : FramedTangleB a₁ c₁} {U : FramedTangleB a₂ c₂}
  {S : FramedTangleB a₃ c₃} {s t m n n' : ℕ} {k : ℕ → ℕ} {b : Bool} {P Q : Set ℝ}

/-- The points of a framed tangle are the segments of length `0`. -/
theorem mem_carrier_iff_segments {p : ℝ × ℝ × ℝ} : p ∈ S.carrier ↔ p ∈ segments 0 S.framing := by
  rw [mem_carrier_iff_exists_framing]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨_, hv, 0, by simp, by simp⟩
  · rintro ⟨q, hq, r, hr, rfl⟩
    obtain rfl : r = 0 := abs_nonpos_iff.1 hr
    exact ⟨q.2, by simpa using hq⟩

/-- The framed tangle `G` has `n` lower and `n'` upper ends at the places of the legs on a foot. -/
structure HasFootEnds (n n' : ℕ) (G : FramedTangleB a₁ c₁) : Prop where
  bottom : ∀ x, (x, 0, 0) ∈ G.carrier ↔ ∃ j < n, x = 7 / 32 + offset n j
  top : ∀ x, (x, 0, G.height) ∈ G.carrier ↔ ∃ j < n', x = 7 / 32 + offset n' j

/-- The ends of a framed tangle over a foot after a half turn. -/
theorem HasFootEnds.flip (h : HasFootEnds n n' G) (hw : G.width = 7 / 16) :
    HasFootEnds n' n (G.flip true true) := by
  have key : ∀ (n : ℕ) (x : ℝ), (∃ j < n, 7 / 16 - x = 7 / 32 + offset n j) ↔
      ∃ j < n, x = 7 / 32 + offset n j := by
    have key : ∀ (n : ℕ) (x : ℝ), (∃ j < n, x = 7 / 32 + offset n j) →
        ∃ j < n, 7 / 16 - x = 7 / 32 + offset n j := by
      rintro n _ ⟨j, hj, rfl⟩
      obtain ⟨j', hj', e⟩ := exists_eq_neg_offset ⟨j, hj, rfl⟩
      exact ⟨j', hj', by rw [← e]; ring⟩
    exact fun n x => ⟨fun h => by simpa using key n _ h, key n x⟩
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [mem_carrier_iff_segments, mem_segments_flip, ← mem_carrier_iff_segments, hw, sub_zero,
      h.top, key]
  · rw [mem_carrier_iff_segments, mem_segments_flip, ← mem_carrier_iff_segments, hw,
      show G.height - (G.flip true true).height = 0 from sub_self _, h.bottom, key]

/-- The places of the legs on a foot, moved to the foot. -/
theorem sub_eq_offset_iff {N : ℕ} {x : ℝ} :
    (∃ j < n, x - (N + 9 / 32) = 7 / 32 + offset n j) ↔ x ∈ footPlaces N n := by
  rw [mem_footPlaces]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  constructor <;> intro <;> linarith

/-- A layered framed tangle is in place. -/
theorem IsLayered.isPlaced (hS : IsLayered (s + m) n b P Q G U S) (hk : k m = n)
    (hP : ∀ x, x ∈ P ↔ !₂[x, 0, 1] ∈ lowerLegs s m k 1) (hG : HasFootEnds n n' G)
    (hGh : G.height = 1 / 4)
    (hU : ∀ x, (x, 0, U.height) ∈ U.carrier ↔ !₂[x, 0, 1] ∈ lowerLegs t 0 k 1)
    (hv : S.toTangleB.HasVerticalEnds) (hb : S.HasBlackboardEnds) : IsPlaced s t (m + 1) k S := by
  have hU0 := U.height_pos
  have hG1 {x z : ℝ} (h : (x, 0, z) ∈ G.carrier) : z ≤ 1 / 4 :=
    hGh ▸ (G.toTangleB.snd_snd_mem_Icc_of_mem_carrier h).2
  have hU1 {x z : ℝ} (h : (x, 0, z) ∈ U.carrier) : 0 ≤ z :=
    (U.toTangleB.snd_snd_mem_Icc_of_mem_carrier h).1
  refine ⟨hv, hb, fun x => ?_, fun x => ?_⟩
  · rw [mem_carrier_iff_segments, hS.mem_segments_iff, ← mem_carrier_iff_segments,
      ← mem_carrier_iff_segments, hG.bottom, sub_eq_offset_iff, mem_lowerLegs_succ, ← hP, hk,
      ← mem_footPlaces, ← mem_footPlaces]
    have e1 : ¬ (x ∈ Q ∧ |(0 : ℝ)| ≤ 0 ∧ 0 - 1 / 4 ∈ Icc (0 : ℝ) 1) := fun h => by
      linarith [h.2.2.1]
    have e2 : (x, (0 : ℝ), (0 : ℝ) - 1 / 4 - 1) ∉ U.carrier := fun h => by linarith [hU1 h]
    have e3 : |(0 : ℝ)| ≤ 0 ∧ 0 ∈ Icc (0 : ℝ) (1 / 4) := by norm_num
    rw [or_iff_left e2, or_iff_left e1, and_iff_left e3, or_assoc]
    refine or_congr_right ?_
    cases b
    · exact or_comm
    · exact Iff.rfl
  · rw [mem_carrier_iff_segments, hS.mem_segments_iff, ← mem_carrier_iff_segments,
      ← mem_carrier_iff_segments, hS.height_eq]
    have e1 : ¬ ((x ∈ P ∨ x ∈ footPlaces (2 * (s + m) + (!b).toNat) n) ∧ |(0 : ℝ)| ≤ 0 ∧
        U.height + 5 / 4 ∈ Icc (0 : ℝ) (1 / 4)) := fun h => by linarith [h.2.2.2]
    have e2 : (x - ((2 * (s + m) + b.toNat : ℕ) + 9 / 32), (0 : ℝ), U.height + 5 / 4) ∉ G.carrier :=
      fun h => by linarith [hG1 h]
    have e3 : ¬ (x ∈ Q ∧ |(0 : ℝ)| ≤ 0 ∧ U.height + 5 / 4 - 1 / 4 ∈ Icc (0 : ℝ) 1) := fun h => by
      linarith [h.2.2.2]
    rw [or_iff_right e1, or_iff_right e2, or_iff_right e3,
      show U.height + 5 / 4 - 1 / 4 - 1 = U.height by ring, hU]
    simp [lowerLegs, upperLegs, add_assoc, one_add_one_eq_two, show (2 : ℝ) - 1 = 1 by norm_num]

open KirbyHandles KirbyHandles.Undotted

variable {A B V : Undotted} {T₀ : A ⟶ B} {T : B ⟶ V} {a₄ c₄ a₅ c₅ : ℕ} {D : FramedTangleB a₄ c₄}
  {R : FramedTangleB a₅ c₅} {i : ℕ}

/-- The layers on top of each other. -/
theorem exists_isLayered (hD : Draws T₀ D) (hR : Draws T R) (hw : R.width = D.width)
    (hDv : D.toTangleB.HasVerticalEnds) (hDb : D.HasBlackboardEnds)
    (hRv : R.toTangleB.HasVerticalEnds) (hRb : R.HasBlackboardEnds) (hDh : D.height = 1 / 4)
    (hDf : D.framing = uprights (P ∪ footPlaces (2 * i + (!b).toNat) n) (1 / 4) ∪
      (fun q => (q.1 + (((2 * i + b.toNat : ℕ) : ℝ) + 9 / 32, 0, 0), q.2)) '' G.framing)
    (hRh : R.height = U.height + 1)
    (hRf : R.framing = uprights Q 1 ∪ (fun q => (q.1 + (0, 0, 1), q.2)) '' U.framing)
    (hG : HasFootEnds n n' G) (hGh : G.height = 1 / 4)
    (hQ : ∀ y, y ∈ Q ↔ y ∈ P ∨ y ∈ footPlaces (2 * i + b.toNat) n' ∨
      y ∈ footPlaces (2 * i + (!b).toNat) n) :
    ∃ (a c : ℕ) (S : FramedTangleB a c), Draws (T₀ ≫ T) S ∧ IsLayered i n b P Q G U S ∧
      S.toTangleB.HasVerticalEnds ∧ S.HasBlackboardEnds := by
  have key : ∀ x, (x, 0, 0) ∈ R.carrier ↔ (x, 0, D.height) ∈ D.carrier := fun x => by
    have e1 : (x, (0 : ℝ), (0 : ℝ)) - (0, 0, 1) ∉ U.carrier := fun h => by
      have := (U.toTangleB.snd_snd_mem_Icc_of_mem_carrier h).1
      norm_num at this
    have e2 : (x, (0 : ℝ), (1 / 4 : ℝ)) - (((2 * i + b.toNat : ℕ) : ℝ) + 9 / 32, 0, 0) =
        (x - ((2 * i + b.toNat : ℕ) + 9 / 32), 0, G.height) := by
      simp [hGh]
    rw [mem_carrier_iff_segments, mem_carrier_iff_segments, hRf, hDf, mem_segments_union,
      mem_segments_union, mem_segments_add, mem_segments_add, mem_segments_uprights,
      mem_segments_uprights, ← mem_carrier_iff_segments, ← mem_carrier_iff_segments, or_iff_left e1,
      hDh, e2, hG.top, sub_eq_offset_iff, hQ, and_iff_left (by norm_num),
      and_iff_left (by norm_num), or_comm (a := x ∈ footPlaces _ n'), ← or_assoc]
    exact Iff.rfl
  obtain ⟨a, c, S, hS, -, hSh, hSv, hSb, hSf⟩ := hD.exists_comp hR hw key hDv hDb hRv hRb
  refine ⟨a, c, S, hS, ⟨?_, ?_⟩, hSv, hSb⟩
  · rw [hSh, hRh, hDh]
    ring
  · rw [hSf, hDf, hRf, hDh]

/-- There are `n` places on a foot. -/
theorem card_footPlaces (N n : ℕ) : (footPlaces N n).card = n := by
  rw [footPlaces, Finset.card_image_of_injective _ fun j j' h =>
    offset_injective (add_left_cancel h), Finset.card_range]

/-- The places of the legs lie in the middle of the foot. -/
theorem lt_of_mem_footPlaces {N : ℕ} {x : ℝ} (h : x ∈ footPlaces N n) :
    N + 5 / 16 < x ∧ x < N + 11 / 16 := by
  obtain ⟨j, hj, rfl⟩ := mem_footPlaces.1 h
  have := abs_lt.1 (abs_offset_lt hj)
  constructor <;> linarith

/-- Every undotted tangle draws a framed tangle over a foot. -/
theorem exists_hasFootEnds (g : bundle n ⟶ bundle n') : ∃ (a c : ℕ) (G : FramedTangleB a c),
    Draws g G ∧ G.width = 7 / 16 ∧ G.height = 1 / 4 ∧ G.toTangleB.HasVerticalEnds ∧
      G.HasBlackboardEnds ∧ HasFootEnds n n' G := by
  have hinj (n : ℕ) : Function.Injective fun j => 7 / 32 + offset n j := fun j j' h =>
    offset_injective (add_left_cancel h)
  have hmem (n : ℕ) : ∀ x ∈ (Finset.range n).image fun j => 7 / 32 + offset n j,
      0 < x ∧ x < 7 / 16 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    have := abs_lt.1 (abs_offset_lt (Finset.mem_range.1 hj))
    constructor <;> linarith
  obtain ⟨a, c, G, hG, hw, hh, hv, hb, h0, h1⟩ := exists_draws_places g (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 4) (hmem n) (hmem n')
    ((Finset.card_image_of_injective _ (hinj n)).trans (Finset.card_range n))
    ((Finset.card_image_of_injective _ (hinj n')).trans (Finset.card_range n'))
  refine ⟨a, c, G, hG, hw, hh, hv, hb, fun x => ?_, fun x => ?_⟩
  · rw [h0]
    simp [eq_comm]
  · rw [hh, h1]
    simp [eq_comm]

/-- A tangle beside two rows of strands. -/
theorem draws_whiskerLeft {X Y A B : Undotted} {f : A ⟶ B}
    (h : Draws (𝟙 (X ⊗ Y) ⊗ₘ (f ⊗ₘ 𝟙 (bundle 0))) S) : Draws (X ◁ (Y ◁ f)) S := by
  have e : X ◁ (Y ◁ f) = ((α_ X Y A).inv ≫ (X ⊗ Y) ◁ (ρ_ A).inv) ≫
      (𝟙 (X ⊗ Y) ⊗ₘ (f ⊗ₘ 𝟙 (𝟙_ Undotted))) ≫ (X ⊗ Y) ◁ (ρ_ B).hom ≫ (α_ X Y B).hom := by
    monoidal
  rw [e]
  simp only [PROB.Presented.associator_eq, PROB.Presented.rightUnitor_eq, eqToIso.hom, eqToIso.inv,
    whiskerLeft_eqToHom, eqToHom_trans]
  exact h.conj _ _

/-- **A tangle over a foot of the last standing 1-handle is pushed through the handle.** -/
theorem exists_pushed {X : Undotted} {p q : ℕ} {k' : ℕ → ℕ} (hkk : ∀ i < m, k' i = k i)
    (hk : k m = q) (hk' : k' m = p) (hX : X.rank = 2 * (s + ∑ i : Fin m, k i))
    (g : bundle q ⟶ bundle p) (T : X ⊗ (bundle p ⊗ bundle q) ⟶ bundle (2 * t)) :
    ∃ (a c a' c' : ℕ) (S : FramedTangleB a c) (S' : FramedTangleB a' c') (W W' : Handlebody s t),
      Draws (X ◁ (g ▷ bundle q) ≫ T) S ∧ Draws (X ◁ (bundle p ◁ turned g) ≫ T) S' ∧
        W.IsBuiltFrom (m + 1) k S ∧ W'.IsBuiltFrom (m + 1) k' S' ∧ W.IsIsotopic W' := by
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * (s + m) := ⟨_, rfl⟩
  obtain ⟨P, hPc, hPw, hP⟩ := exists_finset_lowerLegs s m k
  obtain ⟨Q', hQc', hQw', hQ'⟩ := exists_finset_lowerLegs t 0 k
  have hPN : ∀ x ∈ P, 0 < x ∧ x < N := fun x hx => by
    rw [hN]
    push_cast
    exact hPw x hx
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = N + 2 + 2 * t := ⟨_, rfl⟩
  have ht0 : (0 : ℝ) ≤ t := t.cast_nonneg
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hp : ∀ x ∈ footPlaces N p, N < x ∧ x < N + 1 := fun x h => by
    have := lt_of_mem_footPlaces h
    constructor <;> linarith
  have hq : ∀ x ∈ footPlaces (N + 1) q, N + 5 / 4 < x ∧ x < N + 2 := fun x h => by
    have := lt_of_mem_footPlaces h
    push_cast at this
    constructor <;> linarith
  -- the places between the layers
  have h1 : Disjoint (footPlaces N p) (footPlaces (N + 1) q) :=
    Finset.disjoint_left.2 fun x h h' => by linarith [hp x h, hq x h']
  have h2 : Disjoint P (footPlaces N p ∪ footPlaces (N + 1) q) :=
    Finset.disjoint_left.2 fun x h h' => (Finset.mem_union.1 h').elim
      (fun h' => by linarith [hPN x h, hp x h']) fun h' => by linarith [hPN x h, hq x h']
  have hQc : (P ∪ (footPlaces N p ∪ footPlaces (N + 1) q)).card =
      (X ⊗ (bundle p ⊗ bundle q)).rank := by
    rw [Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1, card_footPlaces,
      card_footPlaces, hPc, ← hX]
    rfl
  have hQw : ∀ x ∈ P ∪ (footPlaces N p ∪ footPlaces (N + 1) q), 0 < x ∧ x < w := by
    intro x hx
    obtain h | h := Finset.mem_union.1 hx
    · constructor <;> linarith [hPN x h]
    obtain h | h := Finset.mem_union.1 h
    · constructor <;> linarith [hp x h]
    · constructor <;> linarith [hq x h]
  -- the framed tangle above the feet
  obtain ⟨_, _, V, hV, hVw, hVh, hVv, hVb, hVf⟩ := exists_draws_lines _ (show 0 < w by linarith)
    one_pos hQw hQc
  obtain ⟨_, _, U, hU, hUw, hUh, hUv, hUb, hU0, hU1⟩ := exists_draws_places T
    (show 0 < w by linarith) one_pos hQw (fun x hx => ⟨(hQw' x hx).1, (hQw' x hx).2.trans_le (by
      push_cast
      linarith)⟩) hQc (hQc'.trans (by simp))
  obtain ⟨_, _, R, hR, hRw, hRh, hRv, hRb, hRf⟩ := hV.exists_comp hU (hUw.trans hVw.symm)
    (fun x => by
      rw [hU0, mem_carrier_iff_segments, hVf, mem_segments_uprights, hVh,
        and_iff_left (by norm_num)]
      rfl) hVv hVb hUv hUb
  rw [Category.id_comp] at hR
  rw [hVf, hVh] at hRf
  -- the framed tangles over the feet
  obtain ⟨_, _, G, hG, hGw, hGh, hGv, hGb, hGe⟩ := exists_hasFootEnds g
  obtain ⟨_, _, D, hD, hDw, hDh, hDv, hDb, hDf⟩ := hG.exists_between hGv hGb X (bundle q)
    (x₀ := N + 9 / 32) (w := w) (P := P) (P' := footPlaces (N + 1) q) (by linarith)
    (by linarith) (fun x hx => by constructor <;> linarith [hPN x hx])
    (fun x hx => by constructor <;> linarith [hq x hx]) (hPc.trans hX.symm) (card_footPlaces _ _)
  obtain ⟨_, _, D', hD', hDw', hDh', hDv', hDb', hDf'⟩ := hG.turned.exists_between
    (hasVerticalEnds_flip hGv _ _) (hasBlackboardEnds_flip hGb _ _) (X ⊗ bundle p) (bundle 0)
    (x₀ := (N + 1 : ℕ) + 9 / 32) (w := w) (P := P ∪ footPlaces N p) (P' := ∅) (by linarith) (by
      have : (G.flip true true).width = G.width := rfl
      push_cast
      linarith) (fun x hx => by
        push_cast
        obtain h | h := Finset.mem_union.1 hx
        · constructor <;> linarith [hPN x h]
        · constructor <;> linarith [hp x h]) (by simp) (by
      rw [Finset.card_union_of_disjoint (h2.mono_right Finset.subset_union_left), card_footPlaces,
        hPc, ← hX]
      rfl) rfl
  rw [id_tensorHom, tensorHom_id] at hD
  have hD' := draws_whiskerLeft hD'
  subst hN
  have hRh : R.height = U.height + 1 := hRh.trans (by rw [hVh])
  have hQ : ∀ y, y ∈ ((P ∪ (footPlaces (2 * (s + m)) p ∪ footPlaces (2 * (s + m) + 1) q) :
      Finset ℝ) : Set ℝ) ↔ y ∈ (P : Set ℝ) ∨ y ∈ footPlaces (2 * (s + m)) p ∨
        y ∈ footPlaces (2 * (s + m) + 1) q := fun y => by
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_union, Finset.mem_coe]
  have hU1 : ∀ x, (x, 0, U.height) ∈ U.carrier ↔ !₂[x, 0, 1] ∈ lowerLegs t 0 k 1 := fun x => by
    rw [hUh, hU1, hQ']
  obtain ⟨a, c, S, hS, hSl, hSv, hSb⟩ := exists_isLayered (i := s + m) (b := false) (n := q)
    (n' := p) hD hR (hRw.trans (hVw.trans hDw.symm)) hDv hDb hRv hRb (hDh.trans hGh) (P := P)
    (hDf.trans (by rw [hGh]; rfl)) hRh hRf hGe hGh hQ
  obtain ⟨a', c', S', hS', hSl', hSv', hSb'⟩ := exists_isLayered (i := s + m) (b := true) (n := p)
    (n' := q) hD' hR (hRw.trans (hVw.trans hDw'.symm)) hDv' hDb' hRv hRb (hDh'.trans hGh) (P := P)
    (hDf'.trans (by
      rw [Finset.coe_union, Finset.coe_empty, union_empty, show (G.flip true true).height = 1 / 4
        from hGh]
      rfl)) hRh hRf (hGe.flip hGw) hGh fun y => (hQ y).trans (or_congr_right or_comm)
  have hpl := hSl.isPlaced hk hP hGe hGh hU1 hSv hSb
  have hpl' := hSl'.isPlaced hk' (fun x => by rw [lowerLegs_congr hkk]; exact hP x) (hGe.flip hGw)
    hGh (fun x => by rw [lowerLegs_congr fun i hi => absurd hi (Nat.not_lt_zero i)]; exact hU1 x)
    hSv' hSb'
  subst hk hk'
  obtain ⟨W, W', hW, hW', hWW⟩ := exists_isIsotopic_of_isLayered hkk (fun y hy => by
    exact_mod_cast (hPN y hy).2) hQ hGw hGh hGb hUb hSl hSl' hpl hpl'
  exact ⟨a, c, a', c', S, S', W, W', hS, hS', hW, hW', hWW⟩

end FurtherNotions.RelativeHandlebody

namespace FurtherNotions.KirbyHandles.NormalForm

open Undotted

attribute [local instance] pairing

variable {s t : ℕ}

/-- The number of strands of the last handle. -/
theorem legNumber_length {a b : ℕ} (n : ℕ) (l : List ℕ)
    (T : withStates legs (bundle a) (n :: l) ⟶ bundle b) :
    legNumber (⟨n :: l, T⟩ : NormalForm a b) l.length = n := by
  simp [legNumber]

/-- The numbers of strands of the other handles. -/
theorem legNumber_of_lt {a b : ℕ} (n : ℕ) (l : List ℕ)
    (T : withStates legs (bundle a) (n :: l) ⟶ bundle b) {i : ℕ} (hi : i < l.length) :
    legNumber (⟨n :: l, T⟩ : NormalForm a b) i = l.reverse.getD i 0 := by
  simp [legNumber, hi, List.getElem?_append_left]

/-- **A tangle on the right foot of the last handle is pushed through the handle.** -/
theorem alike_push (l : List ℕ) {m n : ℕ} (f : bundle m ⟶ bundle n) (g : bundle n ⟶ bundle m)
    (h : minima m ≫ bundle m ◁ f = minima n ≫ g ▷ bundle n)
    (T : withStates legs (bundle (2 * s)) l ⊗ (bundle m ⊗ bundle n) ⟶ bundle (2 * t)) :
    Alike (s := s) (t := t) ⟨m :: l, _ ◁ (bundle m ◁ f) ≫ T⟩ ⟨n :: l, _ ◁ (g ▷ bundle n) ≫ T⟩ := by
  obtain rfl : f = turned g := CenterInduction.eq_rightMate_of_coevaluation (bundle n) (bundle n)
    (bundle m) (bundle m) _ _ h
  have hsum := sum_legNumber (⟨n :: l, _ ◁ (g ▷ bundle n) ≫ T⟩ : NormalForm (2 * s) (2 * t))
  rw [show List.length (n :: l) = l.length + 1 from rfl, Fin.sum_univ_castSucc, Fin.val_last,
    legNumber_length, List.sum_cons, add_comm n, add_left_inj] at hsum
  obtain ⟨a, c, a', c', S, S', W, W', hS, hS', hW, hW', hWW⟩ := exists_pushed (s := s) (t := t)
    (m := l.length) (k := legNumber (⟨n :: l, _ ◁ (g ▷ bundle n) ≫ T⟩ : NormalForm (2 * s) (2 * t)))
    (k' := legNumber (⟨m :: l, _ ◁ (bundle m ◁ turned g) ≫ T⟩ : NormalForm (2 * s) (2 * t)))
    (fun i hi => (legNumber_of_lt _ _ _ hi).trans (legNumber_of_lt _ _ _ hi).symm)
    (legNumber_length _ _ _) (legNumber_length _ _ _)
    (by rw [rank_withStates, mul_add]; exact congrArg (2 * s + 2 * ·) hsum.symm) g T
  exact ⟨W', W, ⟨a', c', S', hS', hW'⟩, ⟨a, c, S, hS, hW⟩, .symm _ _ (.rel _ _ (Or.inl hWW))⟩

end FurtherNotions.KirbyHandles.NormalForm
