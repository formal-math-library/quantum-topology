/-
Colourings of stacked foams of Khovanov.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovRegroup

/-!
# Colourings of a stack

A colouring of two stacked foams consists of colourings of the two that agree along the web between
them, and colours this web.  The Euler characteristics of the surfaces of two colours add up.

## Main results

* `KhovanovFoam.Foam.isColouring_top`: a colouring of a foam colours its top web.
* `KhovanovFoam.Foam.isColouring_stack`: the colourings of a stack.
* `KhovanovFoam.Foam.eulerChar_stack`: its Euler characteristics.
-/

namespace KhovanovFoam

open GlFoam GlFoam.Triangulation LinkPoly.FoamEvaluation

/-- A colouring of the segments of a web: a segment has the colour of the one that it continues, and
the three segments at a vertex have three colours. -/
structure Web.IsColouring (Γ : Web) (γ : Fin Γ.numEdges → Fin 3) : Prop where
  eq_of_head_eq_tail : ∀ e e', Γ.head e = Γ.tail e' → γ e = γ e'
  ne_of_head_eq_head : ∀ e e', e ≠ e' → Γ.head e = Γ.head e' → γ e ≠ γ e'
  ne_of_tail_eq_tail : ∀ e e', e ≠ e' → Γ.tail e = Γ.tail e' → γ e ≠ γ e'

/-- Among three objects of different colours every colour occurs once. -/
theorem card_filter_colour {ι : Type*} {T : Finset ι} (hT : T.card = 3) {γ : ι → Fin 3}
    (hγ : Set.InjOn γ T) (C : Finset (Fin 3)) : (T.filter fun e => γ e ∈ C).card = C.card := by
  have hu : T.image γ = Finset.univ := Finset.eq_univ_of_card _ <| by
    rw [Finset.card_image_of_injOn hγ, hT, Fintype.card_fin]
  rw [← Finset.card_image_of_injOn (hγ.mono (Finset.coe_subset.2 (Finset.filter_subset _ T)))]
  refine congrArg Finset.card (Finset.ext fun k => ?_)
  have hk : k ∈ T.image γ := hu ▸ Finset.mem_univ k
  simp only [Finset.mem_image, Finset.mem_filter] at hk ⊢
  constructor
  · rintro ⟨e, he, rfl⟩
    exact he.2
  · intro h
    obtain ⟨e, he, rfl⟩ := hk
    exact ⟨e, ⟨he, h⟩, rfl⟩

namespace Web.IsColouring

variable {Γ : Web} {γ : Fin Γ.numEdges → Fin 3} (h : Γ.IsColouring γ)
include h

open Classical in
/-- The segments at a point with a colour in `C`, where three segments end. -/
theorem card_head {p : ℝ × ℝ} (hp : (Finset.univ.filter fun e => Γ.head e = p).card = 3)
    (C : Finset (Fin 3)) :
    ((Finset.univ.filter fun e => Γ.head e = p).filter fun e => γ e ∈ C).card = C.card :=
  card_filter_colour hp (fun e he e' he' hee => by
    rw [Finset.mem_coe, Finset.mem_filter] at he he'
    by_contra hne
    exact h.ne_of_head_eq_head e e' hne (he.2.trans he'.2.symm) hee) C

open Classical in
/-- The segments at a point with a colour in `C`, where three segments start. -/
theorem card_tail {p : ℝ × ℝ} (hp : (Finset.univ.filter fun e => Γ.tail e = p).card = 3)
    (C : Finset (Fin 3)) :
    ((Finset.univ.filter fun e => Γ.tail e = p).filter fun e => γ e ∈ C).card = C.card :=
  card_filter_colour hp (fun e he e' he' hee => by
    rw [Finset.mem_coe, Finset.mem_filter] at he he'
    by_contra hne
    exact h.ne_of_tail_eq_tail e e' hne (he.2.trans he'.2.symm) hee) C

open Classical in
/-- The segments of two colours have as many end points as there are segments. -/
theorem card_ends {i j : Fin 3} (hij : i ≠ j) {S : Finset (Fin Γ.numEdges)}
    (hS : ∀ e, e ∈ S ↔ γ e ∈ ({i, j} : Finset (Fin 3))) :
    (S.image Γ.tail ∪ S.image Γ.head).card = S.card := by
  have hf : ∀ (P : Fin Γ.numEdges → Prop) [DecidablePred P], S.filter P =
      (Finset.univ.filter P).filter fun e => γ e ∈ ({i, j} : Finset (Fin 3)) := fun P _ => by
    ext e
    simp [hS, and_comm]
  have key : ∀ p ∈ S.image Γ.tail ∪ S.image Γ.head,
      (S.filter fun e => Γ.tail e = p).card + (S.filter fun e => Γ.head e = p).card = 2 := by
    intro p hp
    have hd := Γ.degree p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hd
    rw [hf, hf]
    rcases hd with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h₁ h₂
      simp only [Finset.mem_union, Finset.mem_image] at hp
      rcases hp with ⟨e, -, he⟩ | ⟨e, -, he⟩
      · exact absurd he (h₂ (Finset.mem_univ e))
      · exact absurd he (h₁ (Finset.mem_univ e))
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h₁
      obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h₂
      have ha' : ∀ e, Γ.head e = p ↔ e = a := fun e => by simpa using Finset.ext_iff.1 ha e
      have hb' : ∀ e, Γ.tail e = p ↔ e = b := fun e => by simpa using Finset.ext_iff.1 hb e
      have hab := h.eq_of_head_eq_tail a b (((ha' a).2 rfl).trans ((hb' b).2 rfl).symm)
      have hS' : a ∈ S := by
        simp only [Finset.mem_union, Finset.mem_image, ha', hb'] at hp
        rcases hp with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
        · rwa [hS, hab, ← hS]
        · exact he
      rw [hS] at hS'
      rw [ha, hb, Finset.filter_true_of_mem (by simpa [← hab] using hS'),
        Finset.filter_true_of_mem (by simpa using hS')]
      rfl
    · rw [h.card_head h₁, Finset.card_eq_zero.1 h₂, Finset.card_pair hij]
      rfl
    · rw [h.card_tail h₂, Finset.card_eq_zero.1 h₁, Finset.card_pair hij]
      rfl
  have h₁ := Finset.sum_congr rfl key
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    ← Finset.card_eq_sum_card_fiberwise fun e he => ?_,
    ← Finset.card_eq_sum_card_fiberwise fun e he => ?_] at h₁
  · omega
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)

end Web.IsColouring

/-- The triangles of a colour do not change across regular edges. -/
theorem IsColouring.eq_iff_of_isRegular {T : ℕ} {vertex : Fin T → Fin 3 → Space} {c : Fin T → Fin 3}
    (h : IsColouring vertex c) (i : Fin 3) (s s' : Fin T × Fin 3)
    (he : edge vertex s' = edge vertex s) (hs : Triangulation.IsRegular vertex s) :
    c s'.1 = i ↔ c s.1 = i := by
  by_cases hne : s = s'
  · rw [hne]
  · rw [(h s s' hne he).1 hs]

/-- Around a vertex without singular edges all triangles have one colour. -/
theorem IsColouring.eq_of_corner_eq {T : ℕ} {vertex : Fin T → Fin 3 → Space} {c : Fin T → Fin 3}
    (h : IsColouring vertex c) (hv : IsComplex vertex) {a b : Fin T × Fin 3}
    (hab : tail vertex a = tail vertex b)
    (hno : ∀ s, IsBinding vertex s →
      tail vertex s ≠ tail vertex a ∧ head vertex s ≠ tail vertex a) :
    c a.1 = c b.1 := by
  -- two triangles with a common edge there have one colour
  have side : ∀ s s' : Fin T × Fin 3, edge vertex s' = edge vertex s →
      tail vertex s = tail vertex a ∨ head vertex s = tail vertex a → c s'.1 = c s.1 := by
    intro s s' he hs
    by_cases hne : s = s'
    · rw [hne]
    have h₁ : ¬ IsBinding vertex s := fun hb => hs.elim (hno s hb).1 (hno s hb).2
    have h₂ := hv.sides_le s
    have h₃ : 1 < (sidesAlong vertex s).card :=
      Finset.one_lt_card.2 ⟨s, mem_sidesAlong.2 rfl, s', mem_sidesAlong.2 he, hne⟩
    refine (h s s' hne he).1 ?_
    unfold IsBinding at h₁
    unfold Triangulation.IsRegular
    omega
  have e2 : ∀ s : Fin T × Fin 3, head vertex (s.1, s.2 + 2) = tail vertex s := fun s => by
    rw [head, tail, add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, add_zero]
  have step : ∀ x y : Fin T × Fin 3, CornerAdj vertex x y → tail vertex x = tail vertex a →
      c x.1 = c y.1 := by
    rintro x y ⟨he, hxy⟩ hx
    have he' : tail vertex x = tail vertex y := he
    rcases hxy with h₁ | h₁ | h₁ | h₁
    · exact (side x y (by rw [edge, edge, he']; exact congrArg _ h₁.symm) (Or.inl hx)).symm
    · exact (side x (y.1, y.2 + 2) (by
        rw [edge, edge, e2, ← he', Sym2.eq_swap]; exact congrArg _ h₁.symm) (Or.inl hx)).symm
    · exact (side (x.1, x.2 + 2) y (by
        rw [edge, edge, e2, he', Sym2.eq_swap]; exact congrArg (s(·, _)) h₁.symm)
        (Or.inr ((e2 x).trans hx))).symm
    · exact (side (x.1, x.2 + 2) (y.1, y.2 + 2) (by
        rw [edge, edge, e2, e2, he']; exact congrArg (s(·, _)) h₁.symm)
        (Or.inr ((e2 x).trans hx))).symm
  have key : ∀ x y, Relation.EqvGen (CornerAdj vertex) x y → tail vertex x = tail vertex a →
      c x.1 = c y.1 := by
    intro x y hxy
    induction hxy with
    | rel x y hxy => exact step x y hxy
    | refl x => exact fun _ => rfl
    | symm x y hxy ih =>
      exact fun hx => (ih ((start_eq_of_eqvGen_cornerAdj hxy).symm.trans hx)).symm
    | trans x y z hxy _ ih₁ ih₂ =>
      exact fun hx => (ih₁ hx).trans (ih₂ ((start_eq_of_eqvGen_cornerAdj hxy).trans hx))
  exact key a b (hv.link_connected a b hab) rfl

namespace Foam

variable {Γ₀ Γ₁ Γ₂ : Web} (U : Foam Γ₀ Γ₁) (V : Foam Γ₁ Γ₂)

/-- A colouring of a foam colours its top web. -/
theorem isColouring_top {c : Fin U.numTriangles → Fin 3} (h : IsColouring U.vertex c) :
    Γ₁.IsColouring fun e => c (U.topSide e).1 := by
  classical
  have hbal : ∀ i p, (Finset.univ.filter fun e => Γ₁.tail e = p ∧ c (U.topSide e).1 = i).card +
        (Finset.univ.filter fun s =>
          (tail U.vertex s = (p, 1) ∧ c s.1 = i) ∧ IsBinding U.vertex s).card =
      (Finset.univ.filter fun e => Γ₁.head e = p ∧ c (U.topSide e).1 = i).card +
        (Finset.univ.filter fun s =>
          (head U.vertex s = (p, 1) ∧ c s.1 = i) ∧ IsBinding U.vertex s).card := fun i p => by
    have := U.isComplex.balance (C := fun t => c t = i) (h.eq_iff_of_isRegular i) (p, 1)
    rwa [U.card_tail_top (fun t => c t = i) rfl, U.card_head_top (fun t => c t = i) rfl] at this
  -- two singular sides of one colour do not start or end at one point
  have hout : ∀ i (v : Space), (Finset.univ.filter fun s : Fin U.numTriangles × Fin 3 =>
      (tail U.vertex s = v ∧ c s.1 = i) ∧ IsBinding U.vertex s).card ≤ 1 := fun i v => by
    refine Finset.card_le_one.2 fun s hs s' hs' => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs hs'
    have ht := hs.1.1.trans hs'.1.1.symm
    exact h.eq_of_isBinding (by rw [edge, edge, ht, U.isComplex.singular_out _ _ hs.2 hs'.2 ht])
      hs'.2 (hs.1.2.trans hs'.1.2.symm)
  have hin : ∀ i (v : Space), (Finset.univ.filter fun s : Fin U.numTriangles × Fin 3 =>
      (head U.vertex s = v ∧ c s.1 = i) ∧ IsBinding U.vertex s).card ≤ 1 := fun i v => by
    refine Finset.card_le_one.2 fun s hs s' hs' => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs hs'
    have ht := hs.1.1.trans hs'.1.1.symm
    exact h.eq_of_isBinding (by rw [edge, edge, ht, U.isComplex.singular_in _ _ hs.2 hs'.2 ht])
      hs'.2 (hs.1.2.trans hs'.1.2.symm)
  have hsub : ∀ (f : Fin Γ₁.numEdges → ℝ × ℝ) p i,
      (Finset.univ.filter fun e => f e = p ∧ c (U.topSide e).1 = i).card ≤
        (Finset.univ.filter fun e => f e = p).card := fun f p i =>
    Finset.card_le_card (Finset.monotone_filter_right _ fun e _ h => h.1)
  have hdeg : ∀ p i,
      ((Finset.univ.filter fun e => Γ₁.tail e = p ∧ c (U.topSide e).1 = i).card = 0 ∨
        (Finset.univ.filter fun e => Γ₁.head e = p ∧ c (U.topSide e).1 = i).card ≤ 1) ∧
      ((Finset.univ.filter fun e => Γ₁.head e = p ∧ c (U.topSide e).1 = i).card = 0 ∨
        (Finset.univ.filter fun e => Γ₁.tail e = p ∧ c (U.topSide e).1 = i).card ≤ 1) := by
    intro p i
    have h₁ := Γ₁.degree p
    have h₂ := hsub Γ₁.tail p i
    have h₃ := hsub Γ₁.head p i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h₁
    omega
  refine ⟨fun e e' he => ?_, fun e e' hne he hc => ?_, fun e e' hne he hc => ?_⟩
  · have h₁ := hbal (c (U.topSide e).1) (Γ₁.head e)
    have h₂ := Γ₁.degree (Γ₁.head e)
    have h₃ : 0 < (Finset.univ.filter fun x => Γ₁.head x = Γ₁.head e).card :=
      Finset.card_pos.2 ⟨e, by simp⟩
    have h₄ : 0 < (Finset.univ.filter fun x => Γ₁.tail x = Γ₁.head e).card :=
      Finset.card_pos.2 ⟨e', by simp [he]⟩
    have h₅ : 0 < (Finset.univ.filter fun x => Γ₁.head x = Γ₁.head e ∧
      c (U.topSide x).1 = c (U.topSide e).1).card := Finset.card_pos.2 ⟨e, by simp⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h₂
    rw [Finset.filter_false_of_mem (p := fun s => (tail U.vertex s = (Γ₁.head e, 1) ∧
      c s.1 = c (U.topSide e).1) ∧ IsBinding U.vertex s) fun s _ hs => ?_,
      Finset.filter_false_of_mem (p := fun s => (head U.vertex s = (Γ₁.head e, 1) ∧
      c s.1 = c (U.topSide e).1) ∧ IsBinding U.vertex s) fun s _ hs => ?_] at h₁
    · simp only [Finset.card_empty, add_zero] at h₁
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (h₅.trans_le h₁.ge)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [← hx.2, Finset.card_le_one.1 (show (Finset.univ.filter fun x =>
        Γ₁.tail x = Γ₁.head e).card ≤ 1 by omega) x (by simp [hx.1]) e' (by simp [he])]
    · have := U.three_le_tail_top hs.2 (by rw [hs.1.1])
      simp only [hs.1.1] at this
      omega
    · have := U.three_le_head_top hs.2 (by rw [hs.1.1])
      simp only [hs.1.1] at this
      omega
  · have h₁ := hbal (c (U.topSide e).1) (Γ₁.head e)
    have h₂ := hout (c (U.topSide e).1) (Γ₁.head e, 1)
    have h₃ : 1 < (Finset.univ.filter fun x => Γ₁.head x = Γ₁.head e ∧
        c (U.topSide x).1 = c (U.topSide e).1).card :=
      Finset.one_lt_card.2 ⟨e, by simp, e', by simp [← he, ← hc], hne⟩
    have h₄ := hdeg (Γ₁.head e) (c (U.topSide e).1)
    omega
  · have h₁ := hbal (c (U.topSide e).1) (Γ₁.tail e)
    have h₂ := hin (c (U.topSide e).1) (Γ₁.tail e, 1)
    have h₃ : 1 < (Finset.univ.filter fun x => Γ₁.tail x = Γ₁.tail e ∧
        c (U.topSide x).1 = c (U.topSide e).1).card :=
      Finset.one_lt_card.2 ⟨e, by simp, e', by simp [← he, ← hc], hne⟩
    have h₄ := hdeg (Γ₁.tail e) (c (U.topSide e).1)
    omega

variable {U V} in
/-- Regular edges of the lower foam at which two of its sides meet are those of the stack. -/
theorem isRegular_lowerSide {s s' : Fin U.numTriangles × Fin 3} (hne : s ≠ s')
    (he : edge U.vertex s' = edge U.vertex s) :
    Triangulation.IsRegular (U.stackVertex V) (U.lowerSide V s) ↔
      Triangulation.IsRegular U.vertex s := by
  unfold Triangulation.IsRegular
  rw [card_sidesAlong_lowerSide, if_neg fun h => hne
    (eq_of_isBoundary ((U.isBetween.isBoundary_iff s).2 (Or.inr h)) he).symm, add_zero]

variable {U V} in
/-- Regular edges of the upper foam at which two of its sides meet are those of the stack. -/
theorem isRegular_upperSide {s s' : Fin V.numTriangles × Fin 3} (hne : s ≠ s')
    (he : edge V.vertex s' = edge V.vertex s) :
    Triangulation.IsRegular (U.stackVertex V) (U.upperSide V s) ↔
      Triangulation.IsRegular V.vertex s := by
  unfold Triangulation.IsRegular
  rw [card_sidesAlong_upperSide, if_neg fun h => hne
    (eq_of_isBoundary ((V.isBetween.isBoundary_iff s).2 (Or.inl h)) he).symm, add_zero]

/-- A colouring of a stack consists of colourings of the two foams that agree along the web between
them. -/
theorem isColouring_stack {c₁ : Fin U.numTriangles → Fin 3} {c₂ : Fin V.numTriangles → Fin 3} :
    IsColouring (U.stackVertex V) (Fin.append c₁ c₂) ↔ IsColouring U.vertex c₁ ∧
      IsColouring V.vertex c₂ ∧ ∀ e, c₁ (U.topSide e).1 = c₂ (V.bottomSide e).1 := by
  refine ⟨fun h => ⟨fun s s' hne he => ?_, fun s s' hne he => ?_, fun e => ?_⟩, fun h => ?_⟩
  · have := h _ _ ((U.lowerSide_injective V).ne hne) ((U.edge_lowerSide_inj V).2 he)
    rw [isRegular_lowerSide hne he, isBinding_lowerSide] at this
    simpa using this
  · have := h _ _ ((U.upperSide_injective V).ne hne) ((U.edge_upperSide_inj V).2 he)
    rw [isRegular_upperSide hne he, isBinding_upperSide] at this
    simpa using this
  · have := (h _ _ (U.lowerSide_ne_upperSide V _ _).symm
      ((U.edge_lowerSide_eq_upperSide V).2 ⟨e, rfl, rfl⟩)).1 (by
        unfold Triangulation.IsRegular
        rw [sidesAlong_bottomSide, Finset.card_pair (U.lowerSide_ne_upperSide V _ _)])
    simpa using this
  · intro s s' hne he
    induction s using U.stackSide_induction V with
    | lower s =>
      induction s' using U.stackSide_induction V with
      | lower s' =>
        have hne' : s ≠ s' := fun h => hne (h ▸ rfl)
        have he' := (U.edge_lowerSide_inj V).1 he
        rw [isRegular_lowerSide hne' he', isBinding_lowerSide]
        simpa using h.1 s s' hne' he'
      | upper s' =>
        obtain ⟨e, rfl, rfl⟩ := (U.edge_lowerSide_eq_upperSide V).1 he.symm
        rw [isBinding_lowerSide]
        simpa [U.not_isBinding_topSide e] using fun _ => (h.2.2 e).symm
    | upper s =>
      induction s' using U.stackSide_induction V with
      | lower s' =>
        obtain ⟨e, rfl, rfl⟩ := (U.edge_lowerSide_eq_upperSide V).1 he
        rw [isBinding_upperSide]
        simpa [V.not_isBinding_bottomSide e] using fun _ => h.2.2 e
      | upper s' =>
        have hne' : s ≠ s' := fun h => hne (h ▸ rfl)
        have he' := (U.edge_upperSide_inj V).1 he
        rw [isRegular_upperSide hne' he', isBinding_upperSide]
        simpa using h.2.1 s s' hne' he'

/-- At a point of its top web a triangle of a foam has the colour of a segment. -/
theorem exists_segment_colour {c : Fin U.numTriangles → Fin 3} (h : IsColouring U.vertex c)
    {s : Fin U.numTriangles × Fin 3} (hs : (tail U.vertex s).2 = 1) :
    ∃ e, (Γ₁.tail e = (tail U.vertex s).1 ∨ Γ₁.head e = (tail U.vertex s).1) ∧
      c (U.topSide e).1 = c s.1 := by
  classical
  -- every colour occurs along a singular edge
  have hthree : ∀ r, IsBinding U.vertex r →
      0 < ((sidesAlong U.vertex r).filter fun x => c x.1 = c s.1).card := fun r hr => by
    have hu : (sidesAlong U.vertex r).image (fun x => c x.1) = Finset.univ :=
      Finset.eq_univ_of_card _ <| by
        rw [Finset.card_image_of_injOn fun x hx y hy hxy => ?_,
          show (sidesAlong U.vertex r).card = 3 from hr, Fintype.card_fin]
        have hx' := mem_sidesAlong.1 hx
        have hy' := mem_sidesAlong.1 hy
        exact h.eq_of_isBinding (hx'.trans hy'.symm) ((isBinding_congr hy').2 hr) hxy
    obtain ⟨x, hx, hx'⟩ := Finset.mem_image.1 (hu ▸ Finset.mem_univ (c s.1))
    exact Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hx, hx'⟩⟩
  by_cases hout : ∃ r, IsBinding U.vertex r ∧ tail U.vertex r = tail U.vertex s
  · obtain ⟨r, hr, hv⟩ := hout
    have h₁ := U.isComplex.card_tail_add (C := fun t => c t = c s.1) (h.eq_iff_of_isRegular _) hr
      fun s' hs' => U.head_ne_tail_top hs' hr (hv ▸ hs)
    rw [U.card_head_top (fun t => c t = c s.1) (hv ▸ hs)] at h₁
    obtain ⟨e, he⟩ := Finset.card_pos.1
      (((hthree r hr).trans_le (Nat.le_add_left _ _)).trans_le h₁.le)
    rw [Finset.mem_filter, hv] at he
    exact ⟨e, Or.inr he.2.1, he.2.2⟩
  by_cases hin : ∃ r, IsBinding U.vertex r ∧ head U.vertex r = tail U.vertex s
  · obtain ⟨r, hr, hv⟩ := hin
    have h₁ := U.isComplex.card_head_add (C := fun t => c t = c s.1) (h.eq_iff_of_isRegular _) hr
      fun s' hs' he => U.head_ne_tail_top hr hs' (by rw [he, hv, hs]) he.symm
    rw [U.card_tail_top (fun t => c t = c s.1) (hv ▸ hs)] at h₁
    obtain ⟨e, he⟩ := Finset.card_pos.1
      (((hthree r hr).trans_le (Nat.le_add_left _ _)).trans_le h₁.le)
    rw [Finset.mem_filter, hv] at he
    exact ⟨e, Or.inl he.2.1, he.2.2⟩
  have hno : ∀ r, IsBinding U.vertex r →
      tail U.vertex r ≠ tail U.vertex s ∧ head U.vertex r ≠ tail U.vertex s := fun r hr =>
    ⟨fun he => hout ⟨r, hr, he⟩, fun he => hin ⟨r, hr, he⟩⟩
  obtain ⟨e, he⟩ := U.isBetween.top_point s.1 s.2 hs
  refine ⟨e, he, ?_⟩
  rcases he with he | he
  · exact (h.eq_of_corner_eq U.isComplex (b := U.topSide e)
      (by rw [tail_topSide, he]; exact Prod.ext rfl hs) hno).symm
  · exact (h.eq_of_corner_eq U.isComplex (b := ((U.topSide e).1, (U.topSide e).2 + 1))
      (by
        rw [show tail U.vertex ((U.topSide e).1, (U.topSide e).2 + 1) = head U.vertex (U.topSide e)
          from rfl, head_topSide, he]
        exact Prod.ext rfl hs) hno).symm

/-- Counting the values of a function on the sides of some triangles of a stack. -/
theorem card_image_append {β β₁ β₂ : Type*} [DecidableEq β] [DecidableEq β₁] [DecidableEq β₂]
    {f : Fin (U.numTriangles + V.numTriangles) × Fin 3 → β} {f₁ : Fin U.numTriangles × Fin 3 → β₁}
    {f₂ : Fin V.numTriangles × Fin 3 → β₂} {g₁ : β₁ → β} {g₂ : β₂ → β}
    (hg₁ : Function.Injective g₁) (hg₂ : Function.Injective g₂)
    (h₁ : ∀ s, f (U.lowerSide V s) = g₁ (f₁ s)) (h₂ : ∀ s, f (U.upperSide V s) = g₂ (f₂ s))
    (c₁ : Fin U.numTriangles → Fin 3) (c₂ : Fin V.numTriangles → Fin 3) (i j : Fin 3) :
    ((pairSurface (Fin.append c₁ c₂) i j ×ˢ Finset.univ).image f).card +
        (((pairSurface c₁ i j ×ˢ Finset.univ).image fun s => f (U.lowerSide V s)) ∩
          (pairSurface c₂ i j ×ˢ Finset.univ).image fun s => f (U.upperSide V s)).card =
      ((pairSurface c₁ i j ×ˢ Finset.univ).image f₁).card +
        ((pairSurface c₂ i j ×ˢ Finset.univ).image f₂).card := by
  have hf : (pairSurface (Fin.append c₁ c₂) i j ×ˢ Finset.univ).image f =
      (pairSurface c₁ i j ×ˢ Finset.univ).image (fun s => f (U.lowerSide V s)) ∪
        (pairSurface c₂ i j ×ˢ Finset.univ).image fun s => f (U.upperSide V s) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true,
      pairSurface, Finset.mem_filter, true_and]
    constructor
    · rintro ⟨s, hs, rfl⟩
      induction s using U.stackSide_induction V with
      | lower s => exact Or.inl ⟨s, by simpa using hs, rfl⟩
      | upper s => exact Or.inr ⟨s, by simpa using hs, rfl⟩
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact ⟨_, by simpa using hs, rfl⟩
      · exact ⟨_, by simpa using hs, rfl⟩
  rw [hf, Finset.card_union_add_card_inter, funext h₁, funext h₂,
    ← Finset.card_image_of_injective _ hg₁, ← Finset.card_image_of_injective _ hg₂,
    Finset.image_image, Finset.image_image]
  rfl

/-- The Euler characteristics of the surfaces of two colours in two stacked foams add up. -/
theorem eulerChar_stack {c₁ : Fin U.numTriangles → Fin 3} {c₂ : Fin V.numTriangles → Fin 3}
    (h : IsColouring U.vertex c₁) (he : ∀ e, c₁ (U.topSide e).1 = c₂ (V.bottomSide e).1)
    {i j : Fin 3} (hij : i ≠ j) :
    eulerChar (U.stackVertex V) (pairSurface (Fin.append c₁ c₂) i j) =
      eulerChar U.vertex (pairSurface c₁ i j) + eulerChar V.vertex (pairSurface c₂ i j) := by
  classical
  let S : Finset (Fin Γ₁.numEdges) := Finset.univ.filter fun e =>
    c₁ (U.topSide e).1 = i ∨ c₁ (U.topSide e).1 = j
  have hS : (S.image Γ₁.tail ∪ S.image Γ₁.head).card = S.card :=
    (U.isColouring_top h).card_ends hij fun e => by simp [S]
  have hmem : ∀ {e}, e ∈ S ↔ c₁ (U.topSide e).1 = i ∨ c₁ (U.topSide e).1 = j := by simp [S]
  have hmem₁ : ∀ {s : Fin U.numTriangles × Fin 3}, s ∈ pairSurface c₁ i j ×ˢ Finset.univ ↔
      c₁ s.1 = i ∨ c₁ s.1 = j := by simp [pairSurface]
  have hmem₂ : ∀ {s : Fin V.numTriangles × Fin 3}, s ∈ pairSurface c₂ i j ×ˢ Finset.univ ↔
      c₂ s.1 = i ∨ c₂ s.1 = j := by simp [pairSurface]
  have hmid : ∀ p : ℝ × ℝ, upperHalf (p, 0) = lowerHalf (p, 1) := fun p => by
    simp [upperHalf, lowerHalf]
  -- the vertices in the middle plane
  have hV := U.card_image_append V (f := fun s => tail _ s) (f₁ := fun s => tail _ s)
    (f₂ := fun s => tail _ s) lowerHalf_injective upperHalf_injective (U.tail_lowerSide V)
    (U.tail_upperSide V) c₁ c₂ i j
  have hV' : (((pairSurface c₁ i j ×ˢ Finset.univ).image fun s =>
      tail (U.stackVertex V) (U.lowerSide V s)) ∩
        ((pairSurface c₂ i j ×ˢ Finset.univ).image fun s =>
          tail (U.stackVertex V) (U.upperSide V s))).card = S.card := by
    have hinj : Function.Injective fun p : ℝ × ℝ => lowerHalf (p, 1) := fun p q h =>
      congrArg Prod.fst (lowerHalf_injective h)
    rw [← hS, ← Finset.card_image_of_injective _ hinj]
    refine congrArg Finset.card (Finset.ext fun x => ?_)
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_union, hmem₁, hmem₂]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, s', hs', hss⟩
      rw [tail_lowerSide, tail_upperSide, eq_comm] at hss
      obtain ⟨h₁, h₂, h₃⟩ := FoamBetween.heights_of_lowerHalf_eq (U.height_tail s)
        (V.height_tail s') hss
      obtain ⟨e, hev, hec⟩ := U.exists_segment_colour h h₁
      rw [← hec, ← hmem] at hs
      exact ⟨(tail U.vertex s).1, hev.imp (fun h => ⟨e, hs, h⟩) fun h => ⟨e, hs, h⟩, by
        rw [tail_lowerSide, ← h₁]⟩
    · rintro ⟨p, ⟨e, hes, rfl⟩ | ⟨e, hes, rfl⟩, rfl⟩
      · rw [hmem] at hes
        exact ⟨⟨U.topSide e, hes, by rw [tail_lowerSide, tail_topSide]⟩,
          ((V.bottomSide e).1, (V.bottomSide e).2 + 1), by simpa [he e] using hes,
          (U.head_upperSide V (V.bottomSide e)).trans (by rw [head_bottomSide, hmid])⟩
      · rw [hmem] at hes
        exact ⟨⟨((U.topSide e).1, (U.topSide e).2 + 1), hes,
          (U.head_lowerSide V (U.topSide e)).trans (by rw [head_topSide])⟩,
          V.bottomSide e, by simpa [he e] using hes, by rw [tail_upperSide, tail_bottomSide, hmid]⟩
  -- the edges in the middle plane
  have hE := U.card_image_append V (f := fun s => edge _ s) (f₁ := fun s => edge _ s)
    (f₂ := fun s => edge _ s) (Sym2.map.injective lowerHalf_injective)
    (Sym2.map.injective upperHalf_injective) (U.edge_lowerSide V) (U.edge_upperSide V) c₁ c₂ i j
  have hE' : (((pairSurface c₁ i j ×ˢ Finset.univ).image fun s =>
      edge (U.stackVertex V) (U.lowerSide V s)) ∩
        ((pairSurface c₂ i j ×ˢ Finset.univ).image fun s =>
          edge (U.stackVertex V) (U.upperSide V s))).card = S.card := by
    have hinj : Function.Injective fun e => edge (U.stackVertex V) (U.lowerSide V (U.topSide e)) :=
      fun e e' h => U.topSide_injective (eq_of_isBoundary
        ((U.isBetween.isBoundary_iff _).2 (Or.inr (by simp))) ((U.edge_lowerSide_inj V).1 h))
    rw [← Finset.card_image_of_injective _ hinj]
    refine congrArg Finset.card (Finset.ext fun x => ?_)
    simp only [Finset.mem_inter, Finset.mem_image, hmem₁, hmem₂]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, s', hs', hss⟩
      obtain ⟨e, rfl, rfl⟩ := (U.edge_lowerSide_eq_upperSide V).1 hss.symm
      exact ⟨e, hmem.2 hs, rfl⟩
    · rintro ⟨e, hes, rfl⟩
      exact ⟨⟨_, hmem.1 hes, rfl⟩, V.bottomSide e, he e ▸ hmem.1 hes,
        ((U.edge_lowerSide_eq_upperSide V).2 ⟨e, rfl, rfl⟩).symm⟩
  have hT : (pairSurface (Fin.append c₁ c₂) i j).card =
      (pairSurface c₁ i j).card + (pairSurface c₂ i j).card := by
    simp only [pairSurface, Finset.card_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  rw [eulerChar, eulerChar, eulerChar, hT]
  push_cast
  omega

end Foam

end KhovanovFoam
