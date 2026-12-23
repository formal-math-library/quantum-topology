import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Lemmas.Diagram.LoopsAmong
import Canon.Lemmas.Diagram.MoveForms
import Canon.Lemmas.Diagram.PlaneMoveRelations
import Canon.Lemmas.Diagram.PresentsTriangle
import Canon.Lemmas.Links2.Proofs.Diagram.OrientedCode
import Canon.Lemmas.Links2.Proofs.Diagram.Removal
import Canon.Lemmas.Links2.Proofs.Diagram.Triangle

/-!
# Reidemeister moves of oriented codes

In the proofs the Reidemeister moves of oriented link diagrams are relations between codes
`Canon.LinkDiagram`: a kink, a bigon or a triangle is changed, and the other crossings keep their
slots and their signs. Officially they are relations between codes `Diagram.PD` with an orientation,
named by the sixteen oriented forms. We show that each move of the proofs is the official move of
the same kind, in some oriented form.

## Main results

* `Published2.Links.Diagram.isReidemeisterOne_iff`, `isReidemeisterTwo_iff`,
  `isReidemeisterThree_iff`: the three moves.
* `Published2.Links.Diagram.orientedReidemeisterStep_iff`: one move of any kind, either way.
* `Published2.Links.Diagram.isReidemeisterTwo_of_isOmega2`, `reidemeisterStep_of_planeDiagram`: the
  codes of plane diagrams that differ by the second move `Diagram.PlaneDiagram.IsOmega2`, or by any
  move, differ by the move of the proofs.
-/

namespace Published2.Links.Diagram

open _root_.Diagram PD
open Canon (LinkDiagram UnorientedDiagram)

variable {L K : LinkDiagram} (hL : L.IsPlanar) (hK : K.IsPlanar)

/-- A planar oriented code of the proofs, as an official oriented diagram. -/
abbrev oriented (D : LinkDiagram) (h : D.IsPlanar) : Σ P : PD, P.Orientation :=
  ⟨ofUnoriented D.toUnorientedDiagram h, ofLinkOrientation D h⟩

/-- A turn of the slots of a crossing which keeps the over strand and the directions is trivial. -/
private theorem turn_eq_zero {x : Fin K.numCrossings} {y : Fin L.numCrossings} {r : ZMod 4}
    (ho : (oriented L hL).1.isOver (y, 0 + r) = (oriented K hK).1.isOver (x, 0))
    (hd : (oriented L hL).2.out (y, 0 + r) = (oriented K hK).2.out (x, 0)) : r = 0 := by
  have h1 := (isOver_ofUnoriented L.toUnorientedDiagram hL (y, 0 + r)).symm.trans
    (ho.trans (isOver_ofUnoriented K.toUnorientedDiagram hK (x, 0)))
  have key : ∀ (r : ZMod 4) (p q : Bool),
      decide (0 + r = 1 ∨ 0 + r = 3) = decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) →
      (![false, p, true, !p] : Fin 4 → Bool) (0 + r : ZMod 4) =
        (![false, q, true, !q] : Fin 4 → Bool) 0 → r = 0 := by decide
  exact key r (L.isPositive y) (K.isPositive x) h1 hd

/-- Crossings with the same sign have the same directions at their slots. -/
private theorem out_eq_of_isPositive_eq {x : Fin K.numCrossings} {y : Fin L.numCrossings}
    (h : K.isPositive x = L.isPositive y) (i : ZMod 4) :
    (oriented L hL).2.out (y, i + 0) = (oriented K hK).2.out (x, i) := by
  rw [add_zero]
  show (![false, L.isPositive y, true, !L.isPositive y] : Fin 4 → Bool) i =
    (![false, K.isPositive x, true, !K.isPositive x] : Fin 4 → Bool) i
  rw [h]

/-- **Erasing crossings** of an oriented code: officially the directions are carried along, in the
proofs the remaining crossings keep their signs. -/
theorem erasesCarrying_iff {cs : List (Fin L.numCrossings)} (hcs : cs.Nodup) :
    (oriented L hL).1.ErasesCarrying cs (oriented K hK).1 (oriented L hL).2.out
        (oriented K hK).2.out ↔
      ∃ f, L.IsErasure cs.toFinset K.toUnorientedDiagram f ∧
        ∀ x, K.isPositive x = L.isPositive (f x) := by
  constructor
  · rintro ⟨f, r, h, hd⟩
    obtain rfl : r = fun _ => 0 :=
      funext fun x => turn_eq_zero hL hK (h.2.2.2.2 x 0) (hd x 0)
    exact ⟨f, (erasesVia_zero_iff hL hK hcs).1 h, fun x => (hd x 1).symm⟩
  · rintro ⟨f, h, hp⟩
    exact ⟨f, fun _ => 0, (erasesVia_zero_iff hL hK hcs).2 h,
      fun x i => out_eq_of_isPositive_eq hL hK (hp x) i⟩

/-- Erasing two different crossings of an oriented code. -/
private theorem erasesCarrying_pair_iff {c d : Fin L.numCrossings} (h : c ≠ d) :
    (oriented L hL).1.ErasesCarrying [c, d] (oriented K hK).1 (oriented L hL).2.out
        (oriented K hK).2.out ↔
      ∃ f, L.IsErasure {c, d} K.toUnorientedDiagram f ∧
        ∀ x, K.isPositive x = L.isPositive (f x) := by
  have := erasesCarrying_iff hL hK (cs := [c, d]) (by simpa using h)
  rwa [show ([c, d] : List (Fin L.numCrossings)).toFinset = {c, d} by simp] at this

/-- A kink is taken out of an oriented code exactly when officially a curl, of some oriented form,
is added to the other code. -/
theorem exists_addsOrientedCurl_iff :
    (∃ p : Bool × Bool, IsOrientedMove (.inl p) (oriented K hK) (oriented L hL)) ↔
      L.IsReidemeisterOne K := by
  constructor
  · rintro ⟨p, ⟨c, s⟩, hk, -, -, he⟩
    obtain ⟨f, he, hp⟩ := (erasesCarrying_iff hL hK (List.nodup_singleton c)).1 he
    exact ⟨c, s, f, hk, he, hp⟩
  · rintro ⟨c, s, f, hk, he, hp⟩
    exact ⟨(_, _), (c, s), hk, rfl, rfl,
      (erasesCarrying_iff hL hK (List.nodup_singleton c)).2 ⟨f, he, hp⟩⟩

/-- A bigon is taken out of an oriented code exactly when officially a bigon, of some oriented form,
is added to the other code. -/
theorem exists_addsOrientedBigon_iff :
    (∃ p : Bool × Bool, IsOrientedMove (.inr (.inl p)) (oriented K hK) (oriented L hL)) ↔
      L.IsReidemeisterTwo K := by
  have hs : ∀ s : Fin 4, s + 1 + 3 = s ∧ s + 3 + 1 = s := by decide
  constructor
  · rintro ⟨p, ⟨⟨c, s⟩, ⟨d, t⟩, hne, hcd, hdc, ha, hb, -, -, he⟩, -⟩
    obtain ⟨f, he, hp⟩ := (erasesCarrying_pair_iff hL hK hne).1 he
    let i : Fin 4 := s
    let j : Fin 4 := t
    have h1 : (i : ℕ) % 2 = 1 := (isOver_eq_iff_mod_two hL (c, i) true).1 ha
    have h2 : (j : ℕ) % 2 = 0 := (isOver_eq_iff_mod_two hL (d, j) false).1 hb
    have key : ∀ s t : Fin 4, (s : ℕ) % 2 = 1 → (t : ℕ) % 2 = 0 →
      ((s + 1 : Fin 4) : ℕ) % 2 = (t : ℕ) % 2 := by decide
    refine ⟨c, d, i + 1, j, f, ⟨hne, hcd, ?_, key i j h1 h2⟩, he, hp⟩
    exact (congrArg (fun i : Fin 4 => L.edge (c, i)) (hs i).1).trans
      ((congrArg L.edge hdc.symm).trans (L.edge_edge _))
  · rintro ⟨c, d, s, t, f, ⟨hne, hcd, hdc, ho⟩, he, hp⟩
    let x : Fin L.numCrossings × Fin 4 := (c, s + 3)
    let y : Fin L.numCrossings × Fin 4 := (d, t)
    have hx : L.edge (x.1, x.2 + 1) = y :=
      (congrArg (fun i => L.edge (c, i)) (hs s).2).trans hcd
    have hy : L.edge (y.1, y.2 + 1) = x := (congrArg L.edge hdc.symm).trans (L.edge_edge _)
    have key : ∀ s t : Fin 4, (s : ℕ) % 2 = (t : ℕ) % 2 →
      ((s + 3 : Fin 4) : ℕ) % 2 = 1 ∧ (t : ℕ) % 2 = 0 ∨
        (t : ℕ) % 2 = 1 ∧ ((s + 3 : Fin 4) : ℕ) % 2 = 0 := by decide
    rcases key s t ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(decide _, decide _), ⟨x, y, hne, hx, hy, (isOver_eq_iff_mod_two hL x true).2 h1,
        (isOver_eq_iff_mod_two hL y false).2 h2, decide_eq_true_iff, decide_eq_true_iff,
        (erasesCarrying_pair_iff hL hK hne).2 ⟨f, he, hp⟩⟩, sameGenus _ _⟩
    · exact ⟨(decide _, decide _), ⟨y, x, hne.symm, hy, hx, (isOver_eq_iff_mod_two hL y true).2 h1,
        (isOver_eq_iff_mod_two hL x false).2 h2, decide_eq_true_iff, decide_eq_true_iff,
        (erasesCarrying_pair_iff hL hK hne.symm).2 ⟨f, Finset.pair_comm c d ▸ he, hp⟩⟩,
        sameGenus _ _⟩

/-- A relabelling of the arcs `F` without a turn of the slots. -/
private theorem forall_edge_add_zero_iff {P Q : PD} {e : P.Crossing ≃ Q.Crossing}
    {F : P.Dart → P.Dart} :
    (∀ x i, Q.edge (e x, i + 0) = (e (F (x, i)).1, (F (x, i)).2 + 0)) ↔
      ∀ d, Q.edge (Prod.map e id d) = Prod.map e id (F d) := by
  simp only [add_zero]
  exact ⟨fun h d => h d.1 d.2, fun h x i => h (x, i)⟩

/-- The arcs of a planar code after the flip of the triangle with the corners `a`, `b`, `c`. -/
private abbrev flipped (a b c : Fin L.numCrossings × Fin 4) :
    Fin L.numCrossings × Fin 4 → Fin L.numCrossings × Fin 4 :=
  (oriented L hL).1.flipEdge a b c

/-- It does not matter which corner is named first. -/
private theorem flipped_rotate {a b c : Fin L.numCrossings × Fin 4} (hab : a.1 ≠ b.1)
    (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) : flipped hL b c a = flipped hL a b c :=
  funext fun d => congrArg (fun T : Equiv.Perm (oriented L hL).1.Dart =>
    T ((oriented L hL).1.edge (T.symm d))) (trianglePerm_rotate (oriented L hL).1 hab hbc hac)

/-- The arcs of a code after the slide of a triangle, carried to another code by a bijection of the
crossings: officially and in the proofs. -/
private theorem forall_flipped_iff {a b c : Fin L.numCrossings} (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) (s t u : Fin 4) (e : Fin L.numCrossings ≃ Fin K.numCrossings) :
    (∀ x, K.edge (Prod.map e id x) =
        Prod.map e id (flipped hL (a, s + 3) (b, t) (c, u) x)) ↔
      ∀ x, Prod.map e id (L.triangleSlide a b c s t u (L.edge x)) =
        K.edge (Prod.map e id (L.triangleSlide a b c s t u x)) := by
  have h := flipEdge_ofUnoriented hL hab hbc hca s t u
  constructor
  · intro h1 x
    exact ((h1 _).trans (congrArg (Prod.map e id) (h x))).symm
  · intro h1 x
    obtain ⟨y, rfl⟩ := (L.triangleSlide a b c s t u).surjective x
    exact (h1 y).symm.trans (congrArg (Prod.map e id) (h y)).symm

/-- A triangle is slid in an oriented code exactly when officially a triangle, of some oriented
form, is flipped. -/
theorem exists_flipsOrientedTriangle_iff :
    (∃ p : Bool × Bool × Bool, IsOrientedMove (.inr (.inr p)) (oriented L hL) (oriented K hK)) ↔
      L.IsReidemeisterThree K := by
  have h4 : ∀ j : Fin 4, j + 1 + 3 = j ∧ j + 3 + 1 = j := by decide
  constructor
  · rintro ⟨p, ⟨b, t⟩, ⟨c, u⟩, ⟨a, i⟩, hbc, hca, hba, h₂, h₃, h₁, ho, ho', -, -, -, hl, e, r, he,
      hov, hd⟩
    obtain rfl : r = fun _ => 0 := funext fun x => turn_eq_zero hK hL (hov x 0) (hd x 0)
    have he' := forall_edge_add_zero_iff.1 he
    let s : Fin 4 := i
    have hs : s + 1 + 3 = s := (h4 s).1
    have hodd : ∀ s : Fin 4, (s : ℕ) % 2 = 0 → ((s + 1 : Fin 4) : ℕ) % 2 = 1 := by decide
    have hr : flipped hL (b, t) (c, u) (a, s) = flipped hL (a, s + 1 + 3) (b, t) (c, u) :=
      (flipped_rotate hL (a := (a, s)) (b := (b, t)) (c := (c, u)) hba.symm hbc
        (Ne.symm hca)).trans (congrArg (fun j => flipped hL (a, j) (b, t) (c, u)) hs.symm)
    have h7 : ∀ x : Fin L.numCrossings × Fin 4, K.edge (Prod.map e id x) =
        Prod.map e id (flipped hL (b, t) (c, u) (a, s) x) := he'
    rw [hr] at h7
    exact ⟨hl.symm, a, b, c, s + 1, t, u, e, ⟨hba.symm, hbc, hca, h₁, h₂,
      h₃.trans (congrArg (Prod.mk a) hs.symm),
      hodd s ((isOver_eq_iff_mod_two hL (a, s) false).1 ho'),
      (isOver_eq_iff_mod_two hL (b, t) true).1 ho⟩, fun x => hd x 1,
      (forall_flipped_iff hL hba.symm hbc hca (s + 1) t u e).1 h7⟩
  · rintro ⟨hl, a, b, c, s, t, u, e, ⟨hab, hbc, hca, h₁, h₂, h₃, hs, ht⟩, hp, he⟩
    have heven : ∀ s : Fin 4, (s : ℕ) % 2 = 1 → ((s + 3 : Fin 4) : ℕ) % 2 = 0 := by decide
    have h5 := (forall_flipped_iff hL hab hbc hca s t u e).2 he
    rw [← flipped_rotate hL hab hbc (Ne.symm hca)] at h5
    refine ⟨(decide _, decide _, decide _), ((b, t) : Fin L.numCrossings × Fin 4),
      ((c, u) : Fin L.numCrossings × Fin 4), ((a, s + 3) : Fin L.numCrossings × Fin 4), hbc, hca,
      hab.symm, h₂, h₃, (congrArg (fun j : Fin 4 => L.edge (a, j)) (h4 s).2).trans h₁,
      (isOver_eq_iff_mod_two hL (b, t) true).2 ht,
      (isOver_eq_iff_mod_two hL (a, s + 3) false).2 (heven s hs), decide_eq_true_iff,
      decide_eq_true_iff, decide_eq_true_iff, hl.symm, e, fun _ => 0,
      forall_edge_add_zero_iff.2 h5, fun x i => ?_,
      fun x i => out_eq_of_isPositive_eq hK hL (hp x).symm i⟩
    rw [add_zero, isOver_ofUnoriented, isOver_ofUnoriented]

/-! ### Renumbered codes -/

section Renumber

variable {L₁ K₁ : LinkDiagram} {σ : Fin L.numCrossings ≃ Fin L₁.numCrossings}
  {ρ : Fin K.numCrossings ≃ Fin K₁.numCrossings}

/-- Crossings may be erased in a renumbered code, and the smaller code may be renumbered. -/
private theorem isErasure_renumber (hl : L.numFreeCircles = L₁.numFreeCircles)
    (hσ : ∀ x, Prod.map σ id (L.edge x) = L₁.edge (Prod.map σ id x))
    (hk : K.numFreeCircles = K₁.numFreeCircles)
    (hρ : ∀ x, Prod.map ρ id (K.edge x) = K₁.edge (Prod.map ρ id x))
    {S : Finset (Fin L.numCrossings)} {f : Fin K.numCrossings → Fin L.numCrossings}
    (h : L.IsErasure S K.toUnorientedDiagram f) :
    L₁.IsErasure (S.map σ.toEmbedding) K₁.toUnorientedDiagram (σ ∘ f ∘ ρ.symm) := by
  have hiso : ∀ {D D' : LinkDiagram} {e : Fin D.numCrossings ≃ Fin D'.numCrossings},
      D.numFreeCircles = D'.numFreeCircles →
      (∀ x, Prod.map e id (D.edge x) = D'.edge (Prod.map e id x)) →
      D.toUnorientedDiagram.IsIso D'.toUnorientedDiagram := fun {D D' e} hf he =>
    ⟨hf, e, fun _ => false, fun x => by
      simp only [Bool.false_eq_true, if_false, add_zero]
      exact he x⟩
  refine ⟨σ.injective.comp (h.injective.comp ρ.symm.injective), fun c => ?_, fun x => ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := σ.surjective c
    have h1 : (∃ y, f y = c) ↔ c ∉ S := h.mem_range c
    have h2 : σ c ∈ S.map σ.toEmbedding ↔ c ∈ S := Finset.mem_map' σ.toEmbedding
    rw [h2, ← h1]
    exact ⟨fun ⟨y, hy⟩ => ⟨ρ.symm y, σ.injective hy⟩, fun ⟨y, hy⟩ =>
      ⟨ρ y, congrArg σ ((congrArg f (ρ.symm_apply_apply y)).trans hy)⟩⟩
  · refine (UnorientedDiagram.mem_closureUnder_passThrough_iff _ _).2 ?_
    have h1 := Canon.generatedSetoid_map (f' := L₁.edge)
      (g' := L₁.passThrough (S.map σ.toEmbedding)) (Prod.map σ id)
      (fun x => .rel _ _ (Or.inl (hσ x).symm)) (fun x => .rel _ _ (Or.inr ?_))
      (h.rel (Prod.map ρ.symm id x))
    · have h2 : K₁.edge x = Prod.map ρ id (K.edge (Prod.map ρ.symm id x)) := by
        rw [hρ]
        exact congrArg K₁.edge (Prod.ext (ρ.apply_symm_apply x.1).symm rfl)
      rw [h2]
      refine (congrArg (L₁.throughSetoid (S.map σ.toEmbedding) _) ?_).mp h1
      exact Prod.ext (congrArg (fun y => σ (f y)) (ρ.symm_apply_apply _).symm) rfl
    · have hmem : σ x.1 ∈ S.map σ.toEmbedding ↔ x.1 ∈ S := Finset.mem_map' σ.toEmbedding
      by_cases hx : x.1 ∈ S
      · simp only [UnorientedDiagram.passThrough, Prod.map_fst, hx, hmem.2 hx, if_true]
        rfl
      · simp only [UnorientedDiagram.passThrough, Prod.map_fst, hx, mt hmem.1 hx, if_false]
  · rw [← (hiso hk hρ).numComponents_eq, h.numComponents_eq, (hiso hl hσ).numComponents_eq]

/-- A kink may be taken out of a renumbered code. -/
theorem isReidemeisterOne_of_isIso (hL : L.IsIso L₁) (hK : K.IsIso K₁)
    (h : L.IsReidemeisterOne K) : L₁.IsReidemeisterOne K₁ := by
  obtain ⟨hl, σ, hp, hσ⟩ := hL
  obtain ⟨hk, ρ, hq, hρ⟩ := hK
  obtain ⟨c, s, f, hc, he, hs⟩ := h
  have h1 := isErasure_renumber hl hσ hk hρ he
  rw [Finset.map_singleton] at h1
  refine ⟨σ c, s, _, ?_, h1, fun x => ?_⟩
  · exact (hσ (c, s)).symm.trans (congrArg (Prod.map σ id) hc)
  · obtain ⟨x, rfl⟩ := ρ.surjective x
    simp only [Function.comp_apply, ρ.symm_apply_apply, hq, hp, hs]

/-- A bigon may be taken out of a renumbered code. -/
theorem isReidemeisterTwo_of_isIso (hL : L.IsIso L₁) (hK : K.IsIso K₁)
    (h : L.IsReidemeisterTwo K) : L₁.IsReidemeisterTwo K₁ := by
  obtain ⟨hl, σ, hp, hσ⟩ := hL
  obtain ⟨hk, ρ, hq, hρ⟩ := hK
  obtain ⟨c, d, s, t, f, ⟨hne, hcd, hdc, ho⟩, he, hs⟩ := h
  have h1 := isErasure_renumber hl hσ hk hρ he
  rw [Finset.map_insert, Finset.map_singleton] at h1
  refine ⟨σ c, σ d, s, t, _, ⟨σ.injective.ne hne, ?_, ?_, ho⟩, h1, fun x => ?_⟩
  · exact (hσ (c, s)).symm.trans (congrArg (Prod.map σ id) hcd)
  · exact (hσ (c, s + 3)).symm.trans (congrArg (Prod.map σ id) hdc)
  · obtain ⟨x, rfl⟩ := ρ.surjective x
    simp only [Function.comp_apply, ρ.symm_apply_apply, hq, hp, hs]

/-- A triangle may be slid in a renumbered code. -/
theorem isReidemeisterThree_of_isIso (hL : L.IsIso L₁) (hK : K.IsIso K₁)
    (h : L.IsReidemeisterThree K) : L₁.IsReidemeisterThree K₁ := by
  obtain ⟨hl, σ, hp, hσ⟩ := hL
  obtain ⟨hk, ρ, hq, hρ⟩ := hK
  obtain ⟨hf, a, b, c, s, t, u, e, ⟨hab, hbc, hca, h₁, h₂, h₃, hs, ht⟩, hsign, he⟩ := h
  have hedge : ∀ {x y}, L.edge x = y → L₁.edge (Prod.map σ id x) = Prod.map σ id y :=
    fun {x y} h => (hσ x).symm.trans (congrArg (Prod.map σ id) h)
  have hinj : Function.Injective (Prod.map σ (id : Fin 4 → Fin 4)) :=
    σ.injective.prodMap Function.injective_id
  have hslide : ∀ x, L₁.triangleSlide (σ a) (σ b) (σ c) s t u (Prod.map σ id x) =
      Prod.map σ id (L.triangleSlide a b c s t u x) := fun x => by
    simp only [UnorientedDiagram.triangleSlide, Equiv.Perm.mul_apply, hinj.map_swap, Prod.map_apply,
      id]
  refine ⟨(hk.symm.trans hf).trans hl, σ a, σ b, σ c, s, t, u, (σ.symm.trans e).trans ρ,
    ⟨σ.injective.ne hab, σ.injective.ne hbc, σ.injective.ne hca, hedge h₁, hedge h₂, hedge h₃, hs,
      ht⟩, fun x => ?_, fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := σ.surjective x
    simp only [Equiv.trans_apply, σ.symm_apply_apply, hq, hp, hsign]
  · obtain ⟨x, rfl⟩ : ∃ y, Prod.map σ id y = x :=
      ⟨Prod.map σ.symm id x, Prod.ext (σ.apply_symm_apply x.1) rfl⟩
    have h5 : ∀ y : Fin L.numCrossings × Fin 4,
        Prod.map ((σ.symm.trans e).trans ρ) id (Prod.map σ id y) =
          Prod.map ρ id (Prod.map e id y) := fun y =>
      Prod.ext (congrArg (fun z => ρ (e z)) (σ.symm_apply_apply y.1)) rfl
    rw [← hσ, hslide, hslide, h5, h5, he, hρ]

/-- For a relation between codes that does not depend on the numbering of the crossings, a planar
step is a pair of planar codes related in one order or the other. -/
private theorem planarStep_iff_of_isIso {R : LinkDiagram → LinkDiagram → Prop}
    (hR : ∀ {L K L₁ K₁ : LinkDiagram}, L.IsIso L₁ → K.IsIso K₁ → R L K → R L₁ K₁) :
    LinkDiagram.PlanarStep R L K ↔ L.IsPlanar ∧ K.IsPlanar ∧ (R L K ∨ R K L) := by
  constructor
  · rintro ⟨L₁, K₁, hL, hK, pL, pK, h⟩
    exact ⟨hL.toUnoriented.isPlanar_iff.2 pL, hK.toUnoriented.isPlanar_iff.2 pK,
      h.imp (hR hL.symm hK.symm) (hR hK.symm hL.symm)⟩
  · rintro ⟨pL, pK, h⟩
    exact ⟨L, K, L.isIso_refl, K.isIso_refl, pL, pK, h⟩

end Renumber

/-! ### The moves -/

/-- The components without crossings of two codes read from codes of the proofs all have the same
direction, so that only their numbers matter. -/
private theorem loopsAmong_oriented (h : L.numFreeCircles ≤ K.numFreeCircles) :
    LoopsAmong (oriented L hL) (oriented K hK) :=
  loopsAmong_of_injective (Y := oriented L hL) (X := oriented K hK) (Fin.castLE h)
    (Fin.castLE_injective h) fun _ => rfl

/-- An official move of a given oriented form is a forward move of this form, one way or the
other. -/
private theorem isOrientedReidemeisterMove_iff
    (τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool) :
    IsOrientedReidemeisterMove τ (oriented L hL) (oriented K hK) ↔
      IsOrientedMove τ (oriented L hL) (oriented K hK) ∨
        IsOrientedMove τ (oriented K hK) (oriented L hL) :=
  or_congr (and_iff_left_of_imp fun h => loopsAmong_oriented hK hL h.loops_le)
    (and_iff_left_of_imp fun h => loopsAmong_oriented hL hK h.loops_le)

/-- **The first Reidemeister move.** Two planar oriented codes differ by an official first move, of
some oriented form, exactly when one of them is the other with a kink taken out. -/
theorem isReidemeisterOne_iff :
    (∃ p : Bool × Bool,
        IsOrientedReidemeisterMove (.inl p) (oriented L hL) (oriented K hK)) ↔
      L.IsReidemeisterOne K ∨ K.IsReidemeisterOne L := by
  simp only [isOrientedReidemeisterMove_iff, exists_or, exists_addsOrientedCurl_iff]
  exact or_comm

/-- **The second Reidemeister move.** Two planar oriented codes differ by an official second move,
of some oriented form, exactly when one of them is the other with a removable bigon taken out. -/
theorem isReidemeisterTwo_iff :
    (∃ p : Bool × Bool,
        IsOrientedReidemeisterMove (.inr (.inl p)) (oriented L hL) (oriented K hK)) ↔
      L.IsReidemeisterTwo K ∨ K.IsReidemeisterTwo L := by
  simp only [isOrientedReidemeisterMove_iff, exists_or, exists_addsOrientedBigon_iff]
  exact or_comm

/-- **The third Reidemeister move.** Two planar oriented codes differ by an official third move, of
some oriented form, exactly when one of them is the other with a triangle slid. -/
theorem isReidemeisterThree_iff :
    (∃ p : Bool × Bool × Bool,
        IsOrientedReidemeisterMove (.inr (.inr p)) (oriented L hL) (oriented K hK)) ↔
      L.IsReidemeisterThree K ∨ K.IsReidemeisterThree L := by
  simp only [isOrientedReidemeisterMove_iff, exists_or, exists_flipsOrientedTriangle_iff]

/-- A removable bigon is taken out of `L` exactly when the official second move leads from `L` to a
code with fewer crossings. -/
theorem isReidemeisterTwo_iff_lt : L.IsReidemeisterTwo K ↔ K.numCrossings < L.numCrossings ∧
    ∃ p : Bool × Bool,
      IsOrientedReidemeisterMove (.inr (.inl p)) (oriented L hL) (oriented K hK) := by
  have h2 : ∀ {L K : LinkDiagram}, L.IsReidemeisterTwo K → K.numCrossings < L.numCrossings := by
    rintro L K ⟨c, d, s, t, f, ⟨hne, -⟩, he, -⟩
    have := he.numCrossings_add
    rw [Finset.card_pair hne] at this
    omega
  rw [isReidemeisterTwo_iff]
  exact ⟨fun h => ⟨h2 h, .inl h⟩, fun ⟨hlt, h⟩ => h.resolve_right fun h => (h2 h).not_gt hlt⟩

/-- **One Reidemeister move.** Two oriented codes, planar or not, differ by one Reidemeister move in
the sense of the proofs exactly when both are planar and the official oriented diagrams differ by
one move, of some oriented form. -/
theorem orientedReidemeisterStep_iff (D D' : LinkDiagram) : D.ReidemeisterStep D' ↔
    ∃ (h : D.IsPlanar) (h' : D'.IsPlanar) (τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool),
      IsOrientedReidemeisterMove τ (oriented D h) (oriented D' h') := by
  have hR := planarStep_iff_of_isIso (L := D) (K := D')
    (R := fun D D' => D.IsReidemeisterOne D' ∨ D.IsReidemeisterTwo D' ∨ D.IsReidemeisterThree D')
    fun hL hK h => h.imp (isReidemeisterOne_of_isIso hL hK)
      (Or.imp (isReidemeisterTwo_of_isIso hL hK) (isReidemeisterThree_of_isIso hL hK))
  refine hR.trans ⟨fun ⟨h, h', hm⟩ => ⟨h, h', ?_⟩, fun ⟨h, h', τ, hm⟩ => ⟨h, h', ?_⟩⟩
  · have h1 := (isReidemeisterOne_iff h h').2
    have h2 := (isReidemeisterTwo_iff h h').2
    have h3 := (isReidemeisterThree_iff h h').2
    rcases hm with (hm | hm | hm) | hm | hm | hm
    · exact (h1 (.inl hm)).elim fun p hp => ⟨_, hp⟩
    · exact (h2 (.inl hm)).elim fun p hp => ⟨_, hp⟩
    · exact (h3 (.inl hm)).elim fun p hp => ⟨_, hp⟩
    · exact (h1 (.inr hm)).elim fun p hp => ⟨_, hp⟩
    · exact (h2 (.inr hm)).elim fun p hp => ⟨_, hp⟩
    · exact (h3 (.inr hm)).elim fun p hp => ⟨_, hp⟩
  · have h1 := (isReidemeisterOne_iff h h').1
    have h2 := (isReidemeisterTwo_iff h h').1
    have h3 := (isReidemeisterThree_iff h h').1
    rcases τ with p | p | p
    · exact (h1 ⟨p, hm⟩).imp .inl .inl
    · exact (h2 ⟨p, hm⟩).imp (.inr ∘ .inl) (.inr ∘ .inl)
    · exact (h3 ⟨p, hm⟩).imp (.inr ∘ .inr) (.inr ∘ .inr)

/-! ### Plane diagrams -/

section Plane

variable {n : ℕ} {E E' : PlaneDiagram n}

/-- **The second move of plane diagrams.** If two plane diagrams differ by a second Reidemeister
move `Ω₂`, then the code of one of them is the code of the other with a removable bigon taken
out. -/
theorem isReidemeisterTwo_of_isOmega2 (h : IsCodeOf L E) (h' : IsCodeOf K E')
    (hm : E.IsOmega2 E') : L.IsReidemeisterTwo K ∨ K.IsReidemeisterTwo L := by
  obtain ⟨hL, h⟩ := h
  obtain ⟨hK, h'⟩ := h'
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, hm⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hm⟩
  · obtain ⟨f, hf⟩ := hm.exists_isForwardMove
    exact .inr ((exists_addsOrientedBigon_iff hK hL).1 ⟨f, hf.isOrientedMove_of_presents h h'⟩)
  · obtain ⟨f, hf⟩ := hm.exists_isForwardMove
    exact .inl ((exists_addsOrientedBigon_iff hL hK).1 ⟨f, hf.isOrientedMove_of_presents h' h⟩)

/-- A Reidemeister move of plane diagrams has some oriented form. -/
private theorem exists_isOrientedMove (hm : E.IsReidemeisterMove E') :
    ∃ τ, E.IsOrientedMove τ E' := by
  classical
  rcases hm with (⟨_, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩) |
    (⟨_, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h⟩) |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
  · exact h.exists_isForwardMove.elim fun _ hf => ⟨_, .inl hf⟩
  · exact h.exists_isForwardMove.elim fun _ hf => ⟨_, .inr hf⟩
  · exact h.exists_isForwardMove.elim fun _ hf => ⟨_, .inl hf⟩
  · exact h.exists_isForwardMove.elim fun _ hf => ⟨_, .inr hf⟩
  · exact ⟨.inr (.inr (decide _, decide _, decide _)), .inl ⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, h, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff⟩⟩

/-- **One move of plane diagrams.** If two plane diagrams differ by one Reidemeister move and by
isotopies of the plane, then their codes differ by one Reidemeister move in the sense of the
proofs. -/
theorem reidemeisterStep_of_planeDiagram (h : IsCodeOf L E) (h' : IsCodeOf K E')
    (hm : E.ReidemeisterStep E') : L.ReidemeisterStep K := by
  obtain ⟨hL, h⟩ := h
  obtain ⟨hK, h'⟩ := h'
  obtain ⟨F, F', hE, hm, hE'⟩ := hm
  obtain ⟨τ, hm⟩ := exists_isOrientedMove hm
  have h1 := h.of_planeIsotopic hE
  have h2 := h'.of_planeIsotopic hE'.symm
  exact (orientedReidemeisterStep_iff L K).2 ⟨hL, hK, τ, (isOrientedReidemeisterMove_iff hL hK τ).2
    (hm.imp (·.isOrientedMove_of_presents h1 h2) (·.isOrientedMove_of_presents h2 h1))⟩

end Plane

end Published2.Links.Diagram
