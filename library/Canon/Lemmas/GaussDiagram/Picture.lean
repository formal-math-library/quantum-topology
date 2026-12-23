/-
Gauss diagrams as signed arrows on oriented circles, up to homeomorphism.
-/
import Canon.GaussDiagram.Reidemeister
import Canon.Lemmas.Checks.ChordDiagram.Picture
import Canon.Lemmas.GaussDiagram.CyclicOrder
import Canon.Virtual.GaussDiagramOf

/-!
# Gauss diagrams as pictures

A Gauss diagram is an oriented circle with finitely many distinct points on it, divided into ordered
pairs, each pair with a sign, up to orientation-preserving homeomorphisms of the circle; a Gauss
diagram of a link has several circles.  The library records it by the cyclic words of the ends of
numbered arrows.  This file draws the arrows on round circles and shows that the two descriptions
agree.

## Main definitions

* `GaussPicture X`: finitely many signed arrows on `X`.
* `GaussPicture.HasGaussDiagram`: the record of a picture on round circles.

## Main results

* `GaussPicture.exists_hasGaussDiagram`: every picture has a record.
* `GaussDiagramB.exists_picture`: every record comes from a picture.
* `GaussPicture.iso_iff_homeomorph`: two pictures have the same record, up to the numbering, exactly
  when an orientation-preserving homeomorphism carries one to the other.
-/

open Checks.Chords Set

/-- Finitely many signed arrows on `X`: ordered pairs of points, the tail and the head of an arrow,
each pair with a sign, such that all these points are distinct.

See more: cdm-vassiliev-book p.34 -/
structure GaussPicture (X : Type*) where
  /-- The arrows: a tail, a head and a sign. -/
  arrows : Set (X × X × ℤˣ)
  /-- There are finitely many arrows. -/
  finite : arrows.Finite
  /-- No arrow ends where it begins. -/
  ne : ∀ a ∈ arrows, a.1 ≠ a.2.1
  /-- No point is an end of two arrows. -/
  eq_of_mem : ∀ a ∈ arrows, ∀ b ∈ arrows, ∀ p, p = a.1 ∨ p = a.2.1 → p = b.1 ∨ p = b.2.1 → a = b

namespace GaussPicture

variable {n : ℕ}

/-- The record `D` is a Gauss diagram of the picture `S` on round circles: its cyclic words list the
ends of the arrows counterclockwise round each circle.

See more: cdm-vassiliev-book p.34 -/
def HasGaussDiagram (S : GaussPicture (Fin n × Circle)) (D : GaussDiagramB n) : Prop :=
  Virtual.IsGaussDiagramOfCrossings
    (fun i s j t => ∃ ε, ((i, Circle.exp s), (j, Circle.exp t), ε) ∈ S.arrows)
    (fun i s j t => ((i, Circle.exp s), (j, Circle.exp t), 1) ∈ S.arrows) D

variable {S T : GaussPicture (Fin n × Circle)} {D E : GaussDiagramB n}

/-- Two arrows with the same tail are equal. -/
theorem eq_of_tail {X : Type*} {S : GaussPicture X} {p q q' : X} {s s' : ℤˣ}
    (h : (p, q, s) ∈ S.arrows) (h' : (p, q', s') ∈ S.arrows) : q = q' ∧ s = s' := by
  simpa using S.eq_of_mem _ h _ h' p (.inl rfl) (.inl rfl)

/-- The record of a picture in other words: the arrows of the picture are those of the record, with
their ends at angles in one turn that increase along the cyclic words. -/
theorem hasGaussDiagram_iff : S.HasGaussDiagram D ↔ ∃ θ : Fin D.arrows × Bool → Fin n × ℝ,
    (∀ e, (θ e).2 ∈ Ico 0 (2 * Real.pi)) ∧
      (∀ i, ∃ l : List (Fin D.arrows × Bool), D.circle i = l ∧
        (l.Pairwise fun e e' => (θ e).2 < (θ e').2) ∧ ∀ e, e ∈ l ↔ (θ e).1 = i) ∧
      S.arrows = range fun a => (place (θ (a, false)), place (θ (a, true)), D.sign a) := by
  constructor
  · rintro ⟨ends, θ, hc, hl, h0, ha, hs⟩
    choose c hc' using D.mem_iff
    have hmem (e i) : e ∈ ends i ↔ c e = i := by
      rw [← Cycle.mem_coe_iff, ← hc, hc', eq_comm]
    refine ⟨fun e => (c e, θ e), h0, fun i => ⟨ends i, hc i, hl i, fun e => hmem e i⟩, ?_⟩
    have hsign (a ε) (h : ((c (a, false), Circle.exp (θ (a, false))),
        (c (a, true), Circle.exp (θ (a, true))), ε) ∈ S.arrows) : D.sign a = ε := by
      have h1 := (ha a _ _ ((hmem _ _).2 rfl) ((hmem _ _).2 rfl)).2
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact h1.2 h
      · exact (Int.units_eq_one_or _).resolve_left fun h2 =>
          absurd (eq_of_tail h (h1.1 h2)).2 (by decide)
    refine Subset.antisymm ?_ ?_
    · rintro ⟨⟨i, z⟩, ⟨j, w⟩, ε⟩ h
      obtain ⟨s, hs0, rfl⟩ := exists_exp_eq 0 z
      obtain ⟨t, ht0, rfl⟩ := exists_exp_eq 0 w
      rw [zero_add] at hs0 ht0
      obtain ⟨a, h1, h2, rfl, rfl⟩ := hs i s j t hs0.1 hs0.2 ht0.1 ht0.2 ⟨ε, h⟩
      obtain rfl := (hmem _ _).1 h1
      obtain rfl := (hmem _ _).1 h2
      obtain rfl := hsign a ε h
      exact ⟨a, rfl⟩
    · rintro _ ⟨a, rfl⟩
      obtain ⟨ε, h⟩ := (ha a _ _ ((hmem _ _).2 rfl) ((hmem _ _).2 rfl)).1
      obtain rfl := hsign a ε h
      exact h
  · rintro ⟨θ, h0, hl, hS⟩
    choose ends hc hl hmem using hl
    refine ⟨ends, fun e => (θ e).2, hc, hl, h0, fun a i j hi hj => ?_,
      fun i s j t hs hs' ht ht' h => ?_⟩
    · obtain rfl := (hmem _ _).1 hi
      obtain rfl := (hmem _ _).1 hj
      have h1 : (place (θ (a, false)), place (θ (a, true)), D.sign a) ∈ S.arrows := hS ▸ ⟨a, rfl⟩
      exact ⟨⟨_, h1⟩, fun h2 => h2 ▸ h1, fun h2 => (eq_of_tail h1 h2).2⟩
    · obtain ⟨ε, h⟩ := h
      rw [hS] at h
      obtain ⟨a, ha⟩ := h
      simp only [Prod.mk.injEq, place] at ha
      have key {e i s} (h1 : (θ e).1 = i) (h2 : Circle.exp (θ e).2 = Circle.exp s) (h3 : 0 ≤ s)
          (h4 : s < 2 * Real.pi) : e ∈ ends i ∧ (θ e).2 = s :=
        ⟨(hmem _ _).2 h1, eq_of_exp_eq_of_mem_Ico (a := 0) (by simpa using h0 e)
          (by simpa using And.intro h3 h4) h2⟩
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := ha
      exact ⟨a, (key h1 h2 hs hs').1, (key h3 h4 ht ht').1, (key h1 h2 hs hs').2,
        (key h3 h4 ht ht').2⟩

/-- **Every picture has a record.** -/
theorem exists_hasGaussDiagram (S : GaussPicture (Fin n × Circle)) :
    ∃ D : GaussDiagramB n, S.HasGaussDiagram D := by
  obtain ⟨m, a, ha, hr⟩ := S.finite.fin_param
  have haS (j) : a j ∈ S.arrows := hr ▸ ⟨j, rfl⟩
  choose θ hθ hexp using fun p : Fin n × Circle => exists_exp_eq 0 p.2
  simp only [zero_add] at hθ
  let x (j : Fin m) (b : Bool) : Fin n × Circle := bif b then (a j).2.1 else (a j).1
  let e (j : Fin m) (b : Bool) : Fin n × ℝ := ((x j b).1, θ (x j b))
  have he (j b) : place (e j b) = x j b := Prod.ext rfl (hexp _)
  have hx (j b) : x j b = (a j).1 ∨ x j b = (a j).2.1 := by cases b <;> simp [x]
  have hinj (j b j' b') (h : x j b = x j' b') : j = j' ∧ b = b' := by
    obtain rfl := ha (S.eq_of_mem _ (haS j) _ (haS j') _ (hx j b) (h ▸ hx j' b'))
    refine ⟨rfl, ?_⟩
    have h1 := S.ne _ (haS j)
    cases b <;> cases b' <;> simp_all [x, eq_comm]
  choose l hl hlt _ using exists_sorted e fun j b j' b' h =>
    hinj _ _ _ _ (by rw [← he, ← he, h])
  refine ⟨{ arrows := m
            circle := fun i => l i
            nodup := fun i => Cycle.nodup_coe_iff.2 ((List.pairwise_map.1 (hlt i)).imp
              fun h h' => h.ne (by rw [h']))
            mem_iff := fun y => ⟨(e y.1 y.2).1, fun i => by rw [Cycle.mem_coe_iff, hl, eq_comm]⟩
            sign := fun j => (a j).2.2 }, hasGaussDiagram_iff.2 ⟨fun y => e y.1 y.2,
    fun y => hθ _, fun i => ⟨l i, rfl, List.pairwise_map.1 (hlt i), fun y => hl i y⟩, ?_⟩⟩
  rw [← hr]
  congr 1
  funext j
  rw [he, he]
  rfl

end GaussPicture

/-- **Every record comes from a picture.** -/
theorem GaussDiagramB.exists_picture {n : ℕ} (D : GaussDiagramB n) :
    ∃ S : GaussPicture (Fin n × Circle), S.HasGaussDiagram D := by
  choose c hc using D.mem_iff
  have h (i) : ∃ l : List (Fin D.arrows × Bool), D.circle i = l :=
    Quotient.inductionOn' (D.circle i) fun l => ⟨l, rfl⟩
  choose l hl using h
  have hmem (e i) : e ∈ l i ↔ c e = i := by rw [← Cycle.mem_coe_iff, ← hl, hc, eq_comm]
  have hnd (i) : (l i).Nodup := Cycle.nodup_coe_iff.1 (hl i ▸ D.nodup i)
  -- the ends on one circle at the angles `0`, `1 / 2`, `2 / 3`, …
  let g (k : ℕ) : ℝ := 1 - 1 / (k + 1)
  have hg : StrictMono g := fun j k h => by
    have : (j : ℝ) < k := by exact_mod_cast h
    simp only [g]
    gcongr
  have hg0 (k) : g k ∈ Ico 0 (2 * Real.pi) := by
    have h1 : (0 : ℝ) < 1 / (k + 1) := by positivity
    have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    constructor <;> simp only [g] <;> linarith [Real.pi_gt_three]
  let θ (e : Fin D.arrows × Bool) : Fin n × ℝ := (c e, g ((l (c e)).idxOf e))
  have hθ : Function.Injective fun e => place (θ e) := fun e e' h => by
    have h1 : c e = c e' := congrArg Prod.fst h
    have h2 := eq_of_exp_eq_of_mem_Ico (a := 0) (by simpa using hg0 _) (by simpa using hg0 _)
      (congrArg Prod.snd h)
    have h3 := hg.injective h2
    rw [← h1] at h3
    exact (List.idxOf_inj ((hmem _ _).2 rfl)).1 h3
  refine ⟨⟨range fun a => (place (θ (a, false)), place (θ (a, true)), D.sign a), finite_range _,
    ?_, ?_⟩, GaussPicture.hasGaussDiagram_iff.2 ⟨θ, fun e => hg0 _, fun i => ⟨l i, hl i, ?_,
      fun e => hmem e i⟩, rfl⟩⟩
  · rintro _ ⟨a, rfl⟩ h
    exact absurd (hθ h) (by simp)
  · have key {a p} (h : p = place (θ (a, false)) ∨ p = place (θ (a, true))) :
        ∃ b, p = place (θ (a, b)) := h.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ p h h'
    obtain ⟨b, rfl⟩ := key h
    obtain ⟨b', h2⟩ := key h'
    rw [(Prod.mk.inj (hθ h2)).1]
  · refine List.pairwise_iff_getElem.2 fun j k hj hk hjk => hg ?_
    have h1 (j) (hj : j < (l i).length) : (l (c (l i)[j])).idxOf (l i)[j] = j := by
      rw [(hmem _ i).1 (List.getElem_mem hj), (hnd i).idxOf_getElem]
    rwa [h1, h1]

namespace GaussPicture

variable {n : ℕ} {S T : GaussPicture (Fin n × Circle)} {D E : GaussDiagramB n}

/-- The map `f` carries the arrows of `S` to those of `T`: tails to tails, heads to heads, and the
signs are kept. -/
def IsCarriedTo {X Y : Type*} (f : X → Y) (S : GaussPicture X) (T : GaussPicture Y) : Prop :=
  T.arrows = (fun a => (f a.1, f a.2.1, a.2.2)) '' S.arrows

/-- An increasing function that covers a homeomorphism of the circle increases by one turn in each
turn. -/
theorem lift_add_two_pi {φ : Circle ≃ₜ Circle} {F : ℝ → ℝ} (hF : Continuous F) (hm : StrictMono F)
    (h : ∀ t, φ (Circle.exp t) = Circle.exp (F t)) (t : ℝ) :
    F (t + 2 * Real.pi) = F t + 2 * Real.pi := by
  have h1 := Circle.lift_add_two_pi (f := (φ : C(Circle, Circle))) hF (fun t => (h t).symm) t
  rcases Circle.degree_homeomorph φ with h2 | h2 <;> rw [h2] at h1
  · simpa using h1
  · have h3 := hm (show t < t + 2 * Real.pi by linarith [Real.pi_pos])
    push_cast at h1
    linarith [Real.pi_pos]

/-- Angles that increase along a list within `[0, 2π)` lie within one turn. -/
theorem isTurn {α : Type*} {θ : α → Fin n × ℝ} {l : List α}
    (h : l.Pairwise fun e e' => (θ e).2 < (θ e').2) (h0 : ∀ e, (θ e).2 ∈ Ico 0 (2 * Real.pi)) :
    IsTurn (l.map fun e => (θ e).2) := by
  refine ⟨List.pairwise_map.2 h, ?_⟩
  simp only [List.mem_map]
  rintro _ ⟨e, -, rfl⟩ _ ⟨e', -, rfl⟩
  linarith [(h0 e).2, (h0 e').1]

/-- Pictures with the same record, up to the numbering, are carried to each other. -/
theorem exists_homeomorph (hS : S.HasGaussDiagram D) (hT : T.HasGaussDiagram E) (h : D.Iso E) :
    ∃ (ρ : Equiv.Perm (Fin n)) (φ : Fin n → Circle ≃ₜ Circle), (∀ i, IsIncreasing (φ i)) ∧
      IsCarriedTo (fun p => (ρ p.1, φ p.1 p.2)) S T := by
  obtain ⟨ρ, σ, hc, hs⟩ := h
  obtain ⟨θ, h0, hl, hS⟩ := hasGaussDiagram_iff.1 hS
  obtain ⟨θ', h0', hl', hT⟩ := hasGaussDiagram_iff.1 hT
  choose l hlc hlt hmem using hl
  choose l' hlc' hlt' hmem' using hl'
  have hφ (i) : ∃ φ : Circle ≃ₜ Circle, IsIncreasing φ ∧
      ∀ e ∈ l i, φ (Circle.exp (θ e).2) = Circle.exp (θ' (σ e.1, e.2)).2 := by
    have h1 : (l i).map (Prod.map σ id) ~r l' (ρ i) := by
      rw [← Cycle.coe_eq_coe, ← hlc', ← hc, hlc]
      rfl
    obtain ⟨r, hr⟩ := h1
    have ht : IsTurn (((l i).map fun e => ((θ e).2, e)).map Prod.fst) := by
      rw [List.map_map]
      exact isTurn (hlt i) h0
    obtain ⟨A, hA, hAe⟩ := ht.exists_rotate r
    obtain ⟨φ, hφ, hφe⟩ := hA.exists_diffeomorph (isTurn (hlt' (ρ i)) h0') (by
      simpa [← hr] using congrArg List.length hAe)
    refine ⟨φ.toHomeomorph, isIncreasing_of_preserves hφ, List.map_inj_left.1
      (List.rotate_injective r ?_)⟩
    have h2 := congrArg (List.map fun x => φ x.1) hAe
    simp only [← hr, List.map_map, List.map_rotate] at h2 hφe ⊢
    exact h2.symm.trans hφe
  choose φ hφ hφe using hφ
  refine ⟨ρ, φ, hφ, ?_⟩
  have key (e : Fin D.arrows × Bool) : place (θ' (σ e.1, e.2)) =
      (ρ (place (θ e)).1, φ (place (θ e)).1 (place (θ e)).2) := by
    have h1 : e ∈ l (θ e).1 := (hmem _ _).2 rfl
    refine Prod.ext ?_ (hφe _ e h1).symm
    refine (hmem' (ρ (θ e).1) _).1 ?_
    rw [← Cycle.mem_coe_iff, ← hlc', ← hc, hlc]
    exact List.mem_map_of_mem (f := Prod.map σ id) h1
  rw [IsCarriedTo, hT, hS, ← range_comp, ← σ.surjective.range_comp]
  congr 1
  funext a
  simp only [Function.comp_apply, key (a, false), key (a, true), hs]

/-- The places of the ends of the arrows are distinct. -/
theorem injective_place {θ : Fin D.arrows × Bool → Fin n × ℝ}
    (h0 : ∀ e, (θ e).2 ∈ Ico 0 (2 * Real.pi)) {l : Fin n → List (Fin D.arrows × Bool)}
    (hl : ∀ i, (l i).Pairwise fun e e' => (θ e).2 < (θ e').2)
    (hmem : ∀ i e, e ∈ l i ↔ (θ e).1 = i) :
    Function.Injective fun e => place (θ e) := fun e e' h =>
  List.inj_on_of_nodup_map ((List.pairwise_map.2 (hl (θ e).1)).imp fun h => h.ne)
    ((hmem _ _).2 rfl) ((hmem _ _).2 (congrArg Prod.fst h).symm) (eq_of_exp_eq_of_mem_Ico (a := 0)
      (by simpa using h0 e) (by simpa using h0 e') (congrArg Prod.snd h))

/-- Pictures that are carried to each other have the same record, up to the numbering. -/
theorem iso_of_homeomorph (hS : S.HasGaussDiagram D) (hT : T.HasGaussDiagram E)
    {ρ : Equiv.Perm (Fin n)} {φ : Fin n → Circle ≃ₜ Circle} (hφ : ∀ i, IsIncreasing (φ i))
    (h : IsCarriedTo (fun p => (ρ p.1, φ p.1 p.2)) S T) : D.Iso E := by
  obtain ⟨θ, h0, hl, hS⟩ := hasGaussDiagram_iff.1 hS
  obtain ⟨θ', h0', hl', hT⟩ := hasGaussDiagram_iff.1 hT
  choose l hlc hlt hmem using hl
  choose l' hlc' hlt' hmem' using hl'
  choose F hF hm hFe using hφ
  have hinj := injective_place h0 hlt hmem
  have hinj' := injective_place h0' hlt' hmem'
  rw [IsCarriedTo, hS, hT, ← range_comp] at h
  have hσ (a) : ∃ a', (∀ b, place (θ' (a', b)) =
      (ρ (θ (a, b)).1, Circle.exp (F (θ (a, b)).1 (θ (a, b)).2))) ∧ D.sign a = E.sign a' := by
    obtain ⟨a', ha'⟩ := h.ge ⟨a, rfl⟩
    simp only [Function.comp_apply, Prod.mk.injEq] at ha'
    refine ⟨a', fun b => ?_, ha'.2.2.symm⟩
    cases b
    · exact ha'.1.trans (congrArg (Prod.mk _) (hFe _ _))
    · exact ha'.2.1.trans (congrArg (Prod.mk _) (hFe _ _))
  choose σ hσ hs using hσ
  have hσi : σ.Injective := fun a a' haa => by
    have h1 := hσ a false
    rw [haa, hσ a' false] at h1
    have h2 := ρ.injective (congrArg Prod.fst h1)
    have h3 := congrArg Prod.snd h1
    simp only at h2 h3
    rw [← hFe, ← hFe, h2] at h3
    exact (Prod.mk.inj (hinj (Prod.ext h2.symm ((φ _).injective h3.symm)))).1
  have hσs : σ.Surjective := fun a' => by
    obtain ⟨a, ha⟩ := h.le ⟨a', rfl⟩
    simp only [Function.comp_apply, Prod.mk.injEq] at ha
    refine ⟨a, (Prod.mk.inj (hinj' ((hσ a false).trans (Eq.trans ?_ ha.1)))).1⟩
    exact congrArg (Prod.mk _) (hFe _ _).symm
  refine ⟨ρ, Equiv.ofBijective σ ⟨hσi, hσs⟩, fun i => ?_, hs⟩
  rw [hlc, hlc']
  refine Cycle.coe_eq_coe.2 (GaussDiagramB.isRotated_map_of_pairwise_lt (T := 2 * Real.pi)
    (U := fun e => F i (θ e).2) (θ' := fun e => (θ' e).2) ((hlt i).imp fun h => hm i h)
    (fun x _ y _ => ?_) (hlt' _) (fun y _ => h0' y) _ (fun e he => ?_) fun e he => ?_)
  · rw [← lift_add_two_pi (hF i) (hm i) (hFe i)]
    exact hm i (by linarith [(h0 y).2, (h0 x).1])
  · obtain rfl := (hmem _ _).1 he
    exact ⟨(hmem' _ _).2 (congrArg Prod.fst (hσ e.1 e.2)),
      Circle.exp_eq_exp.1 (congrArg Prod.snd (hσ e.1 e.2)).symm⟩
  · obtain ⟨a, ha⟩ := hσs e.1
    refine ⟨(a, e.2), (hmem _ _).2 (ρ.injective ?_), Prod.ext ha rfl⟩
    rw [← (hmem' _ _).1 he]
    exact (congrArg Prod.fst (hσ a e.2)).symm.trans (by rw [ha]; rfl)

/-- **Gauss diagrams are pictures up to orientation-preserving homeomorphism.**  Two pictures on
round circles have the same record, up to the numbering of the circles and arrows, exactly when an
orientation-preserving homeomorphism between the unions of the circles carries one to the other. -/
theorem iso_iff_homeomorph (hS : S.HasGaussDiagram D) (hT : T.HasGaussDiagram E) :
    D.Iso E ↔ ∃ (ρ : Equiv.Perm (Fin n)) (φ : Fin n → Circle ≃ₜ Circle),
      (∀ i, IsIncreasing (φ i)) ∧ IsCarriedTo (fun p => (ρ p.1, φ p.1 p.2)) S T :=
  ⟨exists_homeomorph hS hT, fun ⟨_, _, hφ, h⟩ => iso_of_homeomorph hS hT hφ h⟩

end GaussPicture
