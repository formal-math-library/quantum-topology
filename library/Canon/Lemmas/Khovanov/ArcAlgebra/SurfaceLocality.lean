/-
The coefficient of a surface that is a cylinder away from finitely many end points depends only on
the end points.
-/
import Canon.Khovanov.ArcAlgebra.Surface
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation

/-!
# Locality of contraction surfaces

A contraction surface between two closures of one resolution is a cylinder away from the end
points: a circle of the first closure through no end point is a circle of the second, and forms a
component of its own.  So the coefficient of the surface is one factor that only depends on how
the circles of the two closures join the end points and on the labels there, times the condition
that the circles through no end point keep their labels.

## Main definitions and results

* `KhovanovArc.IsSurface`: the circles of two closures and the components between them.
* `KhovanovArc.IsSurface.eq_of_surfaceCoeff_ne_zero`: circles through no end point keep their
  labels.
* `KhovanovArc.IsSurface.inner_eq_of_points`: the condition on circles through no end point,
  carried along maps of points.
* `KhovanovArc.IsSurface.surfaceCoeff_transfer`: two surfaces that agree on the end points have
  the same coefficients.
-/

namespace KhovanovArc

/-- Two maps with the same fibres have images of the same size. -/
theorem card_image_eq_of_iff {α β γ : Type*} [DecidableEq β] [DecidableEq γ] {s : Finset α}
    {u : α → β} {v : α → γ} (h : ∀ a ∈ s, ∀ a' ∈ s, (u a = u a' ↔ v a = v a')) :
    (s.image u).card = (s.image v).card := by
  classical
  refine Finset.card_bij (fun b hb => v (Finset.mem_image.1 hb).choose) ?_ ?_ ?_
  · intro b hb
    exact Finset.mem_image_of_mem _ (Finset.mem_image.1 hb).choose_spec.1
  · intro b hb b' hb' hbb'
    have h1 := (Finset.mem_image.1 hb).choose_spec
    have h2 := (Finset.mem_image.1 hb').choose_spec
    exact h1.2.symm.trans (((h _ h1.1 _ h2.1).2 hbb').trans h2.2)
  · intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
    refine ⟨u a, Finset.mem_image_of_mem _ ha, ?_⟩
    have h1 := (Finset.mem_image.1 (Finset.mem_image_of_mem u ha)).choose_spec
    exact (h _ h1.1 _ ha).1 h1.2

/-- Two products over images of maps with the same fibres agree if their factors agree. -/
theorem prod_image_eq_of_iff {α β γ M : Type*} [DecidableEq β] [DecidableEq γ] [CommMonoid M]
    {s : Finset α} {u : α → β} {v : α → γ} (h : ∀ a ∈ s, ∀ a' ∈ s, (u a = u a' ↔ v a = v a'))
    (F : β → M) (G : γ → M) (hFG : ∀ a ∈ s, F (u a) = G (v a)) :
    ∏ b ∈ s.image u, F b = ∏ c ∈ s.image v, G c := by
  classical
  refine Finset.prod_bij (fun b hb => v (Finset.mem_image.1 hb).choose) ?_ ?_ ?_ ?_
  · intro b hb
    exact Finset.mem_image_of_mem _ (Finset.mem_image.1 hb).choose_spec.1
  · intro b hb b' hb' hbb'
    have h1 := (Finset.mem_image.1 hb).choose_spec
    have h2 := (Finset.mem_image.1 hb').choose_spec
    exact h1.2.symm.trans (((h _ h1.1 _ h2.1).2 hbb').trans h2.2)
  · intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
    refine ⟨u a, Finset.mem_image_of_mem _ ha, ?_⟩
    have h1 := (Finset.mem_image.1 (Finset.mem_image_of_mem u ha)).choose_spec
    exact (h _ h1.1 _ ha).1 h1.2
  · intro b hb
    have h1 := (Finset.mem_image.1 hb).choose_spec
    exact (congrArg F h1.2.symm).trans (hFG _ h1.1)

/-- A number of Boolean conditions on a sum of types splits into the two summands. -/
theorem card_filter_sum {α β : Type*} [Fintype α] [Fintype β] (p : α ⊕ β → Prop)
    [DecidablePred p] : (Finset.univ.filter p).card =
      (Finset.univ.filter fun a => p (Sum.inl a)).card +
        (Finset.univ.filter fun b => p (Sum.inr b)).card := by
  simp only [Finset.card_filter, Fintype.sum_sum_type]

/-- If `a` is the one element over `k`, one element is over `k`, and it has the label `v` exactly
when `a` has. -/
theorem card_filter_unique {γ K : Type*} [Fintype γ] [DecidableEq K] {f : γ → K} {k : K} {a : γ}
    (hf : ∀ c, f c = k ↔ c = a) (b : γ → Bool) (v : Bool) :
    (Finset.univ.filter fun c => f c = k).card = 1 ∧
      (Finset.univ.filter fun c => f c = k ∧ b c = v).card = if b a = v then 1 else 0 := by
  refine ⟨Finset.card_eq_one.2 ⟨a, Finset.ext fun c => by simp [hf c]⟩, ?_⟩
  by_cases h : b a = v
  · rw [if_pos h, Finset.card_eq_one]
    refine ⟨a, Finset.ext fun c => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hf]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', h' ▸ h⟩⟩
  · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro c - ⟨hc, h'⟩
    exact h ((hf c).1 hc ▸ h')

/-- The order of two families of incoming circles does not matter. -/
theorem surfaceCoeff_swap {A B C' K : Type*} [Fintype A] [Fintype B] [Fintype C'] [Fintype K]
    [DecidableEq K] (a : A → K) (b : B → K) (ο : C' → K) (s : K → ℕ) (ℓa : A → Bool)
    (ℓb : B → Bool) (ℓ' : C' → Bool) :
    surfaceCoeff (Sum.elim a b) ο (genusOfSaddles (Sum.elim a b) ο s) (Sum.elim ℓa ℓb) ℓ' =
      surfaceCoeff (Sum.elim b a) ο (genusOfSaddles (Sum.elim b a) ο s) (Sum.elim ℓb ℓa) ℓ' := by
  unfold surfaceCoeff genusOfSaddles
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [card_filter_sum, card_filter_sum, card_filter_sum, card_filter_sum]
  exact congrArg₂ pieceValue
    (congrArg (fun t => (2 + s k - (t + _)) / 2) (Nat.add_comm _ _))
    (congrArg (· + _) (Nat.add_comm _ _))

variable {P E C C' K : Type*}

/-- The circle maps `qf`, `qg` of two closures of one resolution on its points, the components
`π` between the closures, and the end points `pt`: the components are generated by the circles of
both closures, and a point either lies on the circles of one end point in both closures, or on
none in either, its two circles then having the same points. -/
structure IsSurface (qf : P → C) (qg : P → C') (π : P → K) (pt : E → P) : Prop where
  surj_fst : Function.Surjective qf
  surj_snd : Function.Surjective qg
  surj_piece : Function.Surjective π
  piece : ∀ x y, π x = π y ↔
    Relation.EqvGen (fun u v => qf u = qf v ∨ qg u = qg v) x y
  dichotomy : ∀ x, (∃ e, qf x = qf (pt e) ∧ qg x = qg (pt e)) ∨
    ∀ e, qf x ≠ qf (pt e) ∧ qg x ≠ qg (pt e)
  inner : ∀ x y, (∀ e, qf x ≠ qf (pt e)) → (qf x = qf y ↔ qg x = qg y)

namespace IsSurface

variable {qf : P → C} {qg : P → C'} {π : P → K} {pt : E → P}

/-- The component of a point through no end point consists of the points of its circle. -/
theorem piece_inner (hS : IsSurface qf qg π pt) {x y : P} (hx : ∀ e, qf x ≠ qf (pt e)) :
    π x = π y ↔ qf x = qf y := by
  refine ⟨fun h => ?_, fun h => (hS.piece x y).2 (.rel _ _ (Or.inl h))⟩
  have key : ∀ u v, Relation.EqvGen (fun u v => qf u = qf v ∨ qg u = qg v) u v →
      (qf x = qf u ↔ qf x = qf v) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      rcases huv with huv | huv
      · rw [huv]
      · rw [hS.inner x u hx, hS.inner x v hx, huv]
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (key x y ((hS.piece x y).1 h)).1 rfl

/-- A point whose component has an end point lies on the circles of an end point. -/
theorem exists_end (hS : IsSurface qf qg π pt) {x : P} {e : E} (h : π x = π (pt e)) :
    ∃ e', qf x = qf (pt e') ∧ qg x = qg (pt e') := by
  rcases hS.dichotomy x with h' | h'
  · exact h'
  · exact absurd ((hS.piece_inner fun e => (h' e).1).1 h) (h' e).1

/-- Two end points in one component of a surface are in one component of any other surface whose
two closures join the same end points. -/
theorem piece_end_mono {P₁ C₁ C₁' K₁ : Type*} {qf₁ : P₁ → C₁} {qg₁ : P₁ → C₁'} {π₁ : P₁ → K₁}
    {pt₁ : E → P₁} (hS : IsSurface qf qg π pt) (hS₁ : IsSurface qf₁ qg₁ π₁ pt₁)
    (hf : ∀ e e', qf (pt e) = qf (pt e') → qf₁ (pt₁ e) = qf₁ (pt₁ e'))
    (hg : ∀ e e', qg (pt e) = qg (pt e') → qg₁ (pt₁ e) = qg₁ (pt₁ e'))
    {e e' : E} (h : π (pt e) = π (pt e')) : π₁ (pt₁ e) = π₁ (pt₁ e') := by
  classical
  -- the component of the other surface reached from a point through its end point
  let Ψ : P → Option K₁ := fun x =>
    if h : ∃ e, qf x = qf (pt e) ∧ qg x = qg (pt e) then some (π₁ (pt₁ h.choose)) else none
  have hΨ : ∀ e, Ψ (pt e) = some (π₁ (pt₁ e)) := by
    intro e
    have he : ∃ e', qf (pt e) = qf (pt e') ∧ qg (pt e) = qg (pt e') := ⟨e, rfl, rfl⟩
    show dite _ _ _ = _
    rw [dif_pos he]
    exact congrArg some ((hS₁.piece _ _).2 (.rel _ _ (Or.inl (hf _ _ he.choose_spec.1.symm))))
  have key : ∀ u v, Relation.EqvGen (fun u v => qf u = qf v ∨ qg u = qg v) u v → Ψ u = Ψ v := by
    intro u v huv
    induction huv with
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    | rel u v huv =>
      by_cases hu : ∃ e, qf u = qf (pt e) ∧ qg u = qg (pt e)
      · obtain ⟨eu, hu1, hu2⟩ := hu
        have hv : ∃ e, qf v = qf (pt e) ∧ qg v = qg (pt e) :=
          hS.exists_end (((hS.piece v u).2 (.symm _ _ (.rel _ _ huv))).trans
            ((hS.piece u (pt eu)).2 (.rel _ _ (Or.inl hu1))))
        show dite _ _ _ = dite _ _ _
        rw [dif_pos ⟨eu, hu1, hu2⟩, dif_pos hv]
        have h1 := (⟨eu, hu1, hu2⟩ : ∃ e, qf u = qf (pt e) ∧ qg u = qg (pt e)).choose_spec
        have h2 := hv.choose_spec
        refine congrArg some ((hS₁.piece _ _).2 (.rel _ _ ?_))
        rcases huv with huv | huv
        · exact Or.inl (hf _ _ (h1.1.symm.trans (huv.trans h2.1)))
        · exact Or.inr (hg _ _ (h1.2.symm.trans (huv.trans h2.2)))
      · have hv : ¬∃ e, qf v = qf (pt e) ∧ qg v = qg (pt e) := fun ⟨ev, h1, h2⟩ =>
          hu (hS.exists_end (((hS.piece u v).2 (.rel _ _ huv)).trans
            ((hS.piece v (pt ev)).2 (.rel _ _ (Or.inl h1)))))
        show dite _ _ _ = dite _ _ _
        rw [dif_neg hu, dif_neg hv]
  exact Option.some_injective _ ((hΨ e).symm.trans ((key _ _ ((hS.piece _ _).1 h)).trans (hΨ e')))

/-- If the points outside spectator sets of two surfaces correspond along maps from common
points, with the end points among them, and the labels of corresponding points agree, then circles
through no end point keep their labels in the second surface when they do in the first and on the
spectators of the second. -/
theorem inner_eq_of_points {P₁ C₁ C₁' K₁ Y : Type*} {qf₁ : P₁ → C₁} {qg₁ : P₁ → C₁'}
    {π₁ : P₁ → K₁} {pt₁ : E → P₁} (hS₁ : IsSurface qf₁ qg₁ π₁ pt₁)
    {φ : Y → P} {φ₁ : Y → P₁} {O₁ : Set P₁} {ℓ : C → Bool} {ℓ' : C' → Bool} {m : C₁ → Bool}
    {m' : C₁' → Bool} (hO₁ : ∀ w ∈ O₁, m (qf₁ w) = m' (qg₁ w))
    (hcover : ∀ x, x ∉ O₁ → ∃ y, qf₁ x = qf₁ (φ₁ y))
    (hend : ∀ e, ∃ y, qf (pt e) = qf (φ y) ∧ qf₁ (pt₁ e) = qf₁ (φ₁ y))
    (hiff : ∀ y y', qf (φ y) = qf (φ y') ↔ qf₁ (φ₁ y) = qf₁ (φ₁ y'))
    (hm : ∀ y, m (qf₁ (φ₁ y)) = ℓ (qf (φ y))) (hm' : ∀ y, m' (qg₁ (φ₁ y)) = ℓ' (qg (φ y)))
    (h : ∀ x, (∀ e, qf x ≠ qf (pt e)) → ℓ (qf x) = ℓ' (qg x)) :
    ∀ x, (∀ e, qf₁ x ≠ qf₁ (pt₁ e)) → m (qf₁ x) = m' (qg₁ x) := by
  intro x hx
  by_cases hxO : x ∈ O₁
  · exact hO₁ x hxO
  obtain ⟨y, hy⟩ := hcover x hxO
  rw [hy, (hS₁.inner x (φ₁ y) hx).1 hy, hm, hm']
  refine h _ fun e he => hx e ?_
  obtain ⟨ye, h1, h2⟩ := hend e
  rw [hy, (hiff y ye).1 (he.trans h1), h2]

section Coefficient

variable {C₀ : Type*} [Fintype C₀] [Fintype C] [Fintype C'] [Fintype K] [DecidableEq K]
  [Fintype E] {ι : C → K} {ο : C' → K} {ρ : C₀ → E} {ℓ₀ : C₀ → Bool} {ℓ : C → Bool}
  {ℓ' : C' → Bool} {s : K → ℕ} {S : Finset E}

omit [Fintype K] [Fintype E] in
/-- The factor of a component through no end point: one if the circle keeps its label. -/
theorem value_inner (hS : IsSurface qf qg π pt) (hι : ∀ x, ι (qf x) = π x)
    (hο : ∀ x, ο (qg x) = π x) (hs : ∀ k, s k = (S.filter fun e => π (pt e) = k).card / 2)
    {x : P} (hx : ∀ e, qf x ≠ qf (pt e)) :
    pieceValue (genusOfSaddles (Sum.elim (fun c => π (pt (ρ c))) ι) ο s (π x))
      ((Finset.univ.filter fun c => Sum.elim (fun c => π (pt (ρ c))) ι c = π x ∧
          Sum.elim ℓ₀ ℓ c = true).card +
        (Finset.univ.filter fun c => ο c = π x ∧ ℓ' c = false).card) =
      if ℓ (qf x) = ℓ' (qg x) then 1 else 0 := by
  classical
  have h0 : ∀ c, π (pt (ρ c)) ≠ π x := fun c h => hx _ ((hS.piece_inner hx).1 h.symm)
  have hC : ∀ c, ι c = π x ↔ c = qf x := by
    intro c
    obtain ⟨y, rfl⟩ := hS.surj_fst c
    rw [hι, eq_comm, hS.piece_inner hx, eq_comm]
  have hC' : ∀ c, ο c = π x ↔ c = qg x := by
    intro c
    obtain ⟨y, rfl⟩ := hS.surj_snd c
    rw [hο, eq_comm, hS.piece_inner hx, hS.inner x y hx, eq_comm]
  have hs0 : s (π x) = 0 := by
    rw [hs, Finset.filter_false_of_mem fun e _ (h : π (pt e) = π x) =>
      hx e ((hS.piece_inner hx).1 h.symm), Finset.card_empty]
  obtain ⟨hf1, hf2⟩ := card_filter_unique
    (f := fun c => Sum.elim (fun c => π (pt (ρ c))) ι (Sum.inr c)) hC ℓ true
  obtain ⟨hg1, hg2⟩ := card_filter_unique hC' ℓ' false
  unfold genusOfSaddles
  rw [card_filter_sum, card_filter_sum, hf1,
    show (Finset.univ.filter fun c => Sum.elim (fun c => π (pt (ρ c))) ι (Sum.inr c) = π x ∧
      Sum.elim ℓ₀ ℓ (Sum.inr c) = true).card = _ from hf2]
  simp only [Sum.elim_inl, h0, false_and, Finset.filter_false, Finset.card_empty, hg1, hg2, hs0,
    zero_add]
  cases ℓ (qf x) <;> cases ℓ' (qg x) <;> rfl

omit [Fintype E] in
/-- **Circles through no end point keep their labels** where a surface has a non-zero
coefficient. -/
theorem eq_of_surfaceCoeff_ne_zero (hS : IsSurface qf qg π pt) (hι : ∀ x, ι (qf x) = π x)
    (hο : ∀ x, ο (qg x) = π x) (hs : ∀ k, s k = (S.filter fun e => π (pt e) = k).card / 2)
    (hne : surfaceCoeff (Sum.elim (fun c => π (pt (ρ c))) ι) ο
      (genusOfSaddles (Sum.elim (fun c => π (pt (ρ c))) ι) ο s) (Sum.elim ℓ₀ ℓ) ℓ' ≠ 0)
    {x : P} (hx : ∀ e, qf x ≠ qf (pt e)) : ℓ (qf x) = ℓ' (qg x) := by
  have h := Finset.prod_ne_zero_iff.1 hne (π x) (Finset.mem_univ _)
  rw [hS.value_inner hι hο hs hx] at h
  by_contra hc
  rw [if_neg hc] at h
  exact h rfl

/-- The coefficient of a surface: the factors of the components with end points, if the circles
through no end point keep their labels. -/
theorem surfaceCoeff_eq_prod (hS : IsSurface qf qg π pt) (hι : ∀ x, ι (qf x) = π x)
    (hο : ∀ x, ο (qg x) = π x) (hs : ∀ k, s k = (S.filter fun e => π (pt e) = k).card / 2)
    (hin : ∀ x, (∀ e, qf x ≠ qf (pt e)) → ℓ (qf x) = ℓ' (qg x)) :
    surfaceCoeff (Sum.elim (fun c => π (pt (ρ c))) ι) ο
      (genusOfSaddles (Sum.elim (fun c => π (pt (ρ c))) ι) ο s) (Sum.elim ℓ₀ ℓ) ℓ' =
      ∏ k ∈ Finset.univ.image fun e => π (pt e),
        pieceValue (genusOfSaddles (Sum.elim (fun c => π (pt (ρ c))) ι) ο s k)
          ((Finset.univ.filter fun c => Sum.elim (fun c => π (pt (ρ c))) ι c = k ∧
              Sum.elim ℓ₀ ℓ c = true).card +
            (Finset.univ.filter fun c => ο c = k ∧ ℓ' c = false).card) := by
  unfold surfaceCoeff
  refine (Finset.prod_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
  obtain ⟨x, rfl⟩ := hS.surj_piece k
  have hx : ∀ e, qf x ≠ qf (pt e) := fun e h => hk (Finset.mem_image.2
    ⟨e, Finset.mem_univ _, ((hS.piece _ _).2 (.rel _ _ (Or.inl h))).symm⟩)
  rw [hS.value_inner hι hο hs hx, if_pos (hin x hx)]

omit [Fintype C'] [Fintype K] in
/-- The circles of the first closure in a component with end points, counted on the end
points. -/
theorem filter_fst_eq_image [DecidableEq C] (hS : IsSurface qf qg π pt) (hι : ∀ x, ι (qf x) = π x)
    (p : C → Prop) [DecidablePred p] (e : E) :
    (Finset.univ.filter fun c => ι c = π (pt e) ∧ p c) =
      (Finset.univ.filter fun e' => π (pt e') = π (pt e) ∧ p (qf (pt e'))).image
        fun e' => qf (pt e') := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨hc, hp⟩
    obtain ⟨x, rfl⟩ := hS.surj_fst c
    rw [hι] at hc
    obtain ⟨e', h1, -⟩ := hS.exists_end hc
    exact ⟨e', ⟨by rw [← hc, ← hι, ← hι, h1], h1 ▸ hp⟩, h1.symm⟩
  · rintro ⟨e', ⟨h, hp⟩, rfl⟩
    exact ⟨(hι _).trans h, hp⟩

omit [Fintype C] [Fintype K] in
/-- The circles of the second closure in a component with end points, counted on the end
points. -/
theorem filter_snd_eq_image [DecidableEq C'] (hS : IsSurface qf qg π pt)
    (hο : ∀ x, ο (qg x) = π x) (p : C' → Prop) [DecidablePred p] (e : E) :
    (Finset.univ.filter fun c => ο c = π (pt e) ∧ p c) =
      (Finset.univ.filter fun e' => π (pt e') = π (pt e) ∧ p (qg (pt e'))).image
        fun e' => qg (pt e') := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨hc, hp⟩
    obtain ⟨x, rfl⟩ := hS.surj_snd c
    rw [hο] at hc
    obtain ⟨e', -, h1⟩ := hS.exists_end hc
    exact ⟨e', ⟨by rw [← hc, ← hο, ← hο, h1], h1 ▸ hp⟩, h1.symm⟩
  · rintro ⟨e', ⟨h, hp⟩, rfl⟩
    exact ⟨(hο _).trans h, hp⟩

/-- **Locality.**  Let two surfaces have the same end points, let their closures join the same
end points and carry the same labels there, and let the circles through no end point keep their
labels in one exactly when they do in the other.  Then the two coefficients are equal. -/
theorem surfaceCoeff_transfer {P₁ C₁ C₁' K₁ : Type*} [Fintype C₁] [Fintype C₁'] [Fintype K₁]
    [DecidableEq K₁] {qf₁ : P₁ → C₁} {qg₁ : P₁ → C₁'} {π₁ : P₁ → K₁} {pt₁ : E → P₁}
    {ι₁ : C₁ → K₁} {ο₁ : C₁' → K₁} {s₁ : K₁ → ℕ} {m : C₁ → Bool} {m' : C₁' → Bool}
    (hS : IsSurface qf qg π pt) (hι : ∀ x, ι (qf x) = π x) (hο : ∀ x, ο (qg x) = π x)
    (hs : ∀ k, s k = (S.filter fun e => π (pt e) = k).card / 2)
    (hS₁ : IsSurface qf₁ qg₁ π₁ pt₁) (hι₁ : ∀ x, ι₁ (qf₁ x) = π₁ x)
    (hο₁ : ∀ x, ο₁ (qg₁ x) = π₁ x)
    (hs₁ : ∀ k, s₁ k = (S.filter fun e => π₁ (pt₁ e) = k).card / 2)
    (hf : ∀ e e', qf (pt e) = qf (pt e') ↔ qf₁ (pt₁ e) = qf₁ (pt₁ e'))
    (hg : ∀ e e', qg (pt e) = qg (pt e') ↔ qg₁ (pt₁ e) = qg₁ (pt₁ e'))
    (hl : ∀ e, ℓ (qf (pt e)) = m (qf₁ (pt₁ e))) (hl' : ∀ e, ℓ' (qg (pt e)) = m' (qg₁ (pt₁ e)))
    (hin : (∀ x, (∀ e, qf x ≠ qf (pt e)) → ℓ (qf x) = ℓ' (qg x)) ↔
      ∀ x, (∀ e, qf₁ x ≠ qf₁ (pt₁ e)) → m (qf₁ x) = m' (qg₁ x)) :
    surfaceCoeff (Sum.elim (fun c => π (pt (ρ c))) ι) ο
        (genusOfSaddles (Sum.elim (fun c => π (pt (ρ c))) ι) ο s) (Sum.elim ℓ₀ ℓ) ℓ' =
      surfaceCoeff (Sum.elim (fun c => π₁ (pt₁ (ρ c))) ι₁) ο₁
        (genusOfSaddles (Sum.elim (fun c => π₁ (pt₁ (ρ c))) ι₁) ο₁ s₁) (Sum.elim ℓ₀ m) m' := by
  classical
  by_cases h : ∀ x, (∀ e, qf x ≠ qf (pt e)) → ℓ (qf x) = ℓ' (qg x)
  · have hπ : ∀ e e', π (pt e) = π (pt e') ↔ π₁ (pt₁ e) = π₁ (pt₁ e') := fun e e' =>
      ⟨hS.piece_end_mono hS₁ (fun a b => (hf a b).1) fun a b => (hg a b).1,
        hS₁.piece_end_mono hS (fun a b => (hf a b).2) fun a b => (hg a b).2⟩
    rw [hS.surfaceCoeff_eq_prod hι hο hs h, hS₁.surfaceCoeff_eq_prod hι₁ hο₁ hs₁ (hin.1 h)]
    refine prod_image_eq_of_iff (fun a _ a' _ => hπ a a') _ _ fun e _ => ?_
    have cf : ∀ (p : Bool → Prop) [DecidablePred p],
        (Finset.univ.filter fun c => ι c = π (pt e) ∧ p (ℓ c)).card =
          (Finset.univ.filter fun c => ι₁ c = π₁ (pt₁ e) ∧ p (m c)).card := by
      intro p _
      rw [hS.filter_fst_eq_image hι (fun c => p (ℓ c)) e,
        hS₁.filter_fst_eq_image hι₁ (fun c => p (m c)) e,
        Finset.filter_congr fun e' _ => and_congr (hπ e' e) (by rw [hl e'])]
      exact card_image_eq_of_iff fun a _ a' _ => hf a a'
    have cg : ∀ (p : Bool → Prop) [DecidablePred p],
        (Finset.univ.filter fun c => ο c = π (pt e) ∧ p (ℓ' c)).card =
          (Finset.univ.filter fun c => ο₁ c = π₁ (pt₁ e) ∧ p (m' c)).card := by
      intro p _
      rw [hS.filter_snd_eq_image hο (fun c => p (ℓ' c)) e,
        hS₁.filter_snd_eq_image hο₁ (fun c => p (m' c)) e,
        Finset.filter_congr fun e' _ => and_congr (hπ e' e) (by rw [hl' e'])]
      exact card_image_eq_of_iff fun a _ a' _ => hg a a'
    have cf0 : (Finset.univ.filter fun c => ι c = π (pt e)).card =
        (Finset.univ.filter fun c => ι₁ c = π₁ (pt₁ e)).card := by
      convert cf fun _ => True using 3 <;> simp
    have cg0 : (Finset.univ.filter fun c => ο c = π (pt e)).card =
        (Finset.univ.filter fun c => ο₁ c = π₁ (pt₁ e)).card := by
      convert cg fun _ => True using 3 <;> simp
    unfold genusOfSaddles
    rw [card_filter_sum, card_filter_sum, card_filter_sum, card_filter_sum, hs, hs₁]
    exact congrArg₂ pieceValue
      (congrArg (· / 2) (congrArg₂ (· - ·)
        (congrArg (2 + ·) (congrArg (fun t => Finset.card t / 2)
          (Finset.filter_congr fun e' _ => hπ e' e)))
        (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg Finset.card
          (Finset.filter_congr fun c _ => hπ (ρ c) e)) cf0) cg0)))
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg Finset.card
        (Finset.filter_congr fun c _ => and_congr_left' (hπ (ρ c) e))) (cf fun b => b = true))
        (cg fun b => b = false))
  · have h₁ : ¬ ∀ x, (∀ e, qf₁ x ≠ qf₁ (pt₁ e)) → m (qf₁ x) = m' (qg₁ x) := fun h' =>
      h (hin.2 h')
    simp only [Classical.not_forall] at h h₁
    obtain ⟨x, hx, hne⟩ := h
    obtain ⟨y, hy, hne₁⟩ := h₁
    rw [surfaceCoeff, Finset.prod_eq_zero (Finset.mem_univ (π x))
        (by rw [hS.value_inner hι hο hs hx, if_neg hne]),
      surfaceCoeff, Finset.prod_eq_zero (Finset.mem_univ (π₁ y))
        (by rw [hS₁.value_inner hι₁ hο₁ hs₁ hy, if_neg hne₁])]

end Coefficient

end IsSurface

end KhovanovArc
