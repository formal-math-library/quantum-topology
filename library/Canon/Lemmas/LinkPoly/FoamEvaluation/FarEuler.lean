/-
The Euler characteristics of two far steps, exchanged.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.FarColours

/-!
# The middle planes of two far steps

A surface of a cycle step is told by the graph of the selected pairs of points in its middle
plane.  Two steps round cycles without common point see, near each pair of points, one of them
only, so the graphs of the two orders have the same Euler characteristics, up to those of the webs
between the steps.

* `GlFoam.PlaneWeb.selectedPairs`: the selected segments as pairs of points.
* `GlFoam.middleGraph`: the graph in the middle plane of a step.
* `GlFoam.pairEuler_middleGraph_exchange`: the two orders.
-/

namespace GlFoam

open Triangulation

variable {N : ℕ} {n k : ℕ} [NeZero n] [NeZero k]

open Classical in
/-- The segments selected by a condition on pigments, as pairs of points. -/
noncomputable def PlaneWeb.selectedPairs (Δ : PlaneWeb) (γ : Fin Δ.numEdges → Finset (Fin N))
    (Sel : Finset (Fin N) → Prop) : Finset (Sym2 (ℝ × ℝ)) :=
  (Finset.univ.filter fun e => Sel (γ e)).image fun e => s(Δ.tail e, Δ.head e)

/-- A pair is selected if and only if the pigments that flow there are. -/
theorem PlaneWeb.mem_selectedPairs (Δ : PlaneWeb) (γ : Fin Δ.numEdges → Finset (Fin N))
    {Sel : Finset (Fin N) → Prop} (hSel : ¬ Sel ∅) (p q : ℝ × ℝ) :
    s(p, q) ∈ Δ.selectedPairs γ Sel ↔ Sel (Δ.flowColour γ p q) := by
  classical
  simp only [selectedPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : ∃ e, s(Δ.tail e, Δ.head e) = s(p, q)
  · obtain ⟨e, he⟩ := h
    rw [Δ.flowColour_ends γ he]
    exact ⟨fun ⟨e', hs, he'⟩ => Δ.eq_of_ends (he'.trans he.symm) ▸ hs, fun hs => ⟨e, hs, he⟩⟩
  · simp only [not_exists] at h
    rw [Δ.flowColour_eq_empty γ h]
    exact ⟨fun ⟨e, _, he⟩ => absurd he (h e), fun hs => absurd hs hSel⟩

open Classical in
/-- The selected pairs in the middle plane of a step. -/
noncomputable def middleGraph {Γ Γ' : PlaneWeb} (P : Fin n → ℝ × ℝ)
    (γ : Fin Γ.numEdges → Finset (Fin N)) (γ' : Fin Γ'.numEdges → Finset (Fin N))
    (S : Finset (Fin N)) (Sel : Finset (Fin N) → Prop) : Finset (Sym2 (ℝ × ℝ)) :=
  Γ.selectedPairs γ Sel ∪ Γ'.selectedPairs γ' Sel ∪ if Sel S then polygonSides P else ∅

open Classical in
/-- The Euler characteristic of some pairs, as sums over more. -/
theorem pairEuler_eq_sum {U E : Finset (Sym2 (ℝ × ℝ))} (h : U ⊆ E) :
    pairEuler U = (∑ v ∈ pairEnds E, if ∃ e ∈ U, v ∈ e then (1 : ℤ) else 0) -
      ∑ e ∈ E, if e ∈ U then (1 : ℤ) else 0 := by
  rw [pairEuler, Finset.sum_boole, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 h]
  congr 2
  refine congrArg Finset.card ?_
  ext v
  simp only [Finset.mem_filter, mem_pairEnds]
  exact ⟨fun ⟨e, he, hv⟩ => ⟨⟨e, h he, hv⟩, e, he, hv⟩, fun hv => hv.2⟩

variable {Γ Γ₁ Γ₂ Γ' : PlaneWeb} {P : Fin n → ℝ × ℝ} {Q : Fin k → ℝ × ℝ}
  {γ : Fin Γ.numEdges → Finset (Fin N)} {γ₁ : Fin Γ₁.numEdges → Finset (Fin N)}
  {γ₂ : Fin Γ₂.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
  {S T : Finset (Fin N)}

/-- At a point of the second cycle only the second step is seen, elsewhere not that step. -/
theorem flowColour_exchange (hPQ : ∀ a b, P a ≠ Q b) (s₁ : IsPigmentStep γ γ₁ S P)
    (s₂ : IsPigmentStep γ₁ γ' T Q) (t₁ : IsPigmentStep γ γ₂ T Q) (p q : ℝ × ℝ) :
    ((∃ b, Q b = p) → Γ₁.flowColour γ₁ p q = Γ.flowColour γ p q ∧
        Γ₂.flowColour γ₂ p q = Γ'.flowColour γ' p q ∧ s(p, q) ∉ polygonSides P) ∧
      ((∀ b, Q b ≠ p) → Γ'.flowColour γ' p q = Γ₁.flowColour γ₁ p q ∧
        Γ₂.flowColour γ₂ p q = Γ.flowColour γ p q ∧ s(p, q) ∉ polygonSides Q) := by
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨?_, ?_, fun h => ?_⟩
    · refine Finset.filter_congr fun i _ => ?_
      rcases flow_at_point hPQ s₁ s₂ i (Q b) q with ⟨-, e, -⟩ | ⟨h', -⟩
      exacts [by rw [e], absurd rfl (h' b)]
    · refine Finset.filter_congr fun i _ => ?_
      rcases flow_at_point hPQ s₁ s₂ i (Q b) q with ⟨-, -, e⟩ | ⟨h', -⟩
      exacts [by rw [t₁, e], absurd rfl (h' b)]
    · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
      rcases Sym2.eq_iff.1 ha with ⟨e, -⟩ | ⟨-, e⟩ <;> exact hPQ _ b e
  · intro h
    refine ⟨?_, ?_, fun h' => ?_⟩
    · refine Finset.filter_congr fun i _ => ?_
      rw [s₂, polygonTurns_eq_zero_of_not_corner h, ite_self, add_zero]
    · refine Finset.filter_congr fun i _ => ?_
      rw [t₁, polygonTurns_eq_zero_of_not_corner h, ite_self, add_zero]
    · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h'
      rcases Sym2.eq_iff.1 ha with ⟨e, -⟩ | ⟨-, e⟩ <;> exact h _ e

open Classical in
/-- **The two orders.**  The middle planes of two far steps and of the exchanged ones have the same
Euler characteristics, less those of the webs between. -/
theorem pairEuler_middleGraph_exchange (hPQ : ∀ a b, P a ≠ Q b) (s₁ : IsPigmentStep γ γ₁ S P)
    (s₂ : IsPigmentStep γ₁ γ' T Q) (t₁ : IsPigmentStep γ γ₂ T Q)
    {Sel : Finset (Fin N) → Prop} (hSel : ¬ Sel ∅) :
    pairEuler (middleGraph P γ γ₁ S Sel) + pairEuler (middleGraph Q γ₁ γ' T Sel) -
        pairEuler (Γ₁.selectedPairs γ₁ Sel) =
      pairEuler (middleGraph Q γ γ₂ T Sel) + pairEuler (middleGraph P γ₂ γ' S Sel) -
        pairEuler (Γ₂.selectedPairs γ₂ Sel) := by
  set g := Γ.selectedPairs γ Sel with hg
  set g₁ := Γ₁.selectedPairs γ₁ Sel with hg₁
  set g₂ := Γ₂.selectedPairs γ₂ Sel with hg₂
  set g' := Γ'.selectedPairs γ' Sel with hg'
  set A := if Sel S then polygonSides P else ∅
  set B := if Sel T then polygonSides Q else ∅
  have near : ∀ p q, ((∃ b, Q b = p) → (s(p, q) ∈ g₁ ↔ s(p, q) ∈ g) ∧
        (s(p, q) ∈ g₂ ↔ s(p, q) ∈ g') ∧ s(p, q) ∉ A) ∧
      ((∀ b, Q b ≠ p) → (s(p, q) ∈ g' ↔ s(p, q) ∈ g₁) ∧ (s(p, q) ∈ g₂ ↔ s(p, q) ∈ g) ∧
        s(p, q) ∉ B) := by
    intro p q
    obtain ⟨h₁, h₂⟩ := flowColour_exchange hPQ s₁ s₂ t₁ p q
    simp only [hg, hg₁, hg₂, hg', PlaneWeb.mem_selectedPairs _ _ hSel, A, B]
    constructor
    · intro h
      obtain ⟨e₁, e₂, e₃⟩ := h₁ h
      exact ⟨by rw [e₁], by rw [e₂], by split_ifs <;> simp [e₃]⟩
    · intro h
      obtain ⟨e₁, e₂, e₃⟩ := h₂ h
      exact ⟨by rw [e₁], by rw [e₂], by split_ifs <;> simp [e₃]⟩
  set E := g ∪ g₁ ∪ g₂ ∪ g' ∪ A ∪ B with hE
  have sub : ∀ U : Finset (Sym2 (ℝ × ℝ)), U = g ∪ g₁ ∪ A ∨ U = g₁ ∪ g' ∪ B ∨ U = g₁ ∨
      U = g ∪ g₂ ∪ B ∨ U = g₂ ∪ g' ∪ A ∨ U = g₂ → U ⊆ E := by
    intro U hU e he
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [hE, Finset.mem_union] at he ⊢ <;> tauto
  change pairEuler (g ∪ g₁ ∪ A) + pairEuler (g₁ ∪ g' ∪ B) - pairEuler g₁ =
    pairEuler (g ∪ g₂ ∪ B) + pairEuler (g₂ ∪ g' ∪ A) - pairEuler g₂
  rw [pairEuler_eq_sum (sub _ (Or.inl rfl)), pairEuler_eq_sum (sub _ (Or.inr (Or.inl rfl))),
    pairEuler_eq_sum (sub _ (Or.inr (Or.inr (Or.inl rfl)))),
    pairEuler_eq_sum (sub _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    pairEuler_eq_sum (sub _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
    pairEuler_eq_sum (sub _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))]
  have comb : ∀ {s₁ s₂ s₃ s₄ s₅ s₆ t₁ t₂ t₃ t₄ t₅ t₆ : ℤ}, s₁ + s₂ - s₃ = s₄ + s₅ - s₆ →
      t₁ + t₂ - t₃ = t₄ + t₅ - t₆ →
      (s₁ - t₁) + (s₂ - t₂) - (s₃ - t₃) = (s₄ - t₄) + (s₅ - t₅) - (s₆ - t₆) := by
    intros; omega
  refine comb ?_ ?_ <;>
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
  · refine Finset.sum_congr rfl fun v _ => ?_
    have atPoint : ∀ {X Y : Finset (Sym2 (ℝ × ℝ))}, (∀ q, s(v, q) ∈ X ↔ s(v, q) ∈ Y) →
        (if ∃ e ∈ X, v ∈ e then (1 : ℤ) else 0) = if ∃ e ∈ Y, v ∈ e then 1 else 0 := by
      intro X Y hXY
      refine if_congr ?_ rfl rfl
      constructor <;> rintro ⟨e, he, hve⟩ <;> obtain ⟨q, rfl⟩ := hve
      exacts [⟨_, (hXY q).1 he, Sym2.mem_mk_left _ _⟩, ⟨_, (hXY q).2 he, Sym2.mem_mk_left _ _⟩]
    by_cases hv : ∃ b, Q b = v
    · have h := fun q => (near v q).1 hv
      rw [atPoint (X := g ∪ g₁ ∪ A) (Y := g) fun q => by
          simp only [Finset.mem_union, h q, or_false, or_self],
        atPoint (X := g₂ ∪ g' ∪ A) (Y := g') fun q => by
          simp only [Finset.mem_union, h q, or_false, or_self],
        atPoint (X := g₁) (Y := g) fun q => (h q).1,
        atPoint (X := g₂) (Y := g') fun q => (h q).2.1,
        atPoint (X := g₁ ∪ g' ∪ B) (Y := g ∪ g₂ ∪ B) fun q => by
          simp only [Finset.mem_union, h q]]
      ring
    · have h := fun q => (near v q).2 fun b hb => hv ⟨b, hb⟩
      rw [atPoint (X := g₁ ∪ g' ∪ B) (Y := g₁) fun q => by
          simp only [Finset.mem_union, h q, or_false, or_self],
        atPoint (X := g ∪ g₂ ∪ B) (Y := g) fun q => by
          simp only [Finset.mem_union, h q, or_false, or_self],
        atPoint (X := g₂) (Y := g) fun q => (h q).2.1,
        atPoint (X := g ∪ g₁ ∪ A) (Y := g₂ ∪ g' ∪ A) fun q => by
          simp only [Finset.mem_union, h q]]
      ring
  · refine Finset.sum_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | h p q =>
      by_cases hv : ∃ b, Q b = p
      · obtain ⟨a₁, a₂, a₃⟩ := (near p q).1 hv
        simp only [Finset.mem_union, a₁, a₂, a₃, or_false, or_self]
        ring
      · obtain ⟨a₁, a₂, a₃⟩ := (near p q).2 fun b hb => hv ⟨b, hb⟩
        simp only [Finset.mem_union, a₁, a₂, a₃, or_false, or_self]
        ring

end GlFoam
