/-
The components of the two branches at the crossings of a rotational Gauss code.
-/
import Canon.Hennings.Reading
import Canon.Diagram.SelfWrithe
import Canon.Diagram.Projection
import Canon.Knot.LinkingNumber
import Canon.Lemmas.Hennings.Reading
import Canon.Lemmas.Diagram.SelfWritheSum
import Canon.Lemmas.Diagram.PresentsLinking

/-!
# The components of the branches at the crossings of a rotational Gauss code

In a rotational Gauss code of a plane diagram (`Hennings.IsRotationalGaussCode`) every crossing
is passed once over and once under.  This file records on which components, and counts the
crossings by these components modulo `2`.

* `Diagram.PlaneDiagram.finsum_mem_localWrithe_modEq_ncard`: a sum of local writhes over a set
  of crossings has the parity of the number of these crossings.
* `Hennings.IsRotationalGaussCode.exists_over_under`: the component `o c` of the overpassage and
  the component `u c` of the underpassage of every crossing `c`; the number of the crossings
  with both passages on a component has the parity of its self-writhe, and the number of the
  crossings at which a component passes over another one has the parity of their linking
  number, for every link of which the diagram is the vertical projection.
-/

open Set

open scoped Manifold

namespace Diagram.PlaneDiagram

variable {n : ℕ}

/-- A sum of local writhes over a set of crossings has the parity of the number of these
crossings. -/
theorem finsum_mem_localWrithe_modEq_ncard (D : PlaneDiagram n)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : A ⊆ D.crossings) :
    ∑ᶠ p ∈ A, D.localWrithe p ≡ (A.ncard : ℤ) [ZMOD 2] := by
  have hfin : A.Finite := D.finite_crossings.subset hA
  have hunion : A = {p ∈ A | D.localWrithe p = 1} ∪ {p ∈ A | D.localWrithe p = -1} := by
    ext p
    constructor
    · intro hp
      rcases D.localWrithe_eq_one_or_neg_one (hA hp) with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
    · rintro (h | h) <;> exact h.1
  have hdisj : Disjoint {p ∈ A | D.localWrithe p = 1} {p ∈ A | D.localWrithe p = -1} := by
    rw [Set.disjoint_left]
    rintro p ⟨-, h1⟩ ⟨-, h2⟩
    rw [h1] at h2
    exact absurd h2 (by decide)
  have hcard : A.ncard = {p ∈ A | D.localWrithe p = 1}.ncard +
      {p ∈ A | D.localWrithe p = -1}.ncard := by
    conv_lhs => rw [hunion]
    exact Set.ncard_union_eq hdisj (hfin.subset fun p hp => hp.1) (hfin.subset fun p hp => hp.1)
  rw [D.finsum_mem_localWrithe_eq_sub hA, hcard, Int.modEq_iff_dvd]
  refine ⟨({p ∈ A | D.localWrithe p = -1}.ncard : ℤ), ?_⟩
  push_cast
  ring

end Diagram.PlaneDiagram

namespace Hennings

open Real Diagram

/-- An entry of the second of two lists related entrywise is related to an entry of the first
one. -/
theorem exists_mem_of_forall₂ {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {y : β} (hy : y ∈ l₂) : ∃ x ∈ l₁, R x y := by
  induction h with
  | nil => simp at hy
  | @cons a c l l' hac _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy'
    · exact ⟨a, List.mem_cons_self, hac⟩
    · obtain ⟨x, hx, hR⟩ := ih hy'
      exact ⟨x, List.mem_cons_of_mem _ hx, hR⟩

section Components

variable {n m : ℕ} {D : PlaneDiagram n} {b : Fin n → ℝ} {pos : Fin m → Bool} {W : Fin n → ℤ}
  {code : Fin n → List (Fin m × Bool × ℤ)}

/-- **The components of the two branches of the crossings of a rotational Gauss code.**  If
`pos`, `W`, `code` is a rotational Gauss code of a plane diagram `D`, every crossing `c` has its
overpassage on one component `o c` and its underpassage on one component `u c`, and only there.
The number of the crossings with both passages on the component `i` has the parity of the
self-writhe of `i`, and, if `D` is the vertical projection of a link, the number of the crossings
at which `j` passes over another component `i` has the parity of the linking number of the two
components. -/
theorem IsRotationalGaussCode.exists_over_under
    (hread : IsRotationalGaussCode D b pos W code) :
    ∃ o u : Fin m → Fin n,
      (∀ c i, (code i).countP (fun p => p.1 = c ∧ p.2.1 = true) = if i = o c then 1 else 0) ∧
      (∀ c i, (code i).countP (fun p => p.1 = c ∧ p.2.1 = false) = if i = u c then 1 else 0) ∧
      (∀ i, ((Finset.univ.filter fun c => u c = i ∧ o c = i).card : ℤ) ≡
        D.selfWrithe i [ZMOD 2]) ∧
      ∀ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, D.IsProjectionOf K →
        ∀ i j, i ≠ j → ((Finset.univ.filter fun c => u c = i ∧ o c = j).card : ℤ) ≡
          K.linkingNumber i j [ZMOD 2] := by
  classical
  obtain ⟨θ, pt, par, -, hinj, hrange, hpar, -⟩ := hread
  have hc : ∀ c, pt c ∈ D.crossings := fun c => hrange ▸ Set.mem_range_self c
  choose o u so su h1 h2 hne ho hu using fun c => D.exists_over_of_mem_crossings (hc c)
  -- a branch through the crossing `c` is on `o c` if it passes over and on `u c` if not
  have hover : ∀ c k r, D k r = pt c → D.IsOver k r → k = o c := by
    intro c k r hk hov
    rcases D.no_triple (hk.trans (h1 c).symm) ((h1 c).trans (h2 c).symm) with h | h | h
    · exact h.1
    · exact absurd h (hne c)
    · exact absurd ((D.over_iff_of_sameParam h).1 hov) (hu c)
  have hunder : ∀ c k r, D k r = pt c → ¬ D.IsOver k r → k = u c := by
    intro c k r hk hov
    rcases D.no_triple (hk.trans (h1 c).symm) ((h1 c).trans (h2 c).symm) with h | h | h
    · exact absurd ((D.over_iff_of_sameParam h).2 (ho c)) hov
    · exact absurd h (hne c)
    · exact h.1
  refine ⟨o, u, ?_, ?_, ?_, ?_⟩
  · intro c i
    have hzero : ∀ i', i' ≠ o c →
        (code i').countP (fun p => p.1 = c ∧ p.2.1 = true) = 0 := by
      intro i' hi'
      rw [List.countP_eq_zero]
      intro p hp hpc
      simp only [decide_eq_true_eq] at hpc
      obtain ⟨x, -, hx1, hx2, -⟩ := exists_mem_of_forall₂ (hpar i').2.2 hp
      exact hi' (hover c i' x (hpc.1 ▸ hx1) (hx2.1 hpc.2))
    by_cases hi : i = o c
    · rw [if_pos hi]
      have hsum := sum_countP_passages hinj hrange hpar c true
      rw [Finset.sum_eq_single (o c) (fun i' _ hi' => hzero i' hi')
        (fun h => absurd (Finset.mem_univ _) h)] at hsum
      rw [hi]
      exact hsum
    · rw [if_neg hi]
      exact hzero i hi
  · intro c i
    have hzero : ∀ i', i' ≠ u c →
        (code i').countP (fun p => p.1 = c ∧ p.2.1 = false) = 0 := by
      intro i' hi'
      rw [List.countP_eq_zero]
      intro p hp hpc
      simp only [decide_eq_true_eq] at hpc
      obtain ⟨x, -, hx1, hx2, -⟩ := exists_mem_of_forall₂ (hpar i').2.2 hp
      refine hi' (hunder c i' x (hpc.1 ▸ hx1) fun hov => ?_)
      have := hx2.2 hov
      rw [hpc.2] at this
      exact Bool.false_ne_true this
    by_cases hi : i = u c
    · rw [if_pos hi]
      have hsum := sum_countP_passages hinj hrange hpar c false
      rw [Finset.sum_eq_single (u c) (fun i' _ hi' => hzero i' hi')
        (fun h => absurd (Finset.mem_univ _) h)] at hsum
      rw [hi]
      exact hsum
    · rw [if_neg hi]
      exact hzero i hi
  · intro i
    have hS : {p | ∃ s t, D i s = p ∧ D i t = p ∧ ¬ SameParam i i s t} =
        pt '' ↑(Finset.univ.filter fun c => u c = i ∧ o c = i) := by
      ext p
      constructor
      · rintro ⟨s, t, hs, ht, hst⟩
        have hp : p ∈ D.crossings := ⟨i, i, s, t, hs, ht, hst⟩
        rw [← hrange] at hp
        obtain ⟨c, rfl⟩ := hp
        refine ⟨c, ?_, rfl⟩
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        have hx := D.isOver_xor (hs.trans ht.symm) hst
        by_cases hov : D.IsOver i s
        · exact ⟨(hunder c i t ht (hx.1 hov)).symm, (hover c i s hs hov).symm⟩
        · have hov' : D.IsOver i t := not_not.1 fun h => hov (hx.2 h)
          exact ⟨(hunder c i s hs hov).symm, (hover c i t ht hov').symm⟩
      · rintro ⟨c, hcm, rfl⟩
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hcm
        obtain ⟨hui, hoi⟩ := hcm
        have e1 := h1 c
        have e2 := h2 c
        have e3 := hne c
        rw [hoi] at e1 e3
        rw [hui] at e2 e3
        exact ⟨so c, su c, e1, e2, e3⟩
    have hpar' := D.finsum_mem_localWrithe_modEq_ncard (D.setOf_self_double_subset i)
    rw [hS, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset] at hpar'
    rw [PlaneDiagram.selfWrithe, hS]
    exact hpar'.symm
  · intro K hK i j hij
    have hT : {p | ∃ s t, D j s = p ∧ D i t = p ∧ D.IsOver j s} =
        pt '' ↑(Finset.univ.filter fun c => u c = i ∧ o c = j) := by
      ext p
      constructor
      · rintro ⟨s, t, hs, ht, hov⟩
        have hst : ¬ SameParam j i s t := fun h => hij h.1.symm
        have hp : p ∈ D.crossings := ⟨j, i, s, t, hs, ht, hst⟩
        rw [← hrange] at hp
        obtain ⟨c, rfl⟩ := hp
        refine ⟨c, ?_, rfl⟩
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        have hx := D.isOver_xor (hs.trans ht.symm) hst
        exact ⟨(hunder c i t ht (hx.1 hov)).symm, (hover c j s hs hov).symm⟩
      · rintro ⟨c, hcm, rfl⟩
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hcm
        obtain ⟨hui, hoj⟩ := hcm
        have e1 := h1 c
        have e2 := h2 c
        have e3 := ho c
        rw [hoj] at e1 e3
        rw [hui] at e2
        exact ⟨so c, su c, e1, e2, e3⟩
    have hsub : {p | ∃ s t, D j s = p ∧ D i t = p ∧ D.IsOver j s} ⊆ D.crossings := by
      rintro p ⟨s, t, hs, ht, -⟩
      exact ⟨j, i, s, t, hs, ht, fun h => hij h.1.symm⟩
    have hpar' := D.finsum_mem_localWrithe_modEq_ncard hsub
    rw [K.linkingNumber_symm i j, hK.linkingNumber_eq_over (Ne.symm hij)]
    rw [hT, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset] at hpar'
    rw [hT]
    exact hpar'.symm

end Components

end Hennings
