/-
Colourings of the webs without thicknesses.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovImage
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovStackColouring
import Canon.LinkPoly.MOYEvaluation

/-!
# Colourings of the web of a web with thicknesses

A colouring of the segments of the web of Khovanov that underlies a web with thicknesses one and two
colours the latter: a segment of thickness one has its colour, and a segment of thickness two has
the two other ones.

## Main results

* `GlFoam.PlaneWeb.card_isColouring_thinWeb_le`: there are at most as many colourings of the former.
-/

namespace KhovanovFoam

open Classical in
/-- The number of segments of a colour that end at a point, less those that start there, is the same
for every colour. -/
theorem Web.IsColouring.three_mul_card_sub {Γ : Web} {γ : Fin Γ.numEdges → Fin 3}
    (h : Γ.IsColouring γ) (p : ℝ × ℝ) (i : Fin 3) :
    3 * (((Finset.univ.filter fun e => Γ.head e = p ∧ γ e = i).card : ℤ) -
        (Finset.univ.filter fun e => Γ.tail e = p ∧ γ e = i).card) =
      (Finset.univ.filter fun e => Γ.head e = p).card -
        (Finset.univ.filter fun e => Γ.tail e = p).card := by
  have hd := Γ.degree p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hd
  have h₁ := h.card_head (p := p) (C := {i})
  have h₂ := h.card_tail (p := p) (C := {i})
  simp only [Finset.filter_filter, Finset.mem_singleton, Finset.card_singleton] at h₁ h₂
  have hsub : ∀ f : Fin Γ.numEdges → ℝ × ℝ, (Finset.univ.filter fun e => f e = p ∧ γ e = i).card ≤
      (Finset.univ.filter fun e => f e = p).card := fun f =>
    Finset.card_le_card (Finset.monotone_filter_right _ fun e _ h => h.1)
  have h₃ := hsub Γ.head
  have h₄ := hsub Γ.tail
  rcases hd with hd | hd | hd | hd
  · omega
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hd.1
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hd.2
    have hab := h.eq_of_head_eq_tail a b
      (((Finset.mem_filter.1 (ha ▸ Finset.mem_singleton_self a)).2).trans
        ((Finset.mem_filter.1 (hb ▸ Finset.mem_singleton_self b)).2).symm)
    rw [← Finset.filter_filter, ← Finset.filter_filter, ha, hb, Finset.filter_singleton,
      Finset.filter_singleton, hab]
    split_ifs <;> simp
  · have := h₁ hd.1
    omega
  · have := h₂ hd.2
    omega

end KhovanovFoam

namespace GlFoam.PlaneWeb

/-- The colouring of a web with thicknesses. -/
def thickColouring (Γ : PlaneWeb) (γ : Fin Γ.numEdges → Fin 3) (e : Fin Γ.numEdges) :
    Finset (Fin 3) :=
  if Γ.thickness e = 2 then {γ e}ᶜ else {γ e}

theorem thickColouring_injective (Γ : PlaneWeb) : Function.Injective Γ.thickColouring :=
  fun γ γ' h => funext fun e => by
    have := congrFun h e
    unfold thickColouring at this
    split_ifs at this
    · exact Finset.singleton_injective (compl_injective this)
    · exact Finset.singleton_injective this

theorem isColouring_thickColouring {Γ : PlaneWeb} (h : Γ.IsGl 2) {γ : Fin Γ.numEdges → Fin 3}
    (hγ : (Γ.thinWeb h).IsColouring γ) : Γ.IsColouring (Γ.thickColouring γ) := by
  classical
  have hth : ∀ e, Γ.thickness e = 1 ∨ Γ.thickness e = 2 := fun e => by
    have := h e
    have := Γ.thickness_pos e
    omega
  have hsum : ∀ p i,
      3 * (((Finset.univ.filter fun e => Γ.head e = p ∧ i ∈ Γ.thickColouring γ e).card : ℤ) -
        (Finset.univ.filter fun e => Γ.tail e = p ∧ i ∈ Γ.thickColouring γ e).card) = 0 := by
    intro p i
    have h₁ := hγ.three_mul_card_sub p i
    have h₂ := congrArg (Nat.cast (R := ℤ)) (Γ.flow p)
    have key : ∀ e, 3 * ((if Γ.head e = p ∧ i ∈ Γ.thickColouring γ e then (1 : ℤ) else 0) -
        if Γ.tail e = p ∧ i ∈ Γ.thickColouring γ e then 1 else 0) =
      3 * ((if (Γ.thinWeb h).head e = p ∧ γ e = i then 1 else 0) -
          if (Γ.thinWeb h).tail e = p ∧ γ e = i then 1 else 0) -
        ((if (Γ.thinWeb h).head e = p then 1 else 0) - if (Γ.thinWeb h).tail e = p then 1 else 0) +
        ((if Γ.head e = p then (Γ.thickness e : ℤ) else 0) -
          if Γ.tail e = p then (Γ.thickness e : ℤ) else 0) := by
      intro e
      rcases hth e with h' | h' <;> by_cases hi : γ e = i <;> by_cases h₁ : Γ.head e = p <;>
        by_cases h₂ : Γ.tail e = p <;>
        simp [thickColouring, thinWeb, h', hi, h₁, h₂, eq_comm (a := i)]
    have := Finset.sum_congr rfl fun e (_ : e ∈ Finset.univ) => key e
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at this
    simp only [Finset.card_filter, Finset.sum_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero] at h₁ h₂ ⊢
    rw [this, sub_eq_zero.2 h₂, add_zero]
    exact sub_eq_zero.2 h₁
  have hle : ∀ p i, (Finset.univ.filter fun e => Γ.head e = p ∧ i ∈ Γ.thickColouring γ e).card +
      (Finset.univ.filter fun e => Γ.tail e = p ∧ i ∈ Γ.thickColouring γ e).card ≤ 3 := by
    intro p i
    by_cases hp : p ∈ Set.range Γ.tail ∪ Set.range Γ.head
    · have h₁ := Γ.degree p hp
      have h₂ : (Finset.univ.filter fun e => Γ.head e = p ∧ i ∈ Γ.thickColouring γ e).card +
          (Finset.univ.filter fun e => Γ.tail e = p ∧ i ∈ Γ.thickColouring γ e).card ≤
          (Finset.univ.filter fun e => Γ.tail e = p ∨ Γ.head e = p).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun e _ h h' =>
          Γ.tail_ne_head e (h'.1.trans h.1.symm))]
        refine Finset.card_le_card fun e he => ?_
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact he.elim (fun h => Or.inr h.1) fun h => Or.inl h.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h₁
      omega
    · rw [Finset.filter_false_of_mem fun e _ he => hp (Or.inr ⟨e, he.1⟩),
        Finset.filter_false_of_mem fun e _ he => hp (Or.inl ⟨e, he.1⟩)]
      simp
  have hone : ∀ {f : Fin Γ.numEdges → ℝ × ℝ} {e e' : Fin Γ.numEdges} {i : Fin 3}, e ≠ e' →
      f e = f e' → i ∈ Γ.thickColouring γ e → i ∈ Γ.thickColouring γ e' →
      1 < (Finset.univ.filter fun x => f x = f e ∧ i ∈ Γ.thickColouring γ x).card :=
    fun {f e e' i} hne he hi hi' => Finset.one_lt_card.2
      ⟨e, by simp [hi], e', by simp [he, hi'], hne⟩
  refine ⟨fun e => ?_, fun e e' hne he => ?_, fun e e' hne he => ?_, fun p i => ?_⟩
  · rcases hth e with h | h
    · simp [thickColouring, h]
    · simp [thickColouring, h, Finset.card_compl]
  · refine Finset.disjoint_left.2 fun i hi hi' => ?_
    have h₁ := hone hne he hi hi'
    have h₂ := hsum (Γ.head e) i
    have h₃ := hle (Γ.head e) i
    omega
  · refine Finset.disjoint_left.2 fun i hi hi' => ?_
    have h₁ := hone hne he hi hi'
    have h₂ := hsum (Γ.tail e) i
    have h₃ := hle (Γ.tail e) i
    omega
  · have h₁ := hsum p i
    have h₂ : (Finset.univ.filter fun e => Γ.head e = p ∧ i ∈ Γ.thickColouring γ e).card =
      (Finset.univ.filter fun e => Γ.tail e = p ∧ i ∈ Γ.thickColouring γ e).card := by omega
    have h₃ : ∀ f : Fin Γ.numEdges → ℝ × ℝ, (∃ e, f e = p ∧ i ∈ Γ.thickColouring γ e) ↔
        0 < (Finset.univ.filter fun e => f e = p ∧ i ∈ Γ.thickColouring γ e).card := fun f => by
      simp [Finset.card_pos, Finset.filter_nonempty_iff]
    rw [h₃, h₃, h₂]

/-- The web of Khovanov that underlies a web has at most as many colourings. -/
theorem card_isColouring_thinWeb_le {Γ : PlaneWeb} (h : Γ.IsGl 2) :
    Nat.card {γ // (Γ.thinWeb h).IsColouring γ} ≤ Nat.card {c // c ∈ Γ.colourings 3} :=
  Nat.card_le_card_of_injective
    (fun γ => ⟨Γ.thickColouring γ.1, by simpa [colourings] using isColouring_thickColouring h γ.2⟩)
    fun γ γ' hγ => Subtype.ext (Γ.thickColouring_injective (congrArg Subtype.val hγ))

end GlFoam.PlaneWeb
