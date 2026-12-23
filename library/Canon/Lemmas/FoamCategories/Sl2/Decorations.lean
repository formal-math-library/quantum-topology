/-
Decorations of foams separated from their upward parts.
-/
import Canon.Lemmas.FoamCategories.Sl2.ThinExpansion
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Decorations

The decorations of the trivial ladder, combinations of products of dots and parameters, commute
with all foams.  So a foam between thin ladders is a combination of decorations followed by
upward foams, and the endomorphisms of a trivial ladder are decorations as soon as the upward
ones are.  Over uprights labelled `0` or `2` the decorations are the polynomials in the
parameter.

## Main definitions and results

* `FoamCat.Sl2.Bottom`: the decorations of a trivial ladder.
* `FoamCat.Sl2.decorated_mem_separated`: decorations can be moved to the bottom.
* `FoamCat.Sl2.bottom_of_mem_cells`: reduction of endomorphisms of a trivial ladder to upward
  ones.
* `FoamCat.Sl2.Bottom.exists_polynomial`: decorations over labels `0` and `2`.
-/

open PresentedBicategory Polynomial

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} [FoamRelations m]

/-- A dot or parameter on the trivial ladder. -/
inductive BottomAtom (x : Option (Labels m)) : List (Rung m) → List (Rung m) → Cell m → Prop
  | place {lo hi : List (Rung m)} (d : Piece m lo hi) (hd : IsDecoration d) :
      BottomAtom x [] [] (foamCell x [] d [])

/-- The combinations of products of dots and parameters on the trivial ladder, up to relations. -/
abbrev Bottom (x : Option (Labels m)) : Cell m → Prop :=
  Generated (BottomAtom x) x [] []

variable {x : Option (Labels m)} {u v : List (Rung m)} {c δ : Cell m}

/-- Decorations are combinations of diagrams. -/
theorem Bottom.mem_cells (h : Bottom x δ) : δ ∈ foamCells x [] [] := by
  refine Generated.mem_cells (fun u v c h => ?_) h
  obtain ⟨d, hd⟩ := h
  exact foamCell_mem_of_eq (by cases hd <;> rfl) (by cases hd <;> rfl)

/-- Decorations commute with all foams. -/
theorem Bottom.commute (h : Bottom x δ) (hc : c ∈ foamCells x u v) :
    PresentedBicategory.whisk ℤ u [] δ * c - c * PresentedBicategory.whisk ℤ v [] δ ∈
      foamIdeal x u v := by
  have hx := whisk_exchange_mem (x := x) (s := []) (t := []) (n := c) h.mem_cells hc
  rw [whisk_nil] at hx
  rw [List.append_nil, List.append_nil] at hx
  rw [← neg_sub]
  exact neg_mem hx

/-- The combinations of decorations followed by upward foams, up to relations. -/
def separated (x : Option (Labels m)) (u v : List (Rung m)) : Submodule ℤ (Cell m) :=
  Submodule.span ℤ {c | ∃ δ υ, Bottom x δ ∧ Upward x u v υ ∧
    c = PresentedBicategory.whisk ℤ u [] δ * υ} ⊔ foamIdeal x u v

/-- A decoration followed by an upward foam. -/
theorem mul_mem_separated {υ : Cell m} (hδ : Bottom x δ) (hυ : Upward x u v υ) :
    PresentedBicategory.whisk ℤ u [] δ * υ ∈ separated x u v :=
  Submodule.mem_sup_left (Submodule.subset_span ⟨δ, υ, hδ, hυ, rfl⟩)

/-- Decorations followed by upward foams are combinations of diagrams. -/
theorem separated_le_cells : separated x u v ≤ foamCells x u v := by
  refine sup_le (Submodule.span_le.2 ?_) (ideal_le_cells _ _ _)
  rintro c ⟨δ, υ, hδ, hυ, rfl⟩
  have h := mul_mem_cells (whisk_left_mem_cells u hδ.mem_cells)
    (Upward.mem_cells (by rw [List.append_nil]; exact hυ) (x := x) (u := u ++ []) (v := v))
  rwa [List.append_nil] at h

/-- Composites of decorations followed by upward foams are of that form. -/
theorem separated_mul {w : List (Rung m)} {d : Cell m} (hc : c ∈ separated x u v)
    (hd : d ∈ separated x v w) : c * d ∈ separated x u w := by
  obtain ⟨s, hs, i, hi, rfl⟩ := Submodule.mem_sup.1 hc
  rw [add_mul]
  refine add_mem ?_ (Submodule.mem_sup_right
    (mul_mem_ideal_of_mem_cells hi (separated_le_cells hd)))
  obtain ⟨s', hs', i', hi', rfl⟩ := Submodule.mem_sup.1 hd
  have hsc : s ∈ foamCells x u v := separated_le_cells (Submodule.mem_sup_left hs)
  rw [mul_add]
  refine add_mem ?_ (Submodule.mem_sup_right (mul_mem_ideal_of_mem_cells' hsc hi'))
  clear hd hc hsc hi hi'
  induction hs using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb =>
    rw [add_mul]
    exact add_mem ha hb
  | smul r a _ ha =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r ha
  | mem a ha =>
    obtain ⟨δ, υ, hδ, hυ, rfl⟩ := ha
    induction hs' using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb =>
      rw [mul_add]
      exact add_mem ha hb
    | smul r a _ ha =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r ha
    | mem a ha =>
      obtain ⟨δ', υ', hδ', hυ', rfl⟩ := ha
      have key : ∀ a b a' b' a'' : Cell m,
          a * b * (a' * b') = a * a'' * (b * b') + a * (b * a' - a'' * b) * b' :=
        fun a b a' b' a'' => by noncomm_ring
      rw [key _ _ _ _ (PresentedBicategory.whisk ℤ u [] δ'), ← map_mul]
      refine add_mem (mul_mem_separated (hδ.mul hδ') (hυ.mul hυ'))
        (Submodule.mem_sup_right ?_)
      have hδu := whisk_left_mem_cells u hδ.mem_cells
      rw [List.append_nil] at hδu
      refine mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hδu ?_) hυ'.mem_cells
      rw [← neg_sub]
      exact neg_mem (hδ'.commute hυ.mem_cells)

/-- **Decorations move to the bottom.** -/
theorem decorated_mem_separated (h : Decorated x u v c) : c ∈ separated x u v := by
  induction h with
  | ideal h => exact Submodule.mem_sup_right h
  | one u =>
    simpa using mul_mem_separated (u := u) (.one []) (Generated.one u : Upward x u u 1)
  | add _ _ ih ih' => exact add_mem ih ih'
  | smul r _ ih => exact Submodule.smul_mem _ r ih
  | mul _ _ ih ih' => exact separated_mul ih ih'
  | @atom u v c h =>
    rcases h with h | ⟨p, d, hd⟩
    · simpa using mul_mem_separated (u := u) (.one []) (Generated.atom h : Upward x u v c)
    · have e : PresentedBicategory.whisk ℤ (singles p) [] (foamCell x [] d []) =
          foamCell x (singles p) d [] := by
        simpa using whisk_foamCell (x := x) (singles p) [] [] d []
      simpa [e] using mul_mem_separated (u := singles p) (Generated.atom (.place d hd))
        (Generated.one (singles p) : Upward x (singles p) (singles p) 1)

/-- The endomorphisms of the trivial ladder are decorations as soon as the upward ones are. -/
theorem bottom_of_mem_cells (hup : ∀ υ, Upward x [] [] υ → Bottom x υ)
    (hc : c ∈ foamCells x [] []) : Bottom x c := by
  have h := decorated_mem_separated (decorated_of_mem_cells (p := []) (q := []) hc)
  obtain ⟨s, hs, i, hi, rfl⟩ := Submodule.mem_sup.1 h
  refine Generated.add ?_ (.ideal hi)
  clear h hc hi
  induction hs using Submodule.span_induction with
  | zero => exact Generated.zero
  | add a b _ _ ha hb => exact ha.add hb
  | smul r a _ ha => exact ha.smul r
  | mem a ha =>
    obtain ⟨δ, υ, hδ, hυ, rfl⟩ := ha
    rw [show PresentedBicategory.whisk ℤ (singles []) [] δ = δ from whisk_nil δ]
    exact hδ.mul (hup _ hυ)

/-- **Over labels `0` and `2` the decorations are the polynomials in the parameter.** -/
theorem Bottom.exists_polynomial {ℓ : Labels m} (h02 : ∀ j, ℓ j ≠ 1)
    (h : Bottom (some ℓ) δ) :
    ∃ f : Polynomial ℤ,
      δ - aeval (foamCell (some ℓ) [] .param []) f ∈ foamIdeal (some ℓ) [] [] := by
  set P := foamCell (some ℓ) [] .param [] with hP
  have hPf : ∀ (u : List (Rung m)) (f : Polynomial ℤ),
      aeval (PresentedBicategory.whisk ℤ u [] P) f ∈ foamCells (some ℓ) u u := fun u f => by
    have hu : PresentedBicategory.whisk ℤ u [] P ∈ foamCells (some ℓ) u u := by
      have := whisk_left_mem_cells u (foamCell_mem_of_eq (x := some ℓ) (u := []) (p := .param)
        (v := []) (s := []) (t := []) rfl rfl)
      rwa [List.append_nil] at this
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [map_add]
      exact add_mem hf hg
    | monomial n r =>
      rw [aeval_monomial, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (pow_mem_cells hu n)
  have key : ∀ u v c, Generated (BottomAtom (some ℓ)) (some ℓ) u v c →
      c ∈ foamCells (some ℓ) u v ∧ (c ∈ foamIdeal (some ℓ) u v ∨ u = v ∧ ∃ f : Polynomial ℤ,
        c - aeval (PresentedBicategory.whisk ℤ u [] P) f ∈ foamIdeal (some ℓ) u v) := by
    intro u v c hc
    induction hc with
    | ideal h => exact ⟨ideal_le_cells _ _ _ h, Or.inl h⟩
    | one u => exact ⟨one_mem_cells _ _, Or.inr ⟨rfl, 1, by simp⟩⟩
    | add _ _ ih ih' =>
      obtain ⟨hc, h | ⟨huv, f, hf⟩⟩ := ih <;> obtain ⟨hd, h' | ⟨huv', g, hg⟩⟩ := ih'
      · exact ⟨add_mem hc hd, Or.inl (add_mem h h')⟩
      · refine ⟨add_mem hc hd, Or.inr ⟨huv', g, ?_⟩⟩
        rw [add_sub_assoc]
        exact add_mem h hg
      · refine ⟨add_mem hc hd, Or.inr ⟨huv, f, ?_⟩⟩
        rw [add_sub_right_comm]
        exact add_mem hf h'
      · refine ⟨add_mem hc hd, Or.inr ⟨huv, f + g, ?_⟩⟩
        rw [map_add, add_sub_add_comm]
        exact add_mem hf hg
    | smul r _ ih =>
      refine ⟨Submodule.smul_mem _ r ih.1, ih.2.imp (Submodule.smul_mem _ r) ?_⟩
      rintro ⟨huv, f, hf⟩
      refine ⟨huv, r • f, ?_⟩
      rw [map_zsmul, ← smul_sub]
      exact Submodule.smul_mem _ r hf
    | mul _ _ ih ih' =>
      obtain ⟨hc, h | ⟨rfl, f, hf⟩⟩ := ih <;> obtain ⟨hd, h' | ⟨rfl, g, hg⟩⟩ := ih'
      · exact ⟨mul_mem_cells hc hd, Or.inl (mul_mem_ideal_of_mem_cells h hd)⟩
      · exact ⟨mul_mem_cells hc hd, Or.inl (mul_mem_ideal_of_mem_cells h hd)⟩
      · exact ⟨mul_mem_cells hc hd, Or.inl (mul_mem_ideal_of_mem_cells' hc h')⟩
      · refine ⟨mul_mem_cells hc hd, Or.inr ⟨rfl, f * g, ?_⟩⟩
        have e : ∀ a b A B : Cell m, a * b - A * B = (a - A) * b + A * (b - B) :=
          fun a b A B => by noncomm_ring
        rw [map_mul, e]
        exact add_mem (mul_mem_ideal_of_mem_cells hf hd)
          (mul_mem_ideal_of_mem_cells' (hPf _ f) hg)
    | atom h =>
      obtain ⟨d, hd⟩ := h
      refine ⟨foamCell_mem_of_eq (by cases hd <;> rfl) (by cases hd <;> rfl), ?_⟩
      cases hd with
      | dot j =>
        have : foamCell (some ℓ) [] (.dot j) [] = 0 := dif_neg fun h => h02 j h.2.2
        exact Or.inl (by simp [this])
      | param => exact Or.inr ⟨rfl, X, by rw [aeval_X, whisk_nil, sub_self]; exact zero_mem _⟩
  obtain ⟨-, h | ⟨-, f, hf⟩⟩ := key _ _ _ h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨f, by rwa [whisk_nil] at hf⟩

end FoamCat.Sl2
