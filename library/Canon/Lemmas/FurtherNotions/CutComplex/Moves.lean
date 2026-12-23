/-
Edges and relations of the complexes of all cut systems.
-/
import Canon.Lemmas.Combinatorics.WalkHomotopy.Iso
import Canon.Lemmas.FurtherNotions.CutComplex.Crossing
import Canon.Lemmas.Surface.PlanarPieces
import Canon.Surface.CutSystem.FullComplex

/-!
# Moves of families of cuts

A removal and an exchange of cuts make edges of the complexes of all cut systems, and the relations
among the moves make their paths homotopic.

## Main results

* `Supplements.CutComplex.adj_insert`, `Supplements.CutComplex.adj_exchange`: the edges of
  `C(Σ)`.
* `FurtherNotions.CutComplex.adj_insert`, `FurtherNotions.CutComplex.adj_exchange`: the edges of `C̃(Σ)`.
* `Supplements.CutComplex.homotopic_mapLe`: homotopic paths of `C(Σ)` are homotopic in `C̃(Σ)`.
-/

open Set
open scoped Manifold ContDiff

namespace FurtherNotions.CutComplex

open Surface SimpleGraph Supplements Supplements.CutComplex
open Surface.ESurface.CutSystem (mk)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {B C D : Set (Set S)} {c d e U : Set S}

omit [IsManifold I ∞ S] in
/-- To leave out a cut is a move. -/
theorem _root_.Supplements.CutComplex.isMove_remove (h : C = insert c D) : IsMove I C D :=
  ⟨D, c, h.trans union_singleton.symm, Or.inl rfl⟩

omit [IsManifold I ∞ S] in
/-- To exchange two curves that cross once, in a torus with one hole, is a move. -/
theorem _root_.Supplements.CutComplex.isMove_exchange (hU : IsHoledTorus I B U 1)
    (hcU : c ∪ d ⊆ U) (hcd : CrossOnce c d) (h : C = insert c B) (h' : D = insert d B) :
    IsMove I C D :=
  ⟨B, c, h.trans union_singleton.symm,
    Or.inr ⟨U, d, hU, hcU, hcd, h'.trans union_singleton.symm⟩⟩

/-- Moves between different cut systems are edges of `C(Σ)`. -/
theorem _root_.Supplements.CutComplex.adj_of_isMove {hC : X.IsCutSystem C} {hD : X.IsCutSystem D}
    (hne : mk C hC ≠ mk D hD) (h : IsMove I C D) : (cutComplex X).Adj (mk C hC) (mk D hD) :=
  ⟨hne, Or.inl ⟨⟨C, hC⟩, ⟨D, hD⟩, h, rfl, rfl⟩⟩

/-- The graph of `C(Σ)` is part of the graph of `C̃(Σ)`. -/
theorem _root_.Supplements.CutComplex.cutComplex_le (X : ESurface I S) :
    (cutComplex X).toSimpleGraph ≤ (fullComplex X).toSimpleGraph :=
  le_sup_left

/-- To add a cut is to go along an edge. -/
theorem adj_insert (hC : X.IsCutSystem C) (hD : X.IsCutSystem D) (hc : c ∉ C) (h : D = insert c C) :
    (fullComplex X).Adj (mk C hC) (mk D hD) := by
  subst h
  refine (cutComplex_le X (adj_of_isMove (fun h => ?_) (isMove_remove rfl))).symm
  have h1 := ncard_eq_of_mk_eq h
  rw [ncard_insert_of_notMem hc hC.finite] at h1
  omega

/-- To exchange a cut for a curve that crosses it once is to go along an edge. -/
theorem adj_exchange (hC : X.IsCutSystem C) (hD : X.IsCutSystem D) (hcd : CrossOnce c d)
    (h : C = insert c B) (h' : D = insert d B) : (fullComplex X).Adj (mk C hC) (mk D hD) := by
  rw [← union_singleton] at h h'
  subst h h'
  exact Or.inr ⟨mk_ne_of_crossOnce hC hD (Or.inr rfl) (Or.inr rfl) hcd,
    Or.inl ⟨B, c, d, hC, hD, hcd, rfl, rfl⟩⟩

/-- Homotopic paths of `C(Σ)` are homotopic in `C̃(Σ)`. -/
theorem _root_.Supplements.CutComplex.homotopic_mapLe {s t : X.CutSystem}
    {p q : (cutComplex X).Walk s t} (h : WalkHomotopic (cutComplex X).cells p q) :
    WalkHomotopic (fullComplex X).cells (p.mapLe (cutComplex_le X)) (q.mapLe (cutComplex_le X)) := by
  have h1 := h.mapWalk (K := (fullComplex X).cells) (Hom.ofLE (cutComplex_le X))
    (fun _ _ h => .cons ((Hom.ofLE (cutComplex_le X)).map_adj h) .nil) (fun _ _ h => .step_back _)
    fun s c hc => .of_mem (by rw [mapWalk_eq_map]; exact Or.inl ⟨c, hc, rfl⟩)
  rwa [mapWalk_eq_map, mapWalk_eq_map] at h1

variable {C₀ C₁ C₂ C₃ : Set (Set S)} {h₀ : X.IsCutSystem C₀} {h₁ : X.IsCutSystem C₁}
  {h₂ : X.IsCutSystem C₂} {h₃ : X.IsCutSystem C₃}

/-- Three cuts in a torus with one hole, each two of which cross once, are exchanged in turn. -/
theorem _root_.Supplements.CutComplex.triangle_homotopic (hU : IsHoledTorus I D U 1)
    (hcU : c ∪ d ∪ e ⊆ U) (hcd : CrossOnce c d) (hde : CrossOnce d e) (hec : CrossOnce e c)
    (e₀ : C₀ = insert c D) (e₁ : C₁ = insert d D) (e₂ : C₂ = insert e D)
    (a : (fullComplex X).Adj (mk C₀ h₀) (mk C₁ h₁)) (b : (fullComplex X).Adj (mk C₁ h₁) (mk C₂ h₂))
    (c : (fullComplex X).Adj (mk C₀ h₀) (mk C₂ h₂)) :
    WalkHomotopic (fullComplex X).cells (.cons a (.cons b .nil)) (.cons c .nil) := by
  subst e₀ e₁ e₂
  obtain ⟨⟨h, h'⟩, h''⟩ : (_ ⊆ U ∧ _ ⊆ U) ∧ _ ⊆ U := by simpa using hcU
  have a' := adj_of_isMove a.ne (isMove_exchange hU (union_subset h h') hcd rfl rfl)
  have b' := adj_of_isMove b.ne (isMove_exchange hU (union_subset h' h'') hde rfl rfl)
  have c' := adj_of_isMove c.ne (isMove_exchange hU (union_subset h h'') hec.symm rfl rfl)
  refine homotopic_mapLe (p := .cons a' (.cons b' .nil)) (q := .cons c' .nil)
    (.of_append_reverse_nil (.of_mem ⟨[⟨_, h₀⟩, ⟨_, h₁⟩, ⟨_, h₂⟩], ?_, rfl⟩))
  exact Or.inl (Or.inr ⟨D, U, _, _, _, hU, hcU, hcd, hde, hec, by simp⟩)

/-- Four moves that make a relation of `C(Σ)`. -/
theorem _root_.Supplements.CutComplex.square_homotopic (h : [C₀, C₁, C₂, C₃] ∈ relations I S)
    (a : (fullComplex X).Adj (mk C₀ h₀) (mk C₁ h₁)) (b : (fullComplex X).Adj (mk C₁ h₁) (mk C₂ h₂))
    (c : (fullComplex X).Adj (mk C₀ h₀) (mk C₃ h₃)) (d : (fullComplex X).Adj (mk C₃ h₃) (mk C₂ h₂))
    (ha : IsMove I C₀ C₁) (hb : IsMove I C₁ C₂) (hc : IsMove I C₀ C₃) (hd : IsMove I C₃ C₂) :
    WalkHomotopic (fullComplex X).cells (.cons a (.cons b .nil)) (.cons c (.cons d .nil)) :=
  homotopic_mapLe (p := .cons (adj_of_isMove a.ne ha) (.cons (adj_of_isMove b.ne hb) .nil))
    (q := .cons (adj_of_isMove c.ne hc) (.cons (adj_of_isMove d.ne hd) .nil))
    (.of_append_reverse_nil (.of_mem ⟨[⟨_, h₀⟩, ⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩], h, rfl⟩))

/-- Two cuts may be added in either order. -/
theorem insert_insert_homotopic (e₁ : C₁ = insert c C₀) (e₂ : C₂ = insert d C₁)
    (e₃ : C₃ = insert d C₀) (a₀ : (fullComplex X).Adj (mk C₀ h₀) (mk C₁ h₁))
    (a₁ : (fullComplex X).Adj (mk C₁ h₁) (mk C₂ h₂))
    (a₂ : (fullComplex X).Adj (mk C₀ h₀) (mk C₃ h₃))
    (a₃ : (fullComplex X).Adj (mk C₃ h₃) (mk C₂ h₂)) :
    WalkHomotopic (fullComplex X).cells (.cons a₀ (.cons a₁ .nil)) (.cons a₂ (.cons a₃ .nil)) := by
  subst e₁ e₂ e₃
  refine (square_homotopic ?_ a₁.symm a₀.symm a₃.symm a₂.symm (isMove_remove rfl)
    (isMove_remove rfl) (isMove_remove (insert_comm ..)) (isMove_remove rfl)).reverse
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨C₀, d, c, by simp [insert_comm d]⟩)))

/-- **The generalised S̄-move.**  To exchange `c` for `d` and to add a cut that encloses both
amounts to adding this cut first. -/
theorem _root_.Supplements.CutComplex.exchange_enclose (h : IsEnclosedBy I D c d e)
    (e₀ : C₀ = insert c D) (e₁ : C₁ = insert d D) (e₂ : C₂ = insert e C₁) (e₃ : C₃ = insert e C₀)
    (a₀ : (fullComplex X).Adj (mk C₀ h₀) (mk C₁ h₁))
    (a₁ : (fullComplex X).Adj (mk C₁ h₁) (mk C₂ h₂))
    (a₂ : (fullComplex X).Adj (mk C₀ h₀) (mk C₃ h₃))
    (a₃ : (fullComplex X).Adj (mk C₃ h₃) (mk C₂ h₂)) :
    WalkHomotopic (fullComplex X).cells (.cons a₀ (.cons a₁ .nil)) (.cons a₂ (.cons a₃ .nil)) := by
  subst e₀ e₁ e₂ e₃
  refine (WalkHomotopic.of_append_reverse_nil (.of_mem (Or.inr ⟨D, c, d, e,
    [⟨_, h₀⟩, ⟨_, h₃⟩, ⟨_, h₂⟩, ⟨_, h₁⟩], h, ?_, rfl⟩))).symm
  simp [insert_comm e]

/-- Moves in different parts of the surface are made in either order. -/
theorem _root_.Supplements.CutComplex.commute_homotopic {A A' B B' : Set (Set S)}
    (h : Separates D (A ∪ A') (B ∪ B')) (e₀ : C₀ = D ∪ A ∪ B) (e₁ : C₁ = D ∪ A' ∪ B)
    (e₂ : C₂ = D ∪ A' ∪ B') (e₃ : C₃ = D ∪ A ∪ B') (m₀ : IsMove I C₀ C₁) (m₁ : IsMove I C₁ C₂)
    (m₂ : IsMove I C₀ C₃) (m₃ : IsMove I C₃ C₂) (a₀ : (fullComplex X).Adj (mk C₀ h₀) (mk C₁ h₁))
    (a₁ : (fullComplex X).Adj (mk C₁ h₁) (mk C₂ h₂))
    (a₂ : (fullComplex X).Adj (mk C₀ h₀) (mk C₃ h₃))
    (a₃ : (fullComplex X).Adj (mk C₃ h₃) (mk C₂ h₂)) :
    WalkHomotopic (fullComplex X).cells (.cons a₀ (.cons a₁ .nil)) (.cons a₂ (.cons a₃ .nil)) := by
  subst e₀ e₁ e₂ e₃
  exact square_homotopic (Or.inr ⟨D, A, A', B, B', m₀, m₂, h, rfl⟩) a₀ a₁ a₂ a₃ m₀ m₁ m₂ m₃

end FurtherNotions.CutComplex
