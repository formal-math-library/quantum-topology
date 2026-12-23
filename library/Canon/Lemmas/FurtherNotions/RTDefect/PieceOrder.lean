/-
Pieces of walls do not cross.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.EndColours
import Canon.Lemmas.FurtherNotions.RTDefect.PieceUnique

/-!
# Pieces of walls do not cross

Two pieces of walls in one half of a drawn sphere do not cross.  So both ends of the one are on the
same side of the other.

## Main results

* `FurtherNotions.RTDefect.isLeftOf_iff`: the order of the ends of two pieces.
-/

open CategoryTheory MonoidalCategory Finset DefectTQFT DefectTQFT.StratifiedComplex TensorCat
open DefectTQFT.RTDefect FurtherTheory FurtherTheory.RTDefect

noncomputable section

universe u v

namespace FurtherNotions.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : EquatorialSphere P E} {behind b c b' c' : Bool} {i : Fin (d.marks b).length}
  {j : Fin (d.marks c).length} {i' : Fin (d.marks b').length} {j' : Fin (d.marks c').length}
  {l l' : List ℕ} {u t u' t' : ℕ}

/-- The edges of a row are not in walls. -/
theorem pathEdges_rowArc_of_isWallEdge {x y : ℕ} (h : IsWallEdge d.sphere x y) :
    pathEdges (rowArc d b i) {x, y} = 0 := by
  by_contra h'
  obtain ⟨x', y', hxy, he⟩ := exists_infix_of_pathEdges h'
  obtain ⟨r, hr⟩ := exists_region_of_infix d b (hxy.trans (rowArc_prefix d b i).isInfix)
  obtain ⟨-, w, hw⟩ := h
  exact absurd (congrArg (fun z : Σ i, HigherLabel P E i => (z.1 : ℕ))
    (Option.some.inj (hr.symm.trans (he ▸ hw)))) (by norm_num)

/-- The ends of the rows are not on pieces of walls. -/
theorem notMem_of_mem_ends {w : ℕ} (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l)
    (h₂ : 2 ≤ l.length) (hw : w ∈ [d.left, d.right]) : w ∉ l := by
  intro h
  obtain ⟨m, hm⟩ : ∃ m, IsWallEdge d.sphere w m := by
    obtain ⟨s, t, rfl⟩ := List.append_of_mem h
    rcases t with _ | ⟨m, t⟩
    · rcases s.eq_nil_or_concat' with rfl | ⟨s, x, rfl⟩
      · simp at h₂
      · have h := List.isChain_pair.1 (hl.1.infix (l₁ := [x, w]) ⟨s, [], by simp⟩)
        exact ⟨x, h.1.symm, pair_comm x w ▸ h.2⟩
    · exact ⟨m, List.isChain_pair.1 (hl.1.infix (l₁ := [w, m]) ⟨s, t, by simp⟩)⟩
  obtain ⟨c, hc⟩ := d.label_ends w hw
  rcases label_of_isWallEdge (isDefectSphere_sphere d).1 hm with ⟨x, hx⟩ | ⟨x, hx⟩ <;>
    exact absurd (congrArg (fun z : Σ i, HigherLabel P E i => (z.1 : ℕ))
      (Option.some.inj (hc.symm.trans hx))) (by norm_num)

/-- The vertices of a piece of wall between marks are not on the circle of the two rows. -/
theorem notMem_row {w : ℕ} (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (h₂ : 2 ≤ l.length)
    (hw : w ∈ l) (hw' : ∀ b, w ∉ d.marks b) : w ∉ d.left :: d.marks b ++ [d.right] := by
  intro h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_cons.1 h with rfl | h
    · exact notMem_of_mem_ends hl h₂ (by simp) hw
    · exact hw' b h
  · exact notMem_of_mem_ends hl h₂ (List.mem_cons_of_mem _ h) hw

/-- Two pieces of wall in one half of a drawn sphere do not cross. -/
theorem isLeftOf_iff
    (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hi : [(d.marks b)[i], u] <+: l)
    (hj : [(d.marks c)[j], t] <+: l.reverse) (hu : u ∈ d.next b i behind)
    (ht : t ∈ d.next c j behind)
    (hl' : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l') (hi' : [(d.marks b')[i'], u'] <+: l')
    (hj' : [(d.marks c')[j'], t'] <+: l'.reverse) (hu' : u' ∈ d.next b' i' behind)
    (ht' : t' ∈ d.next c' j' behind) (h : l ≠ l') (h' : l.reverse ≠ l') :
    (IsLeftOf d behind i u i' u' ↔ IsLeftOf d behind j t i' u') ↔
      (IsLeftOf d behind i u j' t' ↔ IsLeftOf d behind j t j' t') := by
  have hS := isDefectSphere_sphere d
  have hM (v : ℕ) (x) (h : d.sphere.label {v} = some ⟨1, x⟩) :
      v ∈ {v | ∃ b, v ∈ d.marks b} := ⟨_, d.mem_marks v x h⟩
  obtain ⟨g, hg⟩ := exists_colouring hS fun v hv => sum_pieceCycle hl hi hj hv
  have hedge {x y : ℕ} (hxy : [x, y] <:+: l') : pieceCycle i j l {x, y} = 0 := by
    have hw : IsWallEdge d.sphere x y := List.isChain_pair.1 (hl'.1.infix hxy)
    rw [pieceCycle, pathEdges_rowArc_of_isWallEdge hw, pathEdges_rowArc_of_isWallEdge hw, add_zero,
      add_zero]
    by_contra hne
    obtain ⟨a, b, hab, he⟩ := exists_infix_of_pathEdges hne
    have he := congrArg ((↑) : Finset ℕ → Set ℕ) he
    rw [coe_pair, coe_pair] at he
    rcases Set.pair_eq_pair_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h (eq_of_isPiece hS.1 hM hl hl' hab hxy)
    · exact h' (eq_of_isPiece hS.1 hM (isPiece_reverse hl) hl' (List.reverse_infix.2 hab) hxy)
  have hin {w : ℕ} (hw : w ∈ l') (hw' : ∀ b, w ∉ d.marks b) (m : ℕ) :
      pieceCycle i j l {w, m} = 0 := by
    have hr {b : Bool} (i : Fin (d.marks b).length) : pathEdges (rowArc d b i) {w, m} = 0 :=
      pathEdges_of_notMem (fun h => notMem_row (b := b) hl' hi'.length_le hw hw'
        ((rowArc_prefix d b i).subset h)) m
    rw [pieceCycle, hr, hr, add_zero, add_zero]
    exact pathEdges_of_notMem (fun hwl =>
      (eq_or_eq_of_isPiece hS.1 hM hl hl' hwl hw fun ⟨b, hb⟩ => hw' b hb).elim h h') m
  have hleft (h : ∀ b, 0 < (d.marks b).length) (m : ℕ) (hm : ∀ b, m ≠ (d.marks b)[0]'(h b)) :
      pieceCycle i j l {d.left, m} = 0 := by
    have hr {b : Bool} (i : Fin (d.marks b).length) : pathEdges (rowArc d b i) {d.left, m} = 0 :=
      pathEdges_left_of_isInfix d i.pos (rowArc_prefix d b i).isInfix (hm b)
    rw [pieceCycle, hr, hr, add_zero, add_zero]
    exact pathEdges_of_notMem (notMem_of_mem_ends hl hi.length_le (by simp)) m
  obtain ⟨t₀, ht₀⟩ := exists_isTri_left d i'.pos behind
  obtain ⟨t₁, ht₁⟩ := exists_isTri_left d j'.pos behind
  have hj₁ : [t', (d.marks c')[j']] <:+ l' := by simpa using List.reverse_suffix.2 hj'
  obtain ⟨s, hs, hs'⟩ :=
    exists_triangle_of_isWallEdge (List.isChain_pair.1 (hl'.1.infix hi'.isInfix))
  obtain ⟨s₁, hs₁, hs₁'⟩ :=
    exists_triangle_of_isWallEdge (List.isChain_pair.1 (hl'.1.infix hj₁.isInfix))
  have h₁ := colour_end hl hi hj hu ht hg hu' i'.pos ht₀ (hedge hi'.isInfix) hs hs'
  have h₂ := colour_end hl hi hj hu ht hg ht' j'.pos ht₁ (pair_comm t' _ ▸ hedge hj₁.isInfix) hs₁
    (pair_comm t' _ ▸ hs₁')
  have h₃ : g s = g s₁ := by
    obtain ⟨r, rfl⟩ := hi'
    refine eq_along_path hg (fun v hv => nonempty_cyclicOrder hS hv) r
      (hl'.1.imp fun u w h => ⟨h.1, ?_⟩) hj₁ (fun w hw m _ => hin (List.mem_cons_of_mem _
        (List.mem_of_mem_dropLast hw)) (fun b hb => notMem_of_isPiece hl' hw ⟨b, hb⟩) m)
      (hedge ⟨[], r, rfl⟩) hs hs₁ hs' hs₁'
    obtain ⟨-, w, hw⟩ := h
    exact mem_faces.2 (by rw [hw]; rfl)
  rw [h₁, h₂, colour_first hg hleft i'.pos j'.pos ht₀ ht₁, add_right_inj] at h₃
  have key (p q p' q' : Prop) [Decidable p] [Decidable q] [Decidable p'] [Decidable q'] :
      (if p then 1 else 0 : ZMod 2) + (if q then 1 else 0) =
        (if p' then 1 else 0) + (if q' then 1 else 0) → ((p ↔ q) ↔ (p' ↔ q')) := by
    by_cases hp : p <;> by_cases hq : q <;> by_cases hp' : p' <;> by_cases hq' : q' <;>
      simp [hp, hq, hp', hq']
  exact key _ _ _ _ h₃

end FurtherNotions.RTDefect

end
