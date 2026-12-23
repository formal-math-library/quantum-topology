/-
The relations of foams on the empty sequence of labels.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Blister

/-!
# Foams on the empty sequence of labels

Out of the empty sequence the only combinations of foams are the multiples of the empty foam, and
no relation of `nFoam` or of `nFoam•` has a constant part there. So over every ring different
multiples of the empty foam stay different.

* `FurtherTheory.EmptyWeb.cells_empty`: the combinations of foams.
* `FurtherTheory.EmptyWeb.eq_zero_of_mem_ideal`: the relations between them.
-/

universe u

open PresentedBicategory

namespace FurtherTheory.EmptyWeb

open FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- A diagram out of the empty sequence has no layer. -/
theorem isDiag_empty {x y : List WebStep} {d : List (Layer WebStep FoamGen)}
    (h : IsDiag (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some []) x y d) (hx : x = []) :
    d = [] ∧ y = [] := by
  cases d with
  | nil => exact ⟨rfl, (isDiag_nil_iff.1 h).symm.trans hx⟩
  | cons l d =>
    obtain ⟨h1, -, h3, -⟩ := h
    subst hx
    have hv : l.2.2 = [] := by
      simp at h3
      exact h3.2.2
    rw [hv] at h1
    rcases l with ⟨u, ⟨L, π, R⟩, v⟩
    simp [FoamGen.reg] at h1
    rcases π with _ | _ | _ | _ | _ | _ | _ | ⟨w, M, w'⟩ | ⟨w, M, w'⟩ <;>
      simp [FoamPiece.source] at h1 <;> rcases w with _ | _ <;> simp [Vertex.input] at h1

/-- Out of the empty sequence the only foams are multiples of the empty foam. -/
theorem cells_empty {y : List WebStep} {ρ : FoamCell k}
    (h : ρ ∈ foamCells k n (some []) [] y) :
    ρ ∈ Submodule.span k ({1} : Set (FoamCell k)) ∧ (y ≠ [] → ρ = 0) := by
  induction h using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    obtain ⟨rfl, rfl⟩ := isDiag_empty hd rfl
    simp
  | zero => simp
  | add m m' _ _ hm hm' =>
    exact ⟨add_mem hm.1 hm'.1, fun hy => by rw [hm.2 hy, hm'.2 hy, add_zero]⟩
  | smul c m _ hm =>
    exact ⟨Submodule.smul_mem _ c hm.1, fun hy => by rw [hm.2 hy, smul_zero]⟩

/-- At the empty sequence no relation has a constant part. -/
theorem algebraMapInv_eq_zero {ρ : FoamCell k} (h : ρ ∈ bulletFoamRel k n (some []) [] []) :
    FreeAlgebra.algebraMapInv ρ = 0 := by
  have hz : ∀ (l : List ℕ), (some [] : Option (List ℕ)) = some (eraseZeros l) →
      ∀ x ∈ l, x = 0 := by
    intro l hl x hx
    by_contra hne
    have : x ∈ eraseZeros l := List.mem_filter.2 ⟨hx, by simpa using hne⟩
    rw [← Option.some.inj hl] at this
    simp at this
  rcases h with ((((((⟨hw, -, -⟩ | h) | h) | (h | h)) | h) | h) | h)
  · simp at hw
  · rcases h with ⟨L, a, b, R, ho, -, -, h | h⟩ | ⟨L, a, b, R, ho, -, -, h | h⟩ |
      ⟨L, u, M, v, R, ho, -⟩ | ⟨L, w, M, π, R, ho, -⟩ | ⟨L, π, M, w, R, ho, -⟩ |
      ⟨L, a, b, c, R, ho, h | h⟩
    · have ha := hz _ ho a (by simp)
      subst h ha
      simp [placed, pieceCell, FoamPiece.labels]
    · have ha := hz _ ho a (by simp)
      subst h ha
      simp [placed, pieceCell, FoamPiece.labels]
    · have ha : a + b = 0 := hz _ ho (a + b) (by simp)
      obtain rfl : a = 0 := by omega
      subst h
      simp [placed, pieceCell, FoamPiece.labels]
    · have ha : a + b = 0 := hz _ ho (a + b) (by simp)
      obtain rfl : a = 0 := by omega
      subst h
      simp [placed, pieceCell, FoamPiece.labels]
    · cases u <;> simp [FoamGen.reg, FoamPiece.source, Vertex.input] at ho
    · cases w <;> simp [Vertex.input] at ho
    · cases w <;> simp [Vertex.input] at ho
    all_goals
      have ha := hz _ ho a (by simp)
      have hb := hz _ ho b (by simp)
      have hc := hz _ ho c (by simp)
      obtain ⟨-, -, rfl⟩ := h
      subst ha hb hc
      simp [mergeAssoc, mergeAssocAlt, mergeCoassoc, mergeCoassocAlt, placed, pieceCell,
        FoamPiece.labels]
  · rcases h with ⟨L, a, b, c, R, ho, h | h⟩
    all_goals
      have ha := hz _ ho a (by simp)
      have hb := hz _ ho b (by simp)
      have hc := hz _ ho c (by simp)
      subst ha hb hc
    · obtain ⟨-, -, rfl⟩ := h
      simp [mergeAssoc, mergeCoassoc, placed, pieceCell, FoamPiece.labels]
    · obtain ⟨-, -, rfl⟩ := h
      simp [mergeAssoc, mergeCoassoc, placed, pieceCell, FoamPiece.labels]
  · rcases h with ⟨L, a, b, R, j, ho, -⟩ | ⟨L, b, R, α, -, ho, -⟩ |
      ⟨L, a, b, R, f, g, ⟨d, hf⟩, ⟨d', hg⟩, ho, -, -, h⟩
    · have := hz _ ho (a + b) (by simp)
      exact absurd j.isLt (by omega)
    · exact absurd (hz _ ho (b + 1) (by simp)) (by omega)
    · have ha : a + b = 0 := hz _ ho (a + b) (by simp)
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 0 := by omega
      obtain rfl : d = 0 := Subsingleton.elim _ _
      obtain rfl : d' = 0 := Subsingleton.elim _ _
      rw [MvPolynomial.monomial_zero', map_one] at hf hg
      subst h hf hg
      simp [placed, pieceCell, FoamPiece.labels]
  · rcases h with ⟨L, a, b, R, ho, -, -, h⟩ | ⟨L, a, b, c, d, R, ho, -, -, h⟩
    · have ha : a + b = 0 := hz _ ho (a + b) (by simp)
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 0 := by omega
      subst h
      simp [boxSum, boxPartitions, columnSchur, placed, pieceCell, FoamPiece.labels]
    · have ha := hz _ ho a (by simp)
      have hb := hz _ ho b (by simp)
      have hc := hz _ ho c (by simp)
      have hd := hz _ ho d (by simp)
      subst h ha hb hc hd
      simp [mergeAssoc, placed, pieceCell, FoamPiece.labels, Vertex.labels]
  · rcases h.2 with ⟨L, a, c, e, R, ha, -, ho, -⟩ | ⟨L, a, b, c, d, R, ha, -, -, ho, -⟩ |
      ⟨L, a, c, e, R, ha, -, ho, -⟩ | ⟨L, e, R, ho, -⟩ | ⟨L, e, R, ho, -⟩
    · have := hz _ ho a (by simp); omega
    · have := hz _ ho a (by simp); omega
    · have := hz _ ho a (by simp); omega
    · exact absurd (hz _ ho 1 (by simp)) one_ne_zero
    · exact absurd (hz _ ho 2 (by simp)) (by omega)
  · rcases h with ⟨L, a, b, d, e, R, ho, h⟩ | ⟨L, a, b, e, d, R, ho, h⟩
    · have ha := hz _ ho a (by simp)
      have hb := hz _ ho b (by simp)
      have hde := hz _ ho (d + e) (by simp)
      obtain rfl : d = 0 := by omega
      obtain rfl : e = 0 := by omega
      subst ha hb
      rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
        simp [squareToI, squareToN, mergeAssoc, mergeCoassoc, placed, pieceCell, FoamPiece.labels,
          Vertex.labels]
    · have hd := hz _ ho d (by simp)
      have habe := hz _ ho (a + b + e) (by simp)
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 0 := by omega
      obtain rfl : e = 0 := by omega
      subst hd
      rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
        simp [squareToI, squareToN, mergeAssoc, mergeCoassoc, placed, pieceCell, FoamPiece.labels,
          Vertex.labels]
  · obtain ⟨L, R, ho, -⟩ := h
    exact absurd (hz _ ho 1 (by simp)) one_ne_zero

/-- The relations between endomorphisms of the empty web on the empty sequence are zero. -/
theorem eq_zero_of_mem_ideal {R : Option (List ℕ) → List WebStep → List WebStep → Set (FoamCell k)}
    (hR : ∀ o x y, R o x y ⊆ bulletFoamRel k n o x y) {m : FoamCell k}
    (h : m ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod R (some []) [] []) :
    m = 0 := by
  induction h using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨u, v, x', y', ρ, α, β, hρ, hc, hα, -, rfl⟩ := hm
    by_cases hw : u ++ x' ++ v = []
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (u = [] ∧ x' = []) ∧ v = [] := by simpa [and_assoc] using hw
      rw [wordAct_nil] at hρ hc
      obtain ⟨hs, hne⟩ := cells_empty hc
      by_cases hy : y' = []
      · subst hy
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hs
        have hc0 : c = 0 := by
          rcases hρ with hρ | ⟨p, g, q, g', r, hd, -, -⟩
          · simpa using algebraMapInv_eq_zero (hR _ _ _ hρ)
          · exact absurd (isDiag_empty hd rfl).1 (by simp)
        simp [hc0]
      · simp [hne hy]
    · simp [(cells_empty hα).2 hw]
  | zero => rfl
  | add m m' _ _ hm hm' => rw [hm, hm', add_zero]
  | smul c m _ hm => rw [hm, smul_zero]

end FurtherTheory.EmptyWeb
