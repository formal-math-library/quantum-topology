import Canon.Lemmas.Links2.Proofs.Subfactor.Connection
import Canon.Published2.Paragroup.ConnectionAlgebra

/-!
# The amplitudes of a connection

`Subfactor.Connection.amp` is a number for every path of the upper graph, every path of the lower
graph of the same length, and two vertical edges.  The official amplitudes are a matrix for every
vertex of the lower graph: a row is a vertical edge followed by a path of the lower graph, a column
is a path of the upper graph followed by a vertical edge, and both end at the vertex.  The numbers
are the same; where the paths and the vertical edges do not fit together, the number of the proofs
is zero.

## Main definitions

* `Published2.Links.Amplitudes.row`: the vertical edge and the path of a row.
* `Published2.Links.Amplitudes.col`: the path and the vertical edge of a column.

## Main results

* `Published2.Links.Amplitudes.row_injective`, `exists_row`, `col_injective`, `exists_col`: the rows
  and the columns are the vertical edges and paths that fit together.
* `Published2.Links.Amplitudes.amp_official`: the entries of the official matrices.
* `Published2.Links.Amplitudes.exists_row_col`: every number that is not zero is such an entry.
-/

open Published2.Paragroup
open Subfactor.StringGraph.Path (init_snoc last_snoc)

namespace Published2.Links.Amplitudes

variable {K L : Subfactor.StringGraph} [Nonempty K.V] (γ : Subfactor.Connection K L)

/-- The official connection, with the paths of the upper graph from `⋆`. -/
abbrev official :
    BiunitaryConnection (StringAlgebra.official K).toWeightedGraph
      (SubfactorConnection.weightedGraph L) :=
  SubfactorConnection.official γ

variable {γ} {n : ℕ} {d : L.V}

/-- A vertical edge from an initial vertex ends at an initial vertex. -/
theorem start_lower : (official γ).large.Start d → L.start d := by
  rintro ⟨_, ⟨k⟩, m, rfl, rfl⟩
  exact (γ.start_iff m).1 k

/-- The first vertical edge of a path that then runs in the lower graph. -/
def first : ∀ {n : ℕ} {d : L.V}, (official γ).large.Path n d → γ.E
  | _, _, .start s => s.2.2.1
  | _, _, .snoc _ q => first q

/-- The path in the lower graph of a path that runs there after a first vertical edge. -/
def lower : ∀ {n : ℕ} {d : L.V}, (official γ).large.Path n d → {η : L.Path n // η.last = d}
  | _, d, .start s => ⟨⟨fun _ => d, start_lower s, fun i => i.elim0⟩, rfl⟩
  | _, d, .snoc l q =>
    ⟨(lower q).1.snoc d ((lower q).2.symm ▸ StringAlgebra.adj_of_edgeTo l), last_snoc _ _ _⟩

/-- The end of a path is adjacent to the vertex at which a further edge ends. -/
theorem adj_lower (l : EdgeTo (official γ).large.graph d) (q : (official γ).large.Path n l.source) :
    L.adj (lower q).1.last d :=
  (lower q).2.symm ▸ StringAlgebra.adj_of_edgeTo l

/-- The first vertical edge and the path in the lower graph. -/
def row (q : (official γ).large.Path n d) : γ.E × L.Path n :=
  (first q, (lower q).1)

/-- The paths that run in the upper graph and then down a vertical edge to `d`. -/
abbrev Column (γ : Subfactor.Connection K L) (n : ℕ) (d : L.V) : Type :=
  Σ b, (StringAlgebra.official K).Path n b × (official γ).Edge b d

/-- The path in the upper graph and the last vertical edge. -/
def col (x : Column γ n d) : K.Path n × γ.E :=
  ((StringAlgebra.ofPath x.2.1).1, x.2.2.1)

/-- A row is determined by its vertical edge and its path. -/
theorem row_injective : ∀ {n : ℕ} {d : L.V},
    Function.Injective (row : (official γ).large.Path n d → γ.E × L.Path n)
  | _, _, .start ⟨_, ⟨_⟩, ⟨m, rfl, rfl⟩⟩, .start ⟨_, ⟨_⟩, ⟨m', rfl, _⟩⟩, h => by
    obtain rfl : m = m' := congrArg Prod.fst h
    rfl
  | _, _, .snoc l q, .snoc l' q', h => by
    have h2 : (lower q).1 = (lower q').1 := by
      have := congrArg (fun x => x.2.init) h
      exact (init_snoc _ _ (adj_lower l q)).symm.trans
        (this.trans (init_snoc _ _ (adj_lower l' q')))
    obtain rfl : l = l' :=
      StringAlgebra.edgeTo_ext ((lower q).2.symm.trans ((congrArg _ h2).trans (lower q').2))
    rw [row_injective (Prod.ext (congrArg Prod.fst h :) h2 : row q = row q')]

/-- A column is determined by its path and its vertical edge. -/
theorem col_injective : Function.Injective (col : Column γ n d → K.Path n × γ.E) := by
  rintro ⟨b, p, j⟩ ⟨b', p', j'⟩ h
  cases (StringAlgebra.pathEquiv K n).symm.injective
    (a₁ := ⟨b, p⟩) (a₂ := ⟨b', p'⟩) (congrArg Prod.fst h)
  obtain rfl : j = j' := Subtype.ext (congrArg Prod.snd h)
  rfl

/-- Every path of the lower graph from the lower end of a vertical edge is that of a row. -/
theorem exists_row : ∀ {n : ℕ} {e : γ.E} (η : L.Path n), γ.t e = η.1 0 →
    ∃ q : (official γ).large.Path n η.last, row q = (e, η)
  | 0, e, η, h => ⟨.start ⟨γ.s e, ⟨(γ.start_iff e).2 (h ▸ η.2.1)⟩, ⟨e, rfl, h⟩⟩,
      Prod.ext rfl (Subfactor.StringGraph.Path.ext fun i =>
        congrArg η.1 (Fin.fin_one_eq_zero i).symm)⟩
  | n + 1, e, η, h => by
    obtain ⟨q, hq⟩ := exists_row η.init h
    refine ⟨.snoc (StringAlgebra.edgeTo η.adj_init_last) q, Prod.ext (congrArg Prod.fst hq :) ?_⟩
    refine Subfactor.StringGraph.Path.eq_iff_init_last.2 ⟨?_, (lower _).2⟩
    exact (init_snoc _ _ (adj_lower (StringAlgebra.edgeTo η.adj_init_last) q)).trans
      (congrArg Prod.snd hq)

/-- Every path of the upper graph to the upper end of a vertical edge is that of a column. -/
theorem exists_col {ξ : K.Path n} {ê : γ.E} (hs : γ.s ê = ξ.last) (ht : γ.t ê = d) :
    ∃ x : Column γ n d, col x = (ξ, ê) :=
  ⟨⟨ξ.last, StringAlgebra.toPath ξ, ê, hs, ht⟩, Prod.ext (StringAlgebra.ofPath_toPath ξ) rfl⟩

/-- **The amplitudes agree.**  The entry of the official matrix in a row and a column is the number
of the two paths and the two vertical edges. -/
theorem amp_official : ∀ {n : ℕ} {d : L.V} (q : (official γ).large.Path n d) (x : Column γ n d),
    (official γ).amp n d q x = γ.amp (col x).1 (row q).2 (row q).1 (col x).2
  | 0, d, .start ⟨a, ⟨_⟩, m⟩, ⟨b, .start ⟨_⟩, j⟩ => by
    refine if_congr ⟨fun h => ?_, ?_⟩ rfl rfl
    · cases h
      exact ⟨rfl, m.2⟩
    · obtain ⟨m, rfl, rfl⟩ := m
      obtain ⟨j, rfl, hj⟩ := j
      rintro ⟨h : m = j, -⟩
      subst h
      rfl
  | n + 1, d, .snoc l q, ⟨b, .snoc k p, j⟩ => by
    have key : γ.amp ((StringAlgebra.ofPath p).1.snoc b (StringAlgebra.adj_ofPath k p))
        ((lower q).1.snoc d (adj_lower l q)) (first q) j.1 =
        ∑ f, γ.amp (StringAlgebra.ofPath p).1 (lower q).1 (first q) f * γ.W f j.1 := by
      rw [γ.amp_succ, init_snoc, init_snoc, last_snoc, last_snoc, if_pos j.2]
    refine Eq.trans ?_ key.symm
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun f hf => ?_)
      fun f => congrArg (· * γ.W f.1 j.1) (amp_official q ⟨k.source, p, f⟩)
    by_contra h
    refine hf ⟨⟨f, ?_, ?_⟩, rfl⟩
    · by_contra h'
      exact h (by
        rw [γ.amp_eq_zero_of_s_ne fun h'' => h' (h''.trans (StringAlgebra.ofPath p).2), zero_mul])
    · by_contra h'
      exact h (by rw [γ.amp_eq_zero_of_t_ne fun h'' => h' (h''.trans (lower q).2), zero_mul])

/-- **No other number.**  Every number of the proofs that is not zero is an entry of an official
matrix. -/
theorem exists_row_col {ξ : K.Path n} {η : L.Path n} {e ê : γ.E} (h : γ.amp ξ η e ê ≠ 0) :
    ∃ (d : L.V) (q : (official γ).large.Path n d) (x : Column γ n d),
      row q = (e, η) ∧ col x = (ξ, ê) := by
  obtain ⟨q, hq⟩ := exists_row (γ := γ) η
    (by_contra fun h' => h (γ.amp_eq_zero_of_t_ne_zero h' ξ ê))
  obtain ⟨x, hx⟩ := exists_col (by_contra fun h' => h (γ.amp_eq_zero_of_s_ne h' η e))
    (by_contra fun h' => h (γ.amp_eq_zero_of_t_ne h' ξ e))
  exact ⟨η.last, q, x, hq, hx⟩

end Published2.Links.Amplitudes
