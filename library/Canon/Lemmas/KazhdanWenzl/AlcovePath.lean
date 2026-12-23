import Canon.Lemmas.KazhdanWenzl.AlcoveLabels
import Canon.Lemmas.KazhdanWenzl.PieriPath
import Canon.Lemmas.Young.Count
import Canon.Lemmas.Young.Covers

/-!
# The standard tableau of a path of alcove diagrams

A path of alcove diagrams from the empty diagram to `μ` is a standard tableau of shape `μ`: the
cell added at the `j`-th step holds the entry `j`.

* `KazhdanWenzl.Alc.pathStd`: the standard tableau of a path.
* `KazhdanWenzl.Alc.shape_pathStd`, `KazhdanWenzl.Alc.trunc_pathStd`: its shape and its
  truncation.
-/

namespace KazhdanWenzl

namespace Alc

open YoungDiagram

variable (n l : ℕ)

/-- The standard tableau of a path of alcove diagrams, with its shape. -/
noncomputable def pathStdAux : ∀ (m : ℕ) (μ : Alc n l m),
    PieriPath (Alc.edge n l) m μ → {S : Std m // S.shape = μ.1.1}
  | 0, μ, _ => ⟨default, by
      rw [Std.shape_eq_bot]
      exact (eq_bot_of_card_eq_zero μ.1.2.1).symm⟩
  | m + 1, ν, ⟨⟨μ, h⟩, s⟩ =>
    ⟨(pathStdAux m μ s).1.snoc (ν := ν.1.1) (by
        rw [(pathStdAux m μ s).2, covBy_iff]
        exact ⟨h, by rw [show ν.1.1.card = m + 1 from ν.1.2.1, show μ.1.1.card = m from μ.1.2.1]⟩),
      Std.shape_snoc _ _⟩

/-- The standard tableau of a path of alcove diagrams: the cell added at the `j`-th step holds
the entry `j`. -/
noncomputable def pathStd {m : ℕ} {μ : Alc n l m} (s : PieriPath (Alc.edge n l) m μ) : Std m :=
  (pathStdAux n l m μ s).1

/-- The shape of the standard tableau of a path is the end of the path. -/
theorem shape_pathStd {m : ℕ} {μ : Alc n l m} (s : PieriPath (Alc.edge n l) m μ) :
    (pathStd n l s).shape = μ.1.1 :=
  (pathStdAux n l m μ s).2

/-- The truncation of the standard tableau of a path is the tableau of the shorter path. -/
theorem trunc_pathStd {m : ℕ} {μ : Alc n l m} {ν : Alc n l (m + 1)} (h : Alc.edge n l m μ ν)
    (s : PieriPath (Alc.edge n l) m μ) :
    (pathStd n l (μ := ν) ⟨⟨μ, h⟩, s⟩).trunc = pathStd n l s :=
  Std.trunc_snoc _ _

end Alc

end KazhdanWenzl
