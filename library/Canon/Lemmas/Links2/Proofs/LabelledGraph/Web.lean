import Canon.Lemmas.Links2.Proofs.LabelledGraph.Basic
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.LabelledMap.WebDescent
import Canon.Published2.LabelledWeb

/-!
# Webs in labelled graphs

A web is a set of vertices of one sign which fewer edges leave than there are labels.  The proofs
count these edges by a natural number, which is zero if there are infinitely many, and the official
version by an extended one.  So the two agree for graphs with finitely many vertices, and in an
infinite graph the proofs also have webs that infinitely many edges leave.

## Main results

* `Published2.Links.LabelledGraph.isWeb_iff_or`: the webs of the proofs in every graph.
* `Published2.Links.LabelledGraph.isWeb_graphEquiv_iff`: the official webs in every graph.
* `Published2.Links.LabelledGraph.isWeb_iff`: webs agree in finite graphs.
-/

namespace Published2.Links.LabelledGraph

variable {V : Type*} {m : ℕ} {Γ : Canon.LabelledGraph V m} {L : Set V}

/-- Two vertices have the same sign in the one graph exactly when they do in the other. -/
theorem vertexSign_graphEquiv_eq_iff {v w : V} :
    (graphEquiv V m Γ).vertexSign v = (graphEquiv V m Γ).vertexSign w ↔ Γ.sign v = Γ.sign w := by
  show signOf (Γ.sign v) = signOf (Γ.sign w) ↔ _
  cases Γ.sign v <;> cases Γ.sign w <;> decide

/-- **The official webs** are the webs of the proofs that finitely many edges leave, in every
labelled graph. -/
theorem isWeb_graphEquiv_iff : LabelledWeb.IsWeb (graphEquiv V m Γ) L ↔
    Γ.IsWeb L ∧ {d : V × ZMod m | d.1 ∈ L ∧ (Γ.edge d).1 ∉ L}.Finite := by
  constructor
  · intro h
    have hfin := Set.finite_of_encard_le_coe h.encard_lt.le
    have := h.encard_lt
    rw [← hfin.cast_ncard_eq] at this
    exact ⟨⟨h.nonempty, fun v hv w hw => vertexSign_graphEquiv_eq_iff.1 (h.vertexSign_eq v hv w hw),
      by exact_mod_cast this⟩, hfin⟩
  · rintro ⟨h, hfin⟩
    refine ⟨h.nonempty, fun v hv w hw => vertexSign_graphEquiv_eq_iff.2 (h.sign_eq v hv w hw), ?_⟩
    have := h.ncard_exits_lt
    change {d : V × ZMod m | d.1 ∈ L ∧ (Γ.edge d).1 ∉ L}.encard < m
    rw [← hfin.cast_ncard_eq]
    exact_mod_cast this

/-- **The webs of the proofs** are the official webs and, if there are labels, the nonempty sets of
vertices of one sign that infinitely many edges leave, in every labelled graph. -/
theorem isWeb_iff_or : Γ.IsWeb L ↔ LabelledWeb.IsWeb (graphEquiv V m Γ) L ∨
    0 < m ∧ L.Nonempty ∧ (∀ v ∈ L, ∀ w ∈ L, Γ.sign v = Γ.sign w) ∧
      {d : V × ZMod m | d.1 ∈ L ∧ (Γ.edge d).1 ∉ L}.Infinite := by
  rw [isWeb_graphEquiv_iff]
  constructor
  · intro h
    by_cases hfin : {d : V × ZMod m | d.1 ∈ L ∧ (Γ.edge d).1 ∉ L}.Finite
    · exact Or.inl ⟨h, hfin⟩
    · exact Or.inr ⟨(Nat.zero_le _).trans_lt h.ncard_exits_lt, h.nonempty, h.sign_eq, hfin⟩
  · rintro (h | ⟨hm, hL, hs, hinf⟩)
    · exact h.1
    · exact ⟨hL, hs, hinf.ncard.trans_lt hm⟩

/-- **Webs agree** in the labelled graphs with finitely many vertices. -/
theorem isWeb_iff [Finite V] : Γ.IsWeb L ↔ LabelledWeb.IsWeb (graphEquiv V m Γ) L := by
  rw [isWeb_graphEquiv_iff]
  refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
  have : NeZero m := ⟨fun h0 => by simpa [h0] using h.ncard_exits_lt⟩
  exact Set.toFinite _

end Published2.Links.LabelledGraph
