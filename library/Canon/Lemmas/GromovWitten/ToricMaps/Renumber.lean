/-
New numbers for the vertices and edges of graphs of maps.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Renumber
import Canon.Lemmas.GromovWitten.ToricMaps.Graph
import Canon.Lemmas.TopologicalVertex.Gluing.Triangles

/-!
# Renumberings of graphs of maps

A renumbering of the vertices and edges of a graph carries over the fixed points, the sides and the
degrees of the maps.

## Main definitions

* `GromovWitten.ToricTriangulation.MapGraph.IsRenumbering`: two graphs of maps differ by a
  renumbering.
-/

open Function

namespace GromovWitten.ToricTriangulation.MapGraph

open CurveGraph (Renumbering)

variable {X : ToricTriangulation} {V V' V'' E E' E'' : Type} {n : ℕ}

/-- The graph `Γ'` of maps is the graph `Γ` with new vertices and edges. -/
structure IsRenumbering (ρ : Renumbering V E V' E') (Γ : X.MapGraph V E n)
    (Γ' : X.MapGraph V' E' n) : Prop
    extends CurveGraph.IsRenumbering ρ Γ.toCurveGraph Γ'.toCurveGraph where
  place : ∀ v, Γ'.place (ρ.vertex v) = Γ.place v
  axis : ∀ k s, Γ'.axis (ρ.edge k) (s ^^ ρ.turned k) = Γ.axis k s
  degree : ∀ k, Γ'.degree (ρ.edge k) = Γ.degree k

/-- Every graph of maps can be numbered anew, and what lies at its vertices can be put in any
order. -/
theorem exists_isRenumbering (ρ : Renumbering V E V' E') (Γ : X.MapGraph V E n)
    {L : List (E' × Bool ⊕ Fin n)} (hL : L.Nodup) (hL' : ∀ x, x ∈ L) :
    ∃ Γ' : X.MapGraph V' E' n, IsRenumbering ρ Γ Γ' ∧ Γ'.order = L := by
  obtain ⟨Γ₀, h, ho⟩ := CurveGraph.exists_isRenumbering ρ Γ.toCurveGraph hL hL'
  have hp (s : E' × Bool) : Γ.place (ρ.vertex.symm (Γ₀.ends s.1 s.2)) =
      Γ.place (Γ.ends (ρ.newEnd.symm s).1 (ρ.newEnd.symm s).2) := by
    have hs := h.slotVertex (.inl (ρ.newEnd.symm s))
    rw [Renumbering.slot_inl, Equiv.apply_symm_apply] at hs
    exact congrArg Γ.place (ρ.vertex.symm_apply_eq.2 hs)
  refine ⟨{ Γ₀ with
    place := fun v => Γ.place (ρ.vertex.symm v)
    axis := fun k s => Γ.axis (ρ.newEnd.symm (k, s)).1 (ρ.newEnd.symm (k, s)).2
    degree := fun k => Γ.degree (ρ.edge.symm k)
    degree_pos := fun k => Γ.degree_pos _
    adjacent := fun k => ?_ }, { h with
      place := fun v => congrArg Γ.place (ρ.vertex.symm_apply_apply v)
      axis := fun k s => ?_
      degree := fun k => congrArg Γ.degree (ρ.edge.symm_apply_apply k) }, ho⟩
  · have h0 := hp (k, false)
    have h1 := hp (k, true)
    dsimp only at h0 h1 ⊢
    rw [h0, h1]
    have hk := Γ.adjacent (ρ.edge.symm k)
    change X.Adjacent (Γ.place (Γ.ends (ρ.edge.symm k) (false ^^ ρ.turned (ρ.edge.symm k))),
      Γ.axis (ρ.edge.symm k) (false ^^ ρ.turned (ρ.edge.symm k)))
      (Γ.place (Γ.ends (ρ.edge.symm k) (true ^^ ρ.turned (ρ.edge.symm k))),
      Γ.axis (ρ.edge.symm k) (true ^^ ρ.turned (ρ.edge.symm k)))
    cases ρ.turned (ρ.edge.symm k)
    · exact hk
    · exact ⟨hk.2.symm, hk.1.symm⟩
  · change Γ.axis (ρ.newEnd.symm (ρ.newEnd (k, s))).1 (ρ.newEnd.symm (ρ.newEnd (k, s))).2 = _
    rw [Equiv.symm_apply_apply]

namespace IsRenumbering

variable {ρ : Renumbering V E V' E'} {σ : Renumbering V' E' V'' E''} {Γ : X.MapGraph V E n}
  {Γ' Γ₁ : X.MapGraph V' E' n} {Γ'' : X.MapGraph V'' E'' n}

protected theorem refl (Γ : X.MapGraph V E n) : IsRenumbering (.refl V E) Γ Γ where
  toIsRenumbering := .refl Γ.toCurveGraph
  place _ := rfl
  axis k s := by simp
  degree _ := rfl

protected theorem trans (hρ : IsRenumbering ρ Γ Γ') (hσ : IsRenumbering σ Γ' Γ'') :
    IsRenumbering (ρ.trans σ) Γ Γ'' where
  toIsRenumbering := hρ.toIsRenumbering.trans hσ.toIsRenumbering
  place v := (hσ.place _).trans (hρ.place v)
  axis k s := by
    rw [← hρ.axis, ← hσ.axis, Bool.xor_assoc]
    rfl
  degree k := (hσ.degree _).trans (hρ.degree k)

protected theorem symm (hρ : IsRenumbering ρ Γ Γ') : IsRenumbering ρ.symm Γ' Γ where
  toIsRenumbering := hρ.toIsRenumbering.symm
  place v := (hρ.place _).symm.trans (congrArg Γ'.place (ρ.vertex.apply_symm_apply v))
  axis k s := by
    have h := hρ.axis (ρ.edge.symm k) (s ^^ ρ.turned (ρ.edge.symm k))
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, Equiv.apply_symm_apply] at h
    exact h.symm
  degree k := (hρ.degree _).symm.trans (congrArg Γ'.degree (ρ.edge.apply_symm_apply k))

/-- The new graph is determined by the new vertices and edges, up to the order of what lies at its
vertices. -/
theorem target_eq (hρ : IsRenumbering ρ Γ Γ') (hρ₁ : IsRenumbering ρ Γ Γ₁)
    (h : Γ'.order = Γ₁.order) : Γ' = Γ₁ := by
  have h0 := hρ.toIsRenumbering.target_eq hρ₁.toIsRenumbering h
  have h1 : Γ'.place = Γ₁.place := funext (ρ.vertex.surjective.forall.2 fun v =>
    (hρ.place v).trans (hρ₁.place v).symm)
  have h2 : Γ'.axis = Γ₁.axis := funext (ρ.edge.surjective.forall.2 fun k => funext fun s => by
    have hs : s = ((s ^^ ρ.turned k) ^^ ρ.turned k) := by simp
    rw [hs, hρ.axis, hρ₁.axis])
  have h3 : Γ'.degree = Γ₁.degree := funext (ρ.edge.surjective.forall.2 fun k =>
    (hρ.degree k).trans (hρ₁.degree k).symm)
  cases Γ'
  cases Γ₁
  cases h0
  cases h1
  cases h2
  cases h3
  rfl

/-- A renumbering keeps the class. -/
theorem curveClass_eq [Fintype E] [Fintype E'] (hρ : IsRenumbering ρ Γ Γ') :
    Γ'.curveClass = Γ.curveClass := by
  refine (Fintype.sum_equiv ρ.edge _ _ fun k => ?_).symm
  rw [hρ.degree]
  congr 1
  have hv (s : Bool) : Γ'.place (Γ'.ends (ρ.edge k) (s ^^ ρ.turned k)) =
      Γ.place (Γ.ends k s) :=
    (congrArg Γ'.place (hρ.slotVertex (.inl (k, s)))).trans (hρ.place _)
  have ha := hρ.axis k
  cases ht : ρ.turned k
  · simp only [ht, Bool.xor_false] at hv ha
    exact congrArg ToricTriangulation.curveClass (Subtype.ext (by simp only [side, hv, ha]))
  · simp only [ht, Bool.xor_true, Bool.forall_bool, Bool.not_false, Bool.not_true] at hv ha
    rw [← X.curveClass_swap]
    exact congrArg ToricTriangulation.curveClass
      (Subtype.ext (by simp only [side, InteriorSide.swap, hv, ha]))

end IsRenumbering

end GromovWitten.ToricTriangulation.MapGraph
