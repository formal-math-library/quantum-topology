import Canon.Lemmas.Jacobi.Forest.Away

/-!
# The part of a diagram that does not meet the extra strand

For a Jacobi diagram on sites `S ⊕ Unit`, where `Sum.inr ()` is an extra strand `*`, the
connected components without a leg on `*` form a diagram on the sites `S`, its *free part*.
Its class is not changed by an identification of diagrams, by an AS or IHX relation at a vertex
joined to `*`, or by merging or exchanging two legs on `*`; an AS or IHX relation at a vertex
not joined to `*` is a relation between the free parts.

## Main definitions

* `Jacobi.TangleDiagram.dropStar`: a diagram without legs on `*` as a diagram on `S`.
* `Jacobi.TangleDiagram.OnStar D l`: the leg `l` lies on `*`.
* `Jacobi.TangleDiagram.freePart D`: the components of `D` without a leg on `*`.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram TangleSpace

variable {S : Type}

/-- A diagram on the sites `S ⊕ Unit` without legs on the extra strand `*`, as a diagram on the
sites `S`. -/
def dropStar (E : TangleDiagram (S ⊕ Unit)) (h : E.legs (Sum.inr ()) = []) : TangleDiagram S where
  V := E.V
  L := E.L
  graph := E.graph
  legs := fun s => E.legs (Sum.inl s)
  legs_nodup := fun s => E.legs_nodup _
  legs_disjoint := fun s t hst => E.legs_disjoint _ _ fun e => hst (Sum.inl_injective e)
  legs_cover := fun l => by
    obtain ⟨s | u, hs⟩ := E.legs_cover l
    · exact ⟨s, hs⟩
    · cases u
      rw [h] at hs
      cases hs
  linked_leg := E.linked_leg

/-- Identified diagrams without legs on `*` are identified on the sites `S`. -/
theorem iso_dropStar (κ' : S ⊕ Unit → SiteKind) {X Y : TangleDiagram (S ⊕ Unit)}
    (h : Iso κ' X Y) (hX : X.legs (Sum.inr ()) = []) (hY : Y.legs (Sum.inr ()) = []) :
    Iso (fun s => κ' (Sum.inl s)) (X.dropStar hX) (Y.dropStar hY) := by
  obtain ⟨f, g, hg, hl⟩ := h
  exact ⟨f, g, hg, fun s => hl (Sum.inl s)⟩

/-- The leg `l` of a diagram on the sites `S ⊕ Unit` lies on the extra strand `*`. -/
def OnStar (D : TangleDiagram (S ⊕ Unit)) (l : D.L) : Prop :=
  l ∈ D.legs (Sum.inr ())

/-- The part of a diagram away from its legs on `*` has no leg on `*`. -/
theorem away_onStar_legs (D : TangleDiagram (S ⊕ Unit)) :
    (D.away D.OnStar).legs (Sum.inr ()) = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun l hl => ?_
  exact dif_neg fun h : D.Touches D.OnStar (Sum.inr l) = False =>
    (eq_iff_iff.mp h).mp (D.touches_self (A := D.OnStar) hl)

/-- The free part of a diagram on the sites `S ⊕ Unit`: the diagram on the sites `S` made of
the connected components without a leg on the extra strand `*`. -/
def freePart (D : TangleDiagram (S ⊕ Unit)) : TangleDiagram S :=
  (D.away D.OnStar).dropStar D.away_onStar_legs

variable {k : Type*} [CommRing k] (κ' : S ⊕ Unit → SiteKind)

/-- Identified diagrams have the same legs on `*`, up to the identification. -/
theorem Iso.onStar_iff {D E : TangleDiagram (S ⊕ Unit)} {g : D.L ≃ E.L}
    (hl : ∀ s, (κ' s).SameLegs (E.legs s) ((D.legs s).map g)) (l : D.L) :
    D.OnStar l ↔ E.OnStar (g l) := by
  unfold OnStar
  rw [(hl (Sum.inr ())).mem_iff (g l), List.mem_map_of_injective g.injective]

/-- Identified diagrams have the same free part. -/
theorem of_freePart_iso {D E : TangleDiagram (S ⊕ Unit)} (h : Iso κ' D E) :
    of k (fun s => κ' (Sum.inl s)) E.freePart = of k (fun s => κ' (Sum.inl s)) D.freePart := by
  obtain ⟨f, g, hg, hl⟩ := h
  exact of_iso (iso_dropStar κ'
    (iso_away_of_graph_eq hg hl D.OnStar E.OnStar (Iso.onStar_iff κ' hl)) _ _)

/-- Exchanging two slots of a trivalent vertex that is joined to `*` does not change the free
part. -/
theorem of_freePart_swapSlots_of_touches (D : TangleDiagram (S ⊕ Unit)) (v : D.V) (i j : Fin 3)
    (h : D.Touches D.OnStar (Sum.inl v)) :
    of k (fun s => κ' (Sum.inl s)) (D.swapSlots v i j).freePart =
      of k (fun s => κ' (Sum.inl s)) D.freePart :=
  of_iso (iso_dropStar κ' (iso_away_swapSlots_of_touches D v i j h) _
    (D.swapSlots v i j).away_onStar_legs)

/-- Exchanging two slots of a trivalent vertex that is not joined to `*` changes the sign of
the free part. -/
theorem of_freePart_swapSlots_of_not_touches (D : TangleDiagram (S ⊕ Unit)) (v : D.V)
    {i j : Fin 3} (hij : i ≠ j) (h : ¬ D.Touches D.OnStar (Sum.inl v)) :
    of k (fun s => κ' (Sum.inl s)) (D.swapSlots v i j).freePart =
      - of k (fun s => κ' (Sum.inl s)) D.freePart := by
  have h1 := iso_dropStar κ' (iso_away_swapSlots_of_not_touches D v i j (eq_false h))
    (D.away_onStar_legs) (D.swapSlots v i j).away_onStar_legs
  rw [← of_swapSlots D.freePart ⟨v, eq_false h⟩ hij]
  exact of_iso h1

/-- The exchanges of an IHX relation at an edge that is joined to `*` do not change the free
part. -/
theorem of_freePart_ihxSwap_of_touches (D : TangleDiagram (S ⊕ Unit)) (v w : D.V) (j : Fin 3)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0)
    (h : D.Touches D.OnStar (Sum.inl v)) :
    of k (fun s => κ' (Sum.inl s)) (D.ihxSwap v w j hD hj).freePart =
      of k (fun s => κ' (Sum.inl s)) D.freePart :=
  of_iso (iso_dropStar κ' (iso_away_ihxSwap_of_touches D v w j hD hj h) _
    (D.ihxSwap v w j hD hj).away_onStar_legs)

/-- The free parts of the three diagrams of an IHX relation at an edge between two distinct
vertices that is not joined to `*` satisfy the IHX relation. -/
theorem of_freePart_ihx_of_not_touches (D : TangleDiagram (S ⊕ Unit)) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w)
    (h : ¬ D.Touches D.OnStar (Sum.inl v)) :
    of k (fun s => κ' (Sum.inl s)) D.freePart =
      of k (fun s => κ' (Sum.inl s)) (D.ihxSwap v w 1 hD (by decide)).freePart +
        of k (fun s => κ' (Sum.inl s)) (D.ihxSwap v w 2 hD (by decide)).freePart := by
  have hv : D.Touches D.OnStar (Sum.inl v) = False := eq_false h
  have hw : D.Touches D.OnStar (Sum.inl w) = False := (touches_of_pair_eq D hD _).trans hv
  have hne : (⟨v, hv⟩ : D.freePart.V) ≠ ⟨w, hw⟩ := fun e => hvw (congrArg Subtype.val e)
  rw [of_ihx D.freePart (D.away_pair_zero v w hD hv hw) hne]
  exact congrArg₂ (· + ·)
    (of_iso (iso_dropStar κ' (iso_away_ihxSwap_of_not_touches D v w 1 hD (by decide) hv hw)
      (D.away_onStar_legs) (D.ihxSwap v w 1 hD (by decide)).away_onStar_legs)).symm
    (of_iso (iso_dropStar κ' (iso_away_ihxSwap_of_not_touches D v w 2 hD (by decide) hv hw)
      (D.away_onStar_legs) (D.ihxSwap v w 2 hD (by decide)).away_onStar_legs)).symm

/-- The legs on `*` of a diagram with two legs merged are the remaining legs on `*`. -/
theorem onStar_fuse_iff (D : TangleDiagram (S ⊕ Unit)) {p q : D.L} (hpq : p ≠ q)
    (l : {l : D.L // l ≠ q}) : (D.fuse p q hpq).OnStar l ↔ D.OnStar l.1 := by
  change l ∈ (D.legs (Sum.inr ())).filterMap
    (fun a => if h : a ≠ q then some (⟨a, h⟩ : {l : D.L // l ≠ q}) else none) ↔
      l.1 ∈ D.legs (Sum.inr ())
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hal⟩
    by_cases haq : a ≠ q
    · rw [dif_pos haq] at hal
      rw [← Option.some.inj hal]
      exact ha
    · rw [dif_neg haq] at hal
      cases hal
  · intro h
    exact ⟨l.1, h, (dif_pos l.2).trans rfl⟩

/-- Merging two legs on `*` does not change the free part. -/
theorem of_freePart_fuse (D : TangleDiagram (S ⊕ Unit)) {p q : D.L} (hpq : p ≠ q)
    (hp : D.OnStar p) (hq : D.OnStar q) :
    of k (fun s => κ' (Sum.inl s)) (D.fuse p q hpq).freePart =
      of k (fun s => κ' (Sum.inl s)) D.freePart := by
  have h1 : Iso κ' (D.away D.OnStar) ((D.fuse p q hpq).away (D.fuse p q hpq).OnStar) := by
    rw [(D.fuse p q hpq).away_congr (onStar_fuse_iff D hpq)]
    exact iso_away_fuse D hpq hp hq
  exact of_iso (iso_dropStar κ' h1 _ _)

/-- Exchanging two neighbouring legs on `*` does not change the free part. -/
theorem of_freePart_permLegs (D : TangleDiagram (S ⊕ Unit)) {l₁ l₂ : List D.L} {p q : D.L}
    (hl : D.legs (Sum.inr ()) = l₁ ++ p :: q :: l₂) :
    of k (fun s => κ' (Sum.inl s)) (D.permLegs (Equiv.swap p q)).freePart =
      of k (fun s => κ' (Sum.inl s)) D.freePart := by
  have hp : D.OnStar p := by
    unfold OnStar
    rw [hl]
    simp
  have hq : D.OnStar q := by
    unfold OnStar
    rw [hl]
    simp
  have hiff : ∀ l : D.L, (D.permLegs (Equiv.swap p q)).OnStar l ↔ D.OnStar l := by
    intro l
    change l ∈ (D.legs (Sum.inr ())).map (Equiv.swap p q) ↔ l ∈ D.legs (Sum.inr ())
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      by_cases hap : a = p
      · rw [hap, Equiv.swap_apply_left]
        exact hq
      · by_cases haq : a = q
        · rw [haq, Equiv.swap_apply_right]
          exact hp
        · rwa [Equiv.swap_apply_of_ne_of_ne hap haq]
    · intro h
      refine List.mem_map.mpr ⟨Equiv.swap p q l, ?_, Equiv.swap_apply_self p q l⟩
      by_cases hlp : l = p
      · rw [hlp, Equiv.swap_apply_left]
        exact hq
      · by_cases hlq : l = q
        · rw [hlq, Equiv.swap_apply_right]
          exact hp
        · rwa [Equiv.swap_apply_of_ne_of_ne hlp hlq]
  have h1 : Iso κ' (D.away D.OnStar)
      ((D.permLegs (Equiv.swap p q)).away (D.permLegs (Equiv.swap p q)).OnStar) := by
    rw [(D.permLegs (Equiv.swap p q)).away_congr hiff]
    exact iso_away_permLegs D hl (Or.inl hp)
  exact of_iso (iso_dropStar κ' h1 _ _)

end TangleDiagram

end Jacobi

end
