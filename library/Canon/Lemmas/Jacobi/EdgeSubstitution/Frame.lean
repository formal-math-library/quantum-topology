/-
Diagrams cut at half-edges, and what is glued there.
-/
import Canon.Lemmas.Jacobi.EdgeSubstitution.Graph
import Canon.Lemmas.Jacobi.EdgeSubstitution.Slide
import Canon.Lemmas.Jacobi.EdgeSubstitution.Pairing

/-!
# Diagrams cut at half-edges

What a symmetric combination of coloured diagrams gives when it is glued at the cuts of a diagram
does not depend on the order and on the names of the cuts.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Diagram

variable {S : Type} {n : ℕ}

/-- The diagram cut at the half-edges `c i` for `i` in the list `l`; the ends of the loose edge `i`
have the colour `i`. -/
def TangleDiagram.cutDiagram (D : TangleDiagram S) (c : Fin n → HalfEdge D.V D.L)
    {l : List (Fin n)} (hl : l.Nodup) : TangleDiagram (S ⊕ Colour n) where
  V := D.V
  L := D.L ⊕ Fin n × Fin 2
  graph := D.graph.cut c l
  legs := Sum.elim (fun s => (D.legs s).map Sum.inl) fun i => [Sum.inr (i, 0), Sum.inr (i, 1)]
  legs_nodup := by
    rintro (s | i)
    · exact (D.legs_nodup s).map Sum.inl_injective
    · simp
  legs_disjoint := by
    rintro (s | i) (t | j) h a ha hb <;>
      simp only [Sum.elim_inl, Sum.elim_inr, List.mem_map] at ha hb
    · obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, e⟩ := hb
      exact D.legs_disjoint s t (fun e => h (congrArg _ e)) hx (Sum.inl_injective e ▸ hy)
    · obtain ⟨x, hx, rfl⟩ := ha
      simp at hb
    · obtain ⟨x, hx, rfl⟩ := hb
      simp at ha
    · have hij : i ≠ j := fun e => h (congrArg _ e)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> simp [hij] at hb
  legs_cover := by
    rintro (a | ⟨i, b⟩)
    · obtain ⟨s, hs⟩ := D.legs_cover a
      exact ⟨Sum.inl s, List.mem_map_of_mem hs⟩
    · refine ⟨Sum.inr i, ?_⟩
      fin_cases b <;> simp
  linked_leg v := by
    obtain ⟨a, ha⟩ := D.linked_leg v
    exact D.graph.exists_linked_cut c hl ha

variable {D : TangleDiagram S} {c : Fin n → HalfEdge D.V D.L} {l l' : List (Fin n)}

/-- The loose edges may be given other names together with their colours. -/
theorem iso_permColours_cutDiagram {κ : S → SiteKind} {t : SiteKind} (hl : l.Nodup)
    (hl' : l'.Nodup) {c' : Fin n → HalfEdge D.V D.L}
    {σ : Equiv.Perm (Fin n)}
    (h : D.graph.cut c' l' = (D.graph.cut c l).conj (newPerm D.V D.L σ)) :
    TangleDiagram.Iso (cutKinds κ n t) (permColours σ (D.cutDiagram c hl))
      (D.cutDiagram c' hl') := by
  refine ⟨Equiv.refl _, Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr σ (Equiv.refl _)), ?_, ?_⟩
  · refine h.trans (congrArg (fun e => Diagram.map e (D.graph.cut c l)) ?_)
    exact Equiv.ext fun z => by rcases z with ⟨v, i⟩ | z | ⟨i, b⟩ <;> rfl
  · rintro (s | i)
    · refine SiteKind.SameLegs.of_eq _ ?_
      have e : ∀ m : List D.L, (m.map Sum.inl : List (D.L ⊕ Fin n × Fin 2)) =
          (m.map Sum.inl).map (Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr σ (Equiv.refl _))) :=
        fun m => by rw [List.map_map]; rfl
      exact e (D.legs s)
    · refine SiteKind.SameLegs.of_eq _ ?_
      change [Sum.inr (i, 0), Sum.inr (i, 1)] =
        [Sum.inr (σ (σ.symm i), (0 : Fin 2)), Sum.inr (σ (σ.symm i), 1)]
      rw [σ.apply_symm_apply]

variable (k : Type*) [Field k] [CharZero k] (κ : S → SiteKind)

/-- What is obtained from a diagram by gluing `z` at the cuts. -/
def cutValue (D : TangleDiagram S) (c : Fin n → HalfEdge D.V D.L) (hl : l.Nodup)
    (z : TangleSpace k (colourKinds n)) : TangleSpace k κ :=
  cutPairing k κ (of k _ (D.cutDiagram c hl)) z

variable {k κ} {z : TangleSpace k (colourKinds n)}
  (hz : ∀ σ : Equiv.Perm (Fin n), GaussianParts.recolourHom (k := k) σ z = z)

include hz

/-- The order of the cuts does not matter for a symmetric combination. -/
theorem cutValue_perm (hl : l.Nodup) (hl' : l'.Nodup) (h : l.Perm l') :
    cutValue k κ D c hl' z = cutValue k κ D c hl z := by
  obtain ⟨σ, -, -, e⟩ := D.graph.exists_cut_perm c h hl
  rw [cutValue, cutValue, of_iso (iso_permColours_cutDiagram hl hl' e)]
  conv_lhs => rw [← hz σ]
  exact cutPairing_permColours k κ σ _ z

/-- The names of the cuts do not matter for a symmetric combination. -/
theorem cutValue_comp (hl : l.Nodup) (hl' : l'.Nodup) (σ : Equiv.Perm (Fin n))
    (h : l.map σ = l') :
    cutValue k κ D c hl' z = cutValue k κ D (c ∘ σ) hl z := by
  subst h
  rw [cutValue, cutValue, of_iso (iso_permColours_cutDiagram hl hl' (D.graph.cut_rename c σ l))]
  conv_lhs => rw [← hz σ]
  exact cutPairing_permColours k κ σ _ z

end Jacobi

end
