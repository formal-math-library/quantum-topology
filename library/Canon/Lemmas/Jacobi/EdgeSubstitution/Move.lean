/-
The cuts of a diagram moved.
-/
import Canon.Lemmas.Jacobi.EdgeSubstitution.Frame

/-!
# Moving a cut

What a symmetric combination gives when it is glued at the cuts of a diagram does not change when a
cut moves to the other end of its edge or to another half-edge of its vertex.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Diagram

namespace Diagram

variable {V L : Type*} [DecidableEq V] [DecidableEq L]

/-- A loose edge put in at the other end of an edge is the same edge turned round. -/
theorem conj_swap_partner {G : Diagram V L} {h a b : HalfEdge V L} (hab : G.pair a = b)
    (hha : h ≠ a) (hhb : h ≠ b) :
    G.conj (Equiv.swap (G.pair h) a) = (G.conj (Equiv.swap h a)).conj (Equiv.swap a b) := by
  have hne := G.pair_ne
  have hpp := G.pair_pair
  set τ : Equiv.Perm (HalfEdge V L) :=
    Equiv.swap (G.pair h) a * (Equiv.swap a b * Equiv.swap h a) with hτ
  have key : ∀ x, G.pair (τ x) = τ (G.pair x) := by
    intro x
    simp only [hτ, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    grind
  have e : G.conj τ = G := Diagram.ext fun z => by
    obtain ⟨z, rfl⟩ := τ.surjective z
    rw [map_pair_apply, key]
  rw [← conj_mul]
  have e' : Equiv.swap a b * Equiv.swap h a = Equiv.swap (G.pair h) a * τ := by
    rw [hτ, ← mul_assoc, Equiv.swap_mul_self, one_mul]
  rw [e', conj_mul, e]

variable {n : ℕ} (Γ : Diagram V L) (c : Fin n → HalfEdge V L)

/-- Only the half-edges of the cuts in the list matter. -/
theorem cut_congr {c c' : Fin n → HalfEdge V L} {l : List (Fin n)} (h : ∀ i ∈ l, c i = c' i) :
    Γ.cut c l = Γ.cut c' l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [cut_cons, cut_cons, ih fun j hj => h j (List.mem_cons_of_mem _ hj), cutSwap, cutSwap,
      h i List.mem_cons_self]

/-- The first cut moved to the other end of its edge. -/
theorem cut_update_pair {i : Fin n} {l : List (Fin n)} (hi : i ∉ l) :
    Γ.cut (Function.update c i (Γ.pair (c i))) (l ++ [i]) =
      (Γ.cut c (l ++ [i])).conj
        (Equiv.swap (Sum.inr (Sum.inr (i, 0))) (Sum.inr (Sum.inr (i, 1)))) := by
  induction l with
  | nil =>
    rw [List.nil_append, cut_cons, cut_cons, cut_nil, cut_nil, cutSwap,
      Function.update_self, ← addStruts_pair_old]
    exact conj_swap_partner (addStruts_pair_new Γ i 0) (map_inl_ne_inr _ _) (map_inl_ne_inr _ _)
  | cons j l ih =>
    rw [List.mem_cons, not_or] at hi
    rw [List.cons_append, cut_cons, cut_cons, ih hi.2, ← conj_mul, ← conj_mul, cutSwap,
      Function.update_of_ne (Ne.symm hi.1)]
    congr 1
    refine (Equiv.Perm.disjoint_swap_swap ?_).commute.eq
    simp [map_inl_ne_inr, Ne.symm hi.1]

end Diagram

variable {k : Type*} [Field k] [CharZero k] {S : Type} {κ : S → SiteKind} {n : ℕ}
  {D : TangleDiagram S} {c : Fin n → HalfEdge D.V D.L} {l : List (Fin n)}
  {z : TangleSpace k (colourKinds n)}

/-- Cut diagrams with the same graph are the same. -/
theorem cutDiagram_eq_withGraph {c' : Fin n → HalfEdge D.V D.L} {l' : List (Fin n)}
    (hl : l.Nodup) (hl' : l'.Nodup) {G : Diagram D.V (D.L ⊕ Fin n × Fin 2)}
    (e : D.graph.cut c' l' = G) (hG : G.LegLinked) :
    D.cutDiagram c' hl' = (D.cutDiagram c hl).withGraph G hG := by
  subst e
  rfl

/-- A cut moved to the other end of its edge. -/
theorem cutValue_update_pair
    (hz : ∀ σ : Equiv.Perm (Fin n), GaussianParts.recolourHom (k := k) σ z = z)
    (hl : l.Nodup) {i : Fin n} (hi : i ∈ l) :
    cutValue k κ D (Function.update c i (D.graph.pair (c i))) hl z = cutValue k κ D c hl z := by
  have hp : l.Perm (l.erase i ++ [i]) :=
    (List.perm_cons_erase hi).trans (List.perm_append_comm (l₁ := [i]))
  have hl' : (l.erase i ++ [i]).Nodup := hp.nodup_iff.mp hl
  rw [← cutValue_perm hz hl hl' hp, ← cutValue_perm hz hl hl' hp, cutValue, cutValue]
  refine congrArg (fun x => cutPairing k κ x z) (of_iso ⟨Equiv.refl _,
    Equiv.swap (Sum.inr (i, 0)) (Sum.inr (i, 1)), ?_, ?_⟩)
  · refine (D.graph.cut_update_pair c fun h => hl.not_mem_erase h).trans ?_
    refine congrArg (fun e => Diagram.map e (D.graph.cut c _)) (Equiv.ext fun z => ?_)
    rcases z with z | z
    · exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    · exact Sum.inr_injective.swap_apply _ _ _
  · rintro (s | j)
    · have e : ∀ m : List D.L, (m.map Sum.inl : List (D.L ⊕ Fin n × Fin 2)) =
          (m.map Sum.inl).map (Equiv.swap (Sum.inr (i, 0)) (Sum.inr (i, 1))) := fun m => by
        rw [List.map_map]
        exact List.map_congr_left fun x _ =>
          (Equiv.swap_apply_of_ne_of_ne Sum.inl_ne_inr Sum.inl_ne_inr).symm
      exact SiteKind.SameLegs.of_eq _ (e (D.legs s))
    · have e : List.Perm ([Sum.inr (j, 0), Sum.inr (j, 1)] : List (D.L ⊕ Fin n × Fin 2))
          ([Sum.inr (j, 0), Sum.inr (j, 1)].map
            (Equiv.swap (Sum.inr (i, 0)) (Sum.inr (i, 1)))) := by
        by_cases hj : j = i
        · subst hj
          simpa using List.Perm.swap _ _ _
        · rw [List.map_cons, List.map_cons, List.map_nil,
            Equiv.swap_apply_of_ne_of_ne (by simp [hj]) (by simp [hj]),
            Equiv.swap_apply_of_ne_of_ne (by simp [hj]) (by simp [hj])]
      exact e

/-- A cut moved to another half-edge of its vertex, when what is glued respects link relations. -/
theorem cutValue_update_slot
    (hz : ∀ σ : Equiv.Perm (Fin n), GaussianParts.recolourHom (k := k) σ z = z)
    {Λ : TangleSpace k (cutKinds κ n SiteKind.circledAsterisk) →ₗ[k] TangleSpace k κ}
    (hΛ : ∀ F : TangleDiagram (S ⊕ Colour n), Λ (of k _ F) = cutPairing k κ (of k _ F) z)
    (hl : l.Nodup) {i : Fin n} (hi : i ∈ l) {v : D.V} {a : Fin 3} (hc : c i = Sum.inl (v, a))
    (b : Fin 3) :
    cutValue k κ D (Function.update c i (Sum.inl (v, b))) hl z = cutValue k κ D c hl z := by
  have hp : l.Perm (i :: l.erase i) := List.perm_cons_erase hi
  have hl' : (i :: l.erase i).Nodup := hp.nodup_iff.mp hl
  have hi' : i ∉ l.erase i := hl.not_mem_erase
  have key : ∀ b : Fin 3, D.graph.cut (Function.update c i (Sum.inl (v, b))) (i :: l.erase i) =
      (D.graph.cut c (l.erase i)).conj
        (Equiv.swap (Sum.inl (v, b)) (Sum.inr (Sum.inr (i, 0)))) := fun b => by
    have hc' : ∀ j ∈ l.erase i, Function.update c i (Sum.inl (v, b)) j = c j := fun j hj =>
      Function.update_of_ne (fun e : j = i => hi' (e ▸ hj)) _ _
    rw [cut_cons, cutSwap, Function.update_self, cut_congr _ hc']
    rfl
  have zero : ∀ b : Fin 3, cutValue k κ D (Function.update c i (Sum.inl (v, b))) hl z =
      cutValue k κ D (Function.update c i (Sum.inl (v, 0))) hl z := fun b => by
    rw [← cutValue_perm hz hl hl' hp, ← cutValue_perm hz hl hl' hp, cutValue, cutValue, ← hΛ, ← hΛ]
    refine congrArg Λ ?_
    have h0 := (D.cutDiagram (Function.update c i (Sum.inl (v, 0))) hl').linked_leg
    have hb := (D.cutDiagram (Function.update c i (Sum.inl (v, b))) hl').linked_leg
    have hab : (Sum.inr (i, 0) : D.L ⊕ Fin n × Fin 2) ≠ Sum.inr (i, 1) := by simp
    have hlegs : ∀ x : D.L ⊕ Fin n × Fin 2, x ∈ [Sum.inr (i, (0 : Fin 2)), Sum.inr (i, 1)] ↔
        x = Sum.inr (i, 0) ∨ x = Sum.inr (i, 1) := by simp
    rw [cutDiagram_eq_withGraph hl hl' (key b) (key b ▸ hb),
      cutDiagram_eq_withGraph hl hl' (key 0) (key 0 ▸ h0)]
    exact of_withGraph_cut_slot (k := k) (κ := cutKinds κ n SiteKind.circledAsterisk)
      (D.cutDiagram c hl) (s := Sum.inr i) rfl hab hlegs (D.graph.cut_pair_new c hi' 0) b _ _
  rw [zero, ← zero a, ← hc, Function.update_eq_self]

end Jacobi

end
