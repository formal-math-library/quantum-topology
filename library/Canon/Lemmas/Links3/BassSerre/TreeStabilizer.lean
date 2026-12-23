/-
Orbits and stabilizers for the action of the fundamental group on the Bass–Serre tree.
-/
import Canon.Lemmas.Links3.BassSerre.Tree

/-!
# Orbits and stabilizers on the Bass–Serre tree

* `Published3.BassSerre.exists_smul_eq_iff`: the orbits of the vertices.
* `Published3.BassSerre.smul_vertex_iff`, `Published3.BassSerre.smul_edge_iff`: the groups of the
  vertices and edges are the stabilizers.
-/

universe u

namespace Published3.BassSerre

variable {Γ : BassSerre.GraphOfGroups.{u}} {T : Set Γ.E}

/-- The orbits of the vertices are the vertices of the graph of groups. -/
theorem exists_smul_eq_iff (x y : TreeVertex T) :
    (∃ g : FundamentalGroup Γ T, g • x = y) ↔ x.1 = y.1 := by
  constructor
  · rintro ⟨g, rfl⟩
    rfl
  · obtain ⟨v, x⟩ := x
    obtain ⟨w, y⟩ := y
    rintro rfl
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (FundamentalGroup Γ T) x y
    exact ⟨g, rfl⟩

/-- The group of a vertex is the stabilizer of its coset. -/
theorem smul_vertex_iff (v : Γ.V) (g : FundamentalGroup Γ T) :
    g • (⟨v, (1 : FundamentalGroup Γ T)⟩ : TreeVertex T) = ⟨v, (1 : FundamentalGroup Γ T)⟩ ↔
      ∃ h, ofVertex T v h = g := by
  constructor
  · intro h
    rw [← mk_eq_smul] at h
    have := QuotientGroup.eq.1 (eq_of_heq (Sigma.ext_iff.1 h).2).symm
    rwa [inv_one, one_mul] at this
  · rintro ⟨h, rfl⟩
    exact ofVertex_smul v h

theorem smul_tail (e : Γ.E) (g : FundamentalGroup Γ T) :
    g • (⟨Γ.tail e, (1 : FundamentalGroup Γ T)⟩ : TreeVertex T) = edgeTail T e g :=
  (mk_eq_smul _ g).symm

theorem smul_head (e : Γ.E) (g : FundamentalGroup Γ T) :
    g • (⟨Γ.head e, stableLetter T (e, true)⟩ : TreeVertex T) = edgeHead T e g :=
  rfl

/-- The translates of the edges from the coset of `1` to the coset of `t_e`. -/
theorem smul_translate (e : Γ.E) (g : FundamentalGroup Γ T) :
    s(g • (⟨Γ.tail e, (1 : FundamentalGroup Γ T)⟩ : TreeVertex T),
      g • stableLetter T (e, true) • ⟨Γ.head e, (1 : FundamentalGroup Γ T)⟩) =
      s(edgeTail T e g, edgeHead T e g) := by
  rw [smul_tail, ← mk_eq_smul, smul_head]

/-- The group of an edge is the stabilizer of the edge. -/
theorem smul_edge_iff (hT : IsMaximalTree Γ.tail Γ.head T) (e : Γ.E) (g : FundamentalGroup Γ T) :
    (g • (⟨Γ.tail e, (1 : FundamentalGroup Γ T)⟩ : TreeVertex T) =
        ⟨Γ.tail e, (1 : FundamentalGroup Γ T)⟩ ∧
      g • (⟨Γ.head e, stableLetter T (e, true)⟩ : TreeVertex T) =
        ⟨Γ.head e, stableLetter T (e, true)⟩) ↔
      ∃ c, ofVertex T (Γ.tail e) (Γ.α e c) = g := by
  rw [← one_smul (FundamentalGroup Γ T) (⟨Γ.tail e, (1 : FundamentalGroup Γ T)⟩ : TreeVertex T),
    ← one_smul (FundamentalGroup Γ T) (⟨Γ.head e, stableLetter T (e, true)⟩ : TreeVertex T),
    smul_smul, smul_smul, mul_one, smul_tail, smul_tail, smul_head, smul_head]
  constructor
  · rintro ⟨h3, h4⟩
    have := (edge_eq hT (congrArg₂ (fun x y => s(x, y)) h3 h4).symm).2
    rwa [inv_one, one_mul] at this
  · rintro ⟨c, rfl⟩
    have := edge_congr (T := T) (e := e) (g := 1) (g' := ofVertex T (Γ.tail e) (Γ.α e c))
      (by rw [inv_one, one_mul]; exact ⟨c, rfl⟩)
    exact ⟨this.1.symm, this.2.symm⟩

end Published3.BassSerre
