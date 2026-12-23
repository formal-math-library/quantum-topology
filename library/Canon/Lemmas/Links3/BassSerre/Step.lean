/-
The neighbours of a vertex of the Bass–Serre tree.
-/
import Canon.Lemmas.Links3.BassSerre.TreeStabilizer
import Canon.Lemmas.Links3.BassSerre.VertexGroup
import Canon.Published3.BassSerre.NormalWord

/-!
# The neighbours of a vertex of the Bass–Serre tree

* `Published3.BassSerre.existsUnique_rep`: every element `g g_y` of the fundamental group, for an
  edge `y` and an element `g` of the group of the vertex where it begins, has the form `s g_y h`
  with exactly one representative `s` and with `h` in the image of the group of the edge.
* `Published3.BassSerre.exists_step`, `Published3.BassSerre.step_injective`: the neighbours of the
  coset of `1` are given by the edges with representatives.
-/

universe u

namespace Published3.BassSerre

variable {Γ : BassSerre.GraphOfGroups.{u}} (T : Set Γ.E)

/-- The letter of an edge with a direction conjugates one copy of the edge group to the other. -/
theorem edgeHom_mul_stableLetter (e : Γ.E) (b : Bool) (c : Γ.edgeGroup e) :
    ofVertex T _ (edgeHom (e, b) c) * stableLetter T (e, b) =
      stableLetter T (e, b) * ofVertex T _ (edgeHom (e, !b) c) := by
  have h := mul_inv_eq_iff_eq_mul.1 (stableLetter_mul T e c)
  cases b
  · show ofVertex T _ (Γ.ω e c) * (stableLetter T (e, true))⁻¹ =
      (stableLetter T (e, true))⁻¹ * ofVertex T _ (Γ.α e c)
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq, h]
  · exact h.symm

/-- Every element `g g_y` has the form `s g_y h` with exactly one representative `s` and with `h` in
the image of the group of the edge. -/
theorem existsUnique_rep {T : Set Γ.E} (hT : IsMaximalTree Γ.tail Γ.head T) (S : Transversal Γ)
    (e : Γ.E) (b : Bool) (g : Γ.vertexGroup (source (e, b))) :
    ∃! s, s ∈ S.rep (e, b) ∧ ∃ c, ofVertex T _ g * stableLetter T (e, b) =
      ofVertex T _ s * stableLetter T (e, b) * ofVertex T _ (edgeHom (e, !b) c) := by
  have h : ∀ s, (∃ c, ofVertex T _ g * stableLetter T (e, b) =
      ofVertex T _ s * stableLetter T (e, b) * ofVertex T _ (edgeHom (e, !b) c)) ↔
      s⁻¹ * g ∈ (edgeHom (e, b)).range := fun s => by
    refine exists_congr fun c => ?_
    rw [mul_assoc, ← edgeHom_mul_stableLetter, ← mul_assoc, mul_left_inj, ← map_mul,
      (ofVertex_injective hT _).eq_iff, eq_inv_mul_iff_mul_eq, eq_comm]
  simp only [h]
  obtain ⟨s, hs, hu⟩ := Subgroup.isComplement_iff_existsUnique_inv_mul_mem.1
    (S.isComplement (e, b)) g
  exact ⟨s, ⟨s.2, hs⟩, fun s' hs' => congrArg Subtype.val (hu ⟨s', hs'.1⟩ hs'.2)⟩

variable (Γ) in
/-- An edge with a direction and an element of the group of the vertex where it begins. -/
abbrev Step : Type u :=
  Σ d : Γ.E × Bool, Γ.vertexGroup (source d)

/-- The element `s g_y` of the fundamental group. -/
def Step.val (x : Step Γ) : FundamentalGroup Γ T :=
  ofVertex T _ x.2 * stableLetter T x.1

/-- The vertex of the Bass–Serre tree where a step from the coset of `1` ends. -/
def Step.vert (x : Step Γ) : TreeVertex T :=
  ⟨target x.1, x.val T⟩

/-- The element `g` for the edge `g G_e` of a step. -/
def Step.edgeElement : Step Γ → FundamentalGroup Γ T
  | ⟨(_, true), s⟩ => ofVertex T _ s
  | ⟨(e, false), s⟩ => ofVertex T _ s * (stableLetter T (e, true))⁻¹

theorem mk_ofVertex (v : Γ.V) (g : Γ.vertexGroup v) : (⟨v, ofVertex T v g⟩ : TreeVertex T) =
    ⟨v, (1 : FundamentalGroup Γ T)⟩ := by
  rw [mk_eq_smul, ofVertex_smul]

variable {T}

theorem Step.edge_eq (x : Step Γ) :
    s((⟨source x.1, (1 : FundamentalGroup Γ T)⟩ : TreeVertex T), x.vert T) =
      s(edgeTail T x.1.1 (x.edgeElement T), edgeHead T x.1.1 (x.edgeElement T)) := by
  obtain ⟨⟨e, _ | _⟩, s⟩ := x
  · rw [Sym2.eq_swap]
    refine congrArg₂ (fun x y => s(x, y)) rfl ?_
    rw [edgeHead, edgeElement, inv_mul_cancel_right]
    exact (mk_ofVertex T _ s).symm
  · exact congrArg₂ (fun x y => s(x, y)) (mk_ofVertex T _ s).symm rfl

/-- Two representatives of one coset are equal. -/
theorem Transversal.eq_of_mem (S : Transversal Γ) {d : Γ.E × Bool} {s s' : Γ.vertexGroup (source d)}
    (hs : s ∈ S.rep d) (hs' : s' ∈ S.rep d) (h : s⁻¹ * s' ∈ (edgeHom d).range) : s = s' := by
  have := (Subgroup.isComplement_iff_existsUnique_inv_mul_mem.1 (S.isComplement d) s').unique
    (y₁ := ⟨s, hs⟩) (y₂ := ⟨s', hs'⟩) h (by rw [inv_mul_cancel]; exact OneMemClass.one_mem _)
  exact congrArg Subtype.val this

/-- A step is determined by its two ends. -/
theorem step_injective (hT : IsMaximalTree Γ.tail Γ.head T) (S : Transversal Γ) {x x' : Step Γ}
    (hx : x.2 ∈ S.rep x.1) (hx' : x'.2 ∈ S.rep x'.1) (hs : source x.1 = source x'.1)
    (h : x.vert T = x'.vert T) : x = x' := by
  have h1 : s(edgeTail T x.1.1 (x.edgeElement T), edgeHead T x.1.1 (x.edgeElement T)) =
      s(edgeTail T x'.1.1 (x'.edgeElement T), edgeHead T x'.1.1 (x'.edgeElement T)) := by
    rw [← Step.edge_eq, ← Step.edge_eq, h, hs]
  obtain ⟨he, h2⟩ := edge_eq hT h1
  obtain ⟨⟨e, b⟩, s⟩ := x
  obtain ⟨⟨e', b'⟩, s'⟩ := x'
  obtain rfl : e' = e := he
  have hne := edgeTail_ne_edgeHead hT e' (Step.edgeElement T ⟨(e', b), s⟩)
  have h3 := edge_congr h2
  rcases b <;> rcases b'
  · obtain ⟨c, hc⟩ := h2
    refine congrArg (Sigma.mk _) (S.eq_of_mem hx hx' ⟨c, ofVertex_injective hT _ ?_⟩)
    have h4 : stableLetter T (e', true) * ofVertex T _ (Γ.ω e' c) * (stableLetter T (e', true))⁻¹ =
        stableLetter T (e', true) * ofVertex T _ (s⁻¹ * s') * (stableLetter T (e', true))⁻¹ :=
      (stableLetter_mul T e' c).trans (hc.trans (by simp [Step.edgeElement, mul_assoc]))
    exact mul_left_cancel (mul_right_cancel h4)
  · exact absurd (h.trans h3.2.symm) hne
  · exact absurd (h3.1.trans h.symm) hne
  · obtain ⟨c, hc⟩ := h2
    exact congrArg (Sigma.mk _) (S.eq_of_mem hx hx'
      ⟨c, ofVertex_injective hT _ (hc.trans (by simp [Step.edgeElement]))⟩)

/-- A representative of the coset of an element. -/
theorem Transversal.exists_rep (S : Transversal Γ) (d : Γ.E × Bool) (g : Γ.vertexGroup (source d)) :
    ∃ s ∈ S.rep d, ∃ c, s * edgeHom d c = g := by
  obtain ⟨s, ⟨c, hc⟩, -⟩ :=
    Subgroup.isComplement_iff_existsUnique_inv_mul_mem.1 (S.isComplement d) g
  exact ⟨s, s.2, c, by rw [hc, mul_inv_cancel_left]⟩

/-- The neighbours of the coset of `1` are the ends of steps. -/
theorem exists_step (hT : IsMaximalTree Γ.tail Γ.head T) (S : Transversal Γ) {v : Γ.V}
    {z : TreeVertex T} (h : (tree T).Adj ⟨v, (1 : FundamentalGroup Γ T)⟩ z) :
    ∃ x : Step Γ, source x.1 = v ∧ x.2 ∈ S.rep x.1 ∧ x.vert T = z := by
  obtain ⟨e, g, h⟩ := (tree_adj_iff hT _ _).1 h
  rcases Sym2.eq_iff.1 h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · obtain rfl : v = Γ.tail e := congrArg Sigma.fst h1
    obtain ⟨j, hj⟩ := QuotientGroup.eq.1 (eq_of_heq (Sigma.ext_iff.1 h1).2)
    rw [inv_one, one_mul] at hj
    obtain ⟨s, hs, c, rfl⟩ := S.exists_rep (e, true) j
    refine ⟨⟨(e, true), s⟩, rfl, hs, ?_⟩
    refine (edge_congr (T := T) (e := e) (g := ofVertex T _ s) (g' := g) ⟨c, ?_⟩).2
    have h2 := map_mul (ofVertex T (source (e, true))) s (edgeHom (e, true) c)
    exact eq_inv_mul_of_mul_eq (h2.symm.trans hj)
  · obtain rfl : v = Γ.head e := congrArg Sigma.fst h1
    obtain ⟨j, hj⟩ := QuotientGroup.eq.1 (eq_of_heq (Sigma.ext_iff.1 h1).2)
    rw [inv_one, one_mul] at hj
    obtain ⟨s, hs, c, rfl⟩ := S.exists_rep (e, false) j
    refine ⟨⟨(e, false), s⟩, rfl, hs, ?_⟩
    refine (edge_congr (T := T) (e := e) (g := ofVertex T _ s * (stableLetter T (e, true))⁻¹)
      (g' := g) ⟨c, ?_⟩).1
    have h2 := map_mul (ofVertex T (source (e, false))) s (edgeHom (e, false) c)
    have h3 : g = ofVertex T _ s * ofVertex T _ (Γ.ω e c) * (stableLetter T (e, true))⁻¹ :=
      eq_mul_inv_of_mul_eq (hj.symm.trans h2)
    rw [h3, MonoidHom.comp_apply, ← stableLetter_mul]
    simp [mul_assoc]

end Published3.BassSerre
