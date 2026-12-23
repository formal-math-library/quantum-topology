/-
A layered chain exact on one side keeps twisted tilde complexes of links from being exact.
-/
import Canon.Lemmas.FloerLinks.Detection.LayerCount.TwistedLayer
import Canon.Lemmas.FloerLinks.Detection.Layers.LinkCount
import Canon.Lemmas.FloerLinks.Detection.Layers.Nonvanishing

/-!
# Twisted non-vanishing from a layered chain

The levels of a layered system refine all states of a diagram, of any number of components, down
to its top states (`Grid.Diagram.IsLayeredSystem.refinesTo_levelTopStates`).  So a layered chain
of squares on the curve of a diagram, exact on one side of its signs, keeps every twisted tilde
complex of the diagram from being exact
(`FloerLinks.Detection.not_twistedTildeVanishes_of_isExactSide`), and one such chain on a
diagram of a link that is not split gives twisted non-vanishing for the link
(`FloerLinks.Detection.twistedNonvanishing_of_isExactSide`).
-/

open scoped Manifold

namespace Grid.Diagram

variable {n : ℕ} {ι : Type*} [Fintype ι] {G : Diagram n} {T : ι → RectB n} {σ : ι → ℤˣ}
  {a : ι → ℤ} {lev : ι → ℕ}

/-- The levels below `j` refine the decorations and all states to their cells and top states. -/
theorem IsLayeredSystem.refinesTo_levelTopStates (h : G.IsLayeredSystem T σ a lev) (j : ℕ) :
    G.RefinesTo G.markCells Set.univ (layeredCells G T lev j) (levelTopStates T σ lev j) := by
  induction j with
  | zero =>
    rw [levelTopStates_zero, show layeredCells G T lev 0 = G.markCells by simp [layeredCells]]
    exact .refl
  | succ j ih =>
    obtain ⟨r, T', σ', a', hL, hcells, hstates⟩ := h.exists_level_isLayer j
    rw [← hcells, ← hstates]
    exact .layer T' σ' a' ih hL

end Grid.Diagram

namespace FloerLinks.Detection

open Grid Grid.Cubical Metric

variable {k : Type*} [Field k] {n : ℕ} {ι : Type*} [Fintype ι] {cols rows : Fin n → Vertex}
  {G : Grid.Diagram n} {S : Finset Vertex} {next : Equiv.Perm Vertex} {sq : ι → Square}
  {τ : ι → ℤˣ} {a : ι → ℤ} {lev : ι → ℕ} {lo hi : Vertex}

/-- **A layered chain exact on one side forbids vanishing twists**: for the diagram of a curve of
any number of circles, the twisted tilde homology vanishes for no pairings. -/
theorem not_twistedTildeVanishes_of_isExactSide (h : Records G cols rows S next)
    (hcv : IsCurve S next) (hc : IsLayeredChain S next sq τ a lev) (hsq : Function.Injective sq)
    (hlt : lo.x < hi.x ∧ lo.y < hi.y ∧ lo.z < hi.z) (hbox : ∀ v ∈ S, v ∈ box lo hi)
    (hinner : ∀ t, (sq t).IsInner lo hi)
    (hused : ∀ v ∈ S, v.level % 2 = 1 → ∃ t, (sq t).IsRowEnd v)
    (hside : IsExactSide lo hi sq τ) {l : ℕ} (e : G.Component ≃ Fin l) (w : Fin l → k) :
    ¬ TwistedTildeVanishes G e w := by
  classical
  obtain ⟨T, σ, a', hsys, hcount⟩ :=
    h.exists_isLayeredSystem_sum_sign_ne_zero hcv hc hsq hlt hbox hinner hused hside
  have hlev : ∀ t, lev t < Finset.univ.sup lev + 1 := fun t =>
    Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ t))
  have href := hsys.refinesTo_levelTopStates (Finset.univ.sup lev + 1)
  rw [levelTopStates_eq_topStates T σ lev hlev] at href
  exact not_twistedTildeVanishes_of_refinesTo (fun _ _ => Iff.rfl) href hcount e w

/-- **Twisted non-vanishing from a layered chain**: a link has twisted non-vanishing when, if it
has at least two components and is not split, some diagram of it records a curve with a layered
chain of distinct squares that is exact on one side of its signs. -/
theorem twistedNonvanishing_of_isExactSide {k : Type} [Field k] {l : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : 2 ≤ l → ¬ IsSplit L → ∃ (m : ℕ) (G₁ : Grid.Diagram m) (cols rows : Fin m → Vertex)
      (S : Finset Vertex) (next : Equiv.Perm Vertex) (r : ℕ) (sq : Fin r → Square)
      (τ : Fin r → ℤˣ) (a : Fin r → ℤ) (lev : Fin r → ℕ) (lo hi : Vertex),
      G₁.Presents L ∧ Records G₁ cols rows S next ∧ IsCurve S next ∧
        IsLayeredChain S next sq τ a lev ∧ Function.Injective sq ∧
        (lo.x < hi.x ∧ lo.y < hi.y ∧ lo.z < hi.z) ∧ (∀ v ∈ S, v ∈ box lo hi) ∧
        (∀ t, (sq t).IsInner lo hi) ∧ (∀ v ∈ S, v.level % 2 = 1 → ∃ t, (sq t).IsRowEnd v) ∧
        IsExactSide lo hi sq τ) :
    TwistedNonvanishing k L :=
  twistedNonvanishing_of_exists_presents fun hl hs => by
    obtain ⟨m, G₁, cols, rows, S, next, r, sq, τ, a, lev, lo, hi, hG, h₁, h₂, h₃, h₄, h₅, h₆, h₇,
      h₈, h₉⟩ := h hl hs
    exact ⟨m, G₁, hG,
      fun e w => not_twistedTildeVanishes_of_isExactSide h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ e w⟩

end FloerLinks.Detection
