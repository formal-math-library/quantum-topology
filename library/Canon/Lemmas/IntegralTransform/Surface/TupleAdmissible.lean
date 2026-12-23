import Canon.Lemmas.InfinityCat.SpanDiagram.TupleExchange
import Canon.Lemmas.InfinityCat.SpanDiagram.UniversalSquares
import Canon.Lemmas.IntegralTransform.Surface.ChainTuples

/-!
# Admissibility of the diagrams of tuples of a chain

Let `F` be entrywise on tuples, with right adjoints at all maps of entries.  The diagram of tuples
of a diagram on the entries of a chain is admissible for `F` when, for indices `l' ≤ l ≤ b ≤ b'`
and each position at `b'`, the square of the entries over that position keeps universal arrows.

## Main results

* `IntegralTransform.Surface.isAdmissible_tupleDiagram`
-/

universe u

open CategoryTheory Opposite InfinityCat InfinityCat.PointedTuple Simplicial

noncomputable section

namespace IntegralTransform.Surface

variable {N : ℕ} {V : Fin (N + 1) ⥤ FinPtd.{u + 1}} {D : Type (u + 1)} [Category.{u} D]
  (E : (ChainEntry V)ᵒᵖ ⥤ D) {F : PointedTuple D ⥤ SSet.{u}}

/-- The backward legs of the diagram of a chain fix positions. -/
theorem fixesPositions_tupleDiagram {x x' : SpanShape.{u} N} (φ : x ⟶ x')
    (e : x.last = x'.last) : FixesPositions ((tupleDiagram E).map φ) :=
  ⟨congrArg V.obj e,
    (congrArg V.map (Subsingleton.elim (homOfLE (leOfHom φ).2) (eqToHom e))).trans
      (eqToHom_map V e)⟩

/-- **The diagram of tuples of a chain is admissible** when the squares over single positions keep
universal arrows. -/
theorem isAdmissible_tupleDiagram (hF : IsEntrywise F)
    (hadj : ∀ {A' A : D} (k : A' ⟶ A), hF.EntryHasRightAdjoint k)
    (hsq : ∀ {l' l b b' : Fin (N + 1)} (h : l' ≤ l) (h₁ : l ≤ b) (h₂ : b ≤ b')
      (j : Fin (V.obj b').card) {m : ℕ} (σ : Fin m → Fin (V.obj b).card)
      (_ : Function.Injective σ) (_ : ∀ a, V.map (homOfLE h₂) (σ a) = some j)
      (_ : ∀ i, V.map (homOfLE h₂) i = some j → ∃ a, σ a = i)
      (hl : ∀ a, (⟨l, b, h₁, σ a⟩ : ChainEntry V) ≤ ⟨l', b, h.trans h₁, σ a⟩)
      (hq : (⟨l, b', h₁.trans h₂, j⟩ : ChainEntry V) ≤ ⟨l', b', h.trans (h₁.trans h₂), j⟩)
      (hf : ∀ a, (⟨l, b, h₁, σ a⟩ : ChainEntry V) ≤ ⟨l, b', h₁.trans h₂, j⟩)
      (hf' : ∀ a, (⟨l', b, h.trans h₁, σ a⟩ : ChainEntry V) ≤
        ⟨l', b', h.trans (h₁.trans h₂), j⟩),
      KeepsHomUniversal (F.map (entries fun a => E.map (homOfLE (hl a)).op))
        (entryMap F (E.map (homOfLE hq).op))
        (F.map (collapse fun a => E.map (homOfLE (hf a)).op))
        (F.map (collapse fun a => E.map (homOfLE (hf' a)).op))) :
    SpanShape.IsAdmissible F (tupleDiagram E) := by
  have := fun T => hF.quasicategory T
  let G : SpanShape.{u} N ⥤ PointedTuple D := tupleDiagram E
  have hfix := fun {x x' : SpanShape.{u} N} (φ : x ⟶ x') e => fixesPositions_tupleDiagram E φ e
  have hterm : ∀ {x x' : SpanShape.{u} N} (h : x ≤ x'), x.last = x'.last →
      HasTerminalArrows (F.map (G.map (homOfLE h))) :=
    fun h e => hF.hasTerminalArrows_map (hfix (homOfLE h) e) fun _ _ _ => hadj _
  refine ⟨hterm, fun {x x' y y'} hx hy h h' e₁ e₂ e₃ e₄ c α hc hα => ?_⟩
  have w : G.map (homOfLE h) ≫ G.map (homOfLE hy) = G.map (homOfLE hx) ≫ G.map (homOfLE h') :=
    (G.map_comp _ _).symm.trans ((congrArg G.map (Subsingleton.elim _ _)).trans (G.map_comp _ _))
  refine KeepsHomUniversal.isTerminalArrow ?_ (hterm hx e₁) (hterm hy e₂) ?_ hc hα
  · refine hF.keepsHomUniversal_of_fibres (hfix (homOfLE hx) e₁) (hfix (homOfLE hy) e₂) w
      fun i j hij {m} s s' hs hr hbs hr' => ?_
    obtain ⟨l, b, h₁⟩ := x
    obtain ⟨l', b₁, h₁'⟩ := x'
    obtain ⟨lY, b', hY⟩ := y
    obtain ⟨lY', b₁', hY'⟩ := y'
    change b = b₁ at e₁
    change b' = b₁' at e₂
    change l = lY at e₃
    change l' = lY' at e₄
    subst e₁ e₂ e₃ e₄
    obtain rfl : i = j := by
      have : (V.map (𝟙 b')) i = some j := hij
      rw [V.map_id] at this
      exact Option.some.inj this
    obtain rfl : s = s' := funext fun a => by
      have : (V.map (𝟙 b)) (s a) = some (s' a) := hbs a
      rw [V.map_id] at this
      exact Option.some.inj this
    exact hsq hx.1 h₁ h.2 i s hs (fun a => (hr _).2 ⟨a, rfl⟩) (fun i' hi' => (hr i').1 hi')
      (fun a => ⟨hx.1, le_rfl, hbs a⟩) ⟨hx.1, le_rfl, hij⟩
      (fun a => ⟨le_rfl, h.2, (hr _).2 ⟨a, rfl⟩⟩) (fun a => ⟨le_rfl, h.2, hr' a⟩)
  · exact (F.map_comp _ _).symm.trans ((congrArg F.map w.symm).trans (F.map_comp _ _))

end IntegralTransform.Surface
