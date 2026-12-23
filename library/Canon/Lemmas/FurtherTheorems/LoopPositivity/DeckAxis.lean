/-
A deck transformation shifts some edge of every lifted triangulation along its axis.
-/
import Canon.Lemmas.MarkedSurface.BandGraph.LoopPathExists

/-!
# The edges across the axis of a deck transformation

A deck transformation without fixed cusps translates some lifted triangle along a chain of triangles
that does not turn back.  The sides that the chain crosses are nested, so the first of them and its
translate are disjoint, the ends of the translate lying between its own in the same order.

## Main results

* `FurtherTheorems.LoopPositivity.exists_isEdge_shifted`.
-/

open FareySet FareySet.IdealTriangulation

namespace FurtherTheorems.LoopPositivity

variable {S G C E ι : Type*} [TopologicalSpace S] [TopologicalSpace E] [Group G] [CircularOrder C]
  [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}

/-- **An edge across the axis.**  A deck transformation other than the identity moves some edge
`a b` of every lifted triangulation to one side, so that `a`, its translate, the translate of `b`
and `b` follow each other, when no cusp lies over a puncture. -/
theorem exists_isEdge_shifted (V : FareySet.IdealTriangulation G p cusp ι)
    (hp : ∀ c : C, ¬ IsPunctureCusp G c) {g : G} (hg : g ≠ 1) :
    ∃ a b, V.IsEdge s(a, b) ∧ sbtw a (g • a) (g • b) ∧ sbtw (g • b) b a := by
  obtain ⟨m, T₀, π, h1, h2, h3, h4, -⟩ := V.exists_surface
  have hπ : IsCornerMap G V.label T₀.side π := ⟨h1, h2, h3, h4⟩
  obtain ⟨x₀, -⟩ := V.exists_three
  obtain ⟨X₁, hX₁⟩ := exists_isLiftedFace hπ (π (x₀, x₀, x₀)).1
  obtain ⟨n, fc, cl, ex, en, hn, -, hf, hlast, hstep, hturn, hwrap⟩ :=
    exists_periodic_chain hπ hg hX₁
  have hfix : ∀ c : C, g • c ≠ c := fun c hc => hp c ⟨g, hg, hc⟩
  -- the side left at each step, the last one being the translate of the first
  let e : ℕ → Fin 3 := fun i => if i < n then ex i else ex 0
  have he : ∀ i, i < n → e i = ex i := fun i hi => if_pos hi
  have hen : e n = ex 0 := if_neg (lt_irrefl n)
  have hne : ∀ i, i < n → en i ≠ e (i + 1) := fun i hi => by
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with h | h
    · rw [he (i + 1) h]
      exact hturn i h
    · rw [show i + 1 = n from h, hen]
      rwa [show i = n - 1 by omega]
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw (cl 0 (ex 0))
  have hfin : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ b = a + 2 := by decide
  have hadd : ∀ a : Fin 3, a + 1 + 1 = a + 2 ∧ a + 2 + 1 = a := by decide
  have key : ∀ i ≤ n, cl i (e i) < cl i (e i + 1) ∧ cl i (e i + 1) ≤ cl 0 (ex 0 + 1) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [he 0 hn]
      exact ⟨lt_of_le_of_ne (hbot _) ((hf 0 (Nat.zero_le _)).ne _), le_rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨i1, i2⟩ := ih (by omega)
      rw [he i (by omega)] at i1 i2
      obtain ⟨-, -, s1, s2⟩ := hstep i (by omega)
      have hc := ((hf (i + 1) hi) (en i)).1.1
      rw [s1, s2, hL] at hc
      rcases hfin _ _ (hne i (by omega)) with h | h <;> rw [h]
      · rw [(hadd _).1, s2]
        exact ⟨by grind, by grind⟩
      · rw [(hadd _).2, s1]
        exact ⟨by grind, by grind⟩
  obtain ⟨k1, k2⟩ := key n le_rfl
  simp only [hen, hlast] at k1 k2
  have f1 := hfix (cl 0 (ex 0))
  have f2 := hfix (cl 0 (ex 0 + 1))
  have b1 := lt_of_le_of_ne (hbot (g • cl 0 (ex 0))) f1.symm
  have b2 := lt_of_le_of_ne k2 f2
  refine ⟨cl 0 (ex 0), cl 0 (ex 0 + 1), ((hf 0 (Nat.zero_le _)) (ex 0)).1.2.1, ?_, ?_⟩
  · rw [hL]
    exact Or.inl ⟨b1, k1⟩
  · rw [hL]
    exact Or.inr (Or.inr ⟨b1.trans k1, b2⟩)

end FurtherTheorems.LoopPositivity
