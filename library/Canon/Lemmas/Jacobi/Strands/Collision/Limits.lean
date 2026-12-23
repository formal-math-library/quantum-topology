/-
Limits of the holonomy on tight lines and on lines that go far away.
-/
import Canon.Lemmas.Jacobi.Strands.Collision.Far
import Canon.Lemmas.Jacobi.Strands.Collision.Moves
import Canon.Lemmas.Jacobi.Strands.Collision.Tight
import Canon.Lemmas.Jacobi.Strands.Symmetry.OneLine

/-!
# Limits of the holonomy

Lines that move together give the holonomy of the merged feet.  Lines that go far away, one by one or not at all, give the cabling
of the holonomy of the lines that stay.

## Main results

* `Jacobi.Strands.termTendsto_tight`
* `Jacobi.Strands.termTendsto_far`
-/

open MeasureTheory Set Filter
open scoped Topology Classical

noncomputable section

namespace Jacobi.Strands

variable {n n' : ℕ}

/-- Iterated integrals of densities that agree on the entries of the list. -/
theorem iterated_congr {ι : Type*} {X : ι → Type*} [∀ i, MeasureSpace (X i)]
    {g π g' π' : ∀ i, X i → ℝ} {L : List ι} (h : ∀ i ∈ L, g i = g' i ∧ π i = π' i) (a b : ℝ) :
    iterated g π L a b = iterated g' π' L a b := by
  induction L generalizing a with
  | nil => rfl
  | cons i L ih =>
    obtain ⟨hg, hπ⟩ := h i (List.mem_cons_self ..)
    simp only [iterated, hg, hπ, ih fun j hj => h j (List.mem_cons_of_mem _ hj)]

/-- A list with a density that vanishes has integral zero. -/
theorem iterated_eq_zero_of_mem {ι : Type*} {X : ι → Type*} [∀ i, MeasureSpace (X i)]
    {g π : ∀ i, X i → ℝ} {L : List ι} {i : ι} (hi : i ∈ L) (h : g i = 0) (a b : ℝ) :
    iterated g π L a b = 0 := by
  induction L generalizing a with
  | nil => simp at hi
  | cons j L ih =>
    rcases List.mem_cons.1 hi with rfl | hi
    · simp [iterated, h]
    · simp [iterated, ih hi]

/-- Only the feet of the lines with legs matter. -/
theorem pieceDensity_congr {p v p' v' : Feet n} (P : Piece n)
    (hp : ∀ l, p (P.col l) = p' (P.col l)) (hv : ∀ l, v (P.col l) = v' (P.col l)) :
    pieceDensity p v P = pieceDensity p' v' P ∧ pieceParameter p v P = pieceParameter p' v' P := by
  have hp' : p ∘ P.col = p' ∘ P.col := funext hp
  have hv' : v ∘ P.col = v' ∘ P.col := funext hv
  have hsys : system p v P.col 0 P.graph = system p' v' P.col 0 P.graph := by
    change system (p ∘ P.col) (v ∘ P.col) id 0 P.graph =
      system (p' ∘ P.col) (v' ∘ P.col) id 0 P.graph
    rw [hp', hv']
  refine ⟨funext fun u => ?_, funext fun u => ?_⟩
  · rw [pieceDensity, pieceDensity, indicator_weightDensity_eq_free p v,
      indicator_weightDensity_eq_free p' v', hsys, hp', hv']
  · rw [pieceParameter, pieceParameter, hsys]

/-- The holonomy converges when its iterated weights do. -/
theorem termTendsto_of_tendsto {α : Type*} {l : Filter α} {p v : α → Feet n} {A B : α → ℝ}
    {x : GradedCompletion (TangleSpace.degreePart ℝ (fun _ : Fin n => SiteKind.interval))}
    (w₀ : List (Piece n) → ℝ)
    (h : ∀ L, Tendsto (fun c => iterated (pieceDensity (p c) (v c)) (pieceParameter (p c) (v c))
      L (A c) (B c)) l (𝓝 (w₀ L)))
    (hx : ∀ d, GradedCompletion.component _ d x =
      ∑ L ∈ (finite_pieceLists (n := n) d).toFinset, w₀ L • (L.map Piece.value).prod) :
    TermTendsto (fun c => holonomy (p c) (v c) (A c) (B c)) l x := fun d φ => by
  simp only [component_holonomy, hx, holonomyTerm, map_sum, map_smul, smul_eq_mul]
  exact tendsto_finsetSum _ fun L _ => (h L).mul_const _

/-- **Lines that move together.** -/
theorem termTendsto_tight (p r v : Feet n) {A B : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hsep : ∀ c ∈ Ioo a b, Separated p v c)
    (hA : Tendsto A (𝓝[>] 0) (𝓝 a)) (hB : Tendsto B (𝓝[>] 0) (𝓝 b))
    (hleft : Separated p v a ∨ Tendsto (fun c => (A c - a) / c) (𝓝[>] 0) atTop)
    (hright : Separated p v b ∨ Tendsto (fun c => (b - B c) / c) (𝓝[>] 0) atTop) :
    TermTendsto (fun c : ℝ => holonomy (p + c • r) v (A c) (B c)) (𝓝[>] 0)
      (holonomy p v a b) :=
  termTendsto_holonomy (v := fun _ => v) (p₀ := p) (v₀ := v)
    (tendsto_iterated_tight p r v hab hsep hA hB hleft hright)

/-- **Lines that go far away.**  The lines over none go away with velocities `q` that differ
between any two of them and from those of the other lines; the others stay. -/
theorem termTendsto_far (f : Fin n' → Option (Fin n)) (p v : Feet n) (p' v' q : Feet n')
    (hp : ∀ x i, f x = some i → p' x = p i) (hv : ∀ x i, f x = some i → v' x = v i)
    (hq : ∀ x, (f x).isSome → q x = 0) (hone : ∀ x y, f x = none → q x = q y → x = y)
    {A B : ℝ → ℝ} {a b : ℝ} (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b)) :
    TermTendsto (fun c : ℝ => holonomy (p' + c • q) v' (A c) (B c)) atTop
      (cable f (holonomy p v a b)) := by
  refine termTendsto_of_tendsto (p := fun c => p' + c • q) (v := fun _ => v')
    (fun L => iterated (liftDensity f p' v') (pieceParameter p' v') L a b) (fun L => ?_) fun d => ?_
  swap
  · rw [component_cable, component_holonomy, strandPull_holonomyTerm_option hp hv]
    rfl
  by_cases hL : ∀ P ∈ L, ∀ k, (f (P.col k)).isSome
  · have e1 : ∀ (c : ℝ) (x y : ℝ),
        iterated (pieceDensity (p' + c • q) v') (pieceParameter (p' + c • q) v') L x y =
          iterated (pieceDensity p' v') (pieceParameter p' v') L x y := fun c x y =>
      iterated_congr (fun P hP => pieceDensity_congr P
        (fun k => by simp [hq _ (hL P hP k)]) fun _ => rfl) x y
    have e2 : iterated (liftDensity f p' v') (pieceParameter p' v') L a b =
        iterated (pieceDensity p' v') (pieceParameter p' v') L a b :=
      iterated_congr (fun P hP => ⟨if_pos (hL P hP), rfl⟩) a b
    simp only [e1, e2]
    exact ((continuous_iterated (isDensityFamily_piece p' v') L).tendsto (a, b)).comp
      (hA.prodMk_nhds hB)
  · push Not at hL
    obtain ⟨P, hP, k, hk⟩ := hL
    rw [iterated_eq_zero_of_mem hP (show liftDensity f p' v' P = 0 from if_neg fun h => hk (h k))]
    by_cases hfar : ∃ k k', q (P.col k) ≠ q (P.col k')
    · exact tendsto_iterated_far (a := a - 1) (b := b + 1) p' q v'
        (hA.eventually (Ici_mem_nhds (by linarith)))
        (hB.eventually (Iic_mem_nhds (by linarith))) ⟨P, hP, hfar⟩
    · push Not at hfar
      have hnone : f (P.col k) = none := Option.not_isSome_iff_eq_none.1 hk
      refine tendsto_const_nhds.congr' (.of_forall fun c => (iterated_eq_zero_of_mem hP ?_ _ _).symm)
      exact pieceDensity_eq_zero_of_oneLine _ _ P fun k' => (hone _ _ hnone (hfar k k')).symm

end Jacobi.Strands

end
