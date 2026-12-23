/-
No triangles of negative index for a family switched near few tuples of holomorphic triangles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.TriangleChain
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.TriangleSquares

/-!
# No mixed triangles for a small switch set

Let the triangles of one diagram solve a regular family scaled towards the complex structure, the
scaling being on only where holomorphic triangles of a second diagram are in shrinking sets and in
a closed set which holds only few tuples of the limit of these sets, or where the family is the
complex structure anyway.  Then no sequence of such triangles has index at most `-1`.

## Main results

* `FloerTheory.BorderedUniqueness.false_of_switched_triangle`: the statement.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Metric Filter HeegaardFloer FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ} {w : Fin m → D.Surface}
  {P₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {F₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hadm : D.IsAdmissible) (hw : ∀ o, w o ∉ ⋃ a, familySet D.curve a)
  (hbase : range D.w ⊆ range w)
  (hP₀ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P₀ k))
  (hF₀ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (P₀ 0) (P₀ 1) (P₀ 2) T F₀)
  (hd₁ : ∀ (g g' : D.Generator i j) (φ : D.DiscClass g g'),
    IsWFree (range ∘ D.curve i) (range ∘ D.curve j) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 0) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
    ∃ ν, 0 ≤ ν ∧ IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ ν)
  (hd₂ : ∀ (g g' : D.Generator j l) (φ : D.DiscClass g g'),
    IsWFree (range ∘ D.curve j) (range ∘ D.curve l) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 1) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
    ∃ ν, 0 ≤ ν ∧ IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ ν)
  (hd₃ : ∀ (g g' : D.Generator i l) (φ : D.DiscClass g g'),
    IsWFree (range ∘ D.curve i) (range ∘ D.curve l) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 2) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
    ∃ ν, 0 ≤ ν ∧ IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ ν)
  {Start : D.Generator i j → D.Generator j l → Prop}
  (hstart₁ : ∀ (g g' : D.Generator i j) (h : D.Generator j l) (φ : D.DiscClass g g'),
    IsWFree (range ∘ D.curve i) (range ∘ D.curve j) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 0) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') → Start g h → Start g' h)
  (hstart₂ : ∀ (g : D.Generator i j) (h h' : D.Generator j l) (φ : D.DiscClass h h'),
    IsWFree (range ∘ D.curve j) (range ∘ D.curve l) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 1) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) h.1 h'.1 φ, (∃ z z', u z ≠ u z') → Start g h → Start g h')
  (hreg : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (c : D.TriClass x y v) (μ : ℤ), Start x y → μ ≤ 0 → IsWFreeTriangle w c →
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ →
    ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c,
      IsRegularTriangle p F₀ (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1 u)

include hij hjl hil hp hp' hadm hw hbase hP₀ hF₀ hd₁ hd₂ hd₃ hstart₁ hstart₂ hreg in
/-- **No mixed triangles.**  There is no sequence of triangles of index at most `-1` avoiding the
points, from a start in the set, that are scaled only while holomorphic triangles of a second
diagram are in the shrinking sets and in `C₀`, or where the family is the complex structure. -/
theorem false_of_switched_triangle {N' : ℕ} {D' : MultiDiagram N'} (Δ' : MultiAnalyticData D')
    {i' j' l' : Fin N'} (hij' : i' ≠ j') (hjl' : j' ≠ l') (hil' : i' ≠ l')
    (hadm' : D'.IsAdmissible) {x' : D'.Generator i' j'} {y' : D'.Generator j' l'}
    {v' : D'.Generator i' l'} {χ : ℕ → D'.TriClass x' y' v'}
    (hfree' : ∀ n, IsWFreeTriangle D'.w (χ n))
    {q : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D'.Surface D'.d)}
    (hq : ∀ n, q n ∈ triangleModuli 𝓘(ℝ, Fin D'.d → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace D'.Surface D'.d)) (χ n))
    {C₀ Q : Set (SymmetricProductSpace D'.Surface D'.d)} (hC₀ : IsClosed C₀) (hQ : IsClosed Q)
    (hQ₁ : ∀ g : D'.Generator i' j', g.1 ∈ C₀ → g.1 ∉ Q)
    (hQ₂ : ∀ g : D'.Generator j' l', g.1 ∈ C₀ → g.1 ∉ Q)
    (hQ₃ : ∀ g : D'.Generator i' l', g.1 ∈ C₀ → g.1 ∉ Q)
    {M : Set D'.Surface} (hM : M.Finite) (hMoff : ∀ r ∈ M, r ∉ ⋃ a, familySet D'.curve a)
    (hQC₀ : ∀ s ∈ C₀ ∩ Q, ¬ (points s).Nodup ∨ ∃ r ∈ M, r ∈ points s)
    {U : ℕ → Set (SymmetricProductSpace D'.Surface D'.d)}
    (hU : ∀ V : Set (SymmetricProductSpace D'.Surface D'.d), IsOpen V → Q ⊆ V →
      ∀ᶠ n in atTop, U n ⊆ V)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} (hs : Start x y)
    {φ : ℕ → D.TriClass x y v} (hfree : ∀ n, IsWFreeTriangle w (φ n))
    (hμ : ∀ n μ, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (φ n) μ → μ ≤ -1)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hcls : ∀ n, ∃ h : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 (u n), Quot.mk _ ⟨u n, h⟩ = φ n)
    (hfin : ∀ (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun s : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) s) n,
      energy G (ball 0 1) (diskExtension (u n)) ≠ ⊤)
    {c : ℕ → ℂ → ℝ} (hscaled : ∀ n, IsScaledTriangle F₀ (c n) (u n))
    (hswitch : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, c n z ≠ 1 → diskExtension (q n) z ∈ U n ∩ C₀ ∨
      ∀ (s : SymmetricProductSpace D.Surface D.d) (e : Fin D.d → ℂ),
        F₀ z s e = Complex.I • e) :
    False := by
  classical
  obtain ⟨σ, M₀, Z₁, Z₂, δ, ε₀, -, hδ, hε₀, hsq⟩ := exists_squares_of_holomorphic_triangle Δ'
    hij' hjl' hil' hadm' hfree' hq hC₀ hQ hQ₁ hQ₂ hQ₃ hM hMoff hQC₀ hU
  -- where the family is the complex structure the scaling may be taken to be one
  set I₀ : Set ℂ := {z | ∀ (s : SymmetricProductSpace D.Surface D.d) (e : Fin D.d → ℂ),
    F₀ z s e = Complex.I • e}
  refine false_of_isScaledTriangle_offSquares Δ hij hjl hil hp hp' hadm hw hbase hP₀ hF₀ hd₁ hd₂
    hd₃ hstart₁ hstart₂ hreg hs (fun n => hfree (σ n)) (fun n => hμ (σ n)) (fun n => hcls (σ n))
    (fun G n => hfin G (σ n)) (c := fun n z => if z ∈ I₀ then 1 else c (σ n) z) (fun n => ?_) hδ
    hε₀ (Z₁ := Z₁) (Z₂ := Z₂) fun n z hz hc => ?_
  · refine ⟨fun z hz => ?_, (hscaled (σ n)).contMDiffOn, fun z hz => ?_⟩
    · split_ifs
      exacts [⟨zero_le_one, le_rfl⟩, (hscaled (σ n)).mem_Icc z hz]
    · refine ((hscaled (σ n)).equation z hz).trans ?_
      split_ifs with h
      · exact (Scaling.scaledPath_apply_of_eq (h _) _).trans
          (Scaling.scaledPath_apply_of_eq (h _) _).symm
      · rfl
  · have hI : z ∉ I₀ := fun h => hc (if_pos h)
    rw [if_neg hI] at hc
    exact hsq n z hz ((hswitch (σ n) z hz hc).resolve_right hI)

end FloerTheory.BorderedUniqueness

end
