/-
Triangles with equal turns of maps to the circle have indices that differ by twice the
multiplicity at the basepoint.
-/
import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedPoints
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.DualMaps
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.TurnDomain

/-!
# The index from the turns

When the multiplicities of two classes of triangles with the same corners differ off the curves by
one integer, they differ by a class of discs at the third corner with constant domain, so their
indices differ by twice that integer for each basepoint.  With one basepoint the circles have dual
maps, so this holds of triangles with equal turns of the products of these maps.

## Main results

* `FloerAnalysis.MultiDiagram.index_eq_add_of_multiplicities`: constants and indices.
* `FloerAnalysis.MultiDiagram.exists_turn_maps`: maps whose turns fix the index up to the
  multiplicity at the basepoint.
-/

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MultiDiagram

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- **Indices and constants, for triangles.**  Classes with the same corners whose multiplicities
differ by `K` off the three families have indices that differ by `2 K` for each basepoint. -/
theorem index_eq_add_of_multiplicities (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {ψ₀ ψ : D.TriClass x y v} {μ₀ μ : ℤ}
    (hμ₀ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ₀ μ₀)
    (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ)
    {f : D.Surface → ℤ} {K : ℤ}
    (hf₀ : HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ₀ f)
    (hf : HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ fun q => f q + K) :
    μ = μ₀ + 2 * K * D.k := by
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  have hab : Crosses (D.curve i) (D.curve j) := (D.pair i j hij).crosses
  have hbc : Crosses (D.curve j) (D.curve l) := (D.pair j l hjl).crosses
  have hac : Crosses (D.curve i) (D.curve l) := (D.pair i l hil).crosses
  choose t hta htc using fun k =>
    HS.exists_angle_notMem_two ha hb hc (D.pair j i hij.symm).crosses hbc k
  choose n hn using fun k => HS.exists_hasJump_second ha hb hc hf₀ (hta k) (htc k)
  obtain ⟨φ, hφ, hφm⟩ := HS.exists_class_difference_second ha hb hc hab hbc hac x.2.1 x.2.2 y.2.1
    y.2.2 v.2.1 v.2.2 v.2.1 v.2.2 hμ₀ hμ hf₀ hf fun k =>
      ⟨t k, n k, hta k, htc k,
        by simpa only [add_zero, Pi.add_def] using (hn k).add (hasJump_const (S := D.Surface) K),
        hn k⟩
  -- off the two families the domain of the difference is the constant
  obtain ⟨g, hg⟩ := exists_isDomain φ
  have hcl : ∀ {χ : Fin D.d → Circle → D.Surface}, IsCurveFamily χ →
      ∀ k, IsClosed ((range ∘ χ) k) := fun hχ k => (isCompact_range (hχ.continuous k)).isClosed
  have hopen : IsOpen (offCurves (range ∘ D.curve i) (range ∘ D.curve l)) :=
    ((isClosed_iUnion_of_finite (hcl ha)).union
      (isClosed_iUnion_of_finite (hcl hc))).isOpen_compl
  have hK : ∀ q ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve l), g q = K := by
    intro q hq
    obtain ⟨hqa, hqc⟩ := notMem_of_mem_offCurves hq
    have hev : ∀ᶠ z in 𝓝 q,
        g z = g q ∧ z ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve l) := by
      filter_upwards [CLS.eventually_hasClassMultiplicity (hcl ha) (hcl hc) hqa hqc
        ((hg q hq _).2 rfl), hopen.mem_nhds hq] with z hz hzo
      exact ⟨((hg z hzo _).1 hz).symm, hzo⟩
    obtain ⟨z, ⟨hz, hzo⟩, hzb⟩ := mem_closure_iff_nhds.1 (dense_compl_iUnion_range hb q) _ hev
    obtain ⟨hza, hzc⟩ := notMem_of_mem_offCurves hzo
    have hzb' : ∀ k, z ∉ range (D.curve j k) := fun k hk => hzb (mem_iUnion.2 ⟨k, hk⟩)
    rw [← hz, ← (hg z hzo _).1 (hφm z hza hzb' hzc)]
    ring
  have h := PointedDiagram.index_eq_sum_add_of_chain (D.pair i l hil) (x := v) (y := v) (φ := φ)
    hφ (l := 0) (p := fun _ => v) rfl rfl (ψ := fun a => a.elim0) (ν := fun a => a.elim0)
    (fun a => a.elim0) (K := K) fun q hq =>
      ⟨fun a => a.elim0, fun a => a.elim0, (hg q hq _).2 (by simpa using (hK q hq).symm)⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h
  linarith [h]

/-- **Maps that see the index.**  With one basepoint there are maps of the symmetric product to
the circle such that two triangles with the same corners along which their angles increase equally
between the vertices have indices that differ by twice the difference of their multiplicities at
the basepoint. -/
theorem exists_turn_maps (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) [Subsingleton (Fin D.k)]
    (m₀ : Fin D.k) :
    ∃ h : Fin 3 × Fin D.d → C(SymmetricProductSpace D.Surface D.d, Circle),
      ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
        (uc uψ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (hc : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) x.1 y.1 v.1 uc)
        (hψ : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) x.1 y.1 v.1 uψ) (μc μ nc n : ℤ),
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
          (Quot.mk _ ⟨uc, hc⟩ : D.TriClass x y v) μc →
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
          (Quot.mk _ ⟨uψ, hψ⟩ : D.TriClass x y v) μ →
        IsTriangleMultiplicity (D.w m₀) (Quot.mk _ ⟨uc, hc⟩ : D.TriClass x y v) nc →
        IsTriangleMultiplicity (D.w m₀) (Quot.mk _ ⟨uψ, hψ⟩ : D.TriClass x y v) n →
        (∀ a, ∀ Θc Θψ : C(closedBall (0 : ℂ) 1, ℝ),
          (∀ z, Circle.exp (Θc z) = h a (uc z)) → (∀ z, Circle.exp (Θψ z) = h a (uψ z)) →
          ∀ z z' : closedBall (0 : ℂ) 1, (z : ℂ) ∈ ({-Complex.I, -1, Complex.I} : Set ℂ) →
            (z' : ℂ) ∈ ({-Complex.I, -1, Complex.I} : Set ℂ) →
            Θψ z' - Θψ z = Θc z' - Θc z) →
        μ = μc + 2 * (n - nc) := by
  have : Subsingleton (Fin (D.pair i j hij).k) := inferInstanceAs (Subsingleton (Fin D.k))
  have : Subsingleton (Fin (D.pair i l hil).k) := inferInstanceAs (Subsingleton (Fin D.k))
  obtain ⟨U, V, hU, hV⟩ := (D.pair i j hij).exists_dual_circleMaps m₀
  obtain ⟨-, W, -, hW⟩ := (D.pair i l hil).exists_dual_circleMaps m₀
  refine ⟨fun a => ClassExistence.productMap (![U, V, W] a.1 a.2),
    fun x y v uc uψ hc hψ μc μ nc n hμc hμ hnc hn hturn => ?_⟩
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hl := D.isCurveFamily_curve l
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  obtain ⟨f₀, hf₀⟩ := HS.exists_isTriangleMultiplicities
    (Quot.mk _ ⟨uc, hc⟩ : D.TriClass x y v)
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities
    (Quot.mk _ ⟨uψ, hψ⟩ : D.TriClass x y v)
  have hvertex : ∀ e ≤ 3, Complex.exp (Polygon.triangleTimes e * Complex.I) ∈
      ({-Complex.I, -1, Complex.I} : Set ℂ) := fun e he => by
    match e, he with
    | 0, _ => exact Or.inl ModelDisk.exp_neg_pi_div_two_mul_I
    | 1, _ => exact Or.inr (Or.inr ModelDisk.exp_pi_div_two_mul_I')
    | 2, _ => exact Or.inr (Or.inl Complex.exp_pi_mul_I)
    | 3, _ => exact Or.inl ModelDisk.exp_three_pi_div_two_mul_I
  have hfam : ∀ e < 3, IsCurveFamily
      (Polygon.triangleFamilies (D.curve i) (D.curve j) (D.curve l) e) := fun e he =>
    match e, he with
    | 0, _ => ha
    | 1, _ => hl
    | 2, _ => hb
  have hne : ∀ e < 3, ∀ e' < 3, e ≠ e' →
      Polygon.triangleFamilies i j l e ≠ Polygon.triangleFamilies i j l e' := by
    intro e he e' he' h
    exact match e, he, e', he', h with
    | 0, _, 0, _, h | 1, _, 1, _, h | 2, _, 2, _, h => absurd rfl h
    | 0, _, 1, _, _ => hil
    | 0, _, 2, _, _ => hij
    | 1, _, 0, _, _ => hil.symm
    | 1, _, 2, _, _ => hjl.symm
    | 2, _, 0, _, _ => hij.symm
    | 2, _, 1, _, _ => hjl
  have hfamilies : ∀ e, Polygon.triangleFamilies (D.curve i) (D.curve j) (D.curve l) e =
      D.curve (Polygon.triangleFamilies i j l e) := fun e => by
    rcases e with _ | _ | _ | e <;> rfl
  obtain ⟨K, hK⟩ := Bubble.exists_eq_add_const_of_polygon_turns (m := 3) (by norm_num)
    Polygon.triangleTimes_le Polygon.triangleTimes_three hfam
    (fun e he e' he' h => by
      rw [hfamilies, hfamilies]
      exact finite_curves_inter (D.isCurveFamily_curve _) (D.isCurveFamily_curve _)
        (D.pair _ _ (hne e he e' he' h)).crosses)
    (U := Polygon.triangleFamilies U V W)
    (fun e he => match e, he with
      | 0, _ => hU
      | 1, _ => hW
      | 2, _ => hV)
    (Polygon.isPolygonMap_of_isWhitneyTriangle hψ) (Polygon.isPolygonMap_of_isWhitneyTriangle hc)
    (fun q hq => hf.hasWindingAt q (hq 0 (by omega)) (hq 2 (by omega)) (hq 1 (by omega)))
    (fun q hq => hf₀.hasWindingAt q (hq 0 (by omega)) (hq 2 (by omega)) (hq 1 (by omega)))
    fun e he k Θ Θ₀ hΘ hΘ₀ z z' hz hz' => by
      have h0 := hz ▸ hvertex e he.le
      have h1 := hz' ▸ hvertex (e + 1) he
      match e, he with
      | 0, _ => exact hturn (0, k) Θ₀ Θ hΘ₀ hΘ z z' h0 h1
      | 1, _ => exact hturn (2, k) Θ₀ Θ hΘ₀ hΘ z z' h0 h1
      | 2, _ => exact hturn (1, k) Θ₀ Θ hΘ₀ hΘ z z' h0 h1
  replace hK : ∀ q, (∀ k, q ∉ range (D.curve i k)) → (∀ k, q ∉ range (D.curve j k)) →
      (∀ k, q ∉ range (D.curve l k)) → f q = f₀ q + K := fun q h₁ h₂ h₃ => hK q fun e he =>
    match e, he with
    | 0, _ => h₁
    | 1, _ => h₃
    | 2, _ => h₂
  have hμK := index_eq_add_of_multiplicities hij hjl hil hμc hμ hf₀ (K := K)
    fun q h₁ h₂ h₃ => by
      beta_reduce
      rw [← hK q h₁ h₂ h₃]
      exact hf q h₁ h₂ h₃
  have hw : ∀ a k, D.w m₀ ∉ range (D.curve a k) := fun a k => D.w_notMem_circle' m₀ a k
  obtain rfl : n = f (D.w m₀) :=
    (existsUnique_isTriangleMultiplicity (a := range ∘ D.curve i) (b := range ∘ D.curve j)
      (c := range ∘ D.curve l) (hw i) (hw j) (hw l) _).unique hn (hf _ (hw i) (hw j) (hw l))
  obtain rfl : nc = f₀ (D.w m₀) :=
    (existsUnique_isTriangleMultiplicity (a := range ∘ D.curve i) (b := range ∘ D.curve j)
      (c := range ∘ D.curve l) (hw i) (hw j) (hw l) _).unique hnc (hf₀ _ (hw i) (hw j) (hw l))
  have hk : D.k = 1 :=
    le_antisymm (Fin.subsingleton_iff_le_one.1 ‹_›) (Fin.pos m₀)
  rw [hK _ (hw i) (hw j) (hw l), hμK, hk]
  push_cast
  ring

end FurtherProofs.RationalSurgery.FloerAnalysis.MultiDiagram
