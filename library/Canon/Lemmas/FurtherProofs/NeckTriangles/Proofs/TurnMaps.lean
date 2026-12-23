/-
Maps to the circle that see the index of triangles and are one on a coordinate disc.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.TurnIndex
import Canon.Lemmas.FloerAnalysis.Stab.ModelTurns
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelMultiDiagram

/-!
# Maps that see the index off a disc

With one basepoint the circles of a triple have dual maps to the circle.  Changed inside a
coordinate disc off the circles they stay dual and are one on a smaller disc.  Two triangles with
the same corners along which the products of these maps turn alike have indices that differ by
twice the difference of their multiplicities at the basepoint.

## Main results

* `FurtherProofs.NeckTriangles.index_eq_of_turns`: dual maps see the index.
* `FurtherProofs.NeckTriangles.exists_turn_circleMaps`: the maps.
-/

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open scoped Real

noncomputable section

namespace FurtherProofs.NeckTriangles

variable {D : MultiDiagram 3}

/-- **Dual maps see the index.**  Two triangles with the same corners along which the products of
maps dual to the circles turn alike between the vertices have indices that differ by twice the
difference of their multiplicities at the only basepoint. -/
theorem index_eq_of_turns [Subsingleton (Fin D.k)] (m₀ : Fin D.k)
    {W : Fin 3 → Fin D.d → C(D.Surface, Circle)}
    (hW : ∀ i k j, Circle.degree ((W i k).comp
      ⟨D.curve i j, (D.isCurveFamily_curve i).continuous j⟩) = if j = k then 1 else 0)
    {x : D.Generator 0 1} {y : D.Generator 1 2} {v : D.Generator 0 2}
    {u u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {hu : IsWhitneyTriangle (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 1))
      (torus (range ∘ D.curve 2)) x.1 y.1 v.1 u}
    {hu' : IsWhitneyTriangle (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 1))
      (torus (range ∘ D.curve 2)) x.1 y.1 v.1 u'} {μ μ' n n' : ℤ}
    (hμ : IsTriangleIndex (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2)
      (Quot.mk _ ⟨u, hu⟩ : D.TriClass x y v) μ)
    (hμ' : IsTriangleIndex (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2)
      (Quot.mk _ ⟨u', hu'⟩ : D.TriClass x y v) μ')
    (hn : IsTriangleMultiplicity (D.w m₀) (Quot.mk _ ⟨u, hu⟩ : D.TriClass x y v) n)
    (hn' : IsTriangleMultiplicity (D.w m₀) (Quot.mk _ ⟨u', hu'⟩ : D.TriClass x y v) n')
    (hturn : ∀ i k, ∀ Θ Θ' : C(closedBall (0 : ℂ) 1, ℝ),
      (∀ z, Circle.exp (Θ z) = ClassExistence.productMap (W i k) (u z)) →
      (∀ z, Circle.exp (Θ' z) = ClassExistence.productMap (W i k) (u' z)) →
      ∀ z z' : closedBall (0 : ℂ) 1, (z : ℂ) ∈ ({-Complex.I, -1, Complex.I} : Set ℂ) →
        (z' : ℂ) ∈ ({-Complex.I, -1, Complex.I} : Set ℂ) → Θ' z' - Θ' z = Θ z' - Θ z) :
    μ' = μ + 2 * (n' - n) := by
  have hne : ∀ e < 3, ∀ e' < 3, e ≠ e' →
      Polygon.triangleFamilies (0 : Fin 3) 1 2 e ≠ Polygon.triangleFamilies (0 : Fin 3) 1 2 e' := by
    intro e he e' he' h
    interval_cases e <;> interval_cases e' <;> first | exact absurd rfl h | decide
  have hfam : ∀ {α : Type} (F : Fin 3 → α) (e : ℕ), Polygon.triangleFamilies (F 0) (F 1) (F 2) e =
      F (Polygon.triangleFamilies 0 1 2 e) := fun F e => by
    rcases e with _ | _ | _ | e <;> rfl
  have hvertex : ∀ e ≤ 3, Complex.exp (Polygon.triangleTimes e * Complex.I) ∈
      ({-Complex.I, -1, Complex.I} : Set ℂ) := fun e he => by
    match e, he with
    | 0, _ => exact Or.inl ModelDisk.exp_neg_pi_div_two_mul_I
    | 1, _ => exact Or.inr (Or.inr ModelDisk.exp_pi_div_two_mul_I')
    | 2, _ => exact Or.inr (Or.inl Complex.exp_pi_mul_I)
    | 3, _ => exact Or.inl ModelDisk.exp_three_pi_div_two_mul_I
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities (Quot.mk _ ⟨u, hu⟩ : D.TriClass x y v)
  obtain ⟨f', hf'⟩ := HS.exists_isTriangleMultiplicities (Quot.mk _ ⟨u', hu'⟩ : D.TriClass x y v)
  obtain ⟨K, hK⟩ := Bubble.exists_eq_add_const_of_polygon_turns (m := 3) (by norm_num)
    Polygon.triangleTimes_le Polygon.triangleTimes_three
    (c := fun e => D.curve (Polygon.triangleFamilies 0 1 2 e))
    (fun e _ => D.isCurveFamily_curve _)
    (fun e he e' he' h => finite_curves_inter (D.isCurveFamily_curve _) (D.isCurveFamily_curve _)
      (D.pair _ _ (hne e he e' he' h)).crosses)
    (U := fun e => W (Polygon.triangleFamilies 0 1 2 e)) (fun e _ => hW _)
    (p := Polygon.triangleVertices x.1 y.1 v.1) (u := u') (u₀ := u) (f := f') (f₀ := f)
    (by simpa only [← hfam] using Polygon.isPolygonMap_of_isWhitneyTriangle hu')
    (by simpa only [← hfam] using Polygon.isPolygonMap_of_isWhitneyTriangle hu)
    (fun q hq => hf'.hasWindingAt q (hq 0 (by omega)) (hq 2 (by omega)) (hq 1 (by omega)))
    (fun q hq => hf.hasWindingAt q (hq 0 (by omega)) (hq 2 (by omega)) (hq 1 (by omega)))
    fun e he k Θ Θ₀ hΘ hΘ₀ z z' hz hz' => hturn _ k Θ₀ Θ hΘ₀ hΘ z z' (hz ▸ hvertex e he.le)
      (hz' ▸ hvertex (e + 1) he)
  replace hK : ∀ q, (∀ i k, q ∉ range (D.curve i k)) → f' q = f q + K := fun q h =>
    hK q fun e _ => h _
  have hμK := MultiDiagram.index_eq_add_of_multiplicities (by decide) (by decide) (by decide) hμ hμ'
    hf (K := K) fun q h₁ h₂ h₃ => by
      beta_reduce
      rw [← hK q fun i => by fin_cases i <;> assumption]
      exact hf' q h₁ h₂ h₃
  have hw : ∀ a k, D.w m₀ ∉ range (D.curve a k) := D.w_notMem_circle' m₀
  have huniq := fun ψ : D.TriClass x y v =>
    existsUnique_isTriangleMultiplicity (a := range ∘ D.curve 0) (b := range ∘ D.curve 1)
      (c := range ∘ D.curve 2) (hw 0) (hw 1) (hw 2) ψ
  obtain rfl := (huniq _).unique hn' (hf' _ (hw 0) (hw 1) (hw 2))
  obtain rfl := (huniq _).unique hn (hf _ (hw 0) (hw 1) (hw 2))
  have hk : D.k = 1 := le_antisymm (Fin.subsingleton_iff_le_one.1 ‹_›) (Fin.pos m₀)
  rw [hK _ hw, hμK, hk]
  push_cast
  ring

/-- **Maps that see the index** and are one on a coordinate disc off the circles. -/
theorem exists_turn_circleMaps [Subsingleton (Fin D.k)] (m₀ : Fin D.k)
    (φ : OpenPartialHomeomorph D.Surface ℂ) (hφ : φ.target = ball 0 4)
    (hdis : Disjoint φ.source (circleUnion D)) :
    ∃ W : Fin 3 × Fin D.d → C(D.Surface, Circle),
      (∀ a, ∀ p ∈ φ.source, ‖φ p‖ ≤ 2 → W a p = 1) ∧
      ∀ (x : D.Generator 0 1) (y : D.Generator 1 2) (v : D.Generator 0 2)
        (uc uψ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (hc : IsWhitneyTriangle (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 1))
          (torus (range ∘ D.curve 2)) x.1 y.1 v.1 uc)
        (hψ : IsWhitneyTriangle (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 1))
          (torus (range ∘ D.curve 2)) x.1 y.1 v.1 uψ) (μc μ nc n : ℤ),
        IsTriangleIndex (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2)
          (Quot.mk _ ⟨uc, hc⟩ : D.TriClass x y v) μc →
        IsTriangleIndex (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2)
          (Quot.mk _ ⟨uψ, hψ⟩ : D.TriClass x y v) μ →
        IsTriangleMultiplicity (D.w m₀) (Quot.mk _ ⟨uc, hc⟩ : D.TriClass x y v) nc →
        IsTriangleMultiplicity (D.w m₀) (Quot.mk _ ⟨uψ, hψ⟩ : D.TriClass x y v) n →
        (∀ a, ∀ Θc Θψ : C(closedBall (0 : ℂ) 1, ℝ),
          (∀ z, Circle.exp (Θc z) = ClassExistence.productMap (W a) (uc z)) →
          (∀ z, Circle.exp (Θψ z) = ClassExistence.productMap (W a) (uψ z)) →
          ∀ z z' : closedBall (0 : ℂ) 1, (z : ℂ) ∈ ({-Complex.I, -1, Complex.I} : Set ℂ) →
            (z' : ℂ) ∈ ({-Complex.I, -1, Complex.I} : Set ℂ) →
            Θψ z' - Θψ z = Θc z' - Θc z) →
        μ = μc + 2 * (n - nc) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have : Subsingleton (Fin (D.pair 0 1 h01).k) := inferInstanceAs (Subsingleton (Fin D.k))
  have : Subsingleton (Fin (D.pair 0 2 h02).k) := inferInstanceAs (Subsingleton (Fin D.k))
  obtain ⟨U₀, U₁, hU₀, hU₁⟩ := (D.pair 0 1 h01).exists_dual_circleMaps m₀
  obtain ⟨-, U₂, -, hU₂⟩ := (D.pair 0 2 h02).exists_dual_circleMaps m₀
  let U : Fin 3 → Fin D.d → C(D.Surface, Circle) := ![U₀, U₁, U₂]
  have hU : ∀ i k j, Circle.degree ((U i k).comp
      ⟨D.curve i j, (D.isCurveFamily_curve i).continuous j⟩) = if j = k then 1 else 0 := fun i =>
    match i with
    | 0 => hU₀
    | 1 => hU₁
    | 2 => hU₂
  choose W hW hWU using fun i k => Stab.exists_circleMap_eq_one_on_disc φ hφ (U i k)
  refine ⟨fun a => W a.1 a.2, fun a p hp hp' => hW _ _ p ⟨φ p, mem_closedBall_zero_iff.2 hp',
    φ.left_inv hp⟩, fun x y v uc uψ hc hψ μc μ nc n hμc hμ hnc hn hturn =>
      index_eq_of_turns m₀ (W := W) (fun i k j => ?_) hμc hμ hnc hn fun i k => hturn (i, k)⟩
  rw [← hU i k j]
  refine congrArg _ (ContinuousMap.ext fun t => hWU i k _ fun h => disjoint_left.1 hdis h ?_)
  exact mem_iUnion₂.2 ⟨i, j, mem_range_self t⟩

end FurtherProofs.NeckTriangles

end
