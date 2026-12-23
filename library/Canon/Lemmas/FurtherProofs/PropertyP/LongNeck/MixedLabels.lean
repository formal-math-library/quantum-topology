/-
Labels at the ends of halves over several three-manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MixedUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetLabels

/-!
# The data at the ends of halves

The slices of a half are three-manifolds `N i` with labels `i`, and each of them has a sign.  The
data at such an end are given by the label and the sign.

## Main result

* `FurtherProofs.PropertyP.MixedPiece.exists_forall_isAt`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP.MixedPiece

variable {ϑ K I : Type} [Fintype ϑ]

/-- The data at the ends of a half. -/
private theorem isAt_marked {E : Type} {N : E → Type} [∀ e, TopologicalSpace (N e)]
    [∀ e, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (N e)] [∀ e, IsManifold (𝓡 3) ∞ (N e)]
    [∀ e, MeasurableSpace (N e)] [∀ e, BorelSpace (N e)] [∀ e, MulAction (Fin 2 → ℤˣ) (N e)]
    {f : ∀ e, Fin 3 → (y : N e) → TangentSpace (𝓡 3) y}
    {hf : ∀ e, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f e) univ} [Fintype E]
    {p : MixedPiece ϑ N K} {r : ℝ≥0} {σ : E → ℤˣ} {T : ∀ e, NeckTerm (hf e) K}
    {V : ∀ e, Set (N e)} {u : ℝ} (h : p.IsRegular r σ T V u)
    {A : ∀ e, N e → Matrix (Fin 4) (Fin 4) ℝ} {c : ∀ e, N e → ℍ[ℝ]} (hp : p.HasEnds f σ A c)
    (v : p.solutions) {g : ∀ e, Fin 3 → (y : N e) → TangentSpace (𝓡 3) y}
    {hg : ∀ e, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (g e) univ}
    (hgf : ∀ e i y, g e i y = ((σ e : ℤ) : ℝ) • f e i y) {B : ∀ e, N e → Matrix (Fin 4) (Fin 4) ℝ}
    (hB : ∀ e y, B e y = ((σ e : ℤ) : ℝ) • A e y) {T' : ∀ e, SliceTerm (hg e) pairTwist}
    (hT : ∀ e D, (T' e).toFun D = (T e).term.toFun fun i y => ((σ e : ℤ) : ℝ) • D i y)
    (hT' : ∀ e D d, (T' e).deriv D d = (T e).term.deriv (fun i y => ((σ e : ℤ) : ℝ) • D i y)
      fun i y => ((σ e : ℤ) : ℝ) • d i y) :
    (p.marked r v).IsAt B c T' V := by
  obtain ⟨S, X, hS, -, -, hF⟩ := h
  refine ⟨hp.bijective, p.isManifold, p.measurableSpace, p.borelSpace, p.isFrame, S, _,
    hF.isRegular v, fun e => ⟨?_, fun y => (hp.turn_eq e y).trans (hB e y).symm, hp.field_eq e,
      fun D i y => (hS.toFun_eq D e i y).trans (congrFun₂ (hT e _) i y).symm,
      fun D d i y => (hS.deriv_eq D d e i y).trans (congrFun₂ (hT' e _ _) i y).symm, fun y => ?_⟩⟩
  · obtain rfl : g = fun e i y => ((σ e : ℤ) : ℝ) • f e i y := by
      funext e i y
      exact hgf e i y
    exact hp.isFrameEmbedding e
  · simp only [mem_iUnion, mem_image]
    refine ⟨fun ⟨e', y', hy, h⟩ => ?_, fun hy => ⟨e, y, hy, rfl⟩⟩
    have h1 := hp.bijective.1 (a₁ := ⟨e', y'⟩) (a₂ := ⟨e, y⟩) h
    cases h1
    exact hy

variable {N : I → Type} [∀ i, TopologicalSpace (N i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (N i)] [∀ i, IsManifold (𝓡 3) ∞ (N i)]
  [∀ i, MeasurableSpace (N i)] [∀ i, BorelSpace (N i)] [∀ i, MulAction (Fin 2 → ℤˣ) (N i)]
  [∀ i, CompactSpace (N i)] [∀ i, T2Space (N i)]
  {f : ∀ i, Fin 3 → (y : N i) → TangentSpace (𝓡 3) y}
  {hf : ∀ i, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f i) univ}
  {ht : ∀ i, IsTwist (f i) pairTwist} {T : ∀ i, NeckTerm (hf i) K} {V : ∀ i, Set (N i)}

/-- **The data at the ends** are given by the sign `k.2` of the frame and by the term `T k.1`, the
rotation `A k.1` of the frame and the complex structure `c k.1`. -/
theorem exists_forall_isAt (hT : ∀ i, (T i).term.IsLoopSum (ht i) (V i))
    (A : ∀ i, N i → Matrix (Fin 4) (Fin 4) ℝ) (c : ∀ i, N i → ℍ[ℝ]) :
    ∃ (hf' : ∀ k : I × ℤˣ, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
        (fun i y => ((k.2 : ℤ) : ℝ) • f k.1 i y) univ)
      (hf₁ : ∀ k : I × ℤˣ, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
        (fun i y => -(((k.2 : ℤ) : ℝ) • f k.1 i y)) univ)
      (ht' : ∀ k : I × ℤˣ, IsTwist (fun i y => ((k.2 : ℤ) : ℝ) • f k.1 i y) pairTwist)
      (T' : ∀ k, SliceTerm (hf' k) pairTwist), (∀ k, (T' k).IsLoopSum (ht' k) (V k.1)) ∧
      ∀ {E : Type} [Fintype E] (κ : E → I × ℤˣ) (p : MixedPiece ϑ (fun e => N (κ e).1) K) (r : ℝ≥0)
        (u : ℝ) (v : p.solutions),
        (p.IsRegular r (fun e => (κ e).2) (fun e => T (κ e).1) (fun e => V (κ e).1) u →
          p.HasEnds (fun e => f (κ e).1) (fun e => (κ e).2) (fun e => A (κ e).1)
            (fun e => c (κ e).1) →
          (MarkedHalf.map (N' := fun k : I × ℤˣ => N k.1) κ (p.marked r v)).IsAt
            (fun k y => ((k.2 : ℤ) : ℝ) • A k.1 y) (fun k => c k.1) T' fun k => V k.1) ∧
        (p.IsRegular r (fun e => -(κ e).2) (fun e => T (κ e).1) (fun e => V (κ e).1) u →
          p.HasEnds (fun e => f (κ e).1) (fun e => -(κ e).2) (fun e => A (κ e).1)
            (fun e => c (κ e).1) →
          (MarkedHalf.map (N' := fun k : I × ℤˣ => N k.1) κ (p.marked r v)).IsAt
            (fun k y => -(((k.2 : ℤ) : ℝ) • A k.1 y)) (fun k => c k.1)
              (fun k => (T' k).reverse (hf₁ k)) fun k => V k.1) := by
  choose he ht' T' hT' h1 h2 using fun k : I × ℤˣ => (hT k.1).exists_sign k.2
  refine ⟨he, fun k => isLocalFrameOn_neg_fun (he k), ht', T', hT', fun {E} _ κ p r u v =>
    ⟨fun h hp => ?_, fun h hp => ?_⟩⟩
  · have h3 := isAt_marked h hp v (hg := fun e => he (κ e)) (fun _ _ _ => rfl)
      (fun _ _ => rfl) (fun e => h1 (κ e)) fun e => h2 (κ e)
    exact ⟨h3.bijective, h3.exists_isRegular⟩
  · have h3 := isAt_marked h hp v (hg := fun e => isLocalFrameOn_neg_fun (he (κ e)))
      (B := fun e y => -((((κ e).2 : ℤ) : ℝ) • A (κ e).1 y)) (fun _ _ _ => by simp)
      (fun _ _ => by simp) (T' := fun e => (T' (κ e)).reverse _)
      (fun e D => (h1 (κ e) (-D)).trans (by simp)) fun e D D' =>
        (h2 (κ e) (-D) (-D')).trans (by simp)
    exact ⟨h3.bijective, h3.exists_isRegular⟩

end FurtherProofs.PropertyP.MixedPiece
