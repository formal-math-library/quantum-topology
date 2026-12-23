/-
Labels at the ends of the halves of a net.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LabelledHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetUnion

/-!
# Labelled halves of nets

A half whose slices are copies of a three-manifold `N`, with one of its solutions, is a labelled
half.  The data at an end are given by the sign of the frame and by the term, the rotation of the
frame and the complex structure on `N`.

## Main definition

* `FurtherProofs.PropertyP.NetPiece.labelled p r v`: the half `p` with the solution `v`.

## Main results

* `FurtherProofs.PropertyP.NetPiece.isNet`: nets.
* `FurtherProofs.PropertyP.NetPiece.exists_forall_isAt`: the data at the ends.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {ϑ N K Λ Λ' : Type}

/-- The half with the solution `v`, whose ends are their own labels. -/
abbrev NetPiece.labelled {E : Type} [Fintype E] (p : NetPiece ϑ N E K) (r : ℝ≥0)
    (v : p.solutions) : LabelledHalf ϑ N E (𝓡 3) where
  slices := p.slices
  frame := p.frame
  turn := p.turn
  field := p.field
  half := p.solved r v
  ends := E
  copy := p.copy
  label := id

/-- **A net** is a disjoint union of halves with solutions. -/
theorem NetPiece.isNet {S α : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S] [MulAction (Fin 2 → ℤˣ) S] [Fintype α]
    {F : Fin 3 → (y : S) → TangentSpace (𝓡 3) y} {A : S → Matrix (Fin 4) (Fin 4) ℝ} {c : S → ℍ[ℝ]}
    {E : α → Type} [∀ a, Fintype (E a)] {p : ∀ a, NetPiece ϑ N (E a) K} {r : ℝ≥0}
    {v : ∀ a, (p a).solutions} {L : SolvedHalf ϑ F A c} {φ : ∀ a, (p a).slices → S} {j : _} {g : _}
    (h : L.IsSum (fun a => (p a).solved r (v a)) φ j g) {w : ∀ a, E a → Λ} {i : Λ → N → S}
    (hi : ∀ a e y, φ a ((p a).copy e y) = i (w a e) y) :
    L.IsNet (Finset.univ.val.map fun a => ((p a).labelled r (v a)).map (w a)) i :=
  ⟨α, _, fun a => ((p a).labelled r (v a)).map (w a), φ, j, g, rfl, h, hi⟩

variable [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [MeasurableSpace N] [BorelSpace N] [MulAction (Fin 2 → ℤˣ) N] [Fintype ϑ]
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ} {V : Set N}

/-- The data at the ends of a half. -/
private theorem isAt_labelled {E : Type} [Fintype E] {p : NetPiece ϑ N E K} {r : ℝ≥0} {σ : E → ℤˣ}
    {T : E → NeckTerm hf K} {u : ℝ} (h : p.IsRegular r σ T V u)
    {A : E → N → Matrix (Fin 4) (Fin 4) ℝ} {c : E → N → ℍ[ℝ]} (hp : p.HasEnds f σ A c)
    (v : p.solutions) {e : E → Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    {he : ∀ x, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e x) univ}
    (he' : ∀ x i y, e x i y = ((σ x : ℤ) : ℝ) • f i y) {B : E → N → Matrix (Fin 4) (Fin 4) ℝ}
    (hB : ∀ x y, B x y = ((σ x : ℤ) : ℝ) • A x y) {T' : ∀ x, SliceTerm (he x) pairTwist}
    (hT : ∀ x D, (T' x).toFun D = (T x).term.toFun fun i y => ((σ x : ℤ) : ℝ) • D i y)
    (hT' : ∀ x D d, (T' x).deriv D d = (T x).term.deriv (fun i y => ((σ x : ℤ) : ℝ) • D i y)
      fun i y => ((σ x : ℤ) : ℝ) • d i y) :
    (p.labelled r v).IsAt B c T' V := by
  obtain ⟨S, X, hS, -, -, hF⟩ := h
  refine ⟨hp.bijective, p.isManifold, p.measurableSpace, p.borelSpace, p.isFrame, S, _,
    hF.isRegular v, fun x => ⟨?_, fun y => (hp.turn_eq x y).trans (hB x y).symm, hp.field_eq x,
      fun D i y => (hS.toFun_eq D x i y).trans (congrFun₂ (hT x _) i y).symm,
      fun D d i y => (hS.deriv_eq D d x i y).trans (congrFun₂ (hT' x _ _) i y).symm, fun y => ?_⟩⟩
  · obtain rfl : e = fun x i y => ((σ x : ℤ) : ℝ) • f i y := by
      funext x i y
      exact he' x i y
    exact hp.isFrameEmbedding x
  · simp only [mem_iUnion, mem_image]
    refine ⟨fun ⟨x', y', hy, h⟩ => ?_, fun hy => ⟨x, y, hy, rfl⟩⟩
    have h1 := hp.bijective.1 (a₁ := (x', y')) (a₂ := (x, y)) h
    cases h1
    exact hy

variable [CompactSpace N] [T2Space N]

/-- A term for the frame with a sign. -/
theorem SliceTerm.IsLoopSum.exists_sign {S : SliceTerm hf pairTwist} {ht : IsTwist f pairTwist}
    (hS : S.IsLoopSum ht V) (s : ℤˣ) :
    ∃ (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
        (fun i y => ((s : ℤ) : ℝ) • f i y) univ)
      (ht' : IsTwist (fun i y => ((s : ℤ) : ℝ) • f i y) pairTwist) (S' : SliceTerm he pairTwist),
      S'.IsLoopSum ht' V ∧ (∀ D, S'.toFun D = S.toFun fun i y => ((s : ℤ) : ℝ) • D i y) ∧
        ∀ D d, S'.deriv D d =
          S.deriv (fun i y => ((s : ℤ) : ℝ) • D i y) fun i y => ((s : ℤ) : ℝ) • d i y := by
  have h1 : ∀ e : Fin 3 → (y : N) → TangentSpace (𝓡 3) y, f = e →
      ∃ (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (ht' : IsTwist e pairTwist)
        (S' : SliceTerm he pairTwist), S'.IsLoopSum ht' V ∧ (∀ D, S'.toFun D = S.toFun D) ∧
          ∀ D d, S'.deriv D d = S.deriv D d := by
    rintro _ rfl
    exact ⟨hf, ht, S, hS, fun _ => rfl, fun _ _ => rfl⟩
  have h2 : ∀ e : Fin 3 → (y : N) → TangentSpace (𝓡 3) y, (fun i y => -f i y) = e →
      ∃ (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (ht' : IsTwist e pairTwist)
        (S' : SliceTerm he pairTwist), S'.IsLoopSum ht' V ∧
          (∀ D, S'.toFun D = S.toFun fun i y => -D i y) ∧
            ∀ D d, S'.deriv D d = S.deriv (fun i y => -D i y) fun i y => -d i y := by
    rintro _ rfl
    exact ⟨isLocalFrameOn_neg_fun hf, ht.neg, S.reverse _, hS.reverse _, fun _ => rfl,
      fun _ _ => rfl⟩
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using h1 (fun i y => (((1 : ℤˣ) : ℤ) : ℝ) • f i y) (by simp)
  · simpa using h2 (fun i y => (((-1 : ℤˣ) : ℤ) : ℝ) • f i y) (by simp)

/-- **The data at the ends** are given by the sign `l.2` of the frame and by the term `T l.1`, the
rotation `A l.1` of the frame and the complex structure `c l.1`. -/
theorem NetPiece.exists_forall_isAt {D : Type} {T : D → NeckTerm hf K} {ht : IsTwist f pairTwist}
    (hT : ∀ d, (T d).term.IsLoopSum ht V) (A : D → N → Matrix (Fin 4) (Fin 4) ℝ)
    (c : D → N → ℍ[ℝ]) :
    ∃ (he : ∀ l : D × ℤˣ, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
        (fun i y => ((l.2 : ℤ) : ℝ) • f i y) univ)
      (he' : ∀ l : D × ℤˣ, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
        (fun i y => -(((l.2 : ℤ) : ℝ) • f i y)) univ)
      (ht' : ∀ l : D × ℤˣ, IsTwist (fun i y => ((l.2 : ℤ) : ℝ) • f i y) pairTwist)
      (T' : ∀ l, SliceTerm (he l) pairTwist), (∀ l, (T' l).IsLoopSum (ht' l) V) ∧
      ∀ {E : Type} [Fintype E] (p : NetPiece ϑ N E K) (r : ℝ≥0) (σ : E → ℤˣ) (d : E → D) (u : ℝ)
        (v : p.solutions),
        (p.IsRegular r σ (fun e => T (d e)) V u →
          p.HasEnds f σ (fun e => A (d e)) (fun e => c (d e)) →
          ((p.labelled r v).map fun e => (d e, σ e)).IsAt
            (fun l y => ((l.2 : ℤ) : ℝ) • A l.1 y) (fun l => c l.1) T' V) ∧
        (p.IsRegular r (fun e => -σ e) (fun e => T (d e)) V u →
          p.HasEnds f (fun e => -σ e) (fun e => A (d e)) (fun e => c (d e)) →
          ((p.labelled r v).map fun e => (d e, σ e)).IsAt
            (fun l y => -(((l.2 : ℤ) : ℝ) • A l.1 y)) (fun l => c l.1)
              (fun l => (T' l).reverse (he' l)) V) := by
  choose he ht' T' hT' h1 h2 using fun l : D × ℤˣ => (hT l.1).exists_sign l.2
  refine ⟨he, fun l => isLocalFrameOn_neg_fun (he l), ht', T', hT', fun {E} _ p r σ d u v =>
    ⟨fun h hp => ?_, fun h hp => ?_⟩⟩
  · have h3 := isAt_labelled h hp v (he := fun e => he (d e, σ e)) (fun _ _ _ => rfl)
      (fun _ _ => rfl) (fun e => h1 (d e, σ e)) fun e => h2 (d e, σ e)
    exact ⟨h3.bijective, h3.exists_isRegular⟩
  · have h3 := isAt_labelled h hp v (he := fun e => isLocalFrameOn_neg_fun (he (d e, σ e)))
      (B := fun e y => -(((σ e : ℤ) : ℝ) • A (d e) y)) (fun _ _ _ => by simp) (fun _ _ => by simp)
      (T' := fun e => (T' (d e, σ e)).reverse _)
      (fun e D => (h1 (d e, σ e) (-D)).trans (by simp)) fun e D D' =>
        (h2 (d e, σ e) (-D) (-D')).trans (by simp)
    exact ⟨h3.bijective, h3.exists_isRegular⟩

end FurtherProofs.PropertyP
