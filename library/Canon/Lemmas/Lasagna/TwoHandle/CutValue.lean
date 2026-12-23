/-
The value of a diagram in which one piece is replaced by a combination of others.
-/
import Canon.Lemmas.Lasagna.Cutting.Inside
import Canon.Lemmas.Lasagna.TwoHandle.CabledOut

/-!
# Replacing the part in a ball

If the value of a diagram without balls is a combination of values of a second diagram, then a
diagram with a cable as output that contains the first in a ball has the same combination of the
values of the diagram that contains the second one there and agrees with it outside.

## Main results

* `Lasagna.cabledValue_eq_sum`: linearity in the label of the first ball.
* `Lasagna.cabledValue_eq_sum_of_cut`: the value after the replacement.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {A : Theory.{v} R N} {ι : Type} [Fintype ι] [LinearOrder ι] {K : SphereLink}
  {Ls : ι → SphereLink} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The value is linear in the label of the first ball, over all bidegrees. -/
theorem cabledValue_eq_sum (D : Diagram (fun i : Option ι => i.elim K Ls) (cable T k))
    (d : ι → ℤ × ℤ) (v : ∀ j, A.space (Ls j) (d j)) {n : ℕ} (c : Fin n → R) {p : ℤ × ℤ}
    {q : Fin n → ℤ × ℤ} (x : A.space K p) (y : ∀ i, A.space K (q i))
    (h : DirectSum.of (fun p => A.space K p) p x =
      ∑ i, c i • DirectSum.of (fun p => A.space K p) (q i) (y i)) :
    letI := optionOrder ι
    cabledValue A D (fun j : Option ι => j.elim p d) (insertLabel v x) =
      ∑ i, c i • cabledValue A D (fun j : Option ι => j.elim (q i) d) (insertLabel v (y i)) := by
  classical
  let _ := optionOrder ι
  let ev : ∀ p, A.space K p →ₗ[R]
      A.space (cable T k) (D.surface.degree N fun j : Option ι => j.elim p d) := fun p =>
    (A.evaluate D fun j : Option ι => j.elim p d).toLinearMap (insertLabel v 0) none
  let F := (cableClass A T k).comp (DirectSum.toModule R (ℤ × ℤ) _ fun p =>
    (DirectSum.lof R (ℤ × ℤ) (fun q => A.space (cable T k) q) _).comp (ev p))
  have hF : ∀ p (x : A.space K p), F (DirectSum.of (fun p => A.space K p) p x) =
      cabledValue A D (fun j : Option ι => j.elim p d) (insertLabel v x) := fun p x => by
    rw [cabledValue_eq, LinearMap.comp_apply]
    refine congrArg (cableClass A T k) ?_
    refine (DirectSum.toModule_lof (M := fun q => A.space K q) R p x).trans ?_
    exact congrArg (DirectSum.lof R (ℤ × ℤ) (fun q => A.space (cable T k) q) _)
      (congrArg (A.evaluate D _) (update_insertLabel v x 0))
  rw [← hF, h, map_sum]
  simp only [map_smul, hF]

/-- **Replacing the part in a ball.** -/
theorem cabledValue_eq_sum_of_cut {κ : Type} [Fintype κ] [LinearOrder κ] {LP : κ → SphereLink}
    (W : Diagram (fun e : Empty => (e.elim : SphereLink)) K) (P : Diagram LP K)
    (D : Diagram Ls (cable T k)) (D₂ : Diagram (Sum.elim LP Ls) (cable T k))
    (b : Ball (Manifold.Orientation.euclidean 4)) (hb : b.image ⊆ Metric.ball 0 1)
    (hout : ∀ j, Disjoint (D.ball j).image b.image)
    (hWc : b.toFun '' W.surface.carrier = D.surface.carrier ∩ b.image)
    (hWf : Prod.map (tangentMap (𝓡 4) (𝓡 4) b.toFun) (tangentMap (𝓡 4) (𝓡 4) b.toFun) ''
      W.surface.frames ⊆ D.surface.frames)
    (hWn : tangentMap (𝓡 4) (𝓡 4) b.toFun '' W.surface.normal ⊆ D.surface.normal)
    (hPc : b.toFun '' P.surface.carrier = D₂.surface.carrier ∩ b.image)
    (hPf : Prod.map (tangentMap (𝓡 4) (𝓡 4) b.toFun) (tangentMap (𝓡 4) (𝓡 4) b.toFun) ''
      P.surface.frames ⊆ D₂.surface.frames)
    (hPn : tangentMap (𝓡 4) (𝓡 4) b.toFun '' P.surface.normal ⊆ D₂.surface.normal)
    (hb₁ : ∀ j, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D₂.ball (.inl j)).toFun x = b.toFun ((P.ball j).toFun x))
    (hb₂ : ∀ j, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D₂.ball (.inr j)).toFun x = (D.ball j).toFun x)
    (hc : D.surface.carrier \ b.toFun '' Metric.ball 0 1 =
      D₂.surface.carrier \ b.toFun '' Metric.ball 0 1)
    (hf : {x | x ∈ D.surface.frames ∧ x.1.proj ∉ b.toFun '' Metric.ball 0 1} =
      {x | x ∈ D₂.surface.frames ∧ x.1.proj ∉ b.toFun '' Metric.ball 0 1})
    (hn : {x | x ∈ D.surface.normal ∧ x.proj ∉ b.toFun '' Metric.ball 0 1} =
      {x | x ∈ D₂.surface.normal ∧ x.proj ∉ b.toFun '' Metric.ball 0 1})
    {n : ℕ} (c : Fin n → R) (δ : Fin n → κ → ℤ × ℤ) (z : ∀ i j, A.space (LP j) (δ i j))
    (hval : DirectSum.of (fun p => A.space K p) (W.surface.degree N fun e : Empty => e.elim)
        (A.evaluate W (fun e : Empty => e.elim) fun e => e.elim) =
      ∑ i, c i • DirectSum.of (fun p => A.space K p) (P.surface.degree N (δ i))
        (A.evaluate P (δ i) (z i)))
    (d : ι → ℤ × ℤ) (v : ∀ j, A.space (Ls j) (d j)) :
    letI := sumOrder κ ι
    cabledValue A D d v = ∑ i, c i • cabledValue A D₂ (Sum.elim (δ i) d) (fun j => match j with
      | .inl j => z i j
      | .inr j => v j) := by
  let _ := sumOrder κ ι
  let _ := optionOrder ι
  obtain ⟨-, Dout, -, hbn, hbs, hoc, hof, hon, -⟩ :=
    D.exists_insertion_of_crosses_outer b K hb hout (W.crosses_of_image b hWc hWf hWn)
  have hins : IsInsertion W Dout.ball Dout.surface (Sum.elim (fun e : Empty => e.elim) D.ball)
      D.surface :=
    ⟨fun e => e.elim, fun j x _ => by rw [hbs]; rfl,
      hbn.symm ▸ W.isUnionAlong_of_image b hWc hWf hWn hoc hof hon⟩
  have hins₂ : IsInsertion P Dout.ball Dout.surface D₂.ball D₂.surface :=
    ⟨fun j x hx => by rw [hbn]; exact hb₁ j x hx, fun j x hx => by rw [hbs]; exact hb₂ j x hx,
      hbn.symm ▸ P.isUnionAlong_of_image b hPc hPf hPn (hoc.trans hc) (hof.trans hf)
        (hon.trans hn)⟩
  rw [cabledValue_eq, A.of_evaluate_eq_of_insertion_outer W Dout D hins d v]
  refine ((cabledValue_eq Dout _ _).symm.trans (congrArg (cabledValue A Dout _)
    (funext fun j => ?_))).trans
      ((cabledValue_eq_sum Dout d v c _ (fun i => A.evaluate P (δ i) (z i)) hval).trans
        (Finset.sum_congr rfl fun i _ => congrArg _ ?_))
  · cases j <;> rfl
  · refine Eq.trans ?_ ((cabledValue_comp P Dout D₂ hins₂ (δ i) d (z i) v).symm.trans ?_)
    · exact congrArg (cabledValue A Dout _) (funext fun j => by cases j <;> rfl)
    · exact congrArg (cabledValue A D₂ _) (funext fun j => by cases j <;> rfl)

end Lasagna

end
