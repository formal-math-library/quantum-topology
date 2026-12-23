/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.EdgeFan
import Canon.Lemmas.FurtherTheorems.SLnInjective.FillClass
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersPut
import Canon.Lemmas.FurtherTheorems.SLnInjective.RefilledStandard

/-!
# Strands that return to an interior edge

Over a face let the web start, at some of the strands through an interior side, with a tangle that
has fewer upper ends than lower ones, such as a cap.  Modulo webs with fewer points on the edges it
is zero.

## Main results

* `FurtherTheorems.SLnInjective.faceClass_put_eq_zero`: the class of such a web.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Skein TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- Members of a class are members of the class between equal words. -/
theorem isMember_eqToHom_comp {u u' v : List Bool} (h : u = u') {f : FT.of u' ⟶ FT.of v} {a c : ℕ}
    {T : FramedTangleB a c} :
    FT.IsMember (eqToHom (congrArg FT.of h) ≫ f) T ↔ FT.IsMember f T := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

/-- The strands of one side of a face, among all the strands of the tangle over the face. -/
theorem exists_append_of_mem_side {c : Fin 3 → ℕ} {k : Fin 3} {a b : List Bool} {N : ℕ}
    (ha : ∑ l ∈ Finset.Iio k, c l ≤ a.length) (hN : a.length + N ≤ ∑ l ∈ Finset.Iic k, c l)
    (hb : ∑ l, c l ≤ a.length + N + b.length) :
    ∃ a₁ a₂ b₁ b₂ : List Bool, a = a₁ ++ a₂ ∧ b = b₁ ++ b₂ ∧
      a₁.length = ∑ l ∈ Finset.Iio k, c l ∧ a₂.length + N + b₁.length = c k := by
  have h1 : ∑ l ∈ Finset.Iic k, c l = ∑ l ∈ Finset.Iio k, c l + c k := by
    rw [← Finset.Iio_insert, Finset.sum_insert (by simp), add_comm]
  have h2 : ∑ l ∈ Finset.Iic k, c l ≤ ∑ l, c l :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  refine ⟨a.take (∑ l ∈ Finset.Iio k, c l), a.drop (∑ l ∈ Finset.Iio k, c l),
    b.take (∑ l ∈ Finset.Iic k, c l - (a.length + N)),
    b.drop (∑ l ∈ Finset.Iic k, c l - (a.length + N)), (List.take_append_drop ..).symm,
    (List.take_append_drop ..).symm, List.length_take_of_le ha, ?_⟩
  rw [List.length_drop, List.length_take_of_le (by omega)]
  omega

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {F E : Type*} [Fintype F] {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S} {n : ℕ}
  {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool} {R : Type*} [CommRing R] {r : Rˣ} {f : F}

open Classical in
/-- The class of the webs with the tangle `z` over the face `f` is zero if this is so for every web
with the vertices of `z` and a member of the class `z` above them. -/
theorem faceClass_eq_zero (hk : IsFaceCharts o lam κ) {x : ∀ f, FaceTangle n (portWord (w f))}
    {z : FaceTangle n (portWord (w f))}
    (h : ∀ {a c : ℕ} {T : FramedTangleB a c} {W : FramedWeb (𝓡∂ 2) S n},
      IsRefilled lam κ ε w (Function.update x f z) f (standardRow z.1) T W → FT.IsMember z.2 T →
        StatedSLnSkein.mk o R r W ∈ fewerPoints n o r lam (strandNumber w)) :
    faceClass o r lam κ ε w x f z = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  by_cases hW : ∃ W, IsFilled lam κ ε w (Function.update x f z) W
  · obtain ⟨W, hW⟩ := hW
    obtain ⟨a, c, T, hT, hm⟩ := hW.isRefilled f
    rw [Function.update_self] at hT hm
    rw [hW.fillValue_eq r hk]
    exact h hT hm
  · rw [fillValue, dif_neg hW]
    exact zero_mem _

/-- **Strands that return to an interior edge.**  Let the tangle over the face `f` start with a
tangle `K` between vertical strands, all lower ends `d` of which are at the interior side `k`, and
which has fewer upper ends.  Then the web is zero modulo webs with fewer points on the edges. -/
theorem faceClass_put_eq_zero (hk : IsFaceCharts o lam κ) (hε : ∀ g l, ε g l ≠ 0) {k : Fin 3}
    (hfk : ¬ lam.IsBoundaryEdge (lam.side f k)) (x : ∀ f, FaceTangle n (portWord (w f)))
    {v a b d y t : List Bool} (hy : y.length < d.length)
    (h : portWord (w f) ++ fans n v = a ++ d ++ b) (ht : t = a ++ y ++ b)
    (ha : ∑ l ∈ Finset.Iio k, (w f l).length ≤ a.length)
    (hd : a.length + d.length ≤ ∑ l ∈ Finset.Iic k, (w f l).length) (K : FT.of d ⟶ FT.of y)
    (g : FT.of t ⟶ FT.of []) : faceClass o r lam κ ε w x f ⟨v, put K a b h ht ≫ g⟩ = 0 := by
  classical
  refine faceClass_eq_zero hk fun {a₀ c₀ T W} hT hm => ?_
  have hlen := congrArg List.length h
  obtain ⟨a₁, a₂, b₁, b₂, rfl, rfl, ha₁, hk'⟩ := exists_append_of_mem_side ha hd (b := b) (by
    simp only [List.length_append, portWord, List.length_map, List.length_reverse] at hlen
    rw [Fin.sum_univ_three]
    omega)
  have h' : portWord (w f) ++ fans n v = a₁ ++ (a₂ ++ d ++ b₁) ++ b₂ := by simp [h]
  have ht' : t = a₁ ++ (a₂ ++ y ++ b₁) ++ b₂ := by simp [ht]
  have hm' : FT.IsMember (put K (a₁ ++ a₂) (b₁ ++ b₂) h ht ≫ g) T := hm
  rw [← put_put K rfl rfl a₁ b₂ h' ht', put, Category.assoc, Category.assoc,
    isMember_eqToHom_comp h'] at hm'
  refine IsRefilled.mk_mem_fewerPoints_of_isMember (P := []) (Q := standardRow v) hk hε hfk .nil
    (by simp) (isVertexRow_standardRow v) (fun a ha => ?_) hT ha₁ ?_ ?_ (put K a₂ b₁ rfl rfl)
    (eqToHom (congrArg FT.of ht').symm ≫ g) hm'
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    simp only [vertexPlace]
    linarith
  · rw [List.length_append, List.length_append, hk', List.length_nil, mul_zero, add_zero]
  · simp only [List.length_append]
    omega

end FurtherTheorems.SLnInjective
