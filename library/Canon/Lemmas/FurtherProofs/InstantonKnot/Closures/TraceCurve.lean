/-
The closed curve in which a capped Seifert surface meets the surface of a closure.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CirclePaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CappedArcs

/-!
# The trace of a capped Seifert surface

A Seifert surface capped off inside a closure of a knot meets the surface of the closure in a simple
closed curve. It is made of the arc of the auxiliary surface, at the top or at the bottom, and of an
arc in `R₊` or in `R₋`.

## Main results

* `InstantonKnot.IsCappedFibre.exists_trace`: the closed curve, seen from one side.
-/

open Set Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {C : γ.Closure oY}
  {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {K : Knot.Link (𝓡 3) Z 1} {T : Knot.Tube K} {j : M → Z} {F : Set Z}
  {a : C(unitInterval, C.T)} {θ : Y → ℂ}

/-- The end heights are taken at the ends only. -/
theorem IsHeight.apply_eq_iff {f : M → ℝ} {g : ℝ → ℝ} (h : IsHeight γ f g) {c : ℝ}
    (hc : c = 1 ∨ c = -1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : g t = c ↔ t = c := by
  rcases hc with rfl | rfl
  exacts [h.eq_one_iff' t ht, h.eq_neg_one_iff' t ht]

/-- **The capped surface meets the surface of the closure in a simple closed curve**, which consists
of the arc of the auxiliary surface and an arc of the exterior at the top or at the bottom. -/
theorem IsCappedFibre.exists_trace (h : IsCappedFibre C T j F a θ) (hγ : γ.tori = ∅) {f : M → ℝ}
    {g : ℝ → ℝ} (hh : IsHeight γ f g) {i k : Fin γ.numAnnuli} (hik : i ≠ k) {z w : Circle}
    (h0 : a 0 = C.edge i z) (h1 : a 1 = C.edge k w) {c : Icc (-1 : ℝ) 1}
    (hc : (c : ℝ) = 1 ∨ (c : ℝ) = -1) : ∃ (α : C(unitInterval, M)) (κ : C(Circle, Y)),
      (∀ s, f (α s) = c) ∧ α 0 = γ.collar i (z, (c : ℝ)) ∧ α 1 = γ.collar k (w, (c : ℝ)) ∧
        (∀ s, θ (C.inclM (α s)) = 1) ∧ Injective κ ∧ range κ = {y | θ y = 1} ∩ C.surface ∧
          ∀ s : unitInterval, κ (Circle.exp (Real.pi * s)) = C.inclT (c, a s) ∧
            κ (Circle.exp (-(Real.pi * s))) = C.inclM (α s) := by
  have := C.isOfType.compactSpace
  obtain ⟨α, hαi, hα0, hα1, hαr⟩ : ∃ α : C(unitInterval, M), Injective α ∧
      α 0 = γ.collar i (z, (c : ℝ)) ∧ α 1 = γ.collar k (w, (c : ℝ)) ∧
        range α = {x | j x ∈ F ∧ f x = c} := by
    obtain ⟨⟨α, h2, h3, h4, h5⟩, α', h2', h3', h4', h5'⟩ := h.exists_arcs hγ hik h0 h1
    rcases hc with hc | hc <;> rw [hc]
    · exact ⟨α, h2, h3, h4, h5.trans (ext fun x => and_congr_right' (hh.eq_one_iff x).symm)⟩
    · exact ⟨α', h2', h3', h4',
        h5'.trans (ext fun x => and_congr_right' (hh.eq_neg_one_iff x).symm)⟩
  have hα (s : unitInterval) : j (α s) ∈ F ∧ f (α s) = c := hαr.subset ⟨s, rfl⟩
  have hgc : g c = c := (hh.apply_eq_iff hc c.2).2 rfl
  obtain ⟨κ, hκ⟩ := exists_circleMap (Z := Unit) (X := Y)
    ⟨fun x => C.inclT (c, a x.2), by fun_prop⟩ ⟨fun x => C.inclM (α x.2), by fun_prop⟩
    (fun _ => by simp only [ContinuousMap.coe_mk, h0, hα0, C.glue])
    (fun _ => by simp only [ContinuousMap.coe_mk, h1, hα1, C.glue])
  have hu (s : unitInterval) : κ ((), Circle.exp (Real.pi * s)) = C.inclT (c, a s) := (hκ () s).1
  have hl (s : unitInterval) : κ ((), Circle.exp (-(Real.pi * s))) = C.inclM (α s) := (hκ () s).2
  have hθ (x : M ⊕ Icc (-1 : ℝ) 1 × C.T) (hx : x ∈ cappedPieces C j F a) :
      θ (pieces C (.refl C.T) x) = 1 := (h.eq_one_iff _).2 ⟨x, hx, rfl⟩
  have hS : pieces C (.refl C.T) '' {x | piecesHeight f g x = c} = C.surface := by
    rcases hc with hc | hc <;> rw [hc]
    exacts [image_pieces_top hh C _, image_pieces_bottom hh C _]
  refine ⟨α, ⟨fun z => κ ((), z), by fun_prop⟩, fun s => (hα s).2, hα0, hα1,
    fun s => hθ (.inl (α s)) (hα s).1, injective_of_halves hu hl (fun s t hst => ?_)
    (fun s t hst => hαi ?_) (fun s t hst => ?_), Subset.antisymm ?_ ?_, fun s => ⟨hu s, hl s⟩⟩
  · have h2 := (pieces_eq_iff hh C (.refl C.T) (x := .inr (c, a s)) (x' := .inr (c, a t)) rfl).1 hst
    exact h.isEmbedding_arc.injective (Prod.ext_iff.1 h2).2
  · exact (pieces_eq_iff hh C (.refl C.T) (x := .inl (α s)) (x' := .inl (α t))
      ((hα s).2.trans (hα t).2.symm)).1 hst
  · obtain ⟨i', z', h2, h3⟩ := (pieces_eq_iff hh C (.refl C.T) (x := .inr (c, a s))
      (x' := .inl (α t)) (hgc.trans (hα t).2.symm)).1 hst
    have key {i₁ : Fin γ.numAnnuli} {z₁ : Circle} {s' : unitInterval} (h4 : a s' = C.edge i₁ z₁)
        (h5 : α s' = γ.collar i₁ (z₁, (c : ℝ))) (h6 : s = s') : s = t := by
      subst h6
      have h7 : C.edge i' z' = C.edge i₁ z₁ := h2.symm.trans h4
      obtain rfl : i' = i₁ := by_contra fun hi =>
        disjoint_left.1 (C.edge_disjoint hi) ⟨z', rfl⟩ ⟨z₁, h7.symm⟩
      rw [(C.edge_isEmbedding i').injective h7] at h3
      exact hαi (h5.trans h3.symm)
    rcases h.eq_zero_or_one_of_edge h2 with h4 | h4
    exacts [⟨key h0 hα0 h4, .inl h4⟩, ⟨key h1 hα1 h4, .inr h4⟩]
  · rintro _ ⟨z, rfl⟩
    obtain ⟨s, rfl | rfl⟩ := exists_eq_exp_pi_mul z
    · exact ⟨(congrArg θ (hu s)).trans (hθ (.inr (c, a s)) ⟨s, rfl⟩),
        hS.subset ⟨.inr (c, a s), hgc, (hu s).symm⟩⟩
    · exact ⟨(congrArg θ (hl s)).trans (hθ (.inl (α s)) (hα s).1),
        hS.subset ⟨.inl (α s), (hα s).2, (hl s).symm⟩⟩
  · rintro y ⟨hy, hyS⟩
    obtain ⟨x, hx, rfl⟩ := (h.eq_one_iff y).1 hy
    obtain ⟨x₁, hx₁, he⟩ := hS.superset hyS
    have hx1 : piecesHeight f g x = 1 ∨ piecesHeight f g x = -1 := by
      rcases (isFolding_pieces hh C (.refl C.T)).height _ _ he with h2 | h2 | h2
      · rw [← h2, show piecesHeight f g x₁ = c from hx₁]
        exact hc
      exacts [.inr h2.2, .inl h2.2]
    obtain ⟨x' | ⟨t, y⟩, hx', hxc, he'⟩ := h.exists_height_eq hh hx hx1 hc
    · obtain ⟨s, rfl⟩ := hαr.superset ⟨hx', hxc⟩
      exact ⟨_, (hl s).trans he'⟩
    · obtain ⟨s, rfl⟩ := hx'
      obtain rfl : t = c := Subtype.ext ((hh.apply_eq_iff hc t.2).1 hxc)
      exact ⟨_, (hu s).trans he'⟩

end FurtherProofs.InstantonKnot
