/-
Any two frames of the knot of Hayden and Sundberg are carried to one another over the sphere.
-/
import Canon.Braid.Yamada.Proofs.SameCode
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.CodeSymmetry
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.SpherePosition

/-!
# Two frames of the diagram of `J`

The diagram of `J` has one component, so it is determined on the sphere by its code, and the links
of two of its frames are carried to one another over the sphere.

## Main results

* `FurtherProofs.DiscPair.exists_frame_position`.
-/

noncomputable section

open Set Function Topology Diagram Knot Knot.HaydenSundberg
open scoped Manifold

namespace FurtherProofs.DiscPair

/-- All darts lie on one component. -/
theorem comp_eq_comp (F : Frame knotCode) (d d' : knotCode.1.Dart) : F.comp d = F.comp d' := by
  have hnext : ∀ x : Fin 17 × ZMod 4, F.comp (nextDart x) = F.comp x := fun x =>
    ((F.isMarking.1 _).1).trans (F.isMarking.comp_edge x)
  have hiter : ∀ (k : ℕ) (x : Fin 17 × ZMod 4), F.comp (nextDart^[k] x) = F.comp x := by
    intro k
    induction k with
    | zero => exact fun x => rfl
    | succ k ih => exact fun x => (ih _).trans (hnext x)
  have hmain : ∀ x : Fin 17 × ZMod 4, F.comp x = F.comp ((14, 0) : Fin 17 × ZMod 4) := by
    intro x
    by_cases hx : knotOut x.1 x.2 = true
    · obtain ⟨k, rfl⟩ := exists_nextDart_iterate x hx
      exact hiter k _
    · have h1 : knotOut x.1 (x.2 + 2) = true := by
        rw [knotOut_add_two, Bool.eq_false_iff.2 hx]
        rfl
      obtain ⟨k, hk⟩ := exists_nextDart_iterate (x.1, x.2 + 2) h1
      have h2 := hiter k (14, 0)
      rw [hk] at h2
      exact (F.isMarking.1 x).1.symm.trans h2
  exact (hmain d).trans (hmain d').symm

/-- The link of every frame of the diagram of `J` is a knot. -/
theorem card_eq_one (F : Frame knotCode) : F.n = 1 := by
  have hall : ∀ i : Fin F.n, ∃ d, F.comp d = i := by
    intro i
    have : IsEmpty (Fin knotCode.1.loops) := inferInstanceAs (IsEmpty (Fin 0))
    have h0 : IsEmpty {i : Fin F.n // ∀ t, F.diagram i t ∉ F.diagram.crossings} :=
      F.loop.symm.isEmpty
    have h1 : ¬ ∀ t, F.diagram i t ∉ F.diagram.crossings := fun h => h0.false ⟨i, h⟩
    obtain ⟨t, ht⟩ := not_forall.1 h1
    exact F.isMarking.exists_comp_eq (not_not.1 ht)
  have : Unique (Fin F.n) :=
    { default := F.comp ((14, 0) : Fin 17 × ZMod 4)
      uniq := fun i => by
        obtain ⟨d, rfl⟩ := hall i
        exact comp_eq_comp F _ _ }
  exact (Fintype.card_fin F.n).symm.trans Fintype.card_unique

/-- **Two frames of `J`** are carried to one another over the sphere. -/
theorem exists_frame_position (F F₀ : Frame knotCode) (M : ℝ) :
    ∃ (β : OnePoint (EuclideanSpace ℝ (Fin 3)) ≃ₜ OnePoint (EuclideanSpace ℝ (Fin 3)))
      (S : OnePoint (EuclideanSpace ℝ (Fin 2)) ≃ₜ OnePoint (EuclideanSpace ℝ (Fin 2)))
      (U : Set (OnePoint (EuclideanSpace ℝ (Fin 2)))) (τ : Fin F.n ≃ Fin F₀.n)
      (χ : Fin F.n → ℝ → ℝ), (∀ i, IsCircleReparam (χ i)) ∧
      (∀ i t, β (F.link i t) = F₀.link (τ i) (χ i t)) ∧
      (∀ i t, S (F.diagram i t) = F₀.diagram (τ i) (χ i t)) ∧
      IsPreconnected U ∧ S.symm OnePoint.infty ∈ U ∧
      (∀ i t, (F.diagram i t : OnePoint (EuclideanSpace ℝ (Fin 2))) ∉ U) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), |x 2| ≤ M →
        (vertProj x : OnePoint (EuclideanSpace ℝ (Fin 2))) ∉ U →
        ∃ y : EuclideanSpace ℝ (Fin 3), β x = y ∧ S (vertProj x) = vertProj y := by
  have h := card_eq_one F
  have h₀ := card_eq_one F₀
  obtain ⟨n, L, D, hD, comp, par, hm, l⟩ := F
  obtain ⟨n₀, L₀, D₀, hD₀, comp₀, par₀, hm₀, l₀⟩ := F₀
  simp only at h h₀
  subst h h₀
  exact exists_sphere_position hD hD₀ (PD.Presents.sphereIsotopic ⟨comp, par, hm⟩
    ⟨comp₀, par₀, hm₀⟩ fun i j => Subsingleton.elim i j ▸ .refl) M

end FurtherProofs.DiscPair

end
