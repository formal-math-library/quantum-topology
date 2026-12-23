/-
Links that run alike, with other parameters and other numbers of their components.
-/
import Canon.Knot.Movie
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Knot.OrientedImage

/-!
# Links with other parameters

Two links with the same points and the same directions differ by the numbers of their components
and by changes of parameter of the circles.

## Main definitions

* `FurtherTheorems.TangleCobordism.RunsLike L' L e φ`: the component of `L'` with the number `i` is the
  component of `L` with the number `e i`, run with the parameters `φ i`.
* `FurtherTheorems.TangleCobordism.linkAlong`: the link with other parameters.

## Main results

* `FurtherTheorems.TangleCobordism.exists_runsLike`
-/

open Set Diagram
open scoped Manifold ContDiff

namespace FurtherTheorems.TangleCobordism

variable {n n' : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
  {e : Fin n' ≃ Fin n} {φ : Fin n' → ℝ → ℝ}

/-- The component of `L'` with the number `i` is the component of `L` with the number `e i`, run
with the parameters `φ i`. -/
structure RunsLike (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n')
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (e : Fin n' ≃ Fin n) (φ : Fin n' → ℝ → ℝ) : Prop where
  isCircleReparam : ∀ i, IsCircleReparam (φ i)
  apply_eq : ∀ i s, L' i s = L (e i) (φ i s)

/-- Changes of parameter keep the parameter points. -/
theorem sameParam_equiv_iff (hφ : ∀ i, IsCircleReparam (φ i)) {i j : Fin n'} {s t : ℝ} :
    SameParam (e i) (e j) (φ i s) (φ j t) ↔ SameParam i j s t := by
  rw [← sameParam_reparam_iff hφ]
  exact and_congr_left' e.injective.eq_iff

/-- A link runs like itself. -/
theorem RunsLike.refl (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    RunsLike L L (Equiv.refl _) fun _ => id :=
  ⟨fun _ => isCircleReparam_id, fun _ _ => rfl⟩

/-- If a link runs like another one, the other one runs like it. -/
theorem RunsLike.symm (h : RunsLike L' L e φ) :
    RunsLike L L' e.symm fun j => Function.invFun (φ (e.symm j)) :=
  ⟨fun _ => (h.isCircleReparam _).invFun, fun j s => by
    rw [h.apply_eq, Equiv.apply_symm_apply, (h.isCircleReparam _).apply_invFun]⟩

/-- Links that run like one another in turn run alike. -/
theorem RunsLike.trans {n'' : ℕ}
    {L'' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n''}
    {e' : Fin n'' ≃ Fin n'} {φ' : Fin n'' → ℝ → ℝ} (h' : RunsLike L'' L' e' φ')
    (h : RunsLike L' L e φ) : RunsLike L'' L (e'.trans e) fun i => φ (e' i) ∘ φ' i :=
  ⟨fun _ => (h.isCircleReparam _).comp (h'.isCircleReparam _), fun i s => by
    rw [h'.apply_eq, h.apply_eq]
    rfl⟩

/-- A link with other parameters and other numbers of its components. -/
noncomputable def linkAlong
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (e : Fin n' ≃ Fin n) (hφ : ∀ i, IsCircleReparam (φ i)) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n' :=
  (L.sublink e.toEmbedding).reparam φ (fun i => (hφ i).1) (fun i => (hφ i).2.2)
    fun i => (hφ i).2.1

theorem runsLike_linkAlong (hφ : ∀ i, IsCircleReparam (φ i)) :
    RunsLike (linkAlong L e hφ) L e φ := ⟨hφ, fun _ _ => rfl⟩

/-- Links that run alike have the same points. -/
theorem RunsLike.carrier_eq (h : RunsLike L' L e φ) : L'.carrier = L.carrier := by
  ext x
  simp only [Knot.Link.mem_carrier, h.apply_eq]
  constructor
  · rintro ⟨i, s, rfl⟩
    exact ⟨e i, φ i s, rfl⟩
  · rintro ⟨j, t, rfl⟩
    obtain ⟨s, hs⟩ := (h.isCircleReparam (e.symm j)).surjective t
    exact ⟨e.symm j, s, by rw [hs, Equiv.apply_symm_apply]⟩

/-- The velocity of a link that runs like another one. -/
theorem RunsLike.deriv_eq (h : RunsLike L' L e φ) (i : Fin n') (s : ℝ) :
    deriv (L' i) s = deriv (φ i) s • deriv (L (e i)) (φ i s) := by
  have h1 : (L' i : ℝ → _) = L (e i) ∘ φ i := funext (h.apply_eq i)
  rw [h1]
  exact (((L.contDiff (e i)).differentiable (by simp) _).hasDerivAt.scomp s
    ((h.isCircleReparam i).1.differentiable (by simp) s).hasDerivAt).deriv

/-- Two links with the same points run alike if at some point of every component they have the same
direction. -/
theorem exists_runsLike (hc : L'.carrier = L.carrier)
    (hd : ∀ i, ∃ s j t, L' i s = L j t ∧ ∃ c : ℝ, 0 < c ∧ deriv (L' i) s = c • deriv (L j) t) :
    ∃ (e : Fin n' ≃ Fin n) (φ : Fin n' → ℝ → ℝ), RunsLike L' L e φ := by
  obtain rfl : n' = n := by
    rw [← L'.card_connectedComponents_carrier, hc, L.card_connectedComponents_carrier]
  obtain ⟨σ, hσ⟩ := L.exists_perm_range_subset_of_carrier_eq L' hc.symm
  have key : ∀ i, ∃ φ : ℝ → ℝ, IsCircleReparam φ ∧ ∀ s, L' i s = L (σ i) (φ s) := by
    intro i
    obtain ⟨s, j, t, hst, c, hc, hcd⟩ := hd i
    obtain ⟨t', ht'⟩ := hσ i ⟨s, rfl⟩
    obtain rfl : σ i = j := (L.injective (ht'.trans hst)).1
    obtain ⟨φ, h1, h2, h3, h4⟩ := Knot.Link.exists_reparam_of_range_subset (L.contDiff (σ i))
      (L.periodic _) (L.deriv_ne_zero _) (fun _ _ h => (L.injective h).2) (L'.contDiff i)
      (L'.periodic i) (L'.deriv_ne_zero i) (fun _ _ h => (L'.injective h).2) (hσ i)
      ⟨s, t, hst, c, hc, hcd⟩
    exact ⟨φ, ⟨h1, h3, h2⟩, h4⟩
  choose φ h1 h2 using key
  exact ⟨σ, φ, h1, h2⟩

end FurtherTheorems.TangleCobordism
