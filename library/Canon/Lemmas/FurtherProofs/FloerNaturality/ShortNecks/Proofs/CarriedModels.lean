/-
Stabilised multi-diagrams that are carried to each other.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NeckComplex
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.CarriedMulti

/-!
# Carried models

A map of surfaces carries the circles of a multi-diagram to those of another one, and a map of the
torus carries the circles there.  A map of the stabilised surfaces that is made of both carries the
circles and the generators of one stabilised multi-diagram to those of the other.

## Main results

* `FurtherProofs.FloerNaturality.IsCarriedMulti.model`: the circles.
* `FurtherProofs.FloerNaturality.carries_overGenerator`: the generators.
* `FurtherProofs.FloerNaturality.AreAbove.carried`: generators over selected ones.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab SymmetricProductSpace
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A marked surface carries the generators to their images. -/
theorem carries_markedPoint {n : ℕ} {D : MultiDiagram n} (Z : MarkedSurface D.Surface) {i j : Fin n}
    (x : D.Generator i j) : Carries Z.map x.1 (markedPoint D Z i j x).1 := by
  obtain ⟨p, hp⟩ := mk_surjective x.1
  exact ⟨p, Equiv.refl _, hp, (SymFamily.symmetricMap_mk Z.map p).symm.trans (congrArg _ hp)⟩

section Carried

variable {n n' : ℕ} {D : MultiDiagram n} {D' : MultiDiagram n'} {ι : Fin n → Fin n'}
  {g : D.Surface → D'.Surface} {c : BoundaryCoordinates D.Surface 1}
  {c' : BoundaryCoordinates D'.Surface 1} {hc : (c.coord 0).target = ball 0 4}
  {hc' : (c'.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)}
  {hdis' : Disjoint (c'.coord 0).source (circleUnion D' ∪ range D'.w)}
  {δ : Fin n → Circle → AngleTorus} {hδ : IsTorusSystem δ} {δ' : Fin n' → Circle → AngleTorus}
  {hδ' : IsTorusSystem δ'} {Φ : ModelSurface c → ModelSurface c'} {ρ : AngleTorus → AngleTorus}
  (hold : ∀ x ∈ circleUnion D ∪ range D.w, Φ (oldMap c x) = oldMap c' (g x))
  (hnew : ∀ i t, Φ (newMap c (δ i t)) = newMap c' (ρ (δ i t)))

include hold hnew

/-- **The circles of the stabilised multi-diagrams** are carried to each other. -/
theorem IsCarriedMulti.model (H : IsCarriedMulti D D' ι g)
    (hρ : ∀ i, ρ '' range (δ i) = range (δ' (ι i))) :
    IsCarriedMulti (modelMultiDiagram D c hc hdis hδ) (modelMultiDiagram D' c' hc' hdis' hδ') ι
      Φ where
  surjective := H.surjective
  genus := congrArg (· + 1) H.genus
  one := H.one
  one' := H.one'
  curve i := by
    have h1 : range (Φ ∘ newMap c ∘ δ i) = range (newMap c' ∘ δ' (ι i)) := by
      rw [range_comp (newMap c') (δ' (ι i)), ← hρ, ← range_comp, ← range_comp]
      exact congrArg range (funext (hnew i))
    have h2 : (range fun k => range (Φ ∘ oldMap c ∘ D.curve i k)) =
        range fun k => range (oldMap c' ∘ D'.curve (ι i) k) := by
      have e : ∀ k, range (Φ ∘ oldMap c ∘ D.curve i k) = oldMap c' '' range (g ∘ D.curve i k) :=
        fun k => (congrArg range (funext fun t =>
          hold _ (.inl (mem_iUnion₂.2 ⟨i, k, t, rfl⟩)))).trans (range_comp (oldMap c') _)
      have h := congrArg (image (image (oldMap c'))) (H.curve i)
      rw [← range_comp, ← range_comp] at h
      exact (congrArg range (funext e)).trans (h.trans (congrArg range (funext fun k =>
        (range_comp (oldMap c') (D'.curve (ι i) k)).symm)))
    have key : ∀ {S T : Type} {d : ℕ} (F : S → T) (A : Fin d → Circle → S) (a : Circle → S),
        (range fun k => range (F ∘ (Fin.snoc A a : Fin (d + 1) → Circle → S) k)) =
          insert (range (F ∘ a)) (range fun k => range (F ∘ A k)) := fun F A a => by
      rw [← Fin.range_snoc]
      exact congrArg range (Fin.comp_snoc (fun γ => range (F ∘ γ)) A a)
    exact (key Φ _ _).trans ((congrArg₂ insert h1 h2).trans (key id _ _).symm)
  w m m' := (hold _ (.inr ⟨m, rfl⟩)).trans (congrArg (oldMap c') (H.w m m'))

/-- **The generators of the stabilised multi-diagrams** are carried to each other. -/
theorem carries_overGenerator {i j : Fin n} {i' j' : Fin n'} {x : D.Generator i j}
    {y : D'.Generator i' j'} (h : Carries g x.1 y.1) {p : AngleTorus}
    (hp : p ∈ range (δ i) ∩ range (δ j)) (hp' : ρ p ∈ range (δ' i') ∩ range (δ' j')) :
    Carries Φ (overGenerator hc hdis hδ x hp).1 (overGenerator hc' hdis' hδ' y hp').1 := by
  obtain ⟨q, σ, hq, hy⟩ := h
  have hqD : ∀ k, q k ∈ circleUnion D ∪ range D.w := fun k => by
    obtain ⟨u, hu, hux⟩ := x.2.1
    obtain ⟨l, hl⟩ := SymmetricProductSpace.mem_points_mk.1 (show q k ∈ points (mk u) from
      hux ▸ hq ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩)
    obtain ⟨t, ht⟩ := hu l
    exact .inl (mem_iUnion₂.2 ⟨i, l, t, ht.trans hl⟩)
  obtain ⟨t, rfl⟩ := hp.1
  let σ' : Fin (D'.d + 1) ≃ Fin (D.d + 1) :=
    ⟨Fin.cases 0 fun k => (σ k).succ, Fin.cases 0 fun k => (σ.symm k).succ,
      Fin.cases rfl fun k => congrArg Fin.succ (σ.symm_apply_apply k),
      Fin.cases rfl fun k => congrArg Fin.succ (σ.apply_symm_apply k)⟩
  refine ⟨Fin.cons (newMap c (δ i t)) (oldMap c ∘ q), σ',
    (gluePoint_mk q _).symm.trans (congrArg (fun z => gluePoint (oldMap c) (z, _)) hq), ?_⟩
  refine Eq.trans (congrArg mk (funext (Fin.cases ?_ fun k => ?_)))
    ((gluePoint_mk (g ∘ q ∘ σ) _).symm.trans
      (congrArg (fun z => gluePoint (oldMap c') (z, newMap c' (ρ (δ i t)))) hy))
  · exact hnew i t
  · exact hold _ (hqD (σ k))

end Carried

/-- Selected generators over selected generators are carried to such. -/
theorem AreAbove.carried {D D' : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
    {c' : BoundaryCoordinates D'.Surface 1} {hc : (c.coord 0).target = ball 0 4}
    {hc' : (c'.coord 0).target = ball 0 4}
    {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)}
    {hdis' : Disjoint (c'.coord 0).source (circleUnion D' ∪ range D'.w)}
    {δ δ' : Fin 3 → Circle → AngleTorus} {hδ : IsTorusSystem δ} {hδ' : IsTorusSystem δ'}
    {i j i' j' : Fin 3} {S : Set (D.Generator i j)}
    {S' : Set ((modelMultiDiagram D c hc hdis hδ).Generator i j)} (h : AreAbove hc hdis hδ S S')
    (E : D.Generator i j ≃ D'.Generator i' j')
    (e : (modelMultiDiagram D c hc hdis hδ).Generator i j ≃
      (modelMultiDiagram D' c' hc' hdis' hδ').Generator i' j') {ρ : AngleTorus ≃ AngleTorus}
    (hρ : ∀ p, ρ p ∈ range (δ' i') ∩ range (δ' j') → p ∈ range (δ i) ∩ range (δ j))
    (he : ∀ x p (hp : p ∈ range (δ i) ∩ range (δ j)) (hp' : ρ p ∈ range (δ' i') ∩ range (δ' j')),
      e (overGenerator hc hdis hδ x hp) = overGenerator hc' hdis' hδ' (E x) hp') :
    AreAbove hc' hdis' hδ' (E '' S) (e '' S') := by
  intro y p hp
  obtain ⟨x, rfl⟩ := E.surjective y
  obtain ⟨p, rfl⟩ := ρ.surjective p
  rw [← he x p (hρ p hp) hp, e.injective.mem_set_image, E.injective.mem_set_image]
  exact h x p (hρ p hp)

end FurtherProofs.FloerNaturality

end
