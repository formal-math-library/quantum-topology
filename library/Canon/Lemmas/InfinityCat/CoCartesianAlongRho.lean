import Canon.Lemmas.InfinityCat.CommutativeModules.SegalLegs

/-!
# CoCartesian edges are detected along the `ρ^i`

In a symmetric monoidal infinity-category an edge is coCartesian when its composites with the
coCartesian edges over the `ρ^i` are.

## Main results

* `InfinityCat.IsSymmetricMonoidal.isCoCartesianEdge_of_rho`
-/

universe w

open CategoryTheory Simplicial Opposite SSet Limits

namespace InfinityCat

variable {X : SSet.{w}} {q : X ⟶ NFin.{w}}

/-- An edge is coCartesian if its composites with coCartesian edges over the `ρ^i` are. -/
theorem IsSymmetricMonoidal.isCoCartesianEdge_of_rho (hq : IsSymmetricMonoidal q)
    {a b : X _⦋0⦌} (e : Edge a b) {n : ℕ} (hb : q.app _ b = NFin.pt n)
    (h : ∀ i, ∃ (c : X _⦋0⦌) (g : Edge b c) (f : Edge a c), IsCoCartesianEdge q g.edge ∧
      q.app _ g.edge = (NFin.rho n i).edge ∧ Nonempty (Edge.CompStruct e g f) ∧
      IsCoCartesianEdge q f.edge) :
    IsCoCartesianEdge q e.edge := by
  let q' : X ⟶ nerve FinPtd.{w} := q
  have hi : InnerFibration q' := hq.isCoCartesianFibration.1
  have := quasicategory_of_innerFibration q'
  obtain ⟨F, hF, hE⟩ := hq.segal n
  have key : ∀ {s : (nerve FinPtd.{w}) _⦋0⦌}, q'.app _ b = s →
      ∀ {t : Fin n → (nerve FinPtd.{w}) _⦋0⦌} {φ : ∀ i, Edge s (t i)}
        {F : ∀ i, (fibre q' s : SSet.{w}) ⟶ fibre q' (t i)},
      (∀ i, IsAssociatedFunctor q' (φ i) (F i)) → IsEquivalence (Pi.lift F) →
      (∀ i, (φ i).edge = (NFin.rho n i).edge) → IsCoCartesianEdge q' e.edge := by
    rintro s rfl t φ F hF hE hφ
    refine IsCoCartesianEdge.of_pi_lift hq.isCoCartesianFibration e hF hE fun i => ?_
    obtain ⟨c, g, f, hg, hgq, hc, hf⟩ := h i
    exact ⟨c, g, f, hg, hgq.trans (hφ i).symm, hc, hf⟩
  exact key hb hF hE fun _ => rfl

end InfinityCat
