import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Gap
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Handles.Proofs.StabilisedTorsion

/-!
# The gap on a model

A degree that diffeomorphisms carry changes by one number under all stabilisations of a diagram
next to its basepoint, as each of them is a diffeomorphic image of one model.  When interchanging
the two systems changes the sign of the degree it changes the sign of this number.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.HasStabilisationGap.modelGenerator_sub`: the
  number on a model.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_hasStabilisationGap`,
  `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.HasStabilisationGap.unique`: the number
  exists and is unique.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.HasStabilisationGap.dual`: the two systems
  interchanged. -/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab FloerAnalysis.FlavourLevels

open SymmetricProductSpace (points)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {δ : PointedDegree} {E : PointedDiagram} {x : E.Generator} {g g' : ℚ}
  {c : BoundaryCoordinates E.Surface 1} {hct : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper ∪ range E.w)}

/-- A generator with torsion has one on the model over it. -/
theorem isTorsionAt_modelGenerator (ht : IsTorsionAt E x) :
    IsTorsionAt (modelDiagram E c hct hdis) (modelGenerator hct hdis x) := fun m hm => by
  rw [hasDegreeDifference_modelGenerator_iff] at hm
  exact ht m hm

/-- **The gap on a model**: at the generator of the model the degree is higher by the gap. -/
theorem HasStabilisationGap.modelGenerator_sub (h : HasStabilisationGap δ E x g)
    (hct : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper ∪ range E.w))
    (hc : ∃ m, c.point 0 ∈
      connectedComponentIn (⋃ j, range (E.lower j) ∪ range (E.upper j))ᶜ (E.w m)) :
    δ (modelDiagram E c hct hdis) (modelGenerator hct hdis x) - δ E x = g := by
  obtain ⟨f, hf, hold⟩ := exists_isStabilisationMap_modelDiagram E c hct hdis
  have hw : f '' range E.w = range (modelDiagram E c hct hdis).w := by
    show f '' range E.w = range (oldMap c ∘ E.w)
    rw [range_comp (oldMap c) E.w]
    exact EqOn.image_eq fun _ ⟨j, hj⟩ => hj ▸ hold ((notMem_coord_source E c hdis).2.2 j)
  obtain ⟨x', hx', hover⟩ :=
    ((isStabilisedSet_stabilisedSet hf {x}).mem_iff_modelGenerator hold x).1 rfl
  rw [mem_singleton_iff] at hx'
  subst hx'
  exact h _ _ f hf hw hc _ hover

/-- **All stabilisations have the gap of a model.** -/
theorem hasStabilisationGap_of_model
    (hdiffeo : ∀ (E E' : PointedDiagram) (e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E'.Surface),
      E.k = 1 → E.IsPointedDiffeomorphism E' e → ∀ (h : E'.d = E.d) (x : E.Generator)
        (y : E'.Generator) (q : Fin E.d → E.Surface), x.1 = SymmetricProductSpace.mk q →
        y.1 = SymmetricProductSpace.mk (fun i => e (q (Fin.cast h i))) → IsTorsionAt E x →
        δ E' y = δ E x)
    (hk : E.k = 1) (ht : IsTorsionAt E x) (hct : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper ∪ range E.w))
    (hc : ∃ m, c.point 0 ∈
      connectedComponentIn (⋃ j, range (E.lower j) ∪ range (E.upper j))ᶜ (E.w m)) :
    HasStabilisationGap δ E x
      (δ (modelDiagram E c hct hdis) (modelGenerator hct hdis x) - δ E x) := by
  intro E' p f hf hw hp y hxy
  obtain ⟨Φ, h, q, hΦ, hq, hy⟩ := exists_modelGenerator_carried hk hf hw hp hct hdis hc hxy
  rw [hdiffeo _ E' Φ (show (modelDiagram E c hct hdis).k = 1 from hk) hΦ h _ y q hq hy
    (isTorsionAt_modelGenerator ht)]

/-- **The gap exists** at a generator with torsion. -/
theorem exists_hasStabilisationGap
    (hdiffeo : ∀ (E E' : PointedDiagram) (e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E'.Surface),
      E.k = 1 → E.IsPointedDiffeomorphism E' e → ∀ (h : E'.d = E.d) (x : E.Generator)
        (y : E'.Generator) (q : Fin E.d → E.Surface), x.1 = SymmetricProductSpace.mk q →
        y.1 = SymmetricProductSpace.mk (fun i => e (q (Fin.cast h i))) → IsTorsionAt E x →
        δ E' y = δ E x)
    (hk : E.k = 1) (ht : IsTorsionAt E x) : ∃ g, HasStabilisationGap δ E x g := by
  obtain ⟨c, hct, hdis, hc⟩ := exists_regionCoordinates E ⟨0, by omega⟩
  exact ⟨_, hasStabilisationGap_of_model hdiffeo hk ht hct hdis ⟨_, hc⟩⟩

/-- **The gap is unique.** -/
theorem HasStabilisationGap.unique (hk : E.k = 1) (h : HasStabilisationGap δ E x g)
    (h' : HasStabilisationGap δ E x g') : g = g' := by
  obtain ⟨c, hct, hdis, hc⟩ := exists_regionCoordinates E ⟨0, by omega⟩
  exact (h.modelGenerator_sub hct hdis ⟨_, hc⟩).symm.trans
    (h'.modelGenerator_sub hct hdis ⟨_, hc⟩)

/-- **Interchanging the two systems changes the sign of the gap.** -/
theorem HasStabilisationGap.dual
    (hdual : ∀ (E : PointedDiagram), E.k = 1 → ∀ x : (Duality.dual E).Generator,
      IsTorsionAt E (Duality.dualGenerator E x) →
        δ (Duality.dual E) x = -δ E (Duality.dualGenerator E x))
    (hk : E.k = 1) {x : (Duality.dual E).Generator}
    (ht : IsTorsionAt E (Duality.dualGenerator E x))
    (h : HasStabilisationGap δ E (Duality.dualGenerator E x) g) :
    HasStabilisationGap δ (Duality.dual E) x (-g) := by
  intro E' p f hf hw hp y hxy
  obtain ⟨a, b, q, hpn, hab, hsrc, htgt, hf₁, hf₂, hor, hl, hu⟩ := hf
  have hf' : PointedDiagram.IsStabilisationMap E (Duality.dual E') p f :=
    ⟨b, a, q, fun hmem => hpn (hmem.imp_left Or.symm), (inter_comm _ _).trans hab, hsrc,
      htgt.trans (congrArg compl (union_comm _ _)), hf₁, hf₂, hor, hu, hl⟩
  have hp' : ∃ m, p ∈
      connectedComponentIn (⋃ j, range (E.lower j) ∪ range (E.upper j))ᶜ (E.w m) := by
    simpa only [union_comm] using hp
  set y' : (Duality.dual E').Generator := (Duality.dualGenerator E').symm y
  have hxy' : ∀ a ∈ points (Duality.dualGenerator E x).1, f a ∈ points y'.1 := hxy
  -- the stabilised diagram has one basepoint and torsion at the generator
  have hk' : E'.k = 1 := by
    have hinj : InjOn f (range E.w) := f.injOn.mono fun z hz => by
      rw [hsrc]
      rintro rfl
      exact hpn (Or.inr hz)
    rw [← hk, ← Fintype.card_fin E'.k, ← Fintype.card_fin E.k]
    have h₁ := congrArg ncard hw
    rw [hinj.ncard_image, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      Nat.card_range_of_injective E.w_injective, Nat.card_range_of_injective E'.w_injective] at h₁
    simpa using h₁.symm
  have ht' : IsTorsionAt E' y := fun m hm => by
    refine isTorsionAt_of_isStabilisationMap hk hf' hw hp' hxy' ht m ?_
    exact (Duality.hasDegreeDifference_dual_iff E' y' y' m).2 (by simpa [y'] using hm)
  have h₁ := h (Duality.dual E') p f hf' hw hp' y' hxy'
  have h₂ := hdual E' hk' y' (by simpa [y'] using ht')
  simp only [y', Equiv.apply_symm_apply] at h₂
  have h₃ := hdual E hk x ht
  linarith

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
