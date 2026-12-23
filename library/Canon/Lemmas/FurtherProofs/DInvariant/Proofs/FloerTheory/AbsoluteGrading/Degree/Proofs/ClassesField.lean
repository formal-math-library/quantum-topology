import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Fields

/-!
# Differences of the degree from the models

In a frame a class between two generators is one between their preimages, so by the law of discs
their values differ by its relative degree.  Where values are unique this is a difference of the
degree.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.modelDegree_sub_eq`: differences of the
  degree. -/

open Set Function HeegaardFloer FloerAnalysis

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- **Differences of the degree**: generators with torsion joined by a class have degrees that
differ by its relative degree, where values are unique at torsion. -/
theorem modelDegree_sub_eq {Ms : GradingModels}
    (hframe : ∀ E : PointedDiagram, E.k = 1 → ∃ e s, IsFrame E (Ms E.d E.d_pos) e s)
    (huniq : ∀ (E : PointedDiagram), E.k = 1 → ∀ (x : E.Generator), IsTorsionAt E x →
      ∀ q q', HasDegree Ms E x q → HasDegree Ms E x q' → q = q')
    (E : PointedDiagram) (hk : E.k = 1) (x y : E.Generator) (m : ℤ) (hx : IsTorsionAt E x)
    (hm : E.HasDegreeDifference x y m) : modelDegree Ms E x - modelDegree Ms E y = m := by
  have hy : IsTorsionAt E y := fun d hd => by
    have := hx _ ((hm.trans hd).trans hm.symm)
    linarith
  obtain ⟨e, s, hf⟩ := hframe E hk
  obtain ⟨p, u, qx, hp, hu, hqx⟩ := hf.exists_hasValue x
  obtain ⟨r, v, qy, hr, hv, hqy⟩ := hf.exists_hasValue y
  rw [modelDegree_eq ⟨e, s, p, hf, hp, hu ▸ hqx⟩ fun q hq =>
      huniq E hk x hx q qx hq ⟨e, s, p, hf, hp, hu ▸ hqx⟩,
    modelDegree_eq ⟨e, s, r, hf, hr, hv ▸ hqy⟩ fun q hq =>
      huniq E hk y hy q qy hq ⟨e, s, r, hf, hr, hv ▸ hqy⟩]
  obtain ⟨φ, μ, nw, hμ, hn, rfl⟩ := (hasDegreeDifference_iff_of_isPointedDiffeomorphism
    hf.isPointedDiffeomorphism rfl hu hp.symm hv hr.symm m).1 hm
  rw [GradingModel.HasValue.sub_eq hf.general hμ (hn (0 : Fin 1)) hqx hqy
    (hu ▸ hf.isCentredAt hp hx :)]
  simp [maslovDifference]
  exact (Fin.sum_univ_one fun i => (nw i : ℚ)).symm

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
