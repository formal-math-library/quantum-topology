/-
Chain maps of labelled states that make and take away a circle.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.KeptPlaces

/-!
# Making and taking away a circle

Let a drawn link with one circle more be equivalent, by an isotopy of the circle say, to another
drawn link.  On homology the chain maps to this link that keep the first one and raise the degree by
one are the multiples of one map, and so are the chain maps back.

## Main results

* `Canon.LinkHomology.EqOnHomology.extendStates`: equality on homology over other rings.
* `Canon.LinkHomology.KeepsOver.exists_smul_circleIn`,
  `Canon.LinkHomology.KeepsOver.exists_smul_circleOut`: maps that make and take away a circle.
-/

noncomputable section

open KhRTwo

namespace Canon.LinkHomology

variable {R : Type*} [CommRing R] [Module.IsTorsionFree ℤ R]

/-- **Integral maps that agree on homology** do so with other coefficients. -/
theorem EqOnHomology.extendStates {D D' : LinkDiagram} {f g : Chains ℤ D →ₗ[ℤ] Chains ℤ D'}
    (h : EqOnHomology ℤ f g) :
    EqOnHomology R (LinkHomology.extendStates R f) (LinkHomology.extendStates R g) := by
  intro z hz
  obtain ⟨n, b, w, hb, hw⟩ := exists_integral_coordinates z
  have hsum : z = ∑ j, b j • castStates R D (w j) := by
    funext i
    rw [hw, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, castStates_apply, zsmul_eq_mul, smul_eq_mul, mul_comm]
  rw [hsum, map_sum] at hz
  simp only [map_smul, khovanovDifferential_castStates] at hz
  choose u hu using fun j => h (w j) (funext fun x =>
    eq_zero_of_sum_smul_castStates hb (congrFun hz x) j)
  refine ⟨∑ j, b j • castStates R D' (u j), ?_⟩
  simp only [hsum, map_sum, map_smul, khovanovDifferential_castStates, hu, extendStates_castStates,
    map_sub, smul_sub, Finset.sum_sub_distrib]

variable {Z V W : DrawnDiagram} {S : Set (ℝ × ℝ)}
  {M : Z.diagram.addCircle.Relabelling V.diagram} (h : IsAddedCircle Z V M)
  (hcross : ∀ x, Z.drawing.crossingPoint x ∈ S) (hover : ∀ p, ∃ y ∈ S, IsOver Z p y)
  {E : Chains R V.diagram →ₗ[R] Chains R W.diagram}
  {E' : Chains R W.diagram →ₗ[R] Chains R V.diagram}
include h hcross hover

/-- **Maps that make a circle.**  If the drawn link `V`, which is `Z` with one circle more, is
equivalent to `W`, then the chain maps from `Z` to `W` that keep `Z` and raise the degree by one
are, on homology, the multiples of one map. -/
theorem KeepsOver.exists_smul_circleIn (hm : Matches Z W id S) (hE' : KeepsOver W V S 0 E')
    (hEE' : EqOnHomology R (E ∘ₗ E') LinearMap.id)
    {P : Chains R Z.diagram →ₗ[R] Chains R W.diagram} (hP : KeepsOver Z W S 1 P) :
    ∃ c : R, EqOnHomology R P (c • (E ∘ₗ LinkHomology.extendStates R (circleIn M))) := by
  obtain ⟨n, b, Q, hQ, h'⟩ := (hE'.comp hP hm).exists_areIntegralParts
  obtain ⟨c, hc⟩ := hQ.exists_eq_smul fun j =>
    h.exists_eq_smul_circleIn hcross hover (h' j).1 (h' j).2.1 (h' j).2.2
  refine ⟨c, (hEE'.comp_right hP.comm).symm.trans (.of_eq ?_)⟩
  rw [LinearMap.comp_assoc, hc, LinearMap.comp_smul]

/-- **Maps that take a circle away** are, on homology, the multiples of one map. -/
theorem KeepsOver.exists_smul_circleOut (hm : Matches V W id S) (hE : KeepsOver V W S 0 E)
    (hEE' : EqOnHomology R (E ∘ₗ E') LinearMap.id)
    {P : Chains R W.diagram →ₗ[R] Chains R Z.diagram} (hP : KeepsOver W Z S 1 P) :
    ∃ c : R, EqOnHomology R P (c • (LinkHomology.extendStates R (circleOut M) ∘ₗ E')) := by
  obtain ⟨n, b, Q, hQ, h'⟩ := (hP.comp hE hm).exists_areIntegralParts
  obtain ⟨c, hc⟩ := hQ.exists_eq_smul fun j =>
    h.exists_eq_smul_circleOut hcross hover (h' j).1 (h' j).2.1 (h' j).2.2
  refine ⟨c, (hEE'.comp_left hP.comm).symm.trans (.of_eq ?_)⟩
  rw [← LinearMap.comp_assoc, hc, LinearMap.smul_comp]

end Canon.LinkHomology

end
