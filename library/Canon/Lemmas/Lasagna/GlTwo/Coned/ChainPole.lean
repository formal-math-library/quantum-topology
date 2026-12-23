/-
Paths of poles off a link of the three-sphere.
-/
import Canon.Lasagna.FramedLink
import Canon.Lemmas.Lasagna.DiffeoIsotopy.PolePath

/-!
# Poles off a sphere link

The complement of a link of the three-sphere is not empty, also with finitely many points taken
away, and two points of it are joined in it by smooth paths.

## Main results

* `Lasagna.GlTwo.exists_notMem_carrier_of_finite`, `Lasagna.GlTwo.exists_polePath`.
-/

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev Sph : Type := sphere (0 : E4) 1

theorem exists_link_carrier (T : SphereLink) :
    ∃ (n : ℕ) (K : Knot.Link (𝓡 3) Sph n), K.carrier = T.carrier := by
  obtain ⟨n, K, ν, -, -, -, -, h, -⟩ := T.exists_parametrization'
  refine ⟨n, K, ?_⟩
  ext x
  simp only [Knot.Link.mem_carrier, OrientedFramedLink.carrier, h, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨_, ⟨i, t, 1, one_pos, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, t, a, -, rfl⟩, rfl⟩
    exact ⟨i, t, rfl⟩

/-- A link and finitely many points do not fill the sphere. -/
theorem exists_notMem_carrier_of_finite (T : SphereLink) {S : Set Sph} (hS : S.Finite) :
    ∃ x, x ∉ T.carrier ∧ x ∉ S := by
  obtain ⟨n, K, hK⟩ := exists_link_carrier T
  obtain ⟨c, hc, hcS⟩ := exists_poleOff K hS
  refine ⟨turnedPole c, fun h => ?_, hcS⟩
  obtain ⟨i, t, e⟩ := Knot.Link.mem_carrier.1 (hK ▸ h)
  exact hc i t e

/-- **Two points off a link are joined by a path off it.** -/
theorem exists_polePath (T : SphereLink) {a b : Sph} (ha : a ∉ T.carrier) (hb : b ∉ T.carrier) :
    ∃ γ : ℝ → Sph, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ ∧ (∀ u, γ u ∉ T.carrier) ∧
      γ 0 = a ∧ γ 1 = b := by
  obtain ⟨n, K, hK⟩ := exists_link_carrier T
  obtain ⟨z, -, hz⟩ := exists_notMem_carrier_of_finite T ((finite_singleton b).insert a)
  rw [mem_insert_iff, mem_singleton_iff, not_or] at hz
  set R : E4 ≃ₗᵢ[ℝ] E4 := (Pole.turn z).trans (LinearIsometryEquiv.neg ℝ)
  set r : Sph ≃ Sph := Manifold.sphereEquiv R
  have hsouth : ∀ x : Sph, x ≠ z → (r x : E4) 3 ≠ -1 := fun x hx h => by
    have h3 : (Pole.sphereTurn z x : E4) 3 = 1 := by simpa [r, R] using h
    have hn := mem_sphere_zero_iff_norm.1 (Pole.sphereTurn z x).2
    have h2 := EuclideanSpace.real_norm_sq_eq (Pole.sphereTurn z x : E4)
    rw [hn, Fin.sum_univ_four, h3] at h2
    refine hx ((Pole.sphereTurn_eq_pole_iff z x).1 (Subtype.ext ?_))
    ext k
    fin_cases k <;> simp [Pole.pole, -Pole.coe_sphereTurn, h3] <;>
      nlinarith [sq_nonneg ((Pole.sphereTurn z x : E4) 0), sq_nonneg ((Pole.sphereTurn z x : E4) 1),
        sq_nonneg ((Pole.sphereTurn z x : E4) 2)]
  obtain ⟨ca, hca⟩ := exists_turnedPole_eq (hsouth a fun e => hz.1 e.symm)
  obtain ⟨cb, hcb⟩ := exists_turnedPole_eq (hsouth b fun e => hz.2 e.symm)
  have hrot : ∀ i t, K.rotate R i t = r (K i t) := fun i t =>
    Subtype.ext (Knot.Link.coe_rotate_apply _ _ _ _)
  have hoff : ∀ {x : Sph} {c}, x ∉ T.carrier → turnedPole c = r x →
      PoleOff (K.rotate R) ∅ c := fun {x c} hx hc => ⟨fun i t e => by
    rw [hrot, hc] at e
    exact hx (hK ▸ r.injective e ▸ Knot.Link.apply_mem_carrier K i t), notMem_empty _⟩
  obtain ⟨δ, hδ, h0, h1, hoffδ⟩ := exists_path_poleOff finite_empty (hoff ha hca) (hoff hb hcb)
  refine ⟨fun u => r.symm (turnedPole (δ u)), ?_, fun u h => ?_, ?_, ?_⟩
  · exact ((Manifold.contMDiff_sphereEquiv (n := 3) R.symm).of_le le_top).comp
      ((contDiff_coe_turnedPole.contMDiff.codRestrict_sphere fun c => (turnedPole c).2).comp
        hδ.contMDiff)
  · obtain ⟨i, t, e⟩ := Knot.Link.mem_carrier.1 (hK ▸ h)
    exact (hoffδ u).1 i t (by rw [hrot, e, Equiv.apply_symm_apply])
  · show r.symm (turnedPole (δ 0)) = a
    rw [h0, hca, Equiv.symm_apply_apply]
  · show r.symm (turnedPole (δ 1)) = b
    rw [h1, hcb, Equiv.symm_apply_apply]

end Lasagna.GlTwo

end
