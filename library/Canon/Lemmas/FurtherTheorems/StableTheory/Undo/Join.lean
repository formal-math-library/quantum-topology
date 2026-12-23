/-
Coordinates of a sphere as the join of two spheres.
-/
import Canon.Lemmas.Manifold.RadialCollar
import Canon.Lemmas.FurtherNotions.CompressionBody.Polar

/-!
# Join coordinates of a sphere

A splitting of Euclidean space in two factors makes the sphere the join of the spheres of the
factors.  The complement of each of these is the product of the other one with a factor, by the
central projection.

## Main definitions

* `FurtherTheorems.StableTheory.joinRay`: the point of the sphere on the ray through a vector.

## Main results

* `FurtherTheorems.StableTheory.isLocalDiffeomorph_joinRay`,
  `FurtherTheorems.StableTheory.injective_joinRay`: the coordinates off the first sphere.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.StableTheory

variable {k m n : ℕ}

/-- The point of the sphere on the ray through a vector given by two components. -/
def joinRay (L : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m + 1))) ≃L[ℝ]
    EuclideanSpace ℝ (Fin (n + 1)))
    (p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m + 1))) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  Schoenflies.sphereRetraction n (L p)

variable {L : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m + 1))) ≃L[ℝ]
    EuclideanSpace ℝ (Fin (n + 1))}

/-- The point on a ray does not depend on the vector. -/
theorem joinRay_smul {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin k))
    (y : EuclideanSpace ℝ (Fin (m + 1))) : joinRay L (t • x, t • y) = joinRay L (x, y) := by
  rw [joinRay, show ((t • x, t • y) : _ × _) = t • (x, y) from rfl, map_smul,
    Schoenflies.sphereRetraction_smul ht]
  rfl

/-- Vectors on one ray are proportional. -/
theorem exists_smul_of_joinRay_eq {p q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m + 1))}
    (hp : p ≠ 0) (hq : q ≠ 0) (h : joinRay L p = joinRay L q) : ∃ t : ℝ, 0 < t ∧ q = t • p := by
  have hp' : L p ≠ 0 := fun e => hp (L.injective (e.trans (map_zero L).symm))
  have hq' : L q ≠ 0 := fun e => hq (L.injective (e.trans (map_zero L).symm))
  have h1 := congrArg Subtype.val h
  rw [joinRay, joinRay, Schoenflies.coe_sphereRetraction hp',
    Schoenflies.coe_sphereRetraction hq'] at h1
  refine ⟨‖L q‖ * ‖L p‖⁻¹, by positivity, L.injective ?_⟩
  rw [map_smul, mul_smul, h1, smul_inv_smul₀ (norm_ne_zero_iff.2 hq')]

/-- The point on a ray depends smoothly on the vector. -/
theorem contMDiffAt_joinRay {p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m + 1))}
    (hp : p ≠ 0) : ContMDiffAt ((𝓡 k).prod (𝓡 (m + 1))) (𝓡 n) ∞ (joinRay L) p := by
  have hp' : L p ≠ 0 := fun e => hp (L.injective (e.trans (map_zero L).symm))
  have h1 : ContMDiffAt ((𝓡 k).prod (𝓡 (m + 1))) (𝓡 (n + 1)) ∞ L p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact L.contDiff.contMDiff.contMDiffAt
  exact (Manifold.contMDiffAt_sphereRetraction hp').comp p h1

/-- The coordinates off the first sphere are injective. -/
theorem injective_joinRay : Injective fun p : EuclideanSpace ℝ (Fin k) ×
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 => joinRay L (p.1, p.2) := by
  rintro ⟨x, v⟩ ⟨y, w⟩ h
  have hne : ∀ (z : EuclideanSpace ℝ (Fin k)) (u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1),
      ((z, (u : EuclideanSpace ℝ (Fin (m + 1)))) : _ × _) ≠ 0 := fun z u e =>
    ne_zero_of_mem_unit_sphere u (congrArg Prod.snd e)
  obtain ⟨t, ht, h1⟩ := exists_smul_of_joinRay_eq (hne x v) (hne y w) h
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
  have h4 : t = 1 := by
    have := congrArg norm h3
    rw [Prod.smul_snd, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg ht.le] at this
    exact this.symm
  subst h4
  exact Prod.ext (by simpa using h2.symm) (Subtype.ext (by simpa using h3.symm))

/-- The coordinates of a point off the first sphere. -/
def joinCoord (L : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (m + 1))) ≃L[ℝ]
    EuclideanSpace ℝ (Fin (n + 1))) (e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    EuclideanSpace ℝ (Fin k) × sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  (‖(L.symm e).2‖⁻¹ • (L.symm e).1, Schoenflies.sphereRetraction m (L.symm e).2)

/-- A point off the first sphere is given by its coordinates. -/
theorem joinRay_joinCoord {e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (he : (L.symm e).2 ≠ 0) : joinRay L ((joinCoord L e).1, (joinCoord L e).2) = e := by
  rw [joinCoord, Schoenflies.coe_sphereRetraction he, joinRay_smul (inv_pos.2 (norm_pos_iff.2 he)),
    joinRay, show (((L.symm e).1, (L.symm e).2) : _ × _) = L.symm e from rfl, L.apply_symm_apply,
    Schoenflies.sphereRetraction_coe]

/-- The coordinates are smooth off the first sphere. -/
theorem contMDiffAt_joinCoord {e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (he : (L.symm e).2 ≠ 0) :
    ContMDiffAt (𝓡 n) ((𝓡 k).prod (𝓡 m)) ∞ (joinCoord L) e := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hs : ContMDiff (𝓡 n) ((𝓡 k).prod (𝓡 (m + 1))) ∞
      fun e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => L.symm e := by
    have h1 : ContMDiff (𝓡 (n + 1)) ((𝓡 k).prod (𝓡 (m + 1))) ∞ L.symm := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact L.symm.contDiff.contMDiff
    exact h1.comp contMDiff_coe_sphere
  have hs1 : ContMDiff (𝓡 n) (𝓡 k) ∞
      fun e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => (L.symm e).1 :=
    contMDiff_fst.comp hs
  have hs2 : ContMDiff (𝓡 n) (𝓡 (m + 1)) ∞
      fun e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => (L.symm e).2 :=
    contMDiff_snd.comp hs
  have h1 : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
      ‖(L.symm e).2‖⁻¹) e := by
    have h2 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (m + 1)) => ‖y‖⁻¹) (L.symm e).2 :=
      (contDiffAt_norm ℝ he).inv (norm_ne_zero_iff.2 he)
    exact ContMDiffAt.comp (g := fun y : EuclideanSpace ℝ (Fin (m + 1)) => ‖y‖⁻¹) e h2.contMDiffAt
      hs2.contMDiffAt
  exact (h1.smul hs1.contMDiffAt).prodMk
    ((Manifold.contMDiffAt_sphereRetraction he).comp e hs2.contMDiffAt)

/-- The coordinates off the first sphere are a local diffeomorphism. -/
theorem isLocalDiffeomorph_joinRay : IsLocalDiffeomorph ((𝓡 k).prod (𝓡 m)) (𝓡 n) ∞
    fun p : EuclideanSpace ℝ (Fin k) × sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 =>
      joinRay L (p.1, p.2) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (m + 1))
  have hne : ∀ p : EuclideanSpace ℝ (Fin k) × sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      ((p.1, (p.2 : EuclideanSpace ℝ (Fin (m + 1)))) : _ × _) ≠ 0 := fun p e =>
    ne_zero_of_mem_unit_sphere p.2 (congrArg Prod.snd e)
  have hc : Continuous fun e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => (L.symm e).2 := by
    fun_prop
  have hmem : ∀ p : EuclideanSpace ℝ (Fin k) × sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      (L.symm (joinRay L (p.1, p.2))).2 ≠ 0 := fun p => by
    have hp : L (p.1, (p.2 : EuclideanSpace ℝ (Fin (m + 1)))) ≠ 0 := fun e =>
      hne p (L.injective (e.trans (map_zero L).symm))
    rw [joinRay, Schoenflies.coe_sphereRetraction hp, map_smul, L.symm_apply_apply]
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hp)) (ne_zero_of_mem_unit_sphere p.2)
  have hsm : ContMDiff ((𝓡 k).prod (𝓡 m)) (𝓡 n) ∞ fun p : EuclideanSpace ℝ (Fin k) ×
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 => joinRay L (p.1, p.2) := fun q =>
    ContMDiffAt.comp (g := joinRay L) q (contMDiffAt_joinRay (hne q)) (contMDiff_fst.prodMk
      (contMDiff_coe_sphere.comp contMDiff_snd)).contMDiffAt
  intro p
  exact FurtherNotions.isLocalDiffeomorphAt_of_invOn (U := univ) (g := joinCoord L)
    (V := {e | (L.symm e).2 ≠ 0}) isOpen_univ (isOpen_ne_fun hc continuous_const)
    hsm.contMDiffOn
    (fun e he => (contMDiffAt_joinCoord he).contMDiffWithinAt) (fun q _ => hmem q)
    (fun _ _ => mem_univ _) ⟨fun q _ => injective_joinRay (joinRay_joinCoord (hmem q)),
      fun e he => joinRay_joinCoord he⟩ (mem_univ p)

/-- The coordinates tell the points off the first sphere apart. -/
theorem joinRay_eq_iff {x y : EuclideanSpace ℝ (Fin k)}
    {v w : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1} :
    joinRay L (x, v) = joinRay L (y, w) ↔ x = y ∧ v = w :=
  ⟨fun e => Prod.ext_iff.1 (injective_joinRay (a₁ := (x, v)) (a₂ := (y, w)) e),
    fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

/-- Points with coordinates are off the first sphere. -/
theorem joinRay_ne {x y : EuclideanSpace ℝ (Fin k)} (hy : y ≠ 0)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) : joinRay L (x, v) ≠ joinRay L (y, 0) := by
  intro h1
  obtain ⟨t, ht, h2⟩ := exists_smul_of_joinRay_eq
    (fun e => ne_zero_of_mem_unit_sphere v (congrArg Prod.snd e))
    (fun e => hy (congrArg Prod.fst e)) h1
  exact smul_ne_zero ht.ne' (ne_zero_of_mem_unit_sphere v) (congrArg Prod.snd h2).symm

/-- A point has coordinates or is on the first sphere. -/
theorem exists_joinRay_eq (L : (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (m + 1)))
    ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (∃ (x : EuclideanSpace ℝ (Fin (k + 1))) (v : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1),
      joinRay L (x, v) = e) ∨
    ∃ u : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, joinRay L (u, 0) = e := by
  by_cases he : (L.symm e).2 = 0
  · have h1 : (L.symm e).1 ≠ 0 := fun h1 => ne_zero_of_mem_unit_sphere e
      (L.symm.injective ((Prod.ext h1 he : L.symm e = 0).trans (map_zero L.symm).symm))
    refine Or.inr ⟨Schoenflies.sphereRetraction k (L.symm e).1, ?_⟩
    have h2 := joinRay_smul (L := L) (inv_pos.2 (norm_pos_iff.2 h1)) (L.symm e).1 0
    rw [smul_zero] at h2
    rw [Schoenflies.coe_sphereRetraction h1, h2, ← he, joinRay,
      show (((L.symm e).1, (L.symm e).2) : _ × _) = L.symm e from rfl, L.apply_symm_apply,
      Schoenflies.sphereRetraction_coe]
  · exact Or.inl ⟨_, _, joinRay_joinCoord he⟩

end FurtherTheorems.StableTheory

end
