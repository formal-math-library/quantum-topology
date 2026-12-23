/-
The gluing maps intertwine the stabilisers of paired discs.
-/
import Canon.Lemmas.Kleinian.Gluing.FixedPointSolution

/-!
# Paired stabilisers

An element of the stabiliser of a disc is carried by the gluing map to an element preserving the
exterior of the partner, which lies in the stabiliser of the partner by precision, and is carried
back to the first one, both agreeing on the frontier.

## Main results

* `Kleinian.Gluing.Setup.IsValid.exists_glued_conjugates`: paired stabilisers correspond.
-/

noncomputable section

open Complex Function Hyperbolic Set Topology
open StableMappingClass.Moduli MeasurableRiemann
open scoped MatrixGroups OnePoint
open Kleinian.Deformation Kleinian.Teichmueller Kleinian.Skinning

namespace Kleinian.Gluing

/-- Elements of `PSL(2, ℂ)` that agree at three points are equal. -/
theorem eq_of_three_points {a b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    {p q r : OnePoint ℂ} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : sphereMoebius a p = sphereMoebius b p) (hq : sphereMoebius a q = sphereMoebius b q)
    (hr : sphereMoebius a r = sphereMoebius b r) : a = b := by
  obtain ⟨g, g0, g1, gi⟩ := exists_moebiusAtInfinity_three hpq hpr hqr
  set G : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ := QuotientGroup.mk g
  have hback : ∀ {u v : OnePoint ℂ}, sphereMoebius a u = sphereMoebius b u →
      moebiusAtInfinity g u = v → sphereMoebius (a * G⁻¹) v = sphereMoebius (b * G⁻¹) v :=
    fun {u v} h hv => by
      rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        show sphereMoebius G⁻¹ v = u by
          rw [← hv, ← sphereMoebius_mk, map_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]]
      exact h
  exact mul_right_cancel (eq_of_three (hback hp g0) (hback hq g1) (hback hr gi))

namespace Setup

variable {I J : Type*} {S : Setup I J} {j : J}
  {a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- The stabiliser of a disc preserves its frontier. -/
theorem IsValid.sphereMoebius_mem_frontier (hS : S.IsValid) (ha : a ∈ (S.glued j).group) {u w : ℂ}
    (hu : u ∈ frontier (S.disc j)) (hw : sphereMoebius a (u : OnePoint ℂ) = w) :
    w ∈ frontier (S.disc j) := by
  set D : Set (OnePoint ℂ) := (↑) '' S.disc j
  have hopen : IsOpen D := OnePoint.isOpen_image_coe.2 (hS.isOpen j)
  have hpre : ((↑) : ℂ → OnePoint ℂ) ⁻¹' frontier D = frontier (S.disc j) := by
    rw [OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_frontier_eq_frontier_preimage
      OnePoint.continuous_coe, preimage_image_eq _ OnePoint.coe_injective]
  rw [← hpre, mem_preimage, hopen.frontier_eq] at hu ⊢
  rw [← hw]
  refine ⟨(hS.mapsTo j a ha).closure (continuous_sphereMoebius a) hu.1, fun h => hu.2 ?_⟩
  simpa [D] using hS.mapsTo j a⁻¹ (inv_mem ha) h

/-- **Paired stabilisers correspond**: an element of the stabiliser of the partner is conjugated
by the two gluing maps into one element of the stabiliser of the disc. -/
theorem IsValid.exists_glued_conjugates (hS : S.IsValid) (j : J)
    (ha : a ∈ (S.glued (S.τ j)).group) :
    ∃ e ∈ (S.glued j).group, Conjugates (S.glue (S.τ j)) a e ∧ Conjugates (S.glue j) e a := by
  have hpull := (hS.pulls (S.τ j)).exists_conjugates a ha
  rw [hS.τ_τ] at hpull
  obtain ⟨e, he, hae⟩ := hpull
  have hout := hS.image_disc (S.τ j)
  rw [hS.τ_τ] at hout
  have hext : ∀ u v : ℂ, u ∈ (closure (S.disc j))ᶜ →
      sphereMoebius e⁻¹ (u : OnePoint ℂ) = v → v ∈ (closure (S.disc j))ᶜ := by
    intro u v hu hv
    rw [← hout] at hu ⊢
    obtain ⟨p, hp, rfl⟩ := hu
    obtain ⟨q, hq, hpq⟩ := hS.mapsTo _ _ (inv_mem ha) (mem_image_of_mem ((↑) : ℂ → OnePoint ℂ) hp)
    dsimp only at hpq
    refine ⟨q, hq, OnePoint.coe_injective ?_⟩
    rw [← hv, ← onePointCongr_coe, ← onePointCongr_coe, hpq, map_inv, map_inv, Equiv.Perm.coe_inv,
      Equiv.Perm.coe_inv, Equiv.eq_symm_apply, ← hae, Equiv.apply_symm_apply]
  -- an element of the group preserving the exterior moves a point of the disc into it
  have hmem : e ∈ (S.glued j).group := by
    set P : Set ℂ := S.disc j ∩ {u | sphereMoebius e (u : OnePoint ℂ) ≠ ∞}
    have hPne : P.Nonempty := by
      obtain ⟨u, hu, -⟩ := hS.exists_mem j
      by_contra h
      have hsub : S.disc j ⊆ {u | sphereMoebius e (u : OnePoint ℂ) = ∞} := fun v hv =>
        by_contra fun hv' => h ⟨v, hv, hv'⟩
      have hfin : (S.disc j).Finite := Set.Subsingleton.finite fun x hx y hy =>
        OnePoint.coe_injective ((sphereMoebius e).injective ((hsub hx).trans (hsub hy).symm))
      exact infinite_of_mem_nhds u ((hS.isOpen j).mem_nhds hu) hfin
    have hPopen : IsOpen P := (hS.isOpen j).inter
      (isOpen_compl_singleton.preimage ((continuous_sphereMoebius e).comp OnePoint.continuous_coe))
    have himg : IsOpen (planeMap e '' P) := by
      have h : planeMap e '' P = ((↑) : ℂ → OnePoint ℂ) ⁻¹'
          ((fun v => sphereMoebius e⁻¹ v) ⁻¹' ((↑) '' P)) := by
        ext v
        simp only [mem_image, mem_preimage, map_inv, Equiv.Perm.coe_inv]
        refine ⟨?_, ?_⟩
        · rintro ⟨u, hu, rfl⟩
          exact ⟨u, hu, by rw [coe_planeMap _ hu.2, Equiv.symm_apply_apply]⟩
        · rintro ⟨u, hu, he'⟩
          refine ⟨u, hu, OnePoint.coe_injective ?_⟩
          rw [coe_planeMap _ hu.2, he', Equiv.apply_symm_apply]
      rw [h]
      exact ((OnePoint.isOpen_image_coe.2 hPopen).preimage
        (continuous_sphereMoebius e⁻¹)).preimage OnePoint.continuous_coe
    have hsub : planeMap e '' P ⊆ closure (S.disc j) := by
      rintro _ ⟨u, hu, rfl⟩
      by_contra hn
      exact hext _ u hn (by rw [coe_planeMap _ hu.2]; simp) (subset_closure hu.1)
    obtain ⟨u, hu⟩ := hPne
    have hud : planeMap e u ∈ S.disc j :=
      hS.interior_closure j ▸ interior_maximal hsub himg (mem_image_of_mem _ hu)
    have hg : (S.chart j)⁻¹ * e * S.chart j ∈ (S.frame (S.piece j)).group :=
      ((hS.carries j).mem_group _).1 (by simpa [mul_assoc] using he)
    obtain ⟨-, h⟩ := hS.precise j j rfl _ hg
      ⟨sphereMoebius (S.chart j)⁻¹ (u : OnePoint ℂ), by simpa [translate] using hu.1,
        ⟨_, hud, by simp [coe_planeMap _ hu.2, mul_assoc]⟩⟩
    simpa [mul_assoc] using h
  obtain ⟨f, -, hef⟩ := (hS.pulls j).exists_conjugates e hmem
  refine ⟨e, hmem, hae, ?_⟩
  -- the two agree on the frontier of the partner
  suffices f = a by rwa [← this]
  have hne : ∀ k, (S.disc k).Nonempty := fun k => (hS.exists_mem k).imp fun _ h => h.1
  have hextne : (closure (S.disc (S.τ j)))ᶜ.Nonempty := hS.image_disc j ▸ (hne j).image _
  obtain ⟨u₁, u₂, u₃, m₁, m₂, m₃, n₁₂, n₁₃, n₂₃⟩ :=
    exists_three_mem_frontier (hS.isOpen (S.τ j)) (hne _) hextne
  have key : ∀ u ∈ frontier (S.disc (S.τ j)),
      sphereMoebius f (u : OnePoint ℂ) = sphereMoebius a u := fun u hu => by
    conv_lhs => rw [← hS.glue_glue j u hu, ← onePointCongr_coe, ← hef,
      ← onePointCongr_coe (S.glue (S.τ j)), ← hae]
    induction hv : sphereMoebius a (u : OnePoint ℂ) using OnePoint.rec with
    | infty => rfl
    | coe v =>
      rw [onePointCongr_coe, onePointCongr_coe,
        hS.glue_glue j v (hS.sphereMoebius_mem_frontier ha hu hv)]
  exact eq_of_three_points (OnePoint.coe_injective.ne n₁₂) (OnePoint.coe_injective.ne n₁₃)
    (OnePoint.coe_injective.ne n₂₃) (key _ m₁) (key _ m₂) (key _ m₃)

end Setup

end Kleinian.Gluing
