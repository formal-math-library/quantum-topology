/-
Lemmas only: gradings and degrees of homology along a bijection of the generators.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.TubeGrading
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.SymmetricRanks

/-!
# Degrees along a bijection of the generators

A bijection of the generators that keeps the differential keeps the degrees of the homology, and the
signed count of the generators.  A constant may be subtracted from a Maslov grading.

## Main results

* `FurtherNotions.KnotFloer.classDegrees_comp_symm`, `FurtherNotions.KnotFloer.eulerSum_comp_symm`.
* `FurtherNotions.KnotFloer.IsBigraded.sub_left`.
-/

open Set Finsupp HeegaardFloer FurtherNotions.LinkKnotFloer

noncomputable section

namespace FurtherNotions.KnotFloer

variable {G G' : Type*} {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
  {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}

/-- **The degrees of the homology** along a bijection of the generators. -/
theorem classDegrees_comp_symm (g : G ≃ G')
    (h : ∀ x y, d' (single (g x) 1) (g y) = d (single x 1) y) (M : G → ℤ) :
    classDegrees d' (M ∘ g.symm) = classDegrees d M := by
  let F : (G →₀ ZMod 2) ≃ₗ[ZMod 2] (G' →₀ ZMod 2) := Finsupp.domLCongr g
  have key : ∀ u, d' (F u) = F (d u) := by
    refine fun u => LinearMap.congr_fun (f := d' ∘ₗ F.toLinearMap) (g := F.toLinearMap ∘ₗ d)
      (lhom_ext' fun x => LinearMap.ext_ring ?_) u
    ext y
    obtain ⟨y, rfl⟩ := g.surjective y
    simp [F, h]
  have hs : ∀ (u : G →₀ ZMod 2) e, F u ∈ supported (ZMod 2) (ZMod 2) {x | (M ∘ g.symm) x = e} ↔
      u ∈ supported (ZMod 2) (ZMod 2) {x | M x = e} := fun u e => by
    simp only [mem_supported']
    exact ⟨fun hu x hx => by simpa [F] using hu (g x) (by simpa using hx), fun hu x hx => by
      simpa [F] using hu (g.symm x) hx⟩
  ext e
  constructor
  · rintro ⟨c, hc, hdc, hr⟩
    obtain ⟨u, rfl⟩ := F.surjective c
    exact ⟨u, (hs u e).1 hc, F.map_eq_zero_iff.1 ((key u).symm.trans hdc),
      fun ⟨v, hv⟩ => hr ⟨F v, by rw [key, hv]⟩⟩
  · rintro ⟨u, hu, hdu, hr⟩
    refine ⟨F u, (hs u e).2 hu, by rw [key, hdu, map_zero], fun ⟨v, hv⟩ => hr ?_⟩
    obtain ⟨v, rfl⟩ := F.surjective v
    exact ⟨v, F.injective ((key v).symm.trans hv)⟩

/-- **The signed count** of the generators along a bijection. -/
theorem eulerSum_comp_symm (g : G ≃ G') (M A : G → ℤ) :
    IsKnotFilteredComplex.eulerSum (M ∘ g.symm) (A ∘ g.symm) =
      IsKnotFilteredComplex.eulerSum M A :=
  finsum_comp_equiv (f := fun x => ((M x).negOnePow : ℤ) • AddMonoidAlgebra.single (A x) (1 : ℤ))
    g.symm

/-- A constant may be subtracted from a Maslov grading. -/
theorem IsBigraded.sub_left {D : FloerAnalysis.PointedDiagram} {z : Set D.Surface}
    {M A : D.Generator → ℤ} (h : IsBigraded D z M A) (c : ℤ) :
    IsBigraded D z (fun x => M x - c) A where
  joined := h.joined
  eq_sub x y φ μ P hμ hP := by
    rw [sub_sub_sub_cancel_right]
    exact h.eq_sub x y φ μ P hμ hP

end FurtherNotions.KnotFloer
