/-
A non-trivial symmetry moves a class of first cohomology of a surface group.
-/
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupCocycle
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Symmetries of a representation of a surface group move first cohomology

Let a non-zero operator `T` commute with a representation of the surface group of genus at least
two, and let the space be the kernel plus the range of `T`.  Then `T` carries some cocycle to one
that is not a coboundary: the range of `T` is a representation with more cocycles than
coboundaries.

## Main results

* `Goldman.exists_cocycle_forall_apply_ne_coboundary`
-/

open Function Module

noncomputable section

namespace Goldman

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {g : ℕ} {ρ : Representation k (SurfaceGroup g) V} {T : Module.End k V}

/-- An equivariant operator whose range meets its kernel in zero, and which is not zero, carries
some cocycle of a surface group of genus at least two to one that is not a coboundary. -/
theorem exists_cocycle_forall_apply_ne_coboundary (hg : 2 ≤ g)
    (hcomm : ∀ γ z, T (ρ γ z) = ρ γ (T z)) (hT : T ≠ 0)
    (hC : IsCompl (LinearMap.ker T) (LinearMap.range T)) :
    ∃ u : SurfaceGroup g → V, (∀ x y, u (x * y) = u x + ρ x (u y)) ∧
      ∀ z, ∃ γ, T (u γ) ≠ z - ρ γ z := by
  set R := LinearMap.range T
  have hR : ∀ γ, ∀ r ∈ R, ρ γ r ∈ R := by
    rintro γ _ ⟨v, rfl⟩
    exact ⟨ρ γ v, hcomm γ v⟩
  let ρR : Representation k (SurfaceGroup g) R :=
    { toFun := fun γ => (ρ γ).restrict (hR γ)
      map_one' := by ext r; simp
      map_mul' := fun γ δ => by ext r; simp }
  let δ : R →ₗ[k] (Fin g → R) × (Fin g → R) :=
    (LinearMap.pi fun i => LinearMap.id - ρR (surfaceA g i)).prod
      (LinearMap.pi fun i => LinearMap.id - ρR (surfaceB g i))
  obtain ⟨ξ, hξ, hnot⟩ : ∃ ξ, relatorDifferential ρR (surfaceA g) (surfaceB g) ξ = 0 ∧
      ξ ∉ LinearMap.range δ := by
    by_contra h
    push Not at h
    have hle : LinearMap.ker (relatorDifferential ρR (surfaceA g) (surfaceB g)) ≤
        LinearMap.range δ := fun ξ hξ => h ξ hξ
    have hpos : 0 < finrank k R := Nat.pos_of_ne_zero fun h0 =>
      hT (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h0))
    have h1 := (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le δ)
    have h2 := LinearMap.finrank_range_add_finrank_ker
      (relatorDifferential ρR (surfaceA g) (surfaceB g))
    have h3 := Submodule.finrank_le
      (LinearMap.range (relatorDifferential ρR (surfaceA g) (surfaceB g)))
    rw [finrank_prod, finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h2
    have h4 : 2 * finrank k R ≤ g * finrank k R := Nat.mul_le_mul_right _ hg
    omega
  obtain ⟨u, hu, huv⟩ := exists_surfaceCocycle (ρ := ρR) ξ hξ
  refine ⟨fun γ => (u γ : V), fun x y => congrArg Subtype.val (hu x y), fun z => ?_⟩
  by_contra h
  push Not at h
  obtain ⟨z₀, hz₀, t, ⟨w, rfl⟩, rfl⟩ :=
    Submodule.mem_sup.1 (hC.sup_eq_top ▸ Submodule.mem_top : z ∈ LinearMap.ker T ⊔ R)
  obtain ⟨w₀, hw₀, r, hr, rfl⟩ :=
    Submodule.mem_sup.1 (hC.sup_eq_top ▸ Submodule.mem_top : w ∈ LinearMap.ker T ⊔ R)
  rw [LinearMap.mem_ker] at hz₀ hw₀
  have key : ∀ γ, (u γ : V) = r - ρ γ r := fun γ => by
    have h1 : T ((u γ : V) - (r - ρ γ r)) = z₀ - ρ γ z₀ := by
      simp only [map_sub, hcomm, h γ, map_add, hw₀, zero_add]
      abel
    have hk : T (z₀ - ρ γ z₀) = 0 := by rw [map_sub, hcomm, hz₀, map_zero, sub_zero]
    have h0 := Submodule.disjoint_def.1 hC.disjoint _ hk ⟨_, h1⟩
    rw [h0] at h1
    exact sub_eq_zero.1 (Submodule.disjoint_def.1 hC.disjoint _ h1
      (R.sub_mem (u γ).2 (R.sub_mem hr (hR γ r hr))))
  refine hnot ⟨⟨r, hr⟩, ?_⟩
  refine Prod.ext (funext fun i => Subtype.ext ?_) (funext fun i => Subtype.ext ?_)
  · rw [← (huv i).1]
    exact (key (surfaceA g i)).symm
  · rw [← (huv i).2]
    exact (key (surfaceB g i)).symm

end Goldman
