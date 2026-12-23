/-
Twisted cochains near the ends of the part over the complement of sheets.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Ends
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.SheetTubes

/-!
# Twisted cochains near sheets with handles

Let a map between closed four-manifolds have sheets with handles over parts of the complement of an
open set `W`, and let each other point of this complement have one preimage, also nearby.  If the
unit of a twist on `W` along the turns about the sheets differs from `1` by a unit, then near the
ends of the part over `W` the cocycles come from `W`.

## Main results

* `HandleCalculus.Gompf.IsHandleSheet.hasAcyclicNhds`: the points of a sheet.
* `HandleCalculus.Gompf.exists_sub_coboundary_mem_of_isHandleSheet`: the cocycles near the ends.
-/

open Canon Set Function Filter Topology
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {Y : Type} [TopologicalSpace Y] {R : Type} [CommRing R]

/-- **The points of a sheet**, and those over it, have small acyclic neighbourhoods. -/
theorem IsHandleSheet.hasAcyclicNhds {f : C(M.carrier, Y)} {W : Set Y} {g : ℕ}
    {φ : CellModel 2 2 → Y} {e : Fin g → HandleModel → M.carrier} (h : IsHandleSheet f W φ e)
    {θ : EdgeTwist W R} (hθ : ∀ γ : SingularSimplex W 1,
      (∀ t, (γ t : Y) = complexTube φ (0, Circle.exp (2 * Real.pi * t 1))) →
        IsUnit (θ.val γ - 1 : R)) {q : Y} (hq : q ∈ range φ) (hqW : q ∉ W) :
    HasAcyclicNhds θ q ∧ ∀ y, f y = q → HasAcyclicNhds (θ.comap (f.restrictPreimage W)) y := by
  let L := Complex.orthonormalBasisOneI.repr
  have hL (z : ℂ) : L z = !₂[z.re, z.im] := by
    ext i
    fin_cases i <;> simp [L]
  have hc := h.isOpenEmbedding_complexTube
  obtain ⟨⟨a, b⟩, rfl⟩ := hq
  obtain rfl : b = 0 := not_not.1 fun hb => hqW ((h.mem_iff _).2 hb)
  have h0 : complexTube φ (a, 0) = φ (a, 0) := congrArg φ (by rw [← hL, map_zero])
  let γ : SingularSimplex W 1 := ⟨fun t =>
    ⟨complexTube φ (0, Circle.exp (2 * Real.pi * stdSimplexHomeomorphUnitInterval t)),
      (h.complexTube_mem_iff _).2 (Circle.coe_ne_zero _)⟩,
    (hc.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hγ : ∀ t, (γ t : Y) = complexTube φ (((0, 1) : EuclideanSpace ℝ (Fin 2) × ℂ).1,
      ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℂ).2 * Circle.exp (2 * Real.pi * t 1)) := fun t => by
    rw [one_mul]
    rfl
  have hu := hθ γ fun t => rfl
  refine ⟨h0 ▸ hasAcyclicNhds_of_flat θ hc h.complexTube_mem_iff hγ hu a, fun y hy => ?_⟩
  obtain ⟨t, ht, ht0, hft⟩ := h.exists_tube
  let s : ↥(f ⁻¹' (φ '' {p | p.2 = 0})) := ⟨y, (a, 0), rfl, hy.symm⟩
  have hs : t (s, L 0) = y := by rw [map_zero, ht0]
  refine hs ▸ hasAcyclicNhds_comap_of_flat (d := fun p => t (p.1, L p.2)) θ hc h.complexTube_mem_iff
    hγ hu (ht.comp (IsOpenEmbedding.id.prodMap L.toHomeomorph.isOpenEmbedding)) (fun p => ?_) s
  obtain ⟨x, r, hr, hx⟩ := hft p.1 (L p.2)
  refine ⟨x, r, hr, hx.trans (congrArg φ (Prod.ext rfl ?_))⟩
  rw [← hL, ← Complex.real_smul, map_smul]

/-- A closed manifold is locally a subset of a Euclidean space. -/
theorem exists_local_coordinates (M : ClosedFour) (x : M.carrier) :
    ∃ U ∈ 𝓝 x, ∃ (n : ℕ) (g : M.carrier → Fin n → ℝ), ContinuousOn g U ∧ InjOn g U :=
  ⟨_, extChartAt_source_mem_nhds (I := 𝓡∂ 4) x, 4, WithLp.ofLp ∘ extChartAt (𝓡∂ 4) x,
    (PiLp.continuous_ofLp 2 _).comp_continuousOn (continuousOn_extChartAt x),
    (WithLp.ofLp_injective 2).comp_injOn (extChartAt (𝓡∂ 4) x).injOn⟩

/-- **Near the ends the cocycles come from the target.** -/
theorem exists_sub_coboundary_mem_of_isHandleSheet {f : C(M.carrier, N.carrier)} {W : Set N.carrier}
    (hW : IsOpen W) {ι : Type*} {g : ι → ℕ} {φ : ι → CellModel 2 2 → N.carrier}
    {e : ∀ s, Fin (g s) → HandleModel → M.carrier} (h : ∀ s, IsHandleSheet f W (φ s) (e s))
    (hf : ∀ q ∉ W, (∃ s, q ∈ range (φ s)) ∨ ∀ᶠ q' in 𝓝 q, ∃! y, f y = q') {θ : EdgeTwist W R}
    (hθ : ∀ s, ∀ γ : SingularSimplex W 1,
      (∀ t, (γ t : N.carrier) = complexTube (φ s) (0, Circle.exp (2 * Real.pi * t 1))) →
        IsUnit (θ.val γ - 1 : R)) {k : ℕ} {φ : SingularSimplex (f ⁻¹' W) (k + 1) → R}
    (hφ : (θ.comap (f.restrictPreimage W)).coboundary (k + 1) φ = 0) :
    ∃ ψ, θ.coboundary (k + 1) ψ ∈
        locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ Wᶜ (k + 2) ∧
      ∃ ξ, φ - (fun σ => ψ ((f.restrictPreimage W).comp σ)) -
        (θ.comap (f.restrictPreimage W)).coboundary k ξ ∈
        locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ (f ⁻¹' W)ᶜ (k + 1) := by
  obtain ⟨ψ, ξ, h₁, h₂⟩ := exists_pullback_sub_coboundary_mem (θ := θ) hW
    (exists_local_coordinates M) (exists_local_coordinates N)
    (fun q hq => (hf q hq).symm.imp_right fun ⟨s, hs⟩ => (h s).hasAcyclicNhds (hθ s) hs hq)
    (ψ := φ) (hφ ▸ zero_mem _)
  exact ⟨ψ, h₁, ξ, h₂⟩

end HandleCalculus.Gompf
