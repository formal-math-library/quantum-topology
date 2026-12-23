/-
Flat connections with prescribed holonomy near a given one.
-/
import Canon.Lemmas.Covering.TransportOfLoops
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.FlatTransport
import Canon.Lemmas.Gauge.FlatDeformation.Transport

/-!
# Deformations of a flat connection on a surface bundle

A smooth family of homomorphisms on the fundamental groups of the components of a surface, equal
at `v₀` to the holonomy of a flat connection `A₀` read from chosen points of the fibres, is near
`v₀` the holonomy, read from the same points, of a smooth family of flat connections through `A₀`.
The family is the deformation of `PrincipalBundle.exists_flatConnections_of_transport` for path
transports with the prescribed values on loops.

## Main results

* `ChernSimons.SurfaceBundle.exists_flatFamily_of_transport`: the family of flat connections.
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G}

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- **Deformation of a flat connection.** A smooth family `ρ` of homomorphisms on the fundamental
groups at base points that meet every component once, with the holonomy of `A₀` at `v₀`, is near
`v₀` the holonomy of a smooth family of flat connections through `A₀`. -/
theorem exists_flatFamily_of_transport {A₀ : P.Connection}
    (hA₀ : A₀.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth)
    {q : P.surface.carrier → P.bundle.E} (hq : ∀ y, P.bundle.proj (q y) = y)
    (hloc : ∀ y, ∃ U s, y ∈ U ∧ P.IsHorizontalSection A₀ U s)
    {τ₀ : PathTransport P.surface.carrier G} (hτ₀ : P.IsFlatTransport A₀ q τ₀)
    {C : Type} [Finite C] {x : C → P.surface.carrier} (hx : ∀ y, ∃! c, Joined (x c) y)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ρ : V → ∀ c, (FundamentalGroup P.surface.carrier (x c))ᵐᵒᵖ →* G)
    (hρ : ∀ c g, ContMDiff 𝓘(ℝ, V) I ∞ fun v => ρ v c g) {v₀ : V}
    (hρ₀ : ∀ c (p : Path (x c) (x c)),
      ρ v₀ c (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) = τ₀.toFun p) :
    ∃ γ : V → P.Connection, (∀ v, (γ v).1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth) ∧
      P.IsSmoothFamily γ ∧ γ v₀ = A₀ ∧
      (∀ v y, ∃ U s, y ∈ U ∧ P.IsHorizontalSection (γ v) U s) ∧
      ∀ᶠ v in 𝓝 v₀, ∀ τ, P.IsFlatTransport (γ v) q τ → ∀ c (p : Path (x c) (x c)),
        τ.toFun p = ρ v c (op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) := by
  obtain ⟨τ, hτv₀, hτloop, hτform⟩ := τ₀.exists_family_of_loops hx ρ v₀ hρ₀
  obtain ⟨γ, hflat, hγs, hγ₀, -, hγloc, hev⟩ :=
    PrincipalBundle.exists_flatConnections_of_transport (hQ := P.isSmooth) hA₀ hq hloc
      (τ := τ) (v₀ := v₀) (hτv₀.symm ▸ hτ₀) (fun a b p => by
        obtain ⟨c, g, l, r, h⟩ := hτform a b p
        simp only [h]
        exact ((contMDiff_const (c := l)).mul (hρ c g)).mul (contMDiff_const (c := r)))
      (finite_range x) isClosed_empty isOpen_empty subset_rfl fun _ _ _ _ h => (h 0).elim
  refine ⟨fun v => ⟨γ v, (hflat v).1⟩, hflat, hγs, Subtype.ext hγ₀, hγloc, ?_⟩
  filter_upwards [hev] with v hv σ hσ c p
  obtain ⟨h, hX, rfl⟩ := hv σ hσ
  rw [PathTransport.gauge_toFun, hX _ (mem_range_self c), inv_one, one_mul, mul_one, hτloop]

end ChernSimons.SurfaceBundle
