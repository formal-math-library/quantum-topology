/-
The classes of flat connections as conjugation classes of representations near every point.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.Deformation
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.ModuliHolonomy

/-!
# The representations of the moduli space

With base points in every component, the holonomies tell the classes of the moduli space apart up
to conjugation and every smooth family of representations with central centralisers is, near a
parameter where it gives the holonomies of a connection of the moduli space, the family of the
holonomies of a smooth family there.

## Main results

* `ChernSimons.exists_starHolonomy_realised`: the classes as classes of representations.
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G} {q : P.surface.carrier → P.bundle.E}
  {C : Type} {x : C → P.surface.carrier}

variable (D) in
omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] in
/-- **The classes as conjugation classes of representations**: the holonomies at base points, one
in each component, tell the classes of the moduli space apart up to conjugation, and smooth
families of nearby representations are holonomies of smooth families in the moduli space. -/
theorem exists_starHolonomy_realised [Finite C] (hq : ∀ y, P.bundle.proj (q y) = y)
    (hx : ∀ y, ∃! c, Joined (x c) y)
    (hloc : ∀ A : P.Connection, A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth →
      ∀ y, ∃ U s, y ∈ U ∧ P.IsHorizontalSection A U s) :
    ∃ hol : flatStar D P → ∀ c, Goldman.centralLocus (FundamentalGroup _ (x c))ᵐᵒᵖ G,
      (∀ (A : flatStar D P) τ, P.IsFlatTransport A.1 q τ → ∀ c, (hol A c).1 = τ.loopHom (x c)) ∧
      (∀ A A' : flatStar D P, StarModuli.mk D P A = StarModuli.mk D P A' ↔
        ∀ c, ∃ k : G, (MulAut.conj k).toMonoidHom.comp (hol A c).1 = (hol A' c).1) ∧
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
        (ρ : V → ∀ c, Goldman.centralLocus (FundamentalGroup _ (x c))ᵐᵒᵖ G) (A₀ : flatStar D P)
        (v₀ : V), (∀ c g, ContMDiff 𝓘(ℝ, V) I ∞ fun v => (ρ v c).1 g) → ρ v₀ = hol A₀ →
        ∃ (N : Set V) (γ : V → flatStar D P), IsOpen N ∧ v₀ ∈ N ∧
          P.IsSmoothFamily (fun v => (γ v).1) ∧ γ v₀ = A₀ ∧ ∀ v ∈ N, hol (γ v) = ρ v := by
  have hx' : ∀ y, ∃ c, Joined (x c) y := fun y => (hx y).exists
  obtain ⟨hol, hhol, hcl⟩ := exists_starHolonomy D hq (fun A => hloc A.1 A.2.1) hx'
  refine ⟨hol, hhol, hcl, fun V _ _ _ ρ A₀ v₀ hρ hρ₀ => ?_⟩
  obtain ⟨τ₀, hτ₀⟩ := SurfaceBundle.exists_isFlatTransport hq (hloc A₀.1 A₀.2.1)
  obtain ⟨γ, hflat, hγ, hγ₀, hγloc, hev⟩ := SurfaceBundle.exists_flatFamily_of_transport
    A₀.2.1 hq (hloc A₀.1 A₀.2.1) hτ₀ hx (fun v c => (ρ v c).1) hρ (v₀ := v₀) fun c p => by
      rw [hρ₀, hhol A₀ τ₀ hτ₀ c, PathTransport.loopHom_apply]
  obtain ⟨N, γ', hN, hvN, hγ', hγ'₀, hρ'⟩ := exists_flatStar_family hq hx' A₀ hflat hγ hγloc
    (ρ := ρ) (hev.mono fun v hv τ hτ c => MonoidHom.ext fun a => by
      obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective a.unop
      rw [← op_unop a, ← hp]
      exact hv τ hτ c p)
  refine ⟨N, γ', hN, hvN, hγ', Subtype.ext (hγ'₀.trans hγ₀), fun v hv => funext fun c => ?_⟩
  obtain ⟨τ, hτ⟩ := SurfaceBundle.exists_isFlatTransport hq (hloc (γ' v).1 (γ' v).2.1)
  exact Subtype.ext ((hhol _ τ hτ c).trans (hρ' v hv τ hτ c))

end ChernSimons
