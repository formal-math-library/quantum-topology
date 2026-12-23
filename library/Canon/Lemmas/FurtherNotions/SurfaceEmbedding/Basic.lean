/-
Embedded ribbon graphs over a surface, after Cooke, Excision of skein categories and factorisation
homology, Definition 1.3.
-/
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.EndFamily

/-!
# Embedded ribbon graphs over a surface

In the source a ribbon diagram over a surface `Σ` is an embedding of a coloured ribbon graph in
`Σ × [0, 1]` that sends the unattached bases of the ribbons to the bottom and the top. The diagrams
`RibbonGraphB.SurfaceDiagram` are, besides, vertical near these bases. Here this condition is
dropped.

## Main definitions

* `FurtherNotions.SurfaceEmbedding.IsEmbedding`: ribbon diagrams as in the source.
* `FurtherNotions.SurfaceEmbedding.Isotopic`: smooth isotopies through them.

## Main results

* `FurtherNotions.SurfaceEmbedding.exists_data_eq_iff`: the diagrams `RibbonGraphB.SurfaceDiagram` are
  the embedded ribbon graphs that are vertical near the unattached bases.
-/

open FurtherNotions
open Set CategoryTheory MonoidalCategory Function Bundle TopologicalSpace RibbonGraphB
open RibbonGraphB.SurfaceDiagram
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace FurtherNotions.SurfaceEmbedding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- The curves `γ` with the framings `ν` and the squares `κ` embed the coloured ribbon graph `Γ` in
`U × [0, 1]`, with bottom `A` and top `B`.

Distinct parameters give distinct points, except the ends of an annulus; the curves and squares are
immersed, and the framings are nowhere tangent to the curves.  A ribbon meets a coupon only where
its base is attached to a base of the coupon, in the order of `Γ`, and it continues the coupon
there.  The coupons are oriented upwards.  The unattached bases of ribbons lie at the heights `0`
and `1`, exactly at the points of `A` and `B`, with their colours, framings and directions, and all
else lies over `U` at heights in `(0, 1)`.

See more: cooke-excision-skein-categories p.5 -/
structure IsEmbedding [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] (U : Opens M)
    (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) {Γ : RibbonGraphB} (x : Γ.Colouring C)
    (γ : Fin Γ.ribbons → ℝ → M × ℝ) (ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ)
    (κ : Fin Γ.coupons → ℝ × ℝ → M × ℝ) : Prop where
  strand_contMDiff (r : Fin Γ.ribbons) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s => (γ r s).1) ∧ ContDiff ℝ ∞ fun s => (γ r s).2
  framing_contMDiff (r : Fin Γ.ribbons) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun s =>
      (⟨(γ r s).1, ((ν r s).1, (ν r s).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) ∧
      ContDiff ℝ ∞ fun s => (ν r s).2.2
  plaque_contMDiff (c : Fin Γ.coupons) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q => (κ c q).1) ∧ ContDiff ℝ ∞ fun q => (κ c q).2
  framing_independent (r : Fin Γ.ribbons) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![spaceDeriv (γ r) s 1, ν r s]
  plaque_immersion (c : Fin Γ.coupons) (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
    Injective (spaceDeriv (κ c) q)
  plaque_upward (c : Fin Γ.coupons) (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
    0 < (spaceDeriv (κ c) q (0, 1)).2.2
  annular_periodic (r : Fin Γ.ribbons) (hr : Γ.annular r = true) :
    Periodic (γ r) 1 ∧ Periodic (ν r) 1
  strand_injective (r r' : Fin Γ.ribbons) (s s' : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : γ r s = γ r' s') :
    r = r' ∧ (s = s' ∨ Γ.annular r = true ∧ |s - s'| = 1)
  plaque_injective (c c' : Fin Γ.coupons) (q q' : ℝ × ℝ) (hq : q ∈ unitSquare)
    (hq' : q' ∈ unitSquare) (h : κ c q = κ c' q') : c = c' ∧ q = q'
  strand_plaque (r : Fin Γ.ribbons) (c : Fin Γ.coupons) (s : ℝ) (q : ℝ × ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare) (h : γ r s = κ c q) :
    ∃ e top, (r, e) ∈ Γ.legs c top ∧ s = level e ∧ q.2 = level top
  legs_attached (c : Fin Γ.coupons) (top : Bool) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun b x => IsSurfaceLegAt (γ b.1) (ν b.1) (κ c) b.2 top x) (Γ.legs c top) xs
  boundary_covered (top : Bool) : ∀ a ∈ (if top then B else A).pts,
    ∃ b : Fin Γ.ribbons × Bool, Γ.IsFree b ∧ γ b.1 (level b.2) = (a.1.proj, level top)
  free_end (b : Fin Γ.ribbons × Bool) (hb : Γ.IsFree b) :
    ∃ top, ∃ a ∈ (if top then B else A).pts, x.ribbon b.1 = a.2.1 ∧ a.2.2 = Γ.upward b top ∧
      γ b.1 (level b.2) = (a.1.proj, level top) ∧
        ν b.1 (level b.2) = ((a.1.snd : ℝ × ℝ).1, (a.1.snd : ℝ × ℝ).2, 0)
  strand_mem (r : Fin Γ.ribbons) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ∀ e, Γ.IsFree (r, e) → s ≠ level e) : (γ r s).1 ∈ U ∧ (γ r s).2 ∈ Ioo (0 : ℝ) 1
  plaque_mem (c : Fin Γ.coupons) (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
    (κ c q).1 ∈ U ∧ (κ c q).2 ∈ Ioo (0 : ℝ) 1

/-- Near its end `e` the curve `γ` stays over one point of the surface, with one framing. -/
def IsVertical (γ : ℝ → M × ℝ) (ν : ℝ → ℝ × ℝ × ℝ) (e : Bool) : Prop :=
  ∀ᶠ s in 𝓝[Icc 0 1] (level e), (γ s).1 = (γ (level e)).1 ∧ ν s = ν (level e)

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {Γ : RibbonGraphB} {x : Γ.Colouring C}

variable (U A B) in
/-- Two embedded ribbon graphs are *isotopic* if a smooth family of embeddings of one coloured
graph, with one bottom and one top, leads from the first to the second.

See more: cooke-excision-skein-categories p.5 -/
def Isotopic (d d' : Data C M) : Prop :=
  ∃ (Γ : RibbonGraphB) (x : Γ.Colouring C) (γ : Fin Γ.ribbons → ℝ × ℝ → M × ℝ)
    (ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ) (κ : Fin Γ.coupons → ℝ × ℝ × ℝ → M × ℝ),
    IsSmoothFamily (Icc 0 1) γ ν κ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsEmbedding U A B x (fun r s => γ r (t, s)) (fun r s => ν r (t, s))
        fun c q => κ c (t, q)) ∧
      d = dataAt x γ ν κ 0 ∧ d' = dataAt x γ ν κ 1

/-- The diagrams `RibbonGraphB.SurfaceDiagram` are the embedded ribbon graphs that are vertical near
the unattached bases of the ribbons. -/
theorem exists_data_eq_iff {γ : Fin Γ.ribbons → ℝ → M × ℝ} {ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ}
    {κ : Fin Γ.coupons → ℝ × ℝ → M × ℝ} :
    (∃ S : SurfaceDiagram U A B, S.data = ⟨Γ, x, γ, ν, κ⟩) ↔
      IsEmbedding U A B x γ ν κ ∧ ∀ b, Γ.IsFree b → IsVertical (γ b.1) (ν b.1) b.2 := by
  constructor
  · intro h
    let S := ofData _ h
    exact ⟨⟨S.strand_contMDiff, S.framing_contMDiff, S.plaque_contMDiff, S.framing_independent,
      S.plaque_immersion, S.plaque_upward, S.annular_periodic, S.strand_injective,
      S.plaque_injective, S.strand_plaque, S.legs_attached, S.boundary_covered, fun b hb =>
        have ⟨top, a, ha, h1, h2, h3, h4, _⟩ := S.free_end b hb
        ⟨top, a, ha, h1, h2, h3, h4⟩, S.strand_mem, S.plaque_mem⟩, fun b hb => by
          obtain ⟨top, a, -, -, -, h3, -, h5⟩ := S.free_end b hb
          have h6 : (γ b.1 (level b.2)).1 = a.1.proj := congrArg Prod.fst h3
          exact h5.mono fun s hs => ⟨hs.1.trans h6.symm, hs.2⟩⟩
  · rintro ⟨h, hv⟩
    exact ⟨{
      graph := Γ
      colouring := x
      strand := γ
      framing := ν
      plaque := κ
      boundary_covered := h.boundary_covered
      plaque_upward := h.plaque_upward
      strand_contMDiff := h.strand_contMDiff
      framing_contMDiff := h.framing_contMDiff
      plaque_contMDiff := h.plaque_contMDiff
      framing_independent := h.framing_independent
      plaque_immersion := h.plaque_immersion
      annular_periodic := h.annular_periodic
      strand_injective := h.strand_injective
      plaque_injective := h.plaque_injective
      strand_plaque := h.strand_plaque
      legs_attached := h.legs_attached
      strand_mem := h.strand_mem
      plaque_mem := h.plaque_mem
      free_end := fun b hb => by
        obtain ⟨top, a, ha, h1, h2, h3, h4⟩ := h.free_end b hb
        have h6 : (γ b.1 (level b.2)).1 = a.1.proj := congrArg Prod.fst h3
        exact ⟨top, a, ha, h1, h2, h3, h4, (hv b hb).mono fun s hs => ⟨hs.1.trans h6, hs.2⟩⟩ },
      rfl⟩

end FurtherNotions.SurfaceEmbedding

end
