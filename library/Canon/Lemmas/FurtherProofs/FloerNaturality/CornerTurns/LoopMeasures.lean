/-
Balanced functions on the regions from loops at a torsion generator.
-/
import Canon.Lemmas.FloerTheory.TriangleEdges.FreeLoops
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerTurns.TurnPairing

/-!
# Loops at a torsion generator

Let a tuple of common points of two families with one span of windings be a torsion generator.  The
domain of a class from it to itself, less its multiplicity at the basepoint, has as Euler measure
and twice its point measures the index less twice that multiplicity, that is nothing.  As the
families have one span there are such classes with any jumps across either of them.

## Main results

* `FurtherProofs.FloerNaturality.exists_hasBalancedDomain_first`,
  `FurtherProofs.FloerNaturality.exists_hasBalancedDomain_second`: balanced functions with any
  jumps across one family.
-/

open scoped Manifold ContDiff
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {a b : Fin g → Circle → S} {x : Fin g → S} {z : S}
  (hS : _root_.Surface.IsOfType S g 0 0) (hg : 0 < g)
  (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
  (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
  (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ))
  (hza : ∀ k, z ∉ range (a k)) (hzb : ∀ k, z ∉ range (b k))
  {hx : SymmetricProductSpace.mk x ∈ torus (range ∘ a) ∩ torus (range ∘ b)}
  (ht : IsTorsionGenerator (range ∘ a) (range ∘ b) z ⟨SymmetricProductSpace.mk x, hx⟩)
include hS hg ha hb hab hsa hsb hza hzb ht

/-- **The domain of a loop at a torsion generator is balanced.** -/
theorem hasBalancedDomain_of_combination {p q : Fin g → ℤ}
    (hpq : ∀ u : C(S, Circle), ∑ k, p k * Circle.degree (u.comp ⟨a k, ha.continuous k⟩) +
      ∑ k, q k * Circle.degree (u.comp ⟨b k, hb.continuous k⟩) = 0) :
    HasBalancedDomain a b x z p q := by
  have : CompactSpace S := hS.compactSpace
  have : ConnectedSpace S := hS.connectedSpace
  obtain ⟨φ, hφ⟩ := FloerTheory.TriangleEdges.exists_loop_of_combination hS (by omega) ha hb hx hpq
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ
  have hμ2 : μ = 2 * f z := ht φ μ (f z) hμ ((hf z (fun h => h.elim
    (fun h => by obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact hza k hk)
    fun h => by obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact hzb k hk) _).2 rfl)
  have hreg : ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ y ∈ R, f y = regionValue f R :=
    fun R hR y hy => hf.eqOn_region ha.isClosed_range hb.isClosed_range hR hy
  let C : Cells.CurvePair S g := ⟨fun c => if c then b else a,
    fun c => by cases c <;> assumption, hab⟩
  have hcross : ∀ u ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk x),
      IsCrossing (range ∘ a) (range ∘ b) u := fun u hu => (Cells.CurvePair.isCrossing_iff C).2
    (Cells.CurvePair.mem_crossings_of_mem_points (P := C) hx hu)
  obtain ⟨σ, Z, sgn, ψ, hσ, hzero, hsgn, hσa, hψ, hσb, hψX, hsum⟩ :=
    RegionIndex.exists_quarticSection ha hb hab hsa hsb
  have hind := IND.index_formula_of_section ha hb hab hσ hzero hsgn hσa
    (fun k => hψ.comp (hb.continuous k)) hσb hψX hsum hx hx hμ hf
  have hjump : ∀ {c : Circle → S} {θ : ℝ} {n : ℤ}, HasJump f c θ n →
      HasJump (fun y => f y + -f z) c θ n := fun h => h.mono fun ε hε => by
    rw [← hε]
    ring
  refine ⟨fun y => f y + -f z, fun y hy y' hy' => congrArg (· + -f z)
    (hf.eq_of_mem_connectedComponentIn ha.isClosed_range hb.isClosed_range hy hy'), by ring,
    fun k θ h => hjump ((hφ f hf).1 k θ h), fun k θ h => hjump ((hφ f hf).2 k θ h), ?_⟩
  rw [← IND.pointMeasure_mk, eulerMeasure_add_const ha hb hab hsa hsb hreg,
    pointMeasure_add_const f _ hcross, hS.eulerCharacteristic_eq_of_punctured]
  rw [hμ2] at hind
  push_cast at hind ⊢
  linear_combination -hind

variable (hae : ∀ k, Topology.IsEmbedding (a k)) (hbe : ∀ k, Topology.IsEmbedding (b k))
  (hspan : windingSpan (range (range ∘ a)) = windingSpan (range (range ∘ b)))
include hae hbe hspan

/-- Balanced functions with any jumps across the first family. -/
theorem exists_hasBalancedDomain_first (p : Fin g → ℤ) : ∃ q, HasBalancedDomain a b x z p q := by
  obtain ⟨q, hq⟩ := FloerTheory.TriangleEdges.exists_combination_of_windingSpan_le
    (a := fun k => ⟨a k, ha.continuous k⟩) (b := fun k => ⟨b k, hb.continuous k⟩) hae hbe
    hspan.le p
  exact ⟨q, hasBalancedDomain_of_combination hS hg ha hb hab hsa hsb hza hzb ht hq⟩

/-- Balanced functions with any jumps across the second family. -/
theorem exists_hasBalancedDomain_second (q : Fin g → ℤ) : ∃ p, HasBalancedDomain a b x z p q := by
  obtain ⟨p, hp⟩ := FloerTheory.TriangleEdges.exists_combination_of_windingSpan_le
    (a := fun k => ⟨b k, hb.continuous k⟩) (b := fun k => ⟨a k, ha.continuous k⟩) hbe hae
    hspan.ge q
  exact ⟨p, hasBalancedDomain_of_combination hS hg ha hb hab hsa hsb hza hzb ht
    fun u => (add_comm _ _).trans (hp u)⟩

end FurtherProofs.FloerNaturality
