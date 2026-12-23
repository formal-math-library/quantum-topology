/-
Automorphisms of a marked bundle over a bifold keep the signs of framings.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.BifoldOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TurnGroup
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Turns
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedFramings
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.MovedLimits

/-!
# Automorphisms of marked bundles and signs of framings

An automorphism of a marked bundle over a closed bifold acts on the orienting sections by
conjugation.  So it carries a framing of a critical connection to one of its image with the same
sign, if the signs of the limits over the orbifold are kept.

## Main result

* `FurtherProofs.Orbifold.Official.BifoldSlice.hasSign_transport`: **automorphisms keep the signs
  of framings.**
-/

open scoped Manifold Quaternion Topology
open Filter MeasureTheory Set InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection GaugeAnalysis.Marking
open FarTopology.Excision (OrbifoldField PairPaths conjugateBy)
open GaugeAnalysis.TwistedOrientation (conjugateBy_mem)
open FarTopology.Excision.FrameHolonomy (isBundleIso_star mul_star_of_isRotation)
open FurtherProofs.InstantonKnot (BorderFunction ImaginaryForm)
open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.Orbifold.Official

section Paths

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] {K : Set M}
  {A : BifoldAtlas 3 I M K} {P : BifoldBundle A} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A} (hB : P.IsConnection B)
  {τ : FrameZeroForm A} (hτ : P.IsBundleIso P τ)
include hτ

/-- Orienting sections which correspond under an automorphism. -/
private theorem turn_orientingPath {x y : orientingSubmodule P}
    (h : ∀ t i, ∀ r ∈ A.domain i, (y.1 t).1 i r * τ i r = τ i r * (x.1 t).1 i r ∧
      ∀ μ, (y.1 t).2 i r μ * τ i r = τ i r * (x.1 t).2 i r μ) (t : ℝ) (p : Bifold A) :
    (orientingPath g ho hA hB y t p).1.fst = turn τ p (orientingPath g ho hA hB x t p).1.fst ∧
      ∀ i, (orientingPath g ho hA hB y t p).1.snd i =
        turn τ p ((orientingPath g ho hA hB x t p).1.snd i) :=
  have hx := apply_mem_pairForms x t
  ⟨(turn_toSection hτ hx.1 (fun i r hr => (h t i r hr).1) p).symm,
    fun i => (turn_toForm g hA hτ hx.2 (fun i r hr => (h t i r hr).2) p i).symm⟩

end Paths

namespace BifoldSlice

open SliceDatum (AreContinuedSigns)

variable {N : BifoldSlice} {ξ : OrbifoldField N.metric} {w : Set N.Space}
  {π : InstantonWeb.Perturbation N.atlas univ w} {L : SpinLift N.bundle (univ \ (N.singular ∪ w))}
  {𝔗 : Set (FrameZeroForm N.atlas)} {S : SliceTerm N.quaternions}
  {hS : IsTermOf N.metric N.isOriented N.convex_domain π L N.isConnection S}

/-- Automorphisms act on the orienting sections. -/
private theorem exists_conjugateBy {τ : FrameZeroForm N.atlas}
    (hτ : N.bundle.IsBundleIso N.bundle τ) (x : (slowOperators ξ hS).space) :
    ∃ y : (slowOperators ξ hS).space, y = conjugateBy τ x ∧ ∀ t z,
      ((slowOperators ξ hS).path y t z).1.fst = turn τ z ((slowOperators ξ hS).path x t z).1.fst ∧
        ∀ i, ((slowOperators ξ hS).path y t z).1.snd i =
          turn τ z (((slowOperators ξ hS).path x t z).1.snd i) :=
  ⟨⟨_, conjugateBy_mem hτ x.2⟩, rfl, turn_orientingPath N.metric N.isOriented N.convex_domain
    N.isConnection hτ fun t i r hr => by
      have h := (hτ.2.1 i r hr).1
      simp only [conjugateBy, mul_assoc, h, mul_one, implies_true, and_self]⟩

/-- Automorphisms act on the orienting sections. -/
private theorem exists_conjugateBy_star {τ : FrameZeroForm N.atlas}
    (hτ : N.bundle.IsBundleIso N.bundle τ) (y : (slowOperators ξ hS).space) :
    ∃ x : (slowOperators ξ hS).space, x = conjugateBy (fun i r => star (τ i r)) y ∧ ∀ t z,
      ((slowOperators ξ hS).path y t z).1.fst = turn τ z ((slowOperators ξ hS).path x t z).1.fst ∧
        ∀ i, ((slowOperators ξ hS).path y t z).1.snd i =
          turn τ z (((slowOperators ξ hS).path x t z).1.snd i) :=
  ⟨⟨_, conjugateBy_mem (isBundleIso_star hτ) y.2⟩, rfl, turn_orientingPath N.metric N.isOriented
    N.convex_domain N.isConnection hτ fun t i r hr => by
      have h := mul_star_of_isRotation (hτ.2.1 i r hr)
      simp only [conjugateBy, star_star, ← mul_assoc, h, one_mul, implies_true, and_self]⟩

/-- **Automorphisms keep the signs of framings.** -/
theorem hasSign_transport (h : IsSymmetryGroup N.metric π L 𝔗) {D : (N.datum S).NormalSigns}
    (hDξ : D.unitForm = unitForm ξ S) {ε₀ : ℝ} {ς : ℝ → (N.datum S).EndLabel →
      (N.datum S).EndLabel → BorderFunction (N.datum S).bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 (N.datum S).frame.cylinder.volume)}
    (hς : AreContinuedSigns D.signs ε₀ ς) (hN : S.IsRegular)
    (hD : ∀ u ∈ turnGroup (A := N.atlas) 𝔗, D.IsKeptBy u) {τ : FrameZeroForm N.atlas} (hτ : τ ∈ 𝔗)
    {B B' : {B // S.IsCritical B}}
    (hB : Carries τ (N.form + ofForm N.metric N.convex_domain N.bundle B.1)
      (N.form + ofForm N.metric N.convex_domain N.bundle B'.1)) {l : Ultrafilter ℝ}
    (hl : (l : Filter ℝ) ≤ 𝓝[>] 0) {b : Border (PairPaths N.atlas) (PairPaths N.atlas)} {s : ℤ}
    (hb : (slowOperators ξ hS).HasSign l
      ((unitForm ξ S).switch ((N.datum S).term.limitTerm B.2.1)) (fun ε => ς ε (.inl B) (.inr B))
        b s) :
    (slowOperators ξ hS).HasSign l ((unitForm ξ S).switch ((N.datum S).term.limitTerm B'.2.1))
      (fun ε => ς ε (.inl B') (.inr B'))
        (b.transport (conjugateBy τ) (conjugateBy fun i r => star (τ i r))) s := by
  have hτ' := h.isBundleIso hτ
  have hu := isTurn_turn N.metric N.isOriented N.convex_domain N.isConnection hτ'
  have hu' : (turn τ)⁻¹ ∈ turnGroup (A := N.atlas) 𝔗 := inv_mem (h.mem_turnGroup_iff.2 ⟨τ, hτ, rfl⟩)
  have hC (B : {B // S.IsCritical B}) :=
    isConnection_add_ofForm N.metric N.isOriented N.convex_domain N.isConnection B.2.1
  have h1 := carry_toForm N.metric N.isOriented N.convex_domain N.isConnection hτ' (hC B) (hC B') hB
  rw [toForm_add_ofForm_sub N.metric N.isOriented N.convex_domain N.isConnection B.2.1,
    toForm_add_ofForm_sub N.metric N.isOriented N.convex_domain N.isConnection B'.2.1] at h1
  exact SlowOperators.HasSign.transport hDξ hς hN (hu := hu.symm)
    ((h.isSymmetryGroup_turnGroup hS).isFreeSymmetry hu.symm hu').keeps (hD _ hu')
    (hu.carry.injective (hu.carry_symm_carry.trans h1.symm)) (exists_conjugateBy hτ')
    (exists_conjugateBy_star hτ') hl hb

end BifoldSlice

end FurtherProofs.Orbifold.Official
