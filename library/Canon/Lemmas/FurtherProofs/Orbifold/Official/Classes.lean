/-
Critical connections over the orbifold as official generators.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Symmetry
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TrajectoryOperator

/-!
# The generators on one marked bundle

The generators of the instanton complex of a marked bifold are the classes of critical connections
on all marked bundles.  Those on one bundle are classes of critical connections over the orbifold.

## Main definitions

* `markedSlice`: a marked connection as a slice.
* `IsFree a`: the critical connections have no automorphisms.
* `toClass`: the classes over the orbifold as generators of the complex.

## Main results

* `IsFree.isSymmetryGroup`: the automorphisms of a marked bundle.
* `toClass_mk`: the class of a critical connection.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M] {K U w : Set M}

/-- A marked connection as a closed bifold with a bundle and a connection. -/
abbrev markedSlice {A : BifoldAtlas 3 (𝓡 3) M K} (g : BifoldMetric A) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) (c : MarkedConnection A U w) : BifoldSlice where
  Space := M
  singular := K
  atlas := A
  isOriented := ho
  convex_domain := hA
  metric := g
  bundle := c.bundle
  form := c.form
  isConnection := c.isConnection

/-- The critical connections have no automorphisms but the identity. -/
def IsFree (a : FloerData (𝓡 3) K U w) : Prop :=
  ∀ (c : a.CriticalPoint) (τ : FrameZeroForm a.atlas), c.1.IsIso c.1 τ →
    ∀ i, ∀ x ∈ a.atlas.domain i, τ i x = 1

attribute [local instance] borel

local instance : BorelSpace M := ⟨rfl⟩

variable {a : FloerData (𝓡 3) K U w} {hA : ∀ i, Convex ℝ (a.atlas.domain i)}
  {c : MarkedConnection a.atlas U w}

omit [CompactSpace M] [T2Space M] [Nonempty M] in
/-- The isomorphisms of marked connections on one bundle. -/
theorem IsFree.isSymmetryGroup (hf : IsFree a) : IsSymmetryGroup a.metric a.perturbation c.spin
    {τ | c.bundle.IsBundleIso c.bundle τ ∧ c.spin.IsCompatible c.spin (U \ (K ∪ w)) τ} where
  isBundleIso h := h.1
  mul_mem h h' := ⟨isBundleIso_trans h'.1 h.1, isCompatible_trans h.1 subset_rfl h'.2 h.2⟩
  star_mem h := ⟨isBundleIso_star h.1, isCompatible_symm h.1 h.2⟩
  mem_of_isCompatible h h' := ⟨h, h' _ _ _⟩
  keeps h := keeps_of_isCompatible h.1 h.2
  eq_one {τ B} h hB hτ :=
    hf ⟨⟨c.bundle, B, hB.1, c.spin, c.isMarking⟩, hB⟩ τ ⟨h.1, hτ, h.2⟩

variable {S : SliceTerm (markedSlice a.metric a.isOriented hA c).quaternions}
  (hS : IsTermOf a.metric a.isOriented hA a.perturbation c.spin c.isConnection S)

include hS in
theorem mem_criticalSet_iff {b : Bifold a.atlas → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hb : (markedSlice a.metric a.isOriented hA c).quaternions.IsConnection b) :
    c.form + ofForm a.metric hA c.bundle b ∈ criticalForms a.metric a.perturbation c.spin ↔
      S.IsCritical b := by
  rw [← isCritical_toForm_iff a.metric a.isOriented hA c.isConnection hS
    (isConnection_add_ofForm a.metric a.isOriented hA c.isConnection hb),
    toForm_add_ofForm_sub a.metric a.isOriented hA c.isConnection hb]

/-- A critical connection over the orbifold as a marked connection. -/
def ofCritical (b : {b // S.IsCritical b}) : a.CriticalPoint :=
  ⟨⟨c.bundle, c.form + ofForm a.metric hA c.bundle b.1,
    isConnection_add_ofForm a.metric a.isOriented hA c.isConnection b.2.1, c.spin, c.isMarking⟩,
    (mem_criticalSet_iff hS b.2.1).2 b.2⟩

/-- A class over the orbifold as a generator of the official complex. -/
def toClass (s : S.CriticalClass) : a.CriticalClass := Quot.mk _ (ofCritical hS s.out)

theorem toClass_mk (b : {b // S.IsCritical b}) : toClass hS ⟦b⟧ = Quot.mk _ (ofCritical hS b) := by
  have hb := (⟦b⟧ : S.CriticalClass).out.2.1
  obtain ⟨τ, h1, h2, h3, -⟩ := exists_isBundleIso_of_isGaugeEquivalent a.metric a.isOriented hA
    c.isConnection (isConnection_add_ofForm a.metric a.isOriented hA c.isConnection hb)
    (isConnection_add_ofForm a.metric a.isOriented hA c.isConnection b.2.1) (by
      rw [toForm_add_ofForm_sub a.metric a.isOriented hA c.isConnection hb,
        toForm_add_ofForm_sub a.metric a.isOriented hA c.isConnection b.2.1]
      exact Quotient.mk_out (s := S.criticalSetoid) b)
  exact Quot.sound ⟨τ, h1, h2, h3 _ _ _⟩

end FurtherProofs.Orbifold.Official
