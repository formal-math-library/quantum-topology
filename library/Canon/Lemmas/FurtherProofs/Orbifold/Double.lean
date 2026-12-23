/-
Orbifolds with involutions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RegularLift
import Canon.Lemmas.FurtherProofs.Orbifold.Product
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Space
import Canon.Lemmas.FurtherProofs.Orbifold.Uniformized

/-!
# Quotients by involutions

Near each of their points, singular bordisms and their slices are manifolds or quotients of such by
one involution.  The slices of their ends are quotients of closed manifolds by a group of at most
four involutions.  This is what the comparison of the spectral flow with the charge uses.

## Main definitions

* `FurtherProofs.Orbifold.IsLocallyDouble I X`: the points have local groups of order at most two.
* `FurtherProofs.Orbifold.IsInvolutive I X`: the quotients of closed manifolds by at most four
  involutions.

## Main results

* `FurtherProofs.Orbifold.IsLocallyDouble.prod`: cylinders.
* `FurtherProofs.Orbifold.IsFiniteQuotient.isLocallyDouble`,
  `FurtherProofs.Orbifold.IsFiniteQuotient.isInvolutive`: quotients by finite groups.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- Near each point the orbifold is a manifold or the quotient of one by an involution: at most two
points near a point of the manifold are over the same point. -/
def IsLocallyDouble (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X]
    [OrbifoldSpace I X] : Prop :=
  ∀ y : Cover I X, ∃ W ∈ 𝓝 y, ∀ u ∈ W, (W ∩ proj ⁻¹' {proj u}).encard ≤ 2

/-- **Cylinders** have the local groups of their slices. -/
theorem IsLocallyDouble.prod {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace I X] (h : IsLocallyDouble I X) :
    IsLocallyDouble (𝓘(ℝ, ℝ).prod I) (ℝ × X) := by
  intro y
  obtain ⟨W, hW, h1⟩ := h (Prod.snd y)
  refine ⟨univ ×ˢ W, prod_mem_nhds Filter.univ_mem hW, fun u hu => le_trans ?_ (h1 u.2 hu.2)⟩
  refine encard_le_encard_of_injOn (f := Prod.snd) (fun z hz => ⟨hz.1.2, congrArg Prod.snd hz.2⟩)
    fun z hz w hw e => Prod.ext ?_ e
  exact (congrArg Prod.fst hz.2).trans (congrArg Prod.fst hw.2).symm

/-- The orbifold is the quotient of a closed manifold by at most four involutions: these moves,
among them the identity, give all points over the same point.  Near each point at most two of them
are needed, and where one suffices the orbifold is regular. -/
class IsInvolutive (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X]
    [OrbifoldSpace I X] : Prop where
  isLocallyDouble : IsLocallyDouble I X
  isSharp : IsSharp I X
  compactSpace_cover : CompactSpace (Cover I X)
  exists_isUniformized : ∃ s : Finset (Move I X), IsUniformized (univ : Set (Cover I X)) s ∧
    s.card ≤ 4 ∧ (∀ m ∈ s, Involutive (move m)) ∧ ∃ e ∈ s, ∀ y, move e y = y

instance (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X] [OrbifoldSpace I X]
    [IsInvolutive I X] : CompactSpace (Cover I X) := IsInvolutive.compactSpace_cover

namespace IsFiniteQuotient

variable {I : ModelWithCorners ℝ E H} {G : Type} [Group G] [Finite G] {N : Type}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [MeasurableSpace N]
  [BorelSpace N] [MulAction G N] {X : Type*} [TopologicalSpace X] {p : N → X}

omit [Finite G] [TopologicalSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N] in
private theorem eq_of_smul_eq {y : N} (hy : ∀ g : G, g • y = y → g = 1) {g k : G}
    (e : g • y = k • y) : g = k :=
  (inv_mul_eq_one.1 (hy (k⁻¹ * g) (by rw [mul_smul, e, inv_smul_smul]))).symm

/-- **The local groups of a quotient** are the stabilisers. -/
theorem isLocallyDouble [SigmaCompactSpace N] (h : IsFiniteQuotient I G p)
    (hG : ∀ y : N, Nat.card (MulAction.stabilizer G y) ≤ 2) :
    letI := h.orbifoldSpace
    IsLocallyDouble I X := by
  have := h.continuousConstSMul
  intro (y : N)
  obtain ⟨W, hW, hy, -, h2⟩ := exists_isOpen_stabilizer (G := G) y
  refine ⟨W, hW.mem_nhds hy, fun (u : N) hu => ?_⟩
  have h3 : W ∩ p ⁻¹' {p u} ⊆ (· • u) '' (MulAction.stabilizer G y : Set G) := by
    rintro z ⟨hz, hzu⟩
    obtain ⟨g, rfl⟩ := h.eq_iff.1 (mem_singleton_iff.1 hzu).symm
    exact ⟨g, h2 g u hu hz, rfl⟩
  refine (encard_le_encard h3).trans ((encard_image_le _ _).trans ?_)
  rw [← (toFinite (MulAction.stabilizer G y : Set G)).cast_ncard_eq]
  exact_mod_cast hG y

/-- **The quotient of a closed manifold by a group of at most four involutions.** -/
theorem isInvolutive [I.Boundaryless] [CompactSpace N] (h : IsFiniteQuotient I G p)
    (hG : Nat.card G ≤ 4) (hG' : ∀ g : G, g * g = 1)
    (hN : ∀ y : N, Nat.card (MulAction.stabilizer G y) ≤ 2) :
    letI := h.orbifoldSpace
    IsInvolutive I X := by
  let _ := h.orbifoldSpace
  let _ := Fintype.ofFinite G
  have h1 {y z : N} (e : p z = p y) : z ∈ (· • y) '' ((Finset.univ : Finset G) : Set G) :=
    (h.eq_iff.1 e.symm).imp fun g hg => ⟨Finset.mem_coe.2 (Finset.mem_univ g), hg⟩
  exact ⟨h.isLocallyDouble hN, h.isSharp, ‹CompactSpace N›, (Finset.univ : Finset G), ⟨isOpen_univ,
    fun _ => subset_rfl, fun _ => mapsTo_univ _ _, fun _ _ hz => h1 hz.2,
      fun _ hy _ _ _ _ => eq_of_smul_eq hy⟩,
    (Nat.card_eq_fintype_card (α := G)).symm.trans_le hG,
    fun (g : G) _ (y : N) => (mul_smul g g y).symm.trans ((congrArg (· • y) (hG' g)).trans
      (one_smul G y)),
    (1 : G), Finset.mem_univ (1 : G), one_smul G (α := N)⟩

end IsFiniteQuotient

end FurtherProofs.Orbifold
