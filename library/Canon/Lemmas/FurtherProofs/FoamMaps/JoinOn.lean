/-
Instantons on two cobordisms which make up a marked bundle over their composite.
-/
import Canon.Lemmas.TopologicalTheories.Excision.FrameHolonomy
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Compatible
import Canon.Lemmas.FurtherProofs.FoamMaps.Joined

/-!
# Instantons on the parts of a composite

Instantons on two cobordisms may have the same limit in the middle.  Then they make up a marked
bundle over the composite of the cobordisms.

## Main definitions

* `FurtherProofs.FoamMaps.Composite.JoinOn`: the classes of two instantons which make up a given
  marked bundle.
* `FurtherProofs.FoamMaps.Composite.chainMapOn`: the part of the map of chains which counts these
  pairs.

## Main results

* `InstantonWeb.MarkedConnection.SameBundle.trans`, `InstantonWeb.MarkedConnection.SameBundle.symm`
-/

open scoped Manifold ContDiff
open Set InstantonWeb
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)
open Finsupp (single)
open GaugeAnalysis.BifoldConnection

noncomputable section

namespace InstantonWeb.MarkedConnection.SameBundle

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S} {c c' c'' : MarkedConnection A U w}

theorem refl (c : MarkedConnection A U w) : c.SameBundle c :=
  ⟨1, isBundleIso_refl _, isCompatible_refl _⟩

theorem symm : c.SameBundle c' → c'.SameBundle c := fun ⟨_, h, h'⟩ =>
  ⟨_, isBundleIso_star h, isCompatible_symm h h'⟩

theorem trans : c.SameBundle c' → c'.SameBundle c'' → c.SameBundle c'' :=
  fun ⟨_, h₁, h₁'⟩ ⟨_, h₂, h₂'⟩ =>
    ⟨_, isBundleIso_trans h₁ h₂, isCompatible_trans h₂ subset_rfl h₁' h₂'⟩

end InstantonWeb.MarkedConnection.SameBundle

namespace FurtherProofs.FoamMaps.Composite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' S'' U'' w'' : Set M} {a : FloerData I S U w} {b : FloerData I S' U' w'}
  {c : FloerData I S'' U'' w''} {S₁ U₁ w₁ S₂ U₂ w₂ S₃ U₃ w₃ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₁ U₁ w₁}
  {Y : CylinderCobordism b.metric b.perturbation c.metric c.perturbation S₂ U₂ w₂}
  {Z : CylinderCobordism a.metric a.perturbation c.metric c.perturbation S₃ U₃ w₃}

/-- The classes `q` and `q'` of instantons, which have the same limit in the middle, make up the
marked bundle of `d`. -/
def JoinOn (h : Composite X Y Z) (d : MarkedConnection Z.atlas U₃ w₃) {x : a.CriticalClass}
    {y : b.CriticalClass} {z : c.CriticalClass} (q : X.ModuliSpace x y) (q' : Y.ModuliSpace y z) :
    Prop :=
  ∃ (T : X.ZeroInstanton x y) (T' : Y.ZeroInstanton y z) (d' : MarkedConnection Z.atlas U₃ w₃),
    Quot.mk _ T = q ∧ Quot.mk _ T' = q' ∧ T.1.2.2 = T'.1.2.1 ∧
      h.IsJoined T.1.1 T.1.2.2 T'.1.1 d' ∧ d.SameBundle d'

/-- The part of the composite of the maps of chains which counts pairs of instantons that make up
the marked bundle of `d`. -/
def chainMapOn (h : Composite X Y Z) (d : MarkedConnection Z.atlas U₃ w₃) :
    a.Chain →ₗ[ZMod 2] c.Chain :=
  Finsupp.linearCombination (ZMod 2) fun x => ∑ᶠ z, single z ((Nat.card
    {p : Σ y, X.ModuliSpace x y × Y.ModuliSpace y z // h.JoinOn d p.2.1 p.2.2} : ℕ) : ZMod 2)

/-- The marked bundle may be replaced by an isomorphic one. -/
theorem JoinOn.of_sameBundle {h : Composite X Y Z} {d d' : MarkedConnection Z.atlas U₃ w₃}
    {x : a.CriticalClass} {y : b.CriticalClass} {z : c.CriticalClass} {q : X.ModuliSpace x y}
    {q' : Y.ModuliSpace y z} (hd : d'.SameBundle d) : h.JoinOn d q q' → h.JoinOn d' q q' :=
  fun ⟨T, T', e, h₁, h₂, h₃, h₄, h₅⟩ => ⟨T, T', e, h₁, h₂, h₃, h₄, hd.trans h₅⟩

end FurtherProofs.FoamMaps.Composite
