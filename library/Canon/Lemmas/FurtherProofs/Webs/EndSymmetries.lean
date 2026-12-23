/-
Automorphisms of marked bundles at the ends of cobordisms of webs as symmetries.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.CommutingTerms
import Canon.Lemmas.FurtherProofs.Webs.EndGroups

/-!
# Automorphisms at the ends as symmetries

Instantons on a cobordism of webs are counted up to isomorphism of marked bundles.  On the ends
these isomorphisms are symmetries of the slices, and they keep the perturbations.

## Main results

* `InstantonWeb.CylinderCobordism.isSymmetryGroup_endGroup`
* `InstantonWeb.CylinderCobordism.isSlicewise_of_isTermOf`
-/

open scoped Manifold ContDiff Quaternion
open Set GaugeAnalysis GaugeAnalysis.BifoldConnection FurtherProofs.Orbifold
open FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace InstantonWeb

section Term

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S} (η : CollarPerturbation A U w)
  (g : BifoldMetric A) (π : Perturbation A U w) {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w)))
  (s : ℝ) {C C' : FrameOneForm A}

/-- The terms on the ends are one-forms. -/
theorem CollarPerturbation.isOneForm_term (hC : P.IsConnection C) :
    P.IsOneForm (η.term g π L s C) :=
  isOneForm_add (isOneForm_smul _ (isOneForm_gradient π g L hC))
    (isOneForm_smul _ (isOneForm_gradient _ g L hC))

/-- Automorphisms of marked bundles keep the terms on the ends. -/
theorem CollarPerturbation.term_mul (hC : P.IsConnection C) (hC' : P.IsConnection C')
    {τ : FrameZeroForm A} (hτ : P.IsBundleIso P τ) (hs : L.IsCompatible L (U \ (S ∪ w)) τ)
    (hc : Carries τ C C') (i) (x) (hx : x ∈ A.domain i) (μ) :
    η.term g π L s C' i x μ * τ i x = τ i x * η.term g π L s C i x μ := by
  have h1 (π : Perturbation A U w) : π.gradient g L C' i x μ * τ i x =
      τ i x * π.gradient g L C i x μ := by
    rw [(keeps_of_isCompatible hτ hs).gradient_eq_of_carries hτ hC hC' hc, conjForm, mul_assoc,
      (hτ.2.1 i x hx).1, mul_one]
  simp only [CollarPerturbation.term, Pi.add_apply, Pi.smul_apply, mul_add, add_mul,
    mul_smul_end3, smul_mul_end3, h1]

end Term

namespace CylinderCobordism

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M] {S U w S' U' w' : Set M}
  {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)
  {ha : ∀ i, Convex ℝ (a.atlas.domain i)} {hb : ∀ i, Convex ℝ (b.atlas.domain i)}
  {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}

theorem isBundleIso_of_mem_endAutomorphisms : ∀ {e σ}, σ ∈ X.endAutomorphisms ha hb α β e →
    (X.slices ha hb α β e).bundle.IsBundleIso (X.slices ha hb α β e).bundle σ
  | .inl _, _, h => h.1
  | .inr _, _, h => h.1

attribute [local instance] borel

local instance : BorelSpace M := ⟨rfl⟩

variable (haf : Official.IsFree a) (hbf : Official.IsFree b)
include haf hbf

theorem mem_endGroup_iff : ∀ {e u}, u ∈ X.endGroup ha hb α β e ↔
    ∃ σ ∈ X.endAutomorphisms ha hb α β e, turn σ = u
  | .inl _, _ => (haf.isSymmetryGroup (c := α)).mem_turnGroup_iff
      (N := markedSlice a.metric a.isOriented ha α)
  | .inr _, _ => (hbf.isSymmetryGroup (c := β)).mem_turnGroup_iff
      (N := markedSlice b.metric b.isOriented hb β)

variable {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions}

/-- **The automorphisms of the marked bundles at the ends** are symmetries of the slices. -/
theorem isSymmetryGroup_endGroup
    (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
    (hT' : IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T') :
    ∀ e, ((X.slices ha hb α β e).datum (X.sliceTerm ha hb T T' e)).IsSymmetryGroup
      (X.endGroup ha hb α β e)
  | .inl _ => (haf.isSymmetryGroup (c := α)).isSymmetryGroup_turnGroup
      (N := markedSlice a.metric a.isOriented ha α) hT
  | .inr _ => (hbf.isSymmetryGroup (c := β)).isSymmetryGroup_turnGroup
      (N := markedSlice b.metric b.isOriented hb β) hT'

variable {c : MarkedConnection X.atlas U₄ w₄} {hα : X.left.IsAsymptotic c α (Iic (-1))}
  {hβ : X.right.IsAsymptotic c β (Ici 2)} {hX : ∀ i, Convex ℝ (X.atlas.domain i)} {δ : ℝ}
  {m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ}

/-- **The terms of the equation** are given slice by slice. -/
theorem isSlicewise_of_isTermOf (hδ : 0 ≤ δ)
    {Q : (Bifold X.atlas → FormSpace) → Bifold X.atlas → FormSpace}
    (hQ : m.IsTermOf Q (X.endTerm ha hb α β)) : m.ends.IsSlicewise (X.endGroup ha hb α β) Q := by
  refine hQ.isSlicewise (𝔗 := X.endAutomorphisms ha hb α β) hδ ?_
    (fun e σ => X.isBundleIso_of_mem_endAutomorphisms)
      (fun e u => (X.mem_endGroup_iff haf hbf).1) ?_
  · rintro (i | i) t C hC
    · exact X.leftEnd.isOneForm_term _ _ _ _ hC
    · exact X.rightEnd.isOneForm_term _ _ _ _ hC
  · rintro (i | i) t σ hσ C C' hC hC' h
    · exact X.leftEnd.term_mul _ _ _ _ hC hC' hσ.1 hσ.2 h
    · exact X.rightEnd.term_mul _ _ _ _ hC hC' hσ.1 hσ.2 h

/-- They commute with automorphisms of marked bundles at the ends. -/
theorem mem_commutingData
    (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
    (hT' : IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T') (hδ : 0 ≤ δ)
    {Q : (Bifold X.atlas → FormSpace) → Bifold X.atlas → FormSpace}
    (hQ : m.IsTermOf Q (X.endTerm ha hb α β)) (G : m.frame.Stretch) :
    (G, Q) ∈ m.bundle.commutingData (m.ends.symmetries (X.endGroup ha hb α β)) :=
  have h := X.isSymmetryGroup_endGroup haf hbf hT hT'
  (X.isSlicewise_of_isTermOf haf hbf hδ hQ).mem_commutingData (fun e => (h e).le_automorphisms)
    (fun e => (h e).innerAutomorphisms_le) G

end CylinderCobordism

end InstantonWeb
