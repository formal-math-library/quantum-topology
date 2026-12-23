/-
Connections on marked bundles over a cobordism of foams with a given puncture.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Cylindrical
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.PartMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.ReindexedForms
import Canon.Lemmas.FurtherProofs.Webs.Fillings
import Canon.Lemmas.FurtherProofs.Webs.RegularBelow
import Canon.Lemmas.FurtherProofs.Webs.SameBundles

/-!
# Connections on marked bundles with a given puncture

The marked bundles with a given puncture have the same ends, which may be numbered in any way.

## Main results

* `InstantonWeb.CylinderCobordism.IsFilling.carryFamily`: the perturbations on such a bundle.
* `InstantonWeb.CylinderCobordism.IsFilling.exists_isIso_iff`: isomorphic connections on two of
  them.
-/

open scoped Manifold ContDiff Quaternion
open Set TopologicalSpace FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb.CylinderCobordism.IsFilling

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M] {S U w S' U' w' : Set M}
  {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
  {hX : ∀ i, Convex ℝ (X.atlas.domain i)} {ha : ∀ i, Convex ℝ (a.atlas.domain i)}
  {hb : ∀ i, Convex ℝ (b.atlas.domain i)} {α : MarkedConnection a.atlas U w}
  {β : MarkedConnection b.atlas U' w'} {c c₁ c₂ : MarkedConnection X.atlas U₄ w₄}
  {hα : X.left.IsAsymptotic c α (Iic (-1))} {hβ : X.right.IsAsymptotic c β (Ici 2)}
  {hα₁ : X.left.IsAsymptotic c₁ α (Iic (-1))} {hβ₁ : X.right.IsAsymptotic c₁ β (Ici 2)}
  {hα₂ : X.left.IsAsymptotic c₂ α (Iic (-1))} {hβ₂ : X.right.IsAsymptotic c₂ β (Ici 2)}

local instance : BorelSpace M := ⟨rfl⟩

variable {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions} {δ : ℝ}
  {m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ}
  {m₁ : (X.bifoldEnds ha hb hα₁ hβ₁).Model X.isOriented hX (X.sliceTerm ha hb T T') δ}
  {m₂ : (X.bifoldEnds ha hb hα₂ hβ₂).Model X.isOriented hX (X.sliceTerm ha hb T T') δ} {κ ι : Type}
  {N : κ → SliceDatum (𝓡 3)} {N₀ : ι → SliceDatum (𝓡 3)} {ε : κ → ℝ} {O : Opens (Bifold X.atlas)}
  {T₀ : MetricFrame 𝓘(ℝ, Coord 4) O 4} {F₀ : QuaternionBundle T₀} {q : ι → Bifold X.atlas}
  {C K : Set (Bifold X.atlas)} {W : m.bundle.Ends N ε}
  {j : OpenPartialHomeomorph O (Bifold X.atlas)}
  {W₀ : F₀.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {hm : ∀ x, 0 < m.ends.time x → x ∈ C}
  {hW : ∀ x, 0 < W.time x → x ∈ C} {e : κ ≃ Fin 1 ⊕ Fin 1} (he : W.IsReindexed m.ends e)
  (h : IsFilling q K W j W₀ m₁ hm hW)
include he

/-- **The family of perturbations** on a marked bundle with a given puncture. -/
theorem carryFamily (hC : IsClosed C) {Q : Family m.bundle Unit} (hQC : Q.IsWithin C) (hδ : 0 ≤ δ)
    (hQ1 : Q.metric () = 1) (hQ : Q.IsCylindrical m.ends)
    (hQt : m.IsTermOf (Q.term ()) (X.endTerm ha hb α β)) :
    (h.isRelative.carryFamily hC hQC).metric () = 1 ∧
      (h.isRelative.carryFamily hC hQC).IsCylindrical m₁.ends ∧
      m₁.IsTermOf ((h.isRelative.carryFamily hC hQC).term ()) (X.endTerm ha hb α β) ∧
      (h.isRelative.ends W hW).IsReindexed m₁.ends e := by
  refine ⟨congrArg h.isRelative.isIdentification_frame.carryMetric hQ1, ?_,
    hQt.carryFamily hδ hC hQC hm h.isRelative h.ends_eq, ?_⟩
  · rw [h.ends_eq]
    exact hQ.carry_of_isRelative h.isRelative hC hQC hm
  · rw [h.ends_eq]
    exact h.isRelative.isReindexed he hW hm

/-- **Isomorphic marked connections** on marked bundles with one puncture. -/
theorem exists_isIso_iff (h' : IsFilling q K W j W₀ m₂ hm hW) (hC : X.IsMarkedRegion C)
    (haf : Official.IsFree a) (hbf : Official.IsFree b)
    {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    (hG : ∀ k, HEq (G k) (X.endGroup ha hb α β (e k))) {B : {B // c₁.bundle.IsConnection B}}
    {B' : {B // c₂.bundle.IsConnection B}} : (∃ τ, (c₁.withForm B).IsIso (c₂.withForm B') τ) ↔
      (h.isRelative.ends W hW).AreCarried (h'.isRelative.ends W hW) G (m₁.read (B.1 - m₁.form))
        (m₂.read (B'.1 - m₂.form)) := by
  have h1 := h.isRelative.isIdentification_frame.trans h'.isRelative.isIdentification_frame.symm
  refine (exists_isIso_withForm_iff_areCarried hC haf hbf m₁ m₂ (by simpa using h1)).trans ?_
  rw [h.ends_eq, h'.ends_eq]
  exact ((h'.isRelative.isReindexed he hW hm).areCarried_iff (h.isRelative.isReindexed he hW hm)
    hG).symm

end InstantonWeb.CylinderCobordism.IsFilling
