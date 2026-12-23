/-
Isomorphic marked bundles over a cobordism of foams as isomorphic bundles over the orbifolds.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.MarkedSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndIsomorphisms
import Canon.Lemmas.FurtherProofs.Webs.CarriedInstantons
import Canon.Lemmas.FurtherProofs.Webs.EndSymmetries
import Canon.Lemmas.FurtherProofs.Webs.MarkedRegion

/-!
# Isomorphic marked bundles

Two marked bundles over a cobordism of foams with the same limits are isomorphic if and only if
their bundles over the orbifold are isomorphic by automorphisms of the marked bundles at the ends.
So are connections on them.

## Main results

* `InstantonWeb.CylinderCobordism.sameBundle_iff_areIsomorphic`
* `InstantonWeb.CylinderCobordism.exists_isIso_withForm_iff_areCarried`
-/

open scoped Manifold ContDiff
open Set FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open GaugeAnalysis (isCompatible_congr)

namespace InstantonWeb.CylinderCobordism

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M] {S U w S' U' w' : Set M}
  {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
  {hX : ∀ i, Convex ℝ (X.atlas.domain i)}
  {ha : ∀ i, Convex ℝ (a.atlas.domain i)} {hb : ∀ i, Convex ℝ (b.atlas.domain i)}
  {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
  {c c' : MarkedConnection X.atlas U₄ w₄} {C : Set (Bifold X.atlas)} (hC : X.IsMarkedRegion C)
  {hα : X.left.IsAsymptotic c α (Iic (-1))} {hβ : X.right.IsAsymptotic c β (Ici 2)}
  {hα' : X.left.IsAsymptotic c' α (Iic (-1))} {hβ' : X.right.IsAsymptotic c' β (Ici 2)}
include hC

local instance : BorelSpace M := ⟨rfl⟩

include hα' hβ' in
/-- Isomorphisms respect the markings if and only if they do so far out on the ends. -/
private theorem isCompatible_iff {τ : FrameZeroForm X.atlas}
    (hτ : c.bundle.IsBundleIso c'.bundle τ) : c.spin.IsCompatible c'.spin (U₄ \ (S₄ ∪ w₄)) τ ↔
    ∃ r, ∀ e t, r < (Sum.elim (fun _ => -1) fun _ => 1 : Fin 1 ⊕ Fin 1 → ℝ) e * t →
      ∃ σ ∈ X.endAutomorphisms ha hb α β e, ∀ i, ∀ x ∈ (X.slices ha hb α β e).atlas.domain i,
        τ ((X.bifoldEnds ha hb hα hβ).index e i) (timeCons t x) = σ i x := by
  refine ⟨fun hs => ⟨1, ?_⟩, fun ⟨r, hr⟩ => ?_⟩
  · rintro (i | i) t ht
    · have ht' : t < 0 := by linarith [show 1 < -1 * t from ht]
      exact ⟨fun i x => τ (X.left.index i) (timeCons t x),
        ⟨(X.left.isPiece isOpen_Iio).isBundleIso_slice hα.1 hα'.1 hτ ht',
          X.left.isCompatible_slice isOpen_Iio hα'.1 ⟨hα.2.1, hα.2.2.1⟩ ⟨hα'.2.1, hα'.2.2.1⟩ hτ ht'
            (X.marking_left t ht') hs⟩, fun _ _ _ => rfl⟩
    · have ht' : 1 < t := by linarith [show 1 < 1 * t from ht]
      exact ⟨fun i x => τ (X.right.index i) (timeCons t x),
        ⟨(X.right.isPiece isOpen_Ioi).isBundleIso_slice hβ.1 hβ'.1 hτ ht',
          X.right.isCompatible_slice isOpen_Ioi hβ'.1 ⟨hβ.2.1, hβ.2.2.1⟩ ⟨hβ'.2.1, hβ'.2.2.1⟩ hτ ht'
            (X.marking_right t ht') hs⟩, fun _ _ _ => rfl⟩
  · obtain ⟨σ, hσ, hτσ⟩ := hr (.inl 0) (-(|r| + 1)) (show r < -1 * -(|r| + 1) by
      linarith [le_abs_self r])
    obtain ⟨f, hf, hfm, hf'⟩ := hC.exists_motion (-(|r| + 1))
    exact isCompatible_of_slice ⟨hα.1, hα.2.1, hα.2.2.1⟩ ⟨hα'.1, hα'.2.1, hα'.2.2.1⟩ hτ
      (by linarith [abs_nonneg r]) (isCompatible_congr hσ.2 fun i x hx => (hτσ i x hx).symm) hf hfm
        hf'

variable {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions} {δ : ℝ}
  (haf : Official.IsFree a) (hbf : Official.IsFree b)
  (m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
  (m' : (X.bifoldEnds ha hb hα' hβ').Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
  (h : m.frame.IsIdentification m'.frame (.refl _))
include haf hbf h

/-- **Isomorphic marked bundles** with the same limits are isomorphic over the orbifold. -/
theorem sameBundle_iff_areIsomorphic :
    c.SameBundle c' ↔ m.ends.AreIsomorphic m'.ends (X.endGroup ha hb α β) := by
  rw [BifoldEnds.Model.areIsomorphic_iff m m' (𝔗 := X.endAutomorphisms ha hb α β)
    (fun e σ => X.isBundleIso_of_mem_endAutomorphisms) (fun e u => X.mem_endGroup_iff haf hbf) h]
  exact exists_congr fun τ => and_congr_right fun hτ =>
    isCompatible_iff hC (hα' := hα') (hβ' := hβ') hτ

/-- **Isomorphic marked connections** with the same limits are isomorphic over the orbifold. -/
theorem exists_isIso_withForm_iff_areCarried {B : {B // c.bundle.IsConnection B}}
    {B' : {B // c'.bundle.IsConnection B}} : (∃ τ, (c.withForm B).IsIso (c'.withForm B') τ) ↔
      m.ends.AreCarried m'.ends (X.endGroup ha hb α β) (m.read (B.1 - m.form))
        (m'.read (B'.1 - m'.form)) := by
  refine .trans ?_ (BifoldEnds.Model.areCarried_iff m m' (𝔗 := X.endAutomorphisms ha hb α β)
    (fun e σ => X.isBundleIso_of_mem_endAutomorphisms) (fun e u => X.mem_endGroup_iff haf hbf) h B.2
      B'.2).symm
  exact exists_congr fun τ => and_congr_right fun hτ => and_congr_right fun _ =>
    isCompatible_iff hC (hα := hα) (hβ := hβ) (hα' := hα') (hβ' := hβ') hτ

end InstantonWeb.CylinderCobordism
