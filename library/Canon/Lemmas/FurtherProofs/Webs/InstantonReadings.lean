/-
Isomorphic connections over cobordisms of webs as symmetric forms over the orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FreeAutomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ModelSymmetry
import Canon.Lemmas.FurtherProofs.Orbifold.Official.MovedLifts
import Canon.Lemmas.FurtherProofs.Webs.CarriedInstantons
import Canon.Lemmas.FurtherProofs.Webs.EndSymmetries

/-!
# Isomorphic connections over the orbifold

Connections on a marked bundle over a cobordism of webs are one-forms on the orbifold with ends.
Two of them are isomorphic if the one-forms are carried to each other by a symmetry which on the
ends is an automorphism of the marked bundles there.

## Main result

* `InstantonWeb.CylinderCobordism.exists_isIso_withForm_iff`
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb

/-- The singular points on a product end are those of the slice. -/
private theorem ProductEnd.mem_singular_iff {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S : Set M} {S₄ : Set (ℝ × M)}
    {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄} {A₃ : BifoldAtlas 3 I M S} {g : BifoldMetric A}
    {g₃ : BifoldMetric A₃} {T : Set ℝ} (e : ProductEnd g g₃ T) (hT : IsOpen T) {t : ℝ} (ht : t ∈ T)
    {y : M} : (t, y) ∈ S₄ ↔ y ∈ S := by
  obtain ⟨i, x, hx, rfl⟩ := A₃.exists_chart y
  have h1 := (A.chart_mem_iff _ _ ((e.isPiece hT).timeCons_mem ht hx)).trans
    (e.isPiece hT).isFree_iff.not
  rw [(e.isPiece hT).chart_timeCons i ht hx] at h1
  exact h1.trans (A₃.chart_mem_iff i x hx).symm

namespace CylinderCobordism

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M] {S U w S' U' w' : Set M}
  {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)
  {ha : ∀ i, Convex ℝ (a.atlas.domain i)} {hb : ∀ i, Convex ℝ (b.atlas.domain i)}
  {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}

attribute [local instance] borel

local instance : BorelSpace M := ⟨rfl⟩

variable (haf : Official.IsFree a) (hbf : Official.IsFree b)
  {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions}
  {c : MarkedConnection X.atlas U₄ w₄} {hα : X.left.IsAsymptotic c α (Iic (-1))}
  {hβ : X.right.IsAsymptotic c β (Ici 2)} {hX : ∀ i, Convex ℝ (X.atlas.domain i)} {δ : ℝ}
  (m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
include haf hbf

/-- **Automorphisms of a marked bundle** are symmetries of the orbifold. -/
theorem symmetry_mem_symmetries {τ : FrameZeroForm X.atlas} (hτ : c.bundle.IsBundleIso c.bundle τ)
    (hs : c.spin.IsCompatible c.spin (U₄ \ (S₄ ∪ w₄)) τ) :
    m.symmetry τ ∈ m.ends.symmetries (X.endGroup ha hb α β) := by
  refine (m.symmetry_mem_symmetries_iff (𝔗 := X.endAutomorphisms ha hb α β)
    (fun e σ => X.isBundleIso_of_mem_endAutomorphisms) (fun e u => X.mem_endGroup_iff haf hbf)
      hτ).2 ⟨1, ?_⟩
  rintro (i | i) t ht
  · have ht' : t < 0 := by linarith [show 1 < -1 * t from ht]
    exact ⟨fun i x => τ (X.left.index i) (timeCons t x),
      ⟨(X.left.isPiece isOpen_Iio).isBundleIso_slice hα.1 hα.1 hτ ht',
        X.left.isCompatible_slice isOpen_Iio hα.1 ⟨hα.2.1, hα.2.2.1⟩ ⟨hα.2.1, hα.2.2.1⟩ hτ ht'
          (X.marking_left t ht') hs⟩, fun _ _ _ => rfl⟩
  · have ht' : 1 < t := by linarith [show 1 < 1 * t from ht]
    exact ⟨fun i x => τ (X.right.index i) (timeCons t x),
      ⟨(X.right.isPiece isOpen_Ioi).isBundleIso_slice hβ.1 hβ.1 hτ ht',
        X.right.isCompatible_slice isOpen_Ioi hβ.1 ⟨hβ.2.1, hβ.2.2.1⟩ ⟨hβ.2.1, hβ.2.2.1⟩ hτ ht'
          (X.marking_right t ht') hs⟩, fun _ _ _ => rfl⟩

variable (hU : ∀ t : ℝ, ∃ h : ℝ × (ℝ × M) → ℝ × M, ContinuousOn h (Icc 0 1 ×ˢ (U₄ \ (S₄ ∪ w₄))) ∧
  MapsTo h (Icc 0 1 ×ˢ (U₄ \ (S₄ ∪ w₄))) (U₄ \ (S₄ ∪ w₄)) ∧
    ∀ p ∈ U₄ \ (S₄ ∪ w₄), h (0, p) = p ∧ (h (1, p)).1 = t)
include hU

/-- **Symmetries of the orbifold** are automorphisms of a marked bundle. -/
theorem isCompatible_of_symmetry_mem {τ : FrameZeroForm X.atlas}
    (hτ : c.bundle.IsBundleIso c.bundle τ)
    (h : m.symmetry τ ∈ m.ends.symmetries (X.endGroup ha hb α β)) :
    c.spin.IsCompatible c.spin (U₄ \ (S₄ ∪ w₄)) τ := by
  obtain ⟨r, h3⟩ := (m.symmetry_mem_symmetries_iff (𝔗 := X.endAutomorphisms ha hb α β)
    (fun e σ => X.isBundleIso_of_mem_endAutomorphisms) (fun e u => X.mem_endGroup_iff haf hbf)
      hτ).1 h
  set t := -(|r| + 1)
  have ht : t < 0 := by
    have := abs_nonneg r
    simp only [t]
    linarith
  obtain ⟨σ, hσ, h4⟩ := h3 (.inl 0) t (show r < -1 * t by
    simp only [t]
    linarith [le_abs_self r])
  have h5 := ((X.left.isPiece isOpen_Iio).isCompatible_slice_iff hα.1 ⟨hα.2.1, hα.2.2.1⟩
    ⟨hα.2.1, hα.2.2.1⟩ hτ ht (subset_inter subset_rfl subset_rfl)).1
      (isCompatible_congr hσ.2 fun i x hx => (h4 i x hx).symm)
  obtain ⟨H, hH, hHm, hH'⟩ := hU t
  refine isCompatible_of_homotopy hτ (isOpen_of_spinLift c.spin) (subset_inter subset_rfl
    subset_rfl) h5 hH hHm (fun p hp => (hH' p hp).1) fun p hp => ⟨_, ⟨(hH' p hp).2, ?_⟩, rfl⟩
  have h6 := hHm (x := (1, p)) ⟨⟨zero_le_one, le_rfl⟩, hp⟩
  have h7 := X.marking_left t ht
  rw [← Prod.mk.eta (p := H (1, p)), (hH' p hp).2] at h6
  refine ⟨h7.1.le h6.1, fun h8 => h6.2 (h8.imp (fun h8 => ?_) fun h8 => h7.2.ge h8)⟩
  exact (X.left.mem_singular_iff isOpen_Iio ht).2 h8

/-- **Isomorphic connections on a marked bundle** are symmetric one-forms over the orbifold. -/
theorem exists_isIso_withForm_iff {B B' : {B // c.bundle.IsConnection B}}
    (h : ∃ C, ∀ x, ‖m.read (B.1 - m.form) x‖ ≤ C) (h' : ∃ C, ∀ x, ‖m.read (B'.1 - m.form) x‖ ≤ C) :
    (∃ τ, (c.withForm B).IsIso (c.withForm B') τ) ↔
      m.bundle.AreSymmetric (m.ends.symmetries (X.endGroup ha hb α β)) (m.read (B'.1 - m.form))
        (m.read (B.1 - m.form)) := by
  rw [m.areSymmetric_iff B.2 B'.2 h h']
  exact exists_congr fun τ => and_congr_right fun hτ => and_congr_right fun _ =>
    ⟨X.symmetry_mem_symmetries haf hbf m hτ, X.isCompatible_of_symmetry_mem haf hbf m hU hτ⟩

end CylinderCobordism

end InstantonWeb
