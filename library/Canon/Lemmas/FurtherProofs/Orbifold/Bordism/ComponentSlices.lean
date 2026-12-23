/-
Closed orbifolds which consist of slices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.IrreducibleSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Timed
import Canon.Lemmas.FurtherProofs.Orbifold.Components.OddTorus
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.OneForm.Exists
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Agree

/-!
# Components of closed orbifolds as slices

Let each component of a closed orbifold contain a torus over which a given bundle is odd.  Then no
flat connection over a component is reducible, so the components have data of instanton homology,
if a one-form has no zeros at the singular points.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isDivision_of_isOddTorus`
-/

open scoped Manifold Quaternion
open Set TopologicalSpace
open FurtherProofs.Orbifold.OrbifoldSpace

namespace FurtherProofs.Orbifold

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [OrbifoldSpace (𝓡 3) Y]
  [IsNearlyDouble (𝓡 3) Y] (hd : IsLocallyDouble (𝓡 3) Y) {T : MetricFrame (𝓡 3) Y 3}
  (F : QuaternionBundle T) {w : Y → PiLp 2 fun _ : Fin 3 => ℝ}
  (hw : (MetricBundle.trivial T ℝ).forms.IsSmooth w)
  (hw0 : ∀ y, lift y ∉ (regular : Set (Cover (𝓡 3) Y)) → w y ≠ 0)
include hd hw hw0

/-- A component as a slice. -/
private theorem exists_floerSlice_component {C : Opens Y} (hC : IsClosed (C : Set Y))
    (hCc : IsConnected (C : Set Y)) {φ : ℝ × ℝ → RegularPart (𝓡 3) Y}
    (hφ : F.onRegular.IsOddTorus φ) (h0 : (φ 0).val ∈ C) :
    ∃ (K : FloerSlice) (q : K.Space ≃ₜ C), K.bundle.toMetricBundle.IsIdentification
      (F.onPart C).toMetricBundle q.toOpenPartialHomeomorph := by
  have := IsNearlyDouble.onPart (I := 𝓡 3) C
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isCompact
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 hCc
  have hP := F.toMetricBundle.isClopenPart_onPart hC ⟨_, h0⟩
  have h1 : (MetricBundle.trivial T ℝ).forms.IsClopenPart
      (MetricBundle.trivial (T.onPart C) ℝ).forms (C.openPartialHomeomorphSubtypeCoe ⟨_, h0⟩) :=
    MetricBundle.IsClopenPart.forms
      ⟨hP.isIdentification.toIsIdentification.trivial, hP.source_eq, hP.isClosed_target⟩
  obtain ⟨v, hv, hv0⟩ := (T.onPart C).exists_isSmooth_ne_zero (by simp) (h1.isSmooth_comp hw)
    fun x hx => hw0 x.1 hx
  exact FloerSlice.exists_isIdentification_of_irreducible
    (hasOrder_two_iff.1 ((hasOrder_two_iff.2 hd).openPart C)) (F.onPart C)
    ((T.onPart C).isSlight_compl_regular (by simp)) hv hv0 fun a ha hF f hf hf0 h =>
      F.eq_zero_of_isOddTorus hC hCc.isPreconnected hφ h0 ha hF hf hf0 h

/-- **Closed orbifolds with odd tori** in all components consist of slices. -/
theorem QuaternionBundle.exists_isDivision_of_isOddTorus
    (h : ∀ y : Y, ∃ φ : ℝ × ℝ → RegularPart (𝓡 3) Y,
      F.onRegular.IsOddTorus φ ∧ (φ 0).val ∈ connectedComponent y) :
    ∃ (κ : Type) (_ : Finite κ) (N : κ → FloerSlice) (y : ∀ k, (N k).Space → Y)
      (m : ∀ k, (N k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), IsDivision N F y m := by
  have := locallyConnectedSpace_quotient (𝓡 3) Y
  have : DiscreteTopology (ConnectedComponents Y) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  have : CompactSpace (ConnectedComponents Y) := Quotient.compactSpace
  let C (k : ConnectedComponents Y) : Opens Y :=
    ⟨connectedComponent k.out, isOpen_connectedComponent⟩
  have h1 (k) : ∃ (K : FloerSlice) (q : K.Space ≃ₜ C k), K.bundle.toMetricBundle.IsIdentification
      (F.onPart (C k)).toMetricBundle q.toOpenPartialHomeomorph := by
    obtain ⟨φ, hφ, h0⟩ := h k.out
    exact exists_floerSlice_component hd F hw hw0 isClosed_connectedComponent
      isConnected_connectedComponent hφ h0
  choose K q hq using h1
  have hC (k : ConnectedComponents Y) (y : Y) : y ∈ C k ↔ (y : ConnectedComponents Y) = k :=
    ConnectedComponents.coe_eq_coe'.symm.trans (iff_of_eq (congrArg _ (Quotient.out_eq k)))
  refine ⟨ConnectedComponents Y, finite_of_compact_of_discrete, K, fun k x => (q k x).1,
    fun _ _ => .refl ℝ ℍ[ℝ], fun k x => ?_, fun _ _ _ _ => rfl, fun x y hxy => ?_, fun y => ?_⟩
  · have h2 := F.toMetricBundle.isIdentification_onPart (O := C k)
      (j := (C k).openPartialHomeomorphSubtypeCoe ⟨q k x⟩) fun _ _ => rfl
    exact (h2.agreesAlong.agreesAt (x := q k x) (by simp)).comp_isCoveredAt
      ((hq k).agreesAlong.agreesAt (mem_univ x)).isCoveredAt
  · obtain ⟨k, a⟩ := x
    obtain ⟨l, b⟩ := y
    obtain rfl : k = l := ((hC k _).1 (q k a).2).symm.trans
      ((congrArg _ hxy).trans ((hC l _).1 (q l b).2))
    exact congrArg (Sigma.mk k) ((q k).injective (Subtype.ext hxy))
  · exact ⟨⟨y, (q y).symm ⟨y, (hC y y).2 rfl⟩⟩, congrArg Subtype.val ((q y).apply_symm_apply _)⟩

end FurtherProofs.Orbifold
