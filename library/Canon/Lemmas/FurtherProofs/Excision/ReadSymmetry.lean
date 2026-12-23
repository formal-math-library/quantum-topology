/-
Isomorphisms in the enlarged gauge group as symmetries over the orbifold of an excision cobordism.
-/
import Canon.Lemmas.FurtherProofs.Excision.EndSymmetries
import Canon.Lemmas.FurtherProofs.Excision.Readings
import Canon.Lemmas.FurtherProofs.Orbifold.Official.InnerTurns
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ModelSymmetry
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SlightLocus

/-!
# Isomorphisms in the enlarged gauge group over the orbifold

Marked connections over the cobordism of an excision are connections over an orbifold with two ends.
They are isomorphic in the enlarged gauge group if a symmetry of the bundle over the orbifold
carries one to the other which on the ends is a gauge transformation off the tori.

## Main result

* `FarTopology.Excision.CobordismData.IsReadAs.areSymmetric_iff`
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FarTopology.Excision

variable {X X' : TwistedLink} {T : TorusExcision X X'} (S : T.StandardCobordism)

section Equivalence

variable {A : BifoldAtlas 4 (𝓡 4) S.W S.surface} {c c' c'' : MarkedConnection A univ S.curve}
  {τ τ' : FrameZeroForm A}

/-- The inverse of an isomorphism in the enlarged gauge group. -/
theorem isTwistedIso_slices_symm (h : IsTwistedIso (dualClasses S.slices) c c' τ) :
    IsTwistedIso (dualClasses S.slices) c' c fun i x => star (τ i x) := by
  rw [isTwistedIso_slices_iff] at h ⊢
  exact ⟨isBundleIso_star h.1, carries_symm h.1.1 h.1.2.1 h.2.1, isCompatible_symm h.1 h.2.2⟩

/-- The composite of two isomorphisms in the enlarged gauge group. -/
theorem isTwistedIso_slices_trans (h : IsTwistedIso (dualClasses S.slices) c c' τ)
    (h' : IsTwistedIso (dualClasses S.slices) c' c'' τ') :
    IsTwistedIso (dualClasses S.slices) c c'' fun i x => τ' i x * τ i x := by
  rw [isTwistedIso_slices_iff] at h h' ⊢
  exact ⟨isBundleIso_trans h.1 h'.1, carries_trans h.1.1 h'.1.1 h.2.1 h'.2.1,
    isCompatible_trans h'.1 sdiff_subset h.2.2 h'.2.2⟩

end Equivalence

/-- Gauge transformations off the tori are the automorphisms which lift to determinant one there. -/
private theorem mem_innerOver_iff_tori {X X' : TwistedLink} (T : TorusExcision X X') [Nonempty X.Y]
    {φ : AddSubgroup (signClasses X.Y)} (a : TwistedFloerData X φ)
    (ha : ∀ i, Convex ℝ (a.atlas.domain i)) (α : MarkedConnection a.atlas univ X.curve)
    {u : (a.bundleSlice ha α).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} :
    u ∈ (a.bundleSlice ha α).quaternions.innerOver {y | (y : X.Y) ∉ T.tori} ↔
      ∃ σ, (α.bundle.IsBundleIso α.bundle σ ∧
        α.spin.IsCompatible α.spin ((univ \ (X.link ∪ X.curve)) \ T.tori) σ) ∧ turn σ = u := by
  have h : (univ \ (X.link ∪ X.curve)) \ T.tori = T.toriᶜ ∩ (univ \ (X.link ∪ X.curve)) := by
    rw [sdiff_eq, inter_comm]
  rw [h]
  exact (mem_innerOver_iff (N := a.bundleSlice ha α) (O := T.toriᶜ) α.spin
    (isClosed_tori T).isOpen_compl (compl_eq_univ_sdiff (X.link ∪ X.curve) ▸
      isSlight_of_isLinkLocus a.atlas X.isLinkLocus)).trans (exists_congr fun _ => and_assoc.symm)

namespace CobordismData

variable {S} [Nonempty X.Y] [Nonempty X'.Y] {a : TwistedFloerData X (dualClasses T.tori)}
  {b : TwistedFloerData X' (dualClasses T.symm.tori)}
  {E : CobordismData a b S.left S.right S.surface S.curve (dualClasses S.slices)}
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}

/-- The automorphisms of the slices at the two ends which lift to determinant one off the tori. -/
private def automorphisms (E : CobordismData a b S.left S.right S.surface S.curve
    (dualClasses S.slices)) (α : MarkedConnection a.atlas univ X.curve)
    (β : MarkedConnection b.atlas univ X'.curve) : ∀ e, Set (FrameZeroForm (E.slices α β e).atlas)
  | .inl _ => {σ | α.bundle.IsBundleIso α.bundle σ ∧
    α.spin.IsCompatible α.spin ((univ \ (X.link ∪ X.curve)) \ T.tori) σ}
  | .inr _ => {σ | β.bundle.IsBundleIso β.bundle σ ∧
    β.spin.IsCompatible β.spin ((univ \ (X'.link ∪ X'.curve)) \ T.symm.tori) σ}

private theorem isBundleIso_of_mem : ∀ e, ∀ σ ∈ automorphisms E α β e,
    (E.slices α β e).bundle.IsBundleIso (E.slices α β e).bundle σ
  | .inl _, _, h => h.1
  | .inr _, _, h => h.1

private theorem mem_sliceGroups_iff : ∀ e u, u ∈ sliceGroups (E := E) (α := α) (β := β) e ↔
    ∃ σ ∈ automorphisms E α β e, turn σ = u
  | .inl _, _ => mem_innerOver_iff_tori T a E.convex_left α
  | .inr _, _ => mem_innerOver_iff_tori T.symm b E.convex_right β

variable [LindelofSpace S.W] {c : MarkedConnection E.atlas univ S.curve}
  {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))} {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)}
  {Q : SliceTerm (a.bundleSlice E.convex_left α).quaternions}
  {Q' : SliceTerm (b.bundleSlice E.convex_right β).quaternions} {δ : ℝ}
  {m : (E.bifoldEnds hα hβ).Model E.isOriented E.isConvex (sliceTerms Q Q') δ}

/-- **Isomorphisms of marked connections** in the enlarged gauge group are symmetries of the bundle
over the orbifold. -/
theorem IsReadAs.areSymmetric_iff {c₁ c₂ : MarkedConnection E.atlas univ S.curve}
    {A B : Bifold E.atlas → FormSpace} (h : IsReadAs m c₁ A) (h' : IsReadAs m c₂ B)
    (hA : ∃ C, ∀ x, ‖A x‖ ≤ C) (hB : ∃ C, ∀ x, ‖B x‖ ≤ C) :
    m.bundle.AreSymmetric (m.ends.symmetries sliceGroups) A B ↔
      ∃ τ, IsTwistedIso (dualClasses S.slices) c₁ c₂ τ := by
  obtain ⟨B₁, rfl, τ₁, h₁⟩ := h
  obtain ⟨B₂, rfl, τ₂, h₂⟩ := h'
  rw [m.areSymmetric_read_iff isBundleIso_of_mem mem_sliceGroups_iff B₂.2 B₁.2 hB hA]
  have h3 {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Set M}
      {A₃ : BifoldAtlas 3 (𝓡 3) M K} (u : ℝ → FramePair A₃) : InstantonWeb.IsExpSmall ∅ u :=
    ⟨1, one_pos, fun _ _ _ _ _ => ⟨0, by simp⟩⟩
  have h4 (B) : E.leftEnd.IsAsymptotic (c.withForm B) α ∅ := ⟨hα.1, hα.2.1, hα.2.2.1, h3 _⟩
  have h5 (B) : E.rightEnd.IsAsymptotic (c.withForm B) β ∅ := ⟨hβ.1, hβ.2.1, hβ.2.2.1, h3 _⟩
  refine ⟨fun ⟨τ, hτ, h6, r, h7⟩ => ?_, fun ⟨τ, hτ⟩ => ?_⟩
  · have ht : -(|r| + 2) < -1 := by linarith [abs_nonneg r]
    obtain ⟨σ, hσ, h8⟩ := h7 (.inl 0) (-(|r| + 2)) (show r < -1 * -(|r| + 2) by
      linarith [le_abs_self r])
    have h9 := (isTwistedIso_slices_iff_left S E.leftEnd (h4 B₂) (h4 B₁) ht).2
      ⟨hτ, h6, isCompatible_congr hσ.2 fun i x hx => (h8 i x hx).symm⟩
    exact ⟨_, isTwistedIso_slices_trans S (isTwistedIso_slices_trans S h₁
      (isTwistedIso_slices_symm S h9)) (isTwistedIso_slices_symm S h₂)⟩
  · obtain ⟨ρ, h9⟩ : ∃ ρ, IsTwistedIso (dualClasses S.slices) (c.withForm B₂) (c.withForm B₁) ρ :=
      ⟨_, isTwistedIso_slices_trans S (isTwistedIso_slices_trans S (isTwistedIso_slices_symm S h₂)
        (isTwistedIso_slices_symm S hτ)) h₁⟩
    refine ⟨ρ, h9.1, h9.2.1, 1, ?_⟩
    rintro (i | i) t ht
    · have ht' : t < -1 := by linarith [show 1 < -1 * t from ht]
      exact ⟨E.leftEnd.zeroSlice _ t, ⟨E.leftEnd.isPiece.isBundleIso_slice hα.1 hα.1 h9.1 ht',
        ((isTwistedIso_slices_iff_left S E.leftEnd (h4 B₂) (h4 B₁) ht').1 h9).2.2⟩,
          fun _ _ _ => rfl⟩
    · have ht' : 1 < t := by linarith [show 1 < 1 * t from ht]
      exact ⟨E.rightEnd.zeroSlice _ t, ⟨E.rightEnd.isPiece.isBundleIso_slice hβ.1 hβ.1 h9.1 ht',
        ((isTwistedIso_slices_iff_right S E.rightEnd (h5 B₂) (h5 B₁) ht').1 h9).2.2⟩,
          fun _ _ _ => rfl⟩

end CobordismData

end FarTopology.Excision
