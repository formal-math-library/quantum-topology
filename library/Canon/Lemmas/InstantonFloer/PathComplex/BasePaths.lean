/-
The orientation of the paths from the base point that framings of the two ends give.
-/
import Canon.Lemmas.InstantonFloer.PathComplex.Floer
import Canon.Lemmas.FurtherNotions.JoinedSigns.TameSlices

/-!
# Orientations of the paths from the base point

Orientations of the operators of the base point and of a connection `β` give an orientation of one
path from the base point to `β`.  It belongs to the orientation of all these paths which framings of
the two ends give.

## Main results

* `SingularInstanton.AuxData.isPathOrientation_iff_hasEnds`: **the two orientations agree.**
* `SingularInstanton.AuxData.existsUnique_forall_hasEnds`: orientations of the two ends give exactly
  one orientation of the paths.
-/

open scoped Manifold Quaternion
open SingularInstanton FurtherProofs.Orbifold
open Metric (sphere)

noncomputable section

set_option maxSynthPendingDepth 3

namespace SingularInstanton.AuxData

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
  {a : AuxData Γ M} {J : TangentField Γ.link} {β : Form}
  {o : Set (Border PairPath PairPath) × Set (Border PairPath PairPath)}
  {κ : a.PathOrientation a.basepoint β}

/-- The two orientations over an orbifold. -/
private theorem IsReadOver.isPathOrientation_iff_hasEnds {N : SliceDatum (𝓡 3)}
    [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)] {R : Gram} {r : N.Slice → ℍ[ℝ]}
    {v : N.UnitForm} {𝒮 : WeightedSpaces N Γ.complement a.metric} (h : a.IsReadOver J N R r v 𝒮)
    (hθ : a.basepoint ∈ configurationSpace Γ.complement a.metric M)
    (hβ : β ∈ configurationSpace Γ.complement a.metric M)
    (ho : o ∈ endOrientations a J a.basepoint ×ˢ endOrientations a J β) :
    a.IsPathOrientation J β o (κ.orientation ⟨_, a.endPath_mem_paths hθ hβ⟩) ↔
      ∀ p ∈ o.1, ∀ q ∈ o.2, κ.HasEnds J p q 1 := by
  let x (i : Bool) : N.ZeroTerm := i.rec
    (N.term.limitTerm (h.isSphere.isConnection_toForm hθ))
    (N.term.limitTerm (h.isSphere.isConnection_toForm hβ))
  obtain ⟨ε₀, ς, hς⟩ := SliceDatum.exists_areLimitSigns v x
  obtain ⟨K, hK⟩ := N.term.exists_areJoinedTerms (h.isSphere.isConnection_toForm hβ)
    (h.isSphere.isConnection_toForm hθ)
  obtain ⟨s, hs, hκ⟩ := h.exists_orientation_eq hθ hβ (hς.areSmallSigns (.inl false) (.inl true)) κ
  have e : h.pathTerm hθ hβ ⟨_, a.endPath_mem_paths hθ hβ⟩ = K := by
    ext1 t
    rw [hK.apply_eq]
    exact N.term.limitTerm_congr _ _ (h.isSphere.toForm_endPath hθ hβ endTransition t)
  have hθS := h.areSigns_endOperator hθ hς (j := false) rfl
  have hβS := h.areSigns_endOperator hβ hς (j := true) rfl
  obtain ⟨o₁, o₀⟩ := o
  obtain ⟨p, hp, rfl⟩ := hθS.mem_orientations_iff.1 ho.1.1
  obtain ⟨q, hq, rfl⟩ := hβS.mem_orientations_iff.1 ho.2.1
  rw [h.isPathOrientation_iff hβ hς (j := true) rfl hθ (i := false) rfl hK hp hq, hκ, e,
    (h.areSigns_endPath hβ hς (j := true) rfl hθ (i := false) rfl hK).signClass_eq_iff hs]
  have ep := Int.isUnit_mul_self hp
  have eq := Int.isUnit_mul_self hq
  constructor
  · rintro rfl b hb b' hb'
    refine (h.hasEnds_iff hθ hβ hς (i := false) (j := true) rfl rfl hs hκ hb.1 hb'.1 hb.2
      hb'.2).2 ?_
    linear_combination -q * q * ep - eq
  · intro h1
    obtain ⟨b, hb⟩ := hθS.exists_isFraming hp
    obtain ⟨b', hb'⟩ := hβS.exists_isFraming hq
    have h2 := (h.hasEnds_iff hθ hβ hς (i := false) (j := true) rfl rfl hs hκ hb.1 hb'.1 hb.2
      hb'.2).1 (h1 b hb b' hb')
    linear_combination (-p * q) * h2 - s * q * q * ep - s * eq

variable (ha : IsTame Γ.complement a.metric M a.perturbation)
  (hβ : β ∈ configurationSpace Γ.complement a.metric M)
  (ho : o ∈ endOrientations a J a.basepoint ×ˢ endOrientations a J β)
include ha ho

/-- **The orientation of one path** that orientations of its two ends give belongs to the
orientation of all paths that framings of the two ends give. -/
theorem isPathOrientation_iff_hasEnds : a.IsPathOrientation J β o (κ.orientation
      ⟨_, a.endPath_mem_paths a.isAdmissible.2.2.2.2.2.2 hβ⟩) ↔
    ∀ p ∈ o.1, ∀ q ∈ o.2, κ.HasEnds J p q 1 := by
  obtain ⟨N, _, R, r, v, 𝒮, h⟩ := a.exists_isReadOver ha J
  exact h.isPathOrientation_iff_hasEnds a.isAdmissible.2.2.2.2.2.2 hβ ho

include hβ

/-- **Orientations of the base point and of a connection** give exactly one orientation of the paths
between them. -/
theorem existsUnique_forall_hasEnds :
    ∃! κ : a.PathOrientation a.basepoint β, ∀ p ∈ o.1, ∀ q ∈ o.2, κ.HasEnds J p q 1 := by
  obtain ⟨R, P, hP⟩ := exists_arePathSigns ha J (B := fun i : Bool => i.rec a.basepoint β)
    (Bool.forall_bool.2 ⟨a.isAdmissible.2.2.2.2.2.2, hβ⟩)
  obtain ⟨o₁, o₀⟩ := o
  obtain ⟨s, hs, rfl⟩ := (hP.areSigns false).mem_orientations_iff.1 ho.1.1
  obtain ⟨t, ht, rfl⟩ := (hP.areSigns true).mem_orientations_iff.1 ho.2.1
  obtain ⟨p, hp⟩ := (hP.areSigns false).exists_isFraming hs
  obtain ⟨q, hq⟩ := (hP.areSigns true).exists_isFraming ht
  obtain ⟨κ, h1, h2⟩ := existsUnique_hasEnds ha a.isAdmissible.2.2.2.2.2.2 hβ hp.1 hq.1
  refine ⟨κ, fun p' hp' q' hq' => ?_, fun κ' h3 => h2 κ' (h3 p hp q hq)⟩
  exact (hP.hasEnds_iff (i := false) (j := true) hp'.1 hq'.1 hp'.2 hq'.2).2
    ((hP.hasEnds_iff (i := false) (j := true) hp.1 hq.1 hp.2 hq.2).1 h1)

end SingularInstanton.AuxData
