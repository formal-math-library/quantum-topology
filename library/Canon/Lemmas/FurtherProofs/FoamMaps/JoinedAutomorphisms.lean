/-
Automorphisms of bundles over parts of bifolds.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.JoinedModels
import Canon.Lemmas.FurtherProofs.Webs.InstantonReadings

/-!
# Automorphisms over a part

An automorphism of a bundle over a part of a bifold, read in quaternions, does not depend on whether
it is read on the part or on the whole bifold.

## Main result

* `FurtherProofs.FoamMaps.IsPart.IsRestriction.symmetry_map`
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb GaugeAnalysis
open FurtherProofs.Orbifold FurtherProofs.Orbifold.OrbifoldSpace
open FurtherProofs.Orbifold.Official

noncomputable section

namespace FurtherProofs.FoamMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {R : Set W} {A : BifoldAtlas 4 I W R} {κ : Type*}
  {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}
  {m : D.Model ho hA S δ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W']
  [LindelofSpace W'] [T2Space W'] [Nonempty W'] {R' : Set W'} {A' : BifoldAtlas 4 I' W' R'}
  {κ' : Type*} {g' : BifoldMetric A'} {P' : BifoldBundle A'} {N' : κ' → BifoldSlice}
  {ε' ρ' : κ' → ℝ} {D' : BifoldEnds g' P' N' ε' ρ'}
  {ho' : A'.IsOriented} {hA' : ∀ i, Convex ℝ (A'.domain i)}
  {S' : ∀ e, SliceTerm (N' e).quaternions} {δ' : ℝ} {m' : D'.Model ho' hA' S' δ'} {j : W' → W}
  {k : A'.Index → A.Index} {h : IsPart A' A j k}

/-- **Automorphisms** of a bundle over a part. -/
theorem IsPart.IsRestriction.symmetry_map (hm : h.IsRestriction m' m)
    (hPQ : ∀ i l {x y : Coord 4}, A'.IsRegularPoint i x → A'.IsRegularPoint l y →
      A'.chart i x = A'.chart l y → P.transition (k i) (k l) x y = P'.transition i l x y)
    {τ : FrameZeroForm A} (hτ : P.IsBundleIso P τ) (hτ' : P'.IsBundleIso P' fun i => τ (k i)) :
    (fun x => m.symmetry τ (h.map x)) = m'.symmetry fun i => τ (k i) := by
  obtain ⟨b, hb⟩ : (fun x => m.symmetry τ (h.map x)) ∈ m'.bundle.automorphisms :=
    QuaternionBundle.conj_mem_automorphisms (U := m.symmetry τ) (R := fun _ => .refl ℝ ℍ[ℝ])
      hm.agreesAlong.isCovered rfl (fun _ _ _ => rfl) (m.symmetry_mem_automorphisms hτ)
  obtain ⟨b', hb'⟩ := m'.symmetry_mem_automorphisms hτ'
  refine hb.ext_of_regular hb' fun y hy => eq_of_im (hb.map_mul _) (hb'.map_mul _) fun v hv => ?_
  set x := proj y
  have h1 : lift (h.map x) ∈ (regular : Set (Over A)) := by
    rw [lift_mem_regular_iff_notMem]
    have h1 := (lift_mem_regular_iff_notMem x).1 (lift_mem_regular_iff.2 hy)
    exact fun h2 => h1 (h.preimage_eq.le h2)
  obtain ⟨σ, hσ, h2⟩ := exists_toSection_eq g ho hA m.isConnection h1
    ((InstantonKnot.re_apply_of_map_mul (m.isBundleMap.map_mul _) v).trans hv)
  have h3 (γ : FrameZeroForm A) (i) {x} (hx : x ∈ A.domain i) :
      conjSection τ γ i x * τ i x = τ i x * γ i x := by
    rw [conjSection, mul_assoc, (hτ.2.1 i x hx).1, mul_one]
  have h4 : toSection (fun i => σ (k i)) x = m'.turn x v := by
    have h4 := hm.readSection_map hσ x
    rw [BifoldEnds.Model.readSection, h2, LinearIsometryEquiv.symm_apply_apply] at h4
    exact ((LinearIsometryEquiv.symm_apply_eq _).1 h4.symm)
  have h5 := hm.readSection_map (isZeroForm_conjSection hτ hσ) x
  have h6 := turn_toSection hτ hσ (fun i x hx => h3 σ i hx) (h.map x)
  have h7 := turn_toSection hτ' (h.isZeroForm hPQ hσ)
    (fun i x hx => h3 σ (k i) (h.domain_eq i ▸ hx)) x
  rw [h2] at h6
  rw [h4] at h7
  have h8 : m.symmetry τ (h.map x) v = m.readSection (conjSection τ σ) (h.map x) :=
    congrArg (m.turn (h.map x)).symm h6
  have h9 : m'.symmetry (fun i => τ (k i)) x v =
      m'.readSection (fun i => conjSection τ σ (k i)) x := congrArg (m'.turn x).symm h7
  exact h8.trans (h5.trans h9.symm)

end FurtherProofs.FoamMaps
