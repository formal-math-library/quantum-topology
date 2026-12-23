/-
Bifold bundles with the same ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Official.LocalIso
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RelativeModel

/-!
# Bifold bundles with the same ends

Two bundles over a bifold with cylindrical ends which have the same ends are bundles of quaternion
algebras over one orbifold which are the same on the ends.

## Main result

* `FurtherProofs.Orbifold.Official.BifoldEnds.exists_model_isRelative`
-/

open scoped Manifold Topology
open Set InstantonWeb

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {R : Set W} {A : BifoldAtlas 4 I W R} {κ : Type*}
  {g : BifoldMetric A} {P : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
  {D : BifoldEnds g P N ε ρ} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions} {δ : ℝ}

/-- The inverse of a partial homeomorphism, followed by it, is the identity near each point. -/
private theorem eventuallyEq_symm_trans {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (j : OpenPartialHomeomorph X Y) {y : Y} (hy : y ∈ j.target) :
    y ∈ (j.symm.trans j).source ∧ id =ᶠ[𝓝 y] j.symm.trans j := by
  refine ⟨⟨hy, j.map_target hy⟩, ?_⟩
  filter_upwards [j.open_target.mem_nhds hy] with z hz using (j.right_inv hz).symm

/-- The bundles of two standard models are the same on the ends. -/
theorem Model.IsStandard.isRelative {m : D.Model ho hA S δ} (hm : m.IsStandard) (hδ : 0 < δ)
    {Q : BifoldBundle A} {hQ : ∀ e, IsPullBack Q (N e).bundle {t | ρ e < ε e * t} (D.index e)}
    {m' : (D.withBundle hQ).Model ho hA S δ} (hm' : m'.IsStandard) :
    m'.bundle.IsRelative m.bundle {x | 0 ≤ m.ends.time x} := by
  have h1 : m'.frame.IsIdentification m.frame (.refl (Bifold A)) := by
    refine MetricFrame.isIdentification_refl (hO := isOpen_iUnion fun e =>
      (D.isPiece e).map.open_target) (.of_forall fun x hx => ?_) fun i z hz => ?_
    · obtain ⟨e, he⟩ := mem_iUnion.1 hx
      obtain ⟨h1, h2⟩ := eventuallyEq_symm_trans _ he
      exact ⟨_, h1, h2.symm,
        (hm'.isIdentification_frame e).symm.trans (hm.isIdentification_frame e)⟩
    · rw [mem_iUnion, not_exists] at hz
      exact (hm'.frame_eq i hz).trans (hm.frame_eq i hz).symm
  refine ⟨h1, ?_, fun x => ?_⟩
  · have hO (e : κ) : IsOpen {p : ℝ × (N e).Slice | ρ e + δ / 2 < ε e * p.1} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_fst)
    have hU : IsOpen (⋃ e, ((D.isPiece e).map.restrOpen _ (hO e)).target) :=
      isOpen_iUnion fun e => OpenPartialHomeomorph.open_target _
    have hUe (e : κ) : ((D.isPiece e).map.restrOpen _ (hO e)).target =
        D.collar e '' {p | ρ e + δ / 2 < ε e * p.1} := by
      rw [← OpenPartialHomeomorph.image_source_eq_target]
      refine congrArg (D.collar e '' ·) (Subset.antisymm (fun p hp => hp.2) fun p hp =>
        ⟨⟨?_, mem_univ _⟩, hp⟩)
      have hp : ρ e + δ / 2 < ε e * p.1 := hp
      show ρ e < ε e * p.1
      linarith
    refine ⟨_, hU.isClosed_compl, ?_, disjoint_left.2 fun x hx hx' => hx ?_, ?_⟩
    · simp only [hUe]
      exact D.isCompact (half_pos hδ).le
    · obtain ⟨e, p, hp, rfl⟩ := hm.exists_eq hx'
      refine mem_iUnion.2 ⟨e, hUe e ▸ mem_image_of_mem _ ?_⟩
      show ρ e + δ / 2 < ε e * p.1
      linarith
    · refine .of_forall_exists fun x hx => ?_
      obtain ⟨e, he⟩ := mem_iUnion.1 (not_not.1 hx)
      obtain ⟨h1, h2⟩ := eventuallyEq_symm_trans _ he
      exact ⟨_, (hm'.isIdentification e).symm.trans (hm.isIdentification e), h1, h2⟩
  · obtain ⟨O, hO, U, b, hx, hU⟩ := exists_isBundleMap_near g ho hA m'.isConnection m.isConnection x
    have h2 := (m'.isBundleMap.trans hU).trans (m.isBundleMap.symm m.isIsometry.isPositive)
    obtain ⟨V, b', hV, -⟩ := MetricFrame.IsIdentification.exists_isBundleMap (j := .ofSet O hO)
      ((h1.restrOpen hO).of_eqOnSource ⟨(univ_inter O).symm, fun _ _ => rfl⟩) h2.map_mul
        (by simpa using h2.isCovered)
    exact ⟨O, hO, V, b', hx, hV⟩

/-- **Bundles with the same ends** have models which are the same on the ends. -/
theorem exists_model_isRelative [Finite κ] (D : BifoldEnds g P N ε ρ) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) (S : ∀ e, SliceTerm (N e).quaternions) {δ : ℝ} (hδ : 0 < δ)
    {B : FrameOneForm A} (hB : P.IsConnection B) :
    ∃ m : D.Model ho hA S δ, ∀ (Q : BifoldBundle A)
      (hQ : ∀ e, IsPullBack Q (N e).bundle {t | ρ e < ε e * t} (D.index e)) (B' : FrameOneForm A),
        Q.IsConnection B' → ∃ (m' : (D.withBundle hQ).Model ho hA S δ)
          (h : m'.bundle.IsRelative m.bundle {x | 0 ≤ m.ends.time x}),
            m'.ends = h.ends m.ends fun _ => le_of_lt := by
  obtain ⟨m, hm⟩ := exists_isStandard (D := D) (ho := ho) (hA := hA) (S := S) hB hδ
  refine ⟨m, fun Q hQ B' hB' => ?_⟩
  obtain ⟨m', hm'⟩ := exists_isStandard (D := D.withBundle hQ) (ho := ho) (hA := hA) (S := S) hB' hδ
  have h := hm.isRelative hδ hm'
  have h1 (e : κ) {p : ℝ × (N e).Slice} (hp : 0 < ε e * p.1) :
      (m'.ends.endAt e).map p = (m.ends.endAt e).map p :=
    (m'.map_eq e p hp).trans (m.map_eq e p hp).symm
  exact ⟨{ m' with
    ends := h.ends m.ends fun _ => le_of_lt
    map_eq := m.map_eq
    turn_toSection := fun e p γ hγ hp => by
      rw [← m'.turn_toSection e p hγ hp, h1 e hp]
      rfl
    formMap_toForm := fun e p b hb hp => by
      have h2 := m'.formMap_toForm e p hb hp
      rw [h1 e hp] at h2
      exact h2
    formMap_toValue := fun e p v h₁ h₂ hv hp => by
      have h2 := m'.formMap_toValue e p h₁ h₂ hv hp
      rw [h1 e hp] at h2
      exact h2 }, h, rfl⟩

end FurtherProofs.Orbifold.Official.BifoldEnds
