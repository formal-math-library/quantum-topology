/-
The compression body without the tube is a handlebody.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SplittingBands
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.DiagramExistence.AlphaSlabs
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Taming.SplittingFace

/-!
# The compression body without the tube is a handlebody

Its slabs and the bands over the two axes cut it into the product over what is left of the square
between the axes, a ball, and their middle rims do not separate its face.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SplittingBody`, over
fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.isConnected_sdiff_middleRim`: slabs leaving one ball do not
  separate the face.
* `FloerTheory.BorderedUniqueness.SplittingSetup.exists_lowerBody`: **the handlebody with its
  discs**.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Function Topology BorderedFloer
open BorderedFloer.PointedMatchedCircle hiding bandPoint
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FurtherProofs.ImmersedCurves FurtherProofs.ImmersedCurves.BorderedFloer FloerTheory
  FloerTheory.BorderedUniqueness FloerTheory.BorderedUniqueness.SplittingSetup

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

/-- The sphere of a ball left by slabs: the face and the faces of the slabs in it. -/
private theorem exists_ball_sphere {X : Type*} [TopologicalSpace X] [T2Space X] {m : ℕ}
    {e : Fin m → Slab → X} {U F : Set X} (h : Canon.SlabsInBody e U F)
    (ρ : Canon.slabComplement e U ≃ₜ closedBall (0 : E3) 1) :
    ∃ Y : Set X, IsPreconnected Y ∧ Y.Nonempty ∧ ∀ x, x ∈ Y ↔
      x ∈ Canon.slabComplement e U ∧ (x ∈ F ∨ ∃ p, x ∈ range (Canon.slabFace e p)) := by
  set K := Canon.slabComplement e U
  have : PreconnectedSpace (closedBall (0 : E3) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  have hK : IsPreconnected K := isPreconnected_iff_preconnectedSpace.2
    ⟨by simpa using isPreconnected_univ.image _ ρ.symm.continuous.continuousOn⟩
  have hcomp : ∀ x₀ ∈ K, connectedComponentIn K x₀ = K := fun x₀ hx₀ =>
    (connectedComponentIn_subset _ _).antisymm (hK.subset_connectedComponentIn hx₀ Subset.rfl)
  set x₀ : X := (ρ.symm ⟨0, by simp⟩ : X)
  have hx₀ : x₀ ∈ K := (ρ.symm _).2
  let ψ := (Homeomorph.setCongr (hcomp x₀ hx₀)).trans ρ
  set Y : Set X := (fun u : sphere (0 : E3) 1 =>
    (ρ.symm ⟨u, sphere_subset_closedBall u.2⟩ : X)) '' univ
  have hrank3 : 1 < Module.rank ℝ E3 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have hY : IsPreconnected Y := by
    rw [show Y = range _ from image_univ]
    have : PreconnectedSpace (sphere (0 : E3) 1) :=
      Subtype.preconnectedSpace (isConnected_sphere hrank3 0 zero_le_one).isPreconnected
    exact isPreconnected_range (continuous_subtype_val.comp (ρ.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _)))
  refine ⟨Y, hY, ?_, fun x => ?_⟩
  · obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : E3)) (r := 1)).2 zero_le_one
    exact ⟨_, ⟨v, hv⟩, trivial, rfl⟩
  · constructor
    · rintro ⟨u, -, rfl⟩
      refine ⟨(ρ.symm _).2, ?_⟩
      refine (h.norm_apply_eq_one_iff ψ ⟨_, (hcomp x₀ hx₀).symm ▸ (ρ.symm _).2⟩).1 ?_
      show ‖(ρ (ρ.symm ⟨u, sphere_subset_closedBall u.2⟩) : E3)‖ = 1
      rw [ρ.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.1 u.2
    · rintro ⟨hx, hF⟩
      have hn := (h.norm_apply_eq_one_iff ψ ⟨x, (hcomp x₀ hx₀).symm ▸ hx⟩).2 hF
      refine ⟨⟨(ρ ⟨x, hx⟩ : E3), mem_sphere_zero_iff_norm.2
        (show ‖(ρ ⟨x, hx⟩ : E3)‖ = 1 from hn)⟩, trivial, ?_⟩
      simp

/-- When the complement of the open slabs is one ball, the middle rims do not separate the
face. -/
theorem isConnected_sdiff_middleRim {X : Type*} [TopologicalSpace X] [T2Space X] {m : ℕ}
    {e : Fin m → Slab → X} {U F : Set X} (h : Canon.SlabsInBody e U F)
    (ρ : Canon.slabComplement e U ≃ₜ closedBall (0 : E3) 1) :
    IsConnected (F \ ⋃ i, Canon.middleRim e i) := by
  set K := Canon.slabComplement e U
  obtain ⟨Y, hY, hYne, hYiff⟩ := exists_ball_sphere h ρ
  have hrank2 : 1 < Module.rank ℝ E2 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have hFK : ∀ p (z : closedBall (0 : E2) 1), Canon.slabFace e p z ∈ K := fun p z =>
    Canon.slabFace_mem_slabComplement h.isEmbedding h.range_subset h.disjoint p z
  have hDc : ∀ p, IsClosed (range (Canon.slabFace e p)) := fun p => by
    have hc : Continuous fun z : closedBall (0 : E2) 1 => e p.1 (z, Canon.faceLevel p.2) :=
      (h.isEmbedding p.1).continuous.comp (Continuous.prodMk_left _)
    have : CompactSpace (closedBall (0 : E2) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    exact (isCompact_range hc).isClosed
  have hPre : IsPreconnected (F ∩ Y) := by
    refine isPreconnected_inter_of_discs (D := fun p => range (Canon.slabFace e p)) hY
      h.isClosed_surface hDc ?_ ?_ fun p => ?_
    · intro p q hne
      refine disjoint_left.2 ?_
      rintro _ ⟨z, rfl⟩ ⟨w, he⟩
      exact hne (Canon.slabFace_injective h.isEmbedding h.disjoint he).1.symm
    · intro x hx
      exact ((hYiff x).1 hx).2.imp id fun ⟨p, hp⟩ => mem_iUnion.2 ⟨p, hp⟩
    · have hr : F ∩ range (Canon.slabFace e p) = (fun u : sphere (0 : E2) 1 =>
          Canon.slabFace e p ⟨u, sphere_subset_closedBall u.2⟩) '' univ := by
        ext x
        constructor
        · rintro ⟨hx, z, rfl⟩
          have hz := (h.mem_iff p.1 (z, Canon.faceLevel p.2)).1 hx
          exact ⟨⟨(z : E2), mem_sphere_zero_iff_norm.2 hz⟩, trivial, rfl⟩
        · rintro ⟨u, -, rfl⟩
          exact ⟨(h.mem_iff p.1 (⟨u, sphere_subset_closedBall u.2⟩, Canon.faceLevel p.2)).2
            (mem_sphere_zero_iff_norm.1 u.2), mem_range_self _⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [hr, image_univ]
        have : PreconnectedSpace (sphere (0 : E2) 1) :=
          Subtype.preconnectedSpace (isConnected_sphere hrank2 0 zero_le_one).isPreconnected
        exact isPreconnected_range ((h.isEmbedding p.1).continuous.comp (by fun_prop))
      · rw [hr]
        obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : E2)) (r := 1)).2 zero_le_one
        exact ⟨_, ⟨u, hu⟩, trivial, rfl⟩
      · rintro x ⟨hx, z, rfl⟩
        exact (hYiff _).2 ⟨hFK p z, .inl hx⟩
  have hmid : ∀ i w, e i w ∈ (⋃ j, Canon.middleRim e j) → (w.2 : ℝ) = 0 := fun i w hw => by
    obtain ⟨j, w', hw', he⟩ := mem_iUnion.1 hw
    obtain ⟨-, rfl⟩ := Canon.slab_apply_eq h.isEmbedding h.disjoint he
    exact hw'.2
  have heq : F \ ⋃ i, Canon.middleRim e i = F ∩ Y ∪ ⋃ p : Fin m × Bool, halfRim (e p.1) p.2 := by
    ext x
    constructor
    · rintro ⟨hx, hn⟩
      by_cases hxK : x ∈ K
      · exact .inl ⟨hx, (hYiff x).2 ⟨hxK, .inl hx⟩⟩
      · obtain ⟨i, w, -, rfl⟩ := mem_iUnion.1 (not_not.1 fun hn => hxK ⟨h.subset hx, hn⟩)
        have hw0 : (w.2 : ℝ) ≠ 0 := fun h0 =>
          hn (mem_iUnion.2 ⟨i, w, ⟨(h.mem_iff i w).1 hx, h0⟩, rfl⟩)
        obtain ⟨b, hb⟩ : ∃ b, 0 < (Canon.faceLevel b : ℝ) * w.2 := by
          rcases hw0.lt_or_gt with h0 | h0
          exacts [⟨false, by simpa [Canon.faceLevel] using h0⟩,
            ⟨true, by simpa [Canon.faceLevel] using h0⟩]
        exact .inr (mem_iUnion.2 ⟨(i, b), w, ⟨(h.mem_iff i w).1 hx, hb⟩, rfl⟩)
    · rintro (⟨hx, hY'⟩ | hx)
      · refine ⟨hx, fun hm => ((hYiff x).1 hY').1.2 ?_⟩
        obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hm
        exact mem_iUnion.2 ⟨i, w, by simp [hw.2], rfl⟩
      · obtain ⟨⟨i, b⟩, w, ⟨hn, hb⟩, rfl⟩ := mem_iUnion.1 hx
        refine ⟨(h.mem_iff i w).2 hn, fun hm => ?_⟩
        rw [hmid i w hm, mul_zero] at hb
        exact lt_irrefl _ hb
  rw [heq]
  obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : E2)) (r := 1)).2 zero_le_one
  have hrim : ∀ p : Fin m × Bool,
      Canon.slabFace e p ⟨u, sphere_subset_closedBall hu⟩ ∈ F ∩ Y ∩ halfRim (e p.1) p.2 :=
      fun p => by
    have hF : Canon.slabFace e p ⟨u, sphere_subset_closedBall hu⟩ ∈ F :=
      (h.mem_iff p.1 (⟨u, sphere_subset_closedBall hu⟩, Canon.faceLevel p.2)).2
        (mem_sphere_zero_iff_norm.1 hu)
    have hn : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
    refine ⟨⟨hF, (hYiff _).2 ⟨hFK p _, .inl hF⟩⟩,
      (⟨u, sphere_subset_closedBall hu⟩, Canon.faceLevel p.2), ⟨hn, ?_⟩, rfl⟩
    show 0 < (Canon.faceLevel p.2 : ℝ) * (Canon.faceLevel p.2 : ℝ)
    rw [Canon.faceLevel_mul_self]
    exact one_pos
  refine ⟨?_, isPreconnected_union_iUnion hPre (fun p =>
    isPreconnected_halfRim (h.isEmbedding p.1).continuous hrank2 p.2) fun p => ⟨_, hrim p⟩⟩
  obtain ⟨y, hy⟩ := hYne
  rcases ((hYiff y).1 hy).2 with hF | ⟨p, -⟩
  · exact ⟨_, .inl ⟨hF, hy⟩⟩
  · exact ⟨_, .inl (hrim p).1⟩

namespace SplittingSetup

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {φ : ℝ × ℝ → M} {g : ℕ} {C U : Set M} {a : Fin g → Circle → M}
  {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M} (d : SplittingSetup φ C U a b l)

/-- The gauge of what the bands and the tube leave of the product. -/
def bodyGauge (v : E3) : ℝ :=
  max (max (max |v 0| |v 1| / (1 / 2 - d.σ / 4)) (2 * |v 2|))
    ((min |v 0| |v 1| - (1 / 4 - d.σ / 2) * v 2) / (3 / 8 - d.σ / 4))

theorem isGauge_bodyGauge : IsGauge d.bodyGauge where
  continuous := by unfold bodyGauge; fun_prop
  map_smul r hr v := by
    simp only [bodyGauge, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr,
      ← mul_max_of_nonneg _ _ hr, ← mul_min_of_nonneg _ _ hr, mul_div_assoc]
    rw [show r * min |v 0| |v 1| - (1 / 4 - d.σ / 2) * (r * v 2) =
      r * (min |v 0| |v 1| - (1 / 4 - d.σ / 2) * v 2) by ring, mul_div_assoc,
      show 2 * (r * |v 2|) = r * (2 * |v 2|) by ring, ← mul_max_of_nonneg _ _ hr,
      ← mul_max_of_nonneg _ _ hr]
  pos v hv := by
    have hA : 0 < 1 / 2 - d.σ / 4 := by linarith [d.σ_lt]
    by_contra h
    rw [not_lt, bodyGauge, max_le_iff, max_le_iff, div_le_iff₀ hA, zero_mul, max_le_iff] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, -⟩ := h
    refine hv (PiLp.ext fun i => ?_)
    fin_cases i
    · exact abs_nonpos_iff.1 h0
    · exact abs_nonpos_iff.1 h1
    · exact abs_nonpos_iff.1 (show |v 2| ≤ 0 by linarith)

/-- The point of the product with the coordinates `v` about the middle of its centre line. -/
def bodyPoint (v : E3) : M := d.prod ((v 0, v 1) + squareCentre, v 2 + 1 / 2)

theorem bodyGauge_le_one_iff (v : E3) :
    d.bodyGauge v ≤ 1 ↔ ‖((v 0, v 1) : ℝ × ℝ)‖ ≤ 1 / 2 - d.σ / 4 ∧
      v 2 + 1 / 2 ∈ Icc (0 : ℝ) 1 ∧ min |v 0| |v 1| ≤ d.halfWidth (v 2 + 1 / 2) := by
  have hA : 0 < 1 / 2 - d.σ / 4 := by linarith [d.σ_lt]
  rw [bodyGauge, max_le_iff, max_le_iff, div_le_one hA,
    div_le_one (by linarith [d.σ_lt] : 0 < 3 / 8 - d.σ / 4), Prod.norm_def, Real.norm_eq_abs,
    Real.norm_eq_abs, halfWidth, tubeRadius, mem_Icc,
    show 2 * |v 2| ≤ 1 ↔ |v 2| ≤ 1 / 2 by constructor <;> intro <;> linarith, abs_le]
  constructor
  · exact fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, ⟨by linarith, by linarith⟩, by linarith⟩
  · exact fun ⟨h1, ⟨h2, h3⟩, h4⟩ => ⟨⟨h1, by linarith, by linarith⟩, by linarith⟩

/-- The slabs of the compression body and the two bands. -/
def allSlabs (τ : closedBall (0 : E2) 1 ≃ₜ ↥(Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    Fin (g + 2) → Slab → M :=
  Fin.append (fun i w => d.slab i (⟨Complex.orthonormalBasisOneI.repr.symm w.1,
      mem_closedBall_zero_iff.2 ((LinearIsometryEquiv.norm_map _ _).trans_le
        (mem_closedBall_zero_iff.1 w.1.2))⟩, w.2))
    fun s w => d.bandMap s (τ w.1 : ℝ × ℝ).1 (τ w.1 : ℝ × ℝ).2 w.2

section Hausdorff

variable [T2Space M]

theorem isEmbedding_bandSlab (τ : closedBall (0 : E2) 1 ≃ₜ ↥(Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (s : Fin 2) :
    IsEmbedding fun w : Slab => d.bandMap s (τ w.1 : ℝ × ℝ).1 (τ w.1 : ℝ × ℝ).2 w.2 := by
  have : CompactSpace (closedBall (0 : E2) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hc : Continuous fun w : Slab =>
      d.bandMap s (τ w.1 : ℝ × ℝ).1 (τ w.1 : ℝ × ℝ).2 w.2 := by
    have hb : Continuous fun p : ℝ × ℝ => bandPoint s p.1 p.2 := by
      unfold bandPoint; split_ifs <;> fun_prop
    have hτ : Continuous fun w : Slab => (τ w.1 : ℝ × ℝ) :=
      continuous_subtype_val.comp (τ.continuous.comp continuous_fst)
    refine d.isCompressionBody.continuousOn.comp_continuous
      (f := fun w : Slab => (bandPoint s (d.σ / 4 * (w.2 : ℝ))
        (1 / 2 + (τ w.1 : ℝ × ℝ).1 * d.halfWidth (τ w.1 : ℝ × ℝ).2), (τ w.1 : ℝ × ℝ).2)) ?_
      fun w => ⟨mem_univ _, (τ w.1).2.2⟩
    exact (hb.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).prodMk
      (continuous_const.add (hτ.fst.mul (d.continuous_halfWidth.comp hτ.snd))))).prodMk hτ.snd
  refine (hc.isClosedEmbedding fun w w' e => ?_).isEmbedding
  obtain ⟨-, h1, h2, h3⟩ := d.bandMap_eq (abs_le.2 (τ w.1).2.1) (τ w.1).2.2 (abs_le.2 w.2.2)
    (abs_le.2 (τ w'.1).2.1) (τ w'.1).2.2 (abs_le.2 w'.2.2) e
  exact Prod.ext (τ.injective (Subtype.ext (Prod.ext h1 h2))) (Subtype.ext h3)

theorem slabsInBody {τ : closedBall (0 : E2) 1 ≃ₜ ↥(Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)}
    (hτ : ∀ z : closedBall (0 : E2) 1, ‖(z : E2)‖ = 1 ↔
      |(τ z : ℝ × ℝ).1| = 1 ∨ (τ z : ℝ × ℝ).2 = 0 ∨ (τ z : ℝ × ℝ).2 = 1) :
    Canon.SlabsInBody (d.allSlabs τ) d.lowerPiece
      (d.lowerPiece ∩ d.upperPiece ∪
        torusParametrisation φ '' Surface.markedComplement torusCircle) := by
  have := d.compactSpace
  have hB := d.isCompressionBody
  obtain ⟨hM, hbd⟩ := d.isManifold_lowerPiece
  set L := Complex.orthonormalBasisOneI.repr
  have hcast : ∀ w : Slab, ‖(L.symm (w.1 : E2) : ℂ)‖ ≤ 1 := fun w =>
    (L.symm.norm_map _).trans_le (mem_closedBall_zero_iff.1 w.1.2)
  have hel : ∀ i : Fin g, d.allSlabs τ (Fin.castAdd 2 i) = fun w : Slab =>
      d.slab i (⟨L.symm w.1, mem_closedBall_zero_iff.2 (hcast w)⟩, w.2) := fun i =>
    Fin.append_left _ _ i
  have her : ∀ s : Fin 2, d.allSlabs τ (Fin.natAdd g s) = fun w : Slab =>
      d.bandMap s (τ w.1 : ℝ × ℝ).1 (τ w.1 : ℝ × ℝ).2 w.2 := fun s => Fin.append_right _ _ s
  have hslabL : ∀ i (v : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1), d.slab i v ∈ d.lowerPiece :=
    fun i v => ⟨((hB.slab_isEmbedding i).2 (mem_range_self v)).1, by
      rintro ⟨⟨z, r⟩, ⟨hr, hz⟩, he⟩
      obtain ⟨-, h1⟩ := d.slab_eq_prod hr he.symm
      subst h1
      simp only [tubeRadius_one] at hz
      exact d.point_notMem_slab hr (by linarith [d.σ_le, d.σ_pos]) i ⟨v, he.symm⟩⟩
  have hslabF : ∀ i (v : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1),
      d.slab i v ∈ d.lowerPiece ∩ d.upperPiece ∪
        torusParametrisation φ '' Surface.markedComplement torusCircle ↔ ‖(v.1 : ℂ)‖ = 1 := by
    intro i v
    rw [← hB.slab_mem_iff i v, ← d.lowerPiece_inter_boundary]
    refine ⟨?_, fun h => .inl ⟨hslabL i v, .inl h⟩⟩
    rintro (⟨-, h | ⟨⟨z, r⟩, ⟨hr, hz⟩, he⟩⟩ | ⟨-, h⟩)
    · exact h
    · refine absurd ⟨v, he.symm⟩ (d.point_notMem_slab hr ?_ i)
      obtain ⟨-, h1⟩ := d.slab_eq_prod hr he.symm
      subst h1
      simp only [tubeRadius_one] at hz
      linarith [d.σ_le, d.σ_pos]
    · exact absurd (d.boundary_eq ▸ h) ((hB.slab_isEmbedding i).2 (mem_range_self v)).2
  refine ⟨hM, d.isClosed_lowerPiece.isCompact, hbd, fun k => ?_, fun k => ?_, fun k => ?_, ?_⟩
  · induction k using Fin.addCases with
    | left i =>
      rw [hel]
      let J : closedBall (0 : E2) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
        L.symm.toHomeomorph.subtype fun z => by simp
      exact (hB.slab_isEmbedding i).1.comp (J.isEmbedding.prodMap IsEmbedding.id)
    | right s =>
      rw [her]
      exact d.isEmbedding_bandSlab τ s
  · induction k using Fin.addCases with
    | left i =>
      rw [hel]
      exact range_subset_iff.2 fun w => hslabL i _
    | right s =>
      rw [her]
      exact range_subset_iff.2 fun w =>
        (d.bandMap_mem s (abs_le.2 (τ w.1).2.1) (τ w.1).2.2 (abs_le.2 w.2.2)).1
  · intro w
    induction k using Fin.addCases with
    | left i =>
      rw [hel, hslabF]
      show ‖L.symm (w.1 : E2)‖ = 1 ↔ _
      rw [L.symm.norm_map]
    | right s =>
      obtain ⟨h1, h2, h3⟩ :=
        d.bandMap_mem s (abs_le.2 (τ w.1).2.1) (τ w.1).2.2 (abs_le.2 w.2.2)
      rw [her, hτ, mem_union, ← d.lowerPiece_inter_boundary]
      simp only [mem_inter_iff, h1, true_and, h2, h3]
      tauto
  · intro i j hij
    show Disjoint (range (d.allSlabs τ i)) (range (d.allSlabs τ j))
    have hlb : ∀ (i : Fin g) (s : Fin 2),
        Disjoint (range (d.allSlabs τ (Fin.castAdd 2 i))) (range (d.allSlabs τ (Fin.natAdd g s))) :=
      fun i s => disjoint_left.2 <| by
        rw [hel, her]
        rintro _ ⟨w, rfl⟩ ⟨w', he⟩
        exact d.bandMap_notMem_slab s (abs_le.2 (τ w'.1).2.1) (τ w'.1).2.2 (abs_le.2 w'.2.2) i
          ⟨_, he.symm⟩
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [hel, hel]
        exact (hB.slab_disjoint fun h => hij (by rw [h])).mono
          (range_comp_subset_range _ (d.slab i)) (range_comp_subset_range _ (d.slab j))
      | right j => exact hlb i j
    | right i =>
      induction j using Fin.addCases with
      | left j => exact (hlb j i).symm
      | right j =>
        rw [her, her]
        refine disjoint_left.2 ?_
        rintro _ ⟨w, rfl⟩ ⟨w', he⟩
        exact hij (by rw [(d.bandMap_eq (abs_le.2 (τ w'.1).2.1) (τ w'.1).2.2 (abs_le.2 w'.2.2)
          (abs_le.2 (τ w.1).2.1) (τ w.1).2.2 (abs_le.2 w.2.2) he).1])

/-- The bands and the slabs leave a ball. -/
theorem nonempty_complement_homeomorph
    (τ : closedBall (0 : E2) 1 ≃ₜ ↥(Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    Nonempty (Canon.slabComplement (d.allSlabs τ) d.lowerPiece ≃ₜ closedBall (0 : E3) 1) := by
  obtain ⟨β⟩ := d.isGauge_bodyGauge.nonempty_homeomorph_closedBall
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  set B := {v : E3 | d.bodyGauge v ≤ 1}
  have : CompactSpace B := β.symm.compactSpace
  have hB := d.isCompressionBody
  have hsmall : ∀ v ∈ B, ‖((v 0, v 1) : ℝ × ℝ)‖ < 1 / 2 := fun v hv =>
    ((d.bodyGauge_le_one_iff v).1 hv).1.trans_lt (by linarith [d.σ_pos])
  have hmem : ∀ v ∈ B, d.bodyPoint v ∈ Canon.slabComplement (d.allSlabs τ) d.lowerPiece := by
    intro v hv
    obtain ⟨hA, hr, hmin⟩ := (d.bodyGauge_le_one_iff v).1 hv
    refine ⟨⟨d.prod_mem hr, ?_⟩, fun hm => ?_⟩
    · show d.bodyPoint v ∉ d.openTube
      rw [bodyPoint, d.prod_centre_mem_openTube_iff hr (hsmall v hv).le]
      exact not_lt.2 hmin
    obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    obtain ⟨w, hw, he⟩ := hk
    induction k using Fin.addCases with
    | left i =>
      rw [allSlabs, Fin.append_left] at he
      have := (d.slab_eq_prod hr he).1
      exact (show |(w.2 : ℝ)| < 1 from hw).ne this
    | right s =>
      rw [allSlabs, Fin.append_right] at he
      have hr' : (τ w.1 : ℝ × ℝ).2 ∈ Icc (0 : ℝ) 1 := (τ w.1).2.2
      obtain ⟨-, i, j, hij⟩ := (d.prod_eq_iff hr' hr).1 he
      have hu : |d.σ / 4 * (w.2 : ℝ)| < d.σ / 4 := by
        rw [abs_mul, abs_of_pos (by linarith [d.σ_pos] : 0 < d.σ / 4)]
        exact mul_lt_of_lt_one_right (by linarith [d.σ_pos]) hw
      have key : ∀ (n : ℤ) (x : ℝ), |x| ≤ 1 / 2 - d.σ / 4 →
          d.σ / 4 * (w.2 : ℝ) = x + 1 / 2 + n → False := fun n x hx e => by
        rw [abs_lt] at hu
        rw [abs_le] at hx
        have e1 : (-1 : ℝ) < n := by linarith
        have e2 : (n : ℝ) < 0 := by linarith
        have e1' : -1 < n := by exact_mod_cast e1
        have e2' : n < 0 := by exact_mod_cast e2
        omega
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hA
      fin_cases s
      · exact key i _ hA.1 (by simpa [bandPoint, squareCentre] using congrArg Prod.fst hij)
      · exact key j _ hA.2 (by simpa [bandPoint, squareCentre] using congrArg Prod.snd hij)
  let G : B → Canon.slabComplement (d.allSlabs τ) d.lowerPiece := fun v =>
    ⟨d.bodyPoint v, hmem v v.2⟩
  have hGc : Continuous G := by
    refine Continuous.subtype_mk (hB.continuousOn.comp_continuous
      (f := fun v : B => (((v : E3) 0, (v : E3) 1) + squareCentre, (v : E3) 2 + 1 / 2))
      (by fun_prop) fun v => ⟨mem_univ _, ((d.bodyGauge_le_one_iff v).1 v.2).2.1⟩) _
  have hGi : Injective G := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩ e
    replace e : d.bodyPoint v = d.bodyPoint w := congrArg Subtype.val e
    obtain ⟨-, hrv, -⟩ := (d.bodyGauge_le_one_iff v).1 hv
    obtain ⟨-, hrw, -⟩ := (d.bodyGauge_le_one_iff w).1 hw
    obtain ⟨hr, i, j, hij⟩ := (d.prod_eq_iff hrv hrw).1 e
    have h1 := hsmall v hv
    have h2 := hsmall w hw
    simp only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff] at h1 h2
    have key : ∀ (n : ℤ) (x y : ℝ), x + 1 / 2 = y + 1 / 2 + n → |x| < 1 / 2 → |y| < 1 / 2 → x = y :=
      fun n x y e hx hy => by
        rw [abs_lt] at hx hy
        have e1 : (-1 : ℝ) < n := by linarith
        have e2 : (n : ℝ) < 1 := by linarith
        have e1' : -1 < n := by exact_mod_cast e1
        have e2' : n < 1 := by exact_mod_cast e2
        obtain rfl : n = 0 := by omega
        simpa using e
    refine Subtype.ext (PiLp.ext fun k => ?_)
    fin_cases k
    · exact key i _ _ (by simpa [squareCentre] using congrArg Prod.fst hij) h1.1 h2.1
    · exact key j _ _ (by simpa [squareCentre] using congrArg Prod.snd hij) h1.2 h2.2
    · exact add_right_cancel hr
  have hGs : Surjective G := by
    rintro ⟨x, ⟨hxC, hxT⟩, hxs⟩
    have hslab : x ∉ ⋃ i, d.slab i '' {w | |(w.2 : ℝ)| < 1} := fun hm => by
      obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hm
      let L := Complex.orthonormalBasisOneI.repr
      refine hxs (mem_iUnion.2 ⟨Fin.castAdd 2 i, (⟨L w.1, mem_closedBall_zero_iff.2
        ((L.norm_map _).trans_le (mem_closedBall_zero_iff.1 w.1.2))⟩, w.2), hw, ?_⟩)
      simp [allSlabs, L]
    obtain ⟨⟨x', r⟩, ⟨-, hr⟩, rfl⟩ := hB.image_eq.ge
      (show x ∈ C \ ⋃ i, d.slab i '' {w | |(w.2 : ℝ)| < 1} from ⟨hxC, hslab⟩)
    obtain ⟨y, hy, e⟩ := d.exists_prod_centre (x := x') hr
    have hmin : min |y.1| |y.2| ≤ d.halfWidth r := not_lt.1 fun h => hxT (by
      rw [← e, d.prod_centre_mem_openTube_iff hr hy]
      exact h)
    have hm := d.halfWidth_mem hr
    have hσ := d.σ_pos
    have hband : ∀ (s : Fin 2) (p q : ℝ), 1 / 2 - d.σ / 4 < |p| → |p| ≤ 1 / 2 →
        |q| ≤ d.halfWidth r → y = bandPoint s p q → False := by
      intro s p q hp hp' hq hpq
      set u := foldCoord p
      have hu : |u| < d.σ / 4 := by
        rw [abs_foldCoord hp']
        linarith
      obtain ⟨n, hn⟩ := exists_add_foldCoord p
      have hh : |q / d.halfWidth r| ≤ 1 := by
        rw [abs_div, abs_of_pos (by linarith [hm.1] : 0 < d.halfWidth r)]
        exact (div_le_one (by linarith [hm.1])).2 hq
      have hw : |4 * u / d.σ| < 1 := by
        rw [abs_div, abs_of_pos hσ, div_lt_one hσ, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      refine hxs (mem_iUnion.2 ⟨Fin.natAdd g s, (τ.symm ⟨(q / d.halfWidth r, r), abs_le.1 hh, hr⟩,
        ⟨4 * u / d.σ, abs_le.1 hw.le⟩), hw, ?_⟩)
      simp only [allSlabs, Fin.append_right, τ.apply_symm_apply, bandMap]
      rw [← e, show d.σ / 4 * (4 * u / d.σ) = u by field_simp,
        div_mul_cancel₀ _ (by linarith [hm.1] : d.halfWidth r ≠ 0), d.prod_eq_iff hr hr]
      refine ⟨rfl, if s = 0 then -n else 0, if s = 0 then 0 else -n, ?_⟩
      fin_cases s <;> simp [bandPoint] at hpq <;> ext <;>
        simp [bandPoint, hpq, squareCentre] <;> linarith
    have hyA : ‖y‖ ≤ 1 / 2 - d.σ / 4 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hy ⊢
      constructor <;> refine not_lt.1 fun h => ?_
      · refine hband 0 y.1 y.2 h hy.1 ((min_le_iff.1 hmin).resolve_left fun h' => ?_)
          (by simp [bandPoint])
        linarith [hm.2]
      · refine hband 1 y.2 y.1 h hy.2 ((min_le_iff.1 hmin).resolve_right fun h' => ?_)
          (by simp [bandPoint])
        linarith [hm.2]
    refine ⟨⟨!₂[y.1, y.2, r - 1 / 2], (d.bodyGauge_le_one_iff _).2 ⟨by simpa using hyA,
      by simpa using hr, by simpa using hmin⟩⟩, Subtype.ext ?_⟩
    show d.bodyPoint _ = d.prod (x', r)
    rw [← e]
    simp [bodyPoint]
  exact ⟨(Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective G ⟨hGi, hGs⟩) hGc).symm.trans β⟩

omit [T2Space M] in
/-- The middle rim of a band. -/
theorem middleRim_band {τ : closedBall (0 : E2) 1 ≃ₜ ↥(Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)}
    (hτ : ∀ z : closedBall (0 : E2) 1, ‖(z : E2)‖ = 1 ↔
      |(τ z : ℝ × ℝ).1| = 1 ∨ (τ z : ℝ × ℝ).2 = 0 ∨ (τ z : ℝ × ℝ).2 = 1) (s : Fin 2) :
    Canon.middleRim (d.allSlabs τ) (Fin.natAdd g s) =
      (fun q : ℝ × ℝ => d.bandMap s q.1 q.2 0) ''
        {q | |q.1| ≤ 1 ∧ q.2 ∈ Icc (0 : ℝ) 1 ∧ (|q.1| = 1 ∨ q.2 = 0 ∨ q.2 = 1)} := by
  ext x
  constructor
  · rintro ⟨w, ⟨hn, hw⟩, rfl⟩
    refine ⟨(τ w.1 : ℝ × ℝ), ⟨abs_le.2 (τ w.1).2.1, (τ w.1).2.2, (hτ _).1 hn⟩, ?_⟩
    simp [allSlabs, hw]
  · rintro ⟨q, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨(τ.symm ⟨q, abs_le.1 h1, h2⟩, ⟨0, by norm_num⟩), ⟨?_, rfl⟩, ?_⟩
    · rw [hτ, τ.apply_symm_apply]
      exact h3
    · simp [allSlabs]

/-- **The compression body without the tube is a handlebody**, with discs at the α-circles and
over the axes. -/
theorem exists_lowerBody :
    (∃ f : d.lowerPiece ≃ₜ Manifold3.handlebody (g + 2), ∀ y : d.lowerPiece,
      (y : M) ∈ d.upperPiece ∪ torusParametrisation φ '' Surface.markedComplement torusCircle ↔
        (f y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody (g + 2))) ∧
    (∀ i, ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ d.lowerPiece ∧
      (∀ z, F z ∈ d.upperPiece ∪ torusParametrisation φ '' Surface.markedComplement torusCircle ↔
        ‖(z : ℂ)‖ = 1) ∧
      F '' {z | ‖(z : ℂ)‖ = 1} = range (a i)) ∧
    ∀ s, ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ d.lowerPiece ∧
      (∀ z, F z ∈ d.upperPiece ∪ torusParametrisation φ '' Surface.markedComplement torusCircle ↔
        ‖(z : ℂ)‖ = 1) ∧
      F '' {z | ‖(z : ℂ)‖ = 1} = (fun q : ℝ × ℝ => d.bandMap s q.1 q.2 0) ''
        {q | |q.1| ≤ 1 ∧ q.2 ∈ Icc (0 : ℝ) 1 ∧ (|q.1| = 1 ∨ q.2 = 0 ∨ q.2 = 1)} := by
  obtain ⟨τ, hτ⟩ := Canon.HandlebodyModel.exists_squareMap
  have h := d.slabsInBody hτ
  obtain ⟨ρ⟩ := d.nonempty_complement_homeomorph τ
  have : PreconnectedSpace (closedBall (0 : E3) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  have hK : IsPreconnected (Canon.slabComplement (d.allSlabs τ) d.lowerPiece) :=
    isPreconnected_iff_preconnectedSpace.2
      ⟨by simpa using isPreconnected_univ.image _ ρ.symm.continuous.continuousOn⟩
  obtain ⟨-, Φ, hΦ⟩ := h.exists_homeomorph_handlebody_of_isOfType (fun z hz =>
      ⟨(Homeomorph.setCongr ((connectedComponentIn_subset _ _).antisymm
        (hK.subset_connectedComponentIn hz Subset.rfl))).trans ρ⟩)
    (isConnected_sdiff_middleRim h ρ) d.isOfType_lowerFace
  have hiff : ∀ x ∈ d.lowerPiece, (x ∈ d.upperPiece ∪
      torusParametrisation φ '' Surface.markedComplement torusCircle ↔
      x ∈ d.lowerPiece ∩ d.upperPiece ∪
        torusParametrisation φ '' Surface.markedComplement torusCircle) := fun x hx =>
    ⟨fun h => h.imp (fun h => ⟨hx, h⟩) id, fun h => h.imp (fun h => h.2) id⟩
  have hdisc : ∀ k, ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ d.lowerPiece ∧
      (∀ z, F z ∈ d.upperPiece ∪ torusParametrisation φ '' Surface.markedComplement torusCircle ↔
        ‖(z : ℂ)‖ = 1) ∧
      F '' {z | ‖(z : ℂ)‖ = 1} = Canon.middleRim (d.allSlabs τ) k := fun k => by
    obtain ⟨D, h1, h2, -, h4, h5⟩ :=
      exists_middleDisc (h.isEmbedding k) (h.range_subset k) (h.mem_iff k)
    exact ⟨D, h1, h2, fun z => (hiff _ (h2 (mem_range_self z))).trans (h4 z), h5⟩
  refine ⟨⟨Φ, fun y => (hiff y y.2).trans (hΦ y)⟩, fun i => ?_, fun s => ?_⟩
  · obtain ⟨D, h1, h2, h3, h4⟩ := hdisc (Fin.castAdd 2 i)
    refine ⟨D, h1, h2, h3, h4.trans ?_⟩
    let L := Complex.orthonormalBasisOneI.repr
    rw [← d.isCompressionBody.slab_rim i, Canon.middleRim]
    ext x
    constructor
    · rintro ⟨w, ⟨hn, hw⟩, rfl⟩
      exact ⟨(⟨L.symm w.1, mem_closedBall_zero_iff.2 ((L.symm.norm_map _).trans hn).le⟩, w.2),
        ⟨(L.symm.norm_map _).trans hn, hw⟩, by simp [allSlabs, L]⟩
    · rintro ⟨w, ⟨hn, hw⟩, rfl⟩
      refine ⟨(⟨L w.1, mem_closedBall_zero_iff.2 ((L.norm_map _).trans hn).le⟩, w.2),
        ⟨(L.norm_map _).trans hn, hw⟩, ?_⟩
      simp [allSlabs, L]
  · obtain ⟨D, h1, h2, h3, h4⟩ := hdisc (Fin.natAdd g s)
    exact ⟨D, h1, h2, h3, h4.trans (d.middleRim_band hτ s)⟩

end Hausdorff

end SplittingSetup

end FloerTheory.BorderedUniqueness

end FurtherProofs.ImmersedCurves
