/-
Distances of metrics near a vertex, on an equivalent orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Metrics
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Transfer
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Distortion

/-!
# Distances of metrics which are carried back

The double cover of an orbifold may be a cylinder and the projective plane, joined along a circle of
latitude near a vertex of the plane.  The metrics for these circles are carried back to an
equivalent orbifold.  There they have bounded distances from the given metric, on compact sets which
do not meet the line opposite to the vertex.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.exists_distortion_comap_le`
-/

open scoped Manifold Quaternion Topology Matrix
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (condition condition_mul_le condition_mul_of_mem condition_nonneg)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*}
  [TopologicalSpace L] [OrbifoldSpace I' L] [T2Space L] {T : MetricFrame I M 4}
  {T' : MetricFrame I' L 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph L M} {U : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set L}

/-- The condition number of a metric which is carried back. -/
private theorem QuaternionBundle.IsEquivalence.condition_comap_le (h : F'.IsEquivalence F j U K)
    (G : T.Stretch) (x : L) : condition ((h.comap G).toFun x) ≤
      condition (G.toFun (j x)) * condition ((h.comap 1).toFun x) := by
  have hturn (G : T.Stretch) : h.turn (h.comap G) G x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
    (h.isBundleMap.stretch (h.comap G) G fun x _ => (h.turn_mul _ G x).symm)
      |>.mem_specialOrthogonalGroup (h.isIsometry_comap G) (h.mem_source x)
  have h1 := h.turn_mul (h.comap G) G x
  have h2 : h.turn (h.comap 1) 1 x * 1 = (h.comap 1).toFun x * h.matrix x := h.turn_mul _ 1 x
  have hG := hturn G
  have hT := hturn 1
  set R := h.turn (h.comap G) G x
  set S := h.turn (h.comap 1) 1 x
  have h3 : h.matrix x * (Sᵀ * (h.comap 1).toFun x) = 1 := mul_eq_one_comm.1 (by
    rw [Matrix.mul_assoc, ← h2, mul_one, InstantonKnot.transpose_mul_of_mem hT])
  have h4 : (h.comap G).toFun x = R * (G.toFun (j x) * (Sᵀ * (h.comap 1).toFun x)) := by
    rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h3, mul_one]
  rw [h4, condition_mul_of_mem hG]
  exact (condition_mul_le _ _).trans_eq
    (congrArg _ (condition_mul_of_mem (InstantonKnot.transpose_mem hT) _))

variable [MeasurableSpace E] [BorelSpace E] [T2Space M] {s : Finset (Move I M)} {m : Move I M}
  {N : SliceDatum (𝓡 3)} [CompactSpace (Cover (𝓡 3) N.Slice)]
  {W₁ : F.onCover.Cobordism (fun _ : Fin 1 => N.onCover) fun _ : Fin 1 => N.onCover}

/-- **The metrics for the circles of latitude near a vertex**, carried to an equivalent orbifold,
have bounded distances from the given one on a compact set off the opposite line. -/
theorem QuaternionBundle.IsEquivalence.exists_distortion_comap_le (h : F'.IsEquivalence F j U K)
    (hs : OrbifoldSpace.IsInvolution s m) (D : InstantonKnot.LatitudeSum W₁) {i : Fin 3}
    (hi : i ≠ 2) {C : Set L} (hC : IsCompact C)
    (hCi : Disjoint (proj ⁻¹' (j '' C)) (D.line i)) :
    ∃ b, ∀ᶠ σ in Filter.comap Real.sigmoid (𝓝 ((i : ℕ) : ℝ)), ∀ G₀ : T.Stretch,
      (∀ x, (G₀.toFun x).PosDef) → (∀ y, G₀.toFun (proj y) = (D.metric σ).toFun y) →
        ∀ x ∈ C, ∀ a ∈ Icc (0 : ℝ) 1, ∀ G' : T'.Stretch,
          G'.toFun x = (1 - a) • 1 + a • (h.comap G₀).toFun x → G'.distortion x ≤ b := by
  obtain ⟨b, hb⟩ := D.exists_condition_metric_le hi
    (hs.isCompact_preimage (hC.image h.continuous)) hCi
  obtain ⟨A, hA, -, hCA⟩ := exists_isCompact_cover (I := I') hC isOpen_univ (subset_univ _)
  obtain ⟨b', hb'⟩ := (h.comap 1).cover.exists_condition_le hA
  refine ⟨16 * max (24 * condition (1 : Matrix (Fin 4) (Fin 4) ℝ) ^ 2) (24 * (b * b') ^ 2) ^ 3, ?_⟩
  filter_upwards [hb] with σ hσ G₀ hG₀ hD x hx a ha G' hG'
  obtain ⟨y, hy, rfl⟩ := hCA hx
  refine InstantonKnot.MetricFrame.Stretch.distortion_le_of_eq_add (G := G'.cover) (x := y)
    (G₁ := 1) (G₂ := (h.comap G₀).cover) ha .one (h.posDef_comap G₀ _)
    ((InstantonKnot.MetricFrame.Stretch.distortion_le_condition _ _).trans (le_max_left _ _))
    ((InstantonKnot.MetricFrame.Stretch.distortion_le_condition _ _).trans
      (le_trans ?_ (le_max_right _ _))) hG'
  have h1 := hσ (lift (j (proj y))) (by rw [mem_preimage, proj_lift]; exact mem_image_of_mem j hx)
  rw [← hD, proj_lift] at h1
  have h2 := condition_nonneg ((h.comap G₀).toFun (proj y))
  gcongr
  exact (h.condition_comap_le G₀ _).trans (mul_le_mul h1 (hb' y (interior_subset hy))
    (condition_nonneg _) ((condition_nonneg _).trans h1))

end FurtherProofs.Orbifold
