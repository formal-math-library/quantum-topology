import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.Brieskorn.Frame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.Brieskorn.SeifertSection

/-!
# Points of a Brieskorn manifold given by vectors on the surface

A nonzero vector on the surface `∑ zᵢ^pᵢ = 0` has one real scaling on the link, so one point of a
manifold embedded with the link as image.

## Main results

* `FurtherProofs.DInvariant.Manifold3.brieskornLift`,
  `FurtherProofs.DInvariant.Manifold3.map_brieskornLift`,
  `FurtherProofs.DInvariant.Manifold3.brieskornLift_eq_iff`
* `FurtherProofs.DInvariant.Manifold3.contMDiffAt_brieskornLift`,
  `FurtherProofs.DInvariant.Manifold3.preservesAt_brieskornLift` -/

open scoped Manifold ContDiff Topology

open Module Complex Set Filter Function

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3

open _root_.Manifold3

/-- The nonzero vectors on the surface of the exponents `p`. -/
def surfaceCone (p : Fin 3 → ℕ) : Set (EuclideanSpace ℂ (Fin 3)) :=
  {z | z ≠ 0 ∧ ∑ i, z i ^ p i = 0}

variable {p : Fin 3 → ℕ} {M : Type*} [Nonempty M] {F : M → EuclideanSpace ℂ (Fin 3)}

/-- The point of the manifold under the scaling of `z` to the unit sphere. -/
def brieskornLift (p : Fin 3 → ℕ) (F : M → EuclideanSpace ℂ (Fin 3))
    (z : EuclideanSpace ℂ (Fin 3)) : M :=
  invFun F (weightNormalize (brieskornWeight p) z)

variable (hp : ∀ i, 0 < p i) (hrange : range F = brieskornLink p)

omit [Nonempty M] in
/-- A scaling of a nonzero vector on the surface is another. -/
theorem weightScale_mem_surfaceCone (L : ℂ) {z : EuclideanSpace ℂ (Fin 3)}
    (hz : z ∈ surfaceCone p) :
    weightScale (brieskornWeight p) L z ∈ surfaceCone p :=
  ⟨(weightScale_injective L).ne_iff' (map_zero _) |>.2 hz.1, by
    rw [sum_pow_weightScale, hz.2, mul_zero]⟩

include hp hrange in
/-- The image of the point is the scaled vector. -/
theorem map_brieskornLift {z : EuclideanSpace ℂ (Fin 3)} (hz : z ∈ surfaceCone p) :
    F (brieskornLift p F z) = weightNormalize (brieskornWeight p) z := by
  refine invFun_eq ?_
  have h : weightNormalize (brieskornWeight p) z ∈ brieskornLink p :=
    ⟨norm_weightNormalize (brieskornWeight_pos hp) hz.1,
      (weightScale_mem_surfaceCone _ hz).2⟩
  rwa [← hrange] at h

include hp hrange in
/-- Two vectors give one point exactly if they differ by a real scaling. -/
theorem brieskornLift_eq_iff {z z' : EuclideanSpace ℂ (Fin 3)} (hz : z ∈ surfaceCone p)
    (hz' : z' ∈ surfaceCone p) :
    brieskornLift p F z = brieskornLift p F z' ↔
      ∃ r : ℝ, z' = weightScale (brieskornWeight p) (r : ℂ) z := by
  refine ⟨fun h => exists_eq_weightScale ?_, ?_⟩
  · rw [← map_brieskornLift hp hrange hz, ← map_brieskornLift hp hrange hz', h]
  · rintro ⟨r, rfl⟩
    rw [brieskornLift, brieskornLift,
      weightNormalize_weightScale (brieskornWeight_pos hp) r hz.1]

include hp hrange in
/-- Every point of the manifold is the point of its image. -/
theorem brieskornLift_map (hinj : Injective F) (x : M) : brieskornLift p F (F x) = x := by
  have h : F x ∈ brieskornLink p := hrange ▸ mem_range_self x
  rw [brieskornLift, weightNormalize_of_norm_eq_one (brieskornWeight_pos hp) h.1,
    leftInverse_invFun hinj]

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  (hF : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞ F)
  {Z : ℝ × ℂ → EuclideanSpace ℂ (Fin 3)} {O : Set (ℝ × ℂ)}

include hp hrange hF in
/-- The points of a smooth family of vectors form a smooth map. -/
theorem contMDiffAt_brieskornLift (hO : IsOpen O) (hZ : ∀ y ∈ O, ContDiffAt ℝ ∞ Z y)
    (hmem : ∀ y ∈ O, Z y ∈ surfaceCone p) {x : ℝ × ℂ} (hx : x ∈ O) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun y => brieskornLift p F (Z y)) x :=
  contMDiffAt_of_brieskornEmbedding hF hO
    (fun y hy => (contDiffAt_weightNormalize (brieskornWeight_pos hp) (hmem y hy).1).comp y
      (hZ y hy))
    (fun y hy => map_brieskornLift hp hrange (hmem y hy)) hx

include hp hrange hF in
/-- A family whose differential is `(θ, μ) ↦ θ i W z + μ U` in the frame of the surface, up to
real multiples of `W z`, with `(θ, μ)` of positive determinant, gives a positive map. -/
theorem preservesAt_brieskornLift (hor : IsLinkOrientationAlong p F o) (hO : IsOpen O)
    (hZ : ∀ y ∈ O, ContDiffAt ℝ ∞ Z y) (hmem : ∀ y ∈ O, Z y ∈ surfaceCone p) {x : ℝ × ℂ}
    (hx : x ∈ O) {U : EuclideanSpace ℂ (Fin 3)}
    (hind : LinearIndependent ℂ ![weightMul (brieskornWeight p) (Z x), U])
    {T : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ} (hT : 0 < LinearMap.det T)
    (hD : ∀ v, fderiv ℝ Z x v =
      (T v).1 • (I • weightMul (brieskornWeight p) (Z x)) + (T v).2 • U) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt o
      (fun y => brieskornLift p F (Z y)) x := by
  have hW := brieskornWeight_pos hp
  obtain ⟨r, D, hD', hDv⟩ := exists_hasFDerivAt_weightNormalize_comp hW
    ((hZ x hx).differentiableAt (by simp)).hasFDerivAt (hmem x hx).1
  refine preservesAt_of_kahlerSquare_pos hF hor
    (contMDiffAt_brieskornLift hp hrange hF hO hZ hmem hx) (G := weightNormalize _ ∘ Z) ?_ hD' ?_
  · filter_upwards [hO.mem_nhds hx] with y hy using map_brieskornLift hp hrange (hmem y hy)
  · set L := weightScale (brieskornWeight p) (weightLog (brieskornWeight p) (Z x) : ℂ)
    have hout : brieskornOutward p (F (brieskornLift p F (Z x))) =
        ((∏ j, p j : ℕ) : ℝ)⁻¹ • L (weightMul (brieskornWeight p) (Z x)) := by
      rw [map_brieskornLift hp hrange (hmem x hx), brieskornOutward_eq_weightMul hp]
      congr 1
      ext i
      simp [L, weightNormalize]
      ring
    rw [hout]
    refine kahlerSquare_frame_pos (U := L U) (r := r)
      (inv_pos.2 (Nat.cast_pos.2 (Finset.prod_pos fun i _ => hp i))) ?_ (fun v => ?_) hT
    · have h := hind.map' L.toLinearMap (LinearMap.ker_eq_bot.2 (weightScale_injective _))
      rwa [show L.toLinearMap ∘ ![weightMul (brieskornWeight p) (Z x), U] =
        ![L (weightMul (brieskornWeight p) (Z x)), L U] by funext i; fin_cases i <;> rfl] at h
    · rw [hDv, hD]
      simp only [map_add, map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)
          (E := (EuclideanSpace ℂ (Fin 3))), L]
      abel

/-- The differential of a family in coordinates. -/
theorem fderiv_apply_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : E → EuclideanSpace ℂ (Fin 3)}
    {x : E} (hZ : DifferentiableAt ℝ Z x) {i : Fin 3} {T : E →L[ℝ] ℂ}
    (hT : HasFDerivAt (fun y => Z y i) T x) (v : E) : fderiv ℝ Z x v i = T v := by
  have h : HasFDerivAt (fun y => Z y i)
      ((PiLp.proj 2 (fun _ : Fin 3 => ℂ) i : (EuclideanSpace ℂ (Fin 3)) →L[ℂ] ℂ).restrictScalars ℝ
          ∘L fderiv ℝ Z x) x :=
    (((PiLp.proj 2 (fun _ : Fin 3 => ℂ) i : (EuclideanSpace ℂ (Fin 3)) →L[ℂ] ℂ).restrictScalars
    ℝ).hasFDerivAt).comp x
      hZ.hasFDerivAt
  rw [← h.unique hT]
  rfl

end FurtherProofs.DInvariant.Manifold3
