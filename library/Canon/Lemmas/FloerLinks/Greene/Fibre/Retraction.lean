/-
A retraction of a neighbourhood of the standard surface, and normals of its curves.
-/
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.QuantumRep.ThickenedStandard
import Canon.Lemmas.QuantumRep.InfiniteImage.ThickeningRange
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A retraction onto the standard surface

The gradient push is a tubular neighbourhood of the standard surface; its foot is a smooth
retraction, the identity on tangent vectors.

## Main results

* `FloerLinks.Greene.Fibre.exists_retraction`: the retraction.
* `FloerLinks.Greene.Fibre.sq_norm_smul_eq`: coordinates with respect to a normal, a tangent and
  their vector product.
-/

open Set Function Filter Module
open scoped Manifold ContDiff Gradient RealInnerProductSpace

noncomputable section

namespace FloerLinks.Greene.Fibre

/-- A smooth retraction of a neighbourhood onto the standard surface; at the surface its
differential fixes the tangent vectors. -/
theorem exists_retraction (g : ℕ) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin 3)))
        (R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsOpen V ∧ Surface.standard g ⊆ V ∧ ContDiffOn ℝ ∞ R V ∧
        MapsTo R V (Surface.standard g) ∧ (∀ x ∈ Surface.standard g, R x = x) ∧
        ∀ x ∈ Surface.standard g, ∀ w,
          fderiv ℝ (Surface.StandardModel.defect g) x w = 0 → fderiv ℝ R x w = w := by
  obtain ⟨δ, -, hinj, hbij⟩ := QuantumRep.exists_pos_standardThickening g
  have : Nonempty (Surface.standard g) :=
    (Surface.StandardModel.isPathConnected_carrier g).nonempty.to_subtype
  set Φ := QuantumRep.standardThickening g δ with hΦ
  have hc := QuantumRep.contMDiff_standardThickening g δ
  have hloc : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Φ := fun q =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall hc) (hbij q)
  have he := hloc.isLocalHomeomorph.isOpenEmbedding_of_injective hinj
  have hfix : ∀ x (hx : x ∈ Surface.standard g), invFun Φ x = ((⟨x, hx⟩ : Surface.standard g), 0) :=
    fun x hx => by
      conv_lhs => rw [show x = Φ ((⟨x, hx⟩ : Surface.standard g), 0) from
        (QuantumRep.standardThickening_apply_zero g δ ⟨x, hx⟩).symm]
      exact leftInverse_invFun hinj _
  set R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y => ((invFun Φ y).1 : EuclideanSpace ℝ (Fin 3)) with hR
  have hsub : Surface.standard g ⊆ range Φ := fun x hx =>
    ⟨((⟨x, hx⟩ : Surface.standard g), 0), QuantumRep.standardThickening_apply_zero g δ ⟨x, hx⟩⟩
  have hRs : ContDiffOn ℝ ∞ R (range Φ) := contMDiffOn_iff_contDiffOn.1
    (((Surface.contMDiff_standard_val g).comp contMDiff_fst).comp_contMDiffOn
      (Manifold.contMDiffOn_invFun_of_isOpenEmbedding he hc hbij))
  refine ⟨range Φ, R, he.isOpen_range, hsub, hRs, fun y _ => (invFun Φ y).1.2,
    fun x hx => congrArg (fun q : Surface.standard g × ℝ => (q.1 : EuclideanSpace ℝ (Fin 3)))
      (hfix x hx), fun x hx w hw => ?_⟩
  set z : Surface.standard g := ⟨x, hx⟩
  set dι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Subtype.val : Surface.standard g → EuclideanSpace ℝ (Fin 3)) z with hdι
  set L : Module.Dual ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (fderiv ℝ (Surface.StandardModel.defect g) x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) with hL
  have hrange : LinearMap.range (dι : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      LinearMap.ker L := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact Surface.fderiv_defect_mfderiv_standard_val g z v
    · have hne : L ≠ 0 := fun h => Surface.StandardModel.fderiv_defect_ne_zero hx
        (ContinuousLinearMap.coe_injective h)
      have h := Module.Dual.finrank_ker_add_one_of_ne_zero hne
      rw [finrank_euclideanSpace_fin] at h
      rw [LinearMap.finrank_range_of_inj
        (show Injective dι from Surface.injective_mfderiv_standard_val g z),
        finrank_euclideanSpace_fin]
      omega
  obtain ⟨v, rfl⟩ : ∃ v, dι v = w :=
    (hrange.ge (show w ∈ LinearMap.ker L from hw) : w ∈ LinearMap.range
      (dι : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))
  have hd : DifferentiableAt ℝ R x :=
    (hRs.contDiffAt (he.isOpen_range.mem_nhds (hsub hx))).differentiableAt (by simp)
  have hcomp : R ∘ (Subtype.val : Surface.standard g → EuclideanSpace ℝ (Fin 3)) = Subtype.val :=
    funext fun y => congrArg (fun q : Surface.standard g × ℝ => (q.1 : EuclideanSpace ℝ (Fin 3)))
      (hfix y y.2)
  have h := mfderiv_comp (I := 𝓡 2) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) z hd.mdifferentiableAt
    ((Surface.contMDiff_standard_val g).mdifferentiableAt (by simp))
  rw [hcomp, mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h v).symm

/-- The vector product. -/
def normalIn (N a : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[N 1 * a 2 - N 2 * a 1, N 2 * a 0 - N 0 * a 2, N 0 * a 1 - N 1 * a 0]

/-- The vector product of two smooth maps is smooth. -/
theorem contDiff_normalIn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N a : X → EuclideanSpace ℝ (Fin 3)} (hN : ContDiff ℝ ∞ N) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ fun x => normalIn (N x) (a x) := by
  have hc : ∀ {f : X → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ f →
      ∀ i, ContDiff ℝ ∞ fun x => f x i :=
    fun hf i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hf
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;>
    exact ((hc hN _).mul (hc ha _)).sub ((hc hN _).mul (hc ha _))

/-- The vector product is orthogonal to both factors. -/
theorem inner_normalIn (N a : EuclideanSpace ℝ (Fin 3)) :
    ⟪N, normalIn N a⟫ = 0 ∧ ⟪a, normalIn N a⟫ = 0 := by
  simp only [normalIn, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  constructor <;> simp <;> ring

/-- Lagrange's identity for the vector product. -/
theorem inner_self_normalIn (N a : EuclideanSpace ℝ (Fin 3)) :
    ⟪normalIn N a, normalIn N a⟫ = ⟪N, N⟫ * ⟪a, a⟫ - ⟪N, a⟫ ^ 2 := by
  simp only [normalIn, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  simp
  ring

/-- The vector product of two non-zero orthogonal vectors is non-zero. -/
theorem normalIn_ne_zero {N a : EuclideanSpace ℝ (Fin 3)} (hN : N ≠ 0) (ha : a ≠ 0)
    (h : ⟪N, a⟫ = 0) : normalIn N a ≠ 0 := fun h0 => by
  have := inner_self_normalIn N a
  rw [h0, inner_zero_left, h] at this
  simp at this
  rcases this with h' | h'
  · exact hN h'
  · exact ha h'

/-- Coordinates with respect to `N`, `a` and their vector product. -/
theorem sq_norm_smul_eq (N a w : EuclideanSpace ℝ (Fin 3)) :
    ⟪normalIn N a, normalIn N a⟫ • w = ⟪w, normalIn N a⟫ • normalIn N a +
      (⟪w, N⟫ * ⟪a, a⟫ - ⟪w, a⟫ * ⟪N, a⟫) • N + (⟪w, a⟫ * ⟪N, N⟫ - ⟪w, N⟫ * ⟪N, a⟫) • a := by
  simp only [normalIn, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ext i
  fin_cases i <;> simp <;> ring

end FloerLinks.Greene.Fibre

end
