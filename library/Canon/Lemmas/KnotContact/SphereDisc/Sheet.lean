/-
The sheets of the image of the unit conormal lift in the cotangent bundle of the sphere.
-/
import Canon.Lemmas.Checks.KnotContact.MorseIndex
import Canon.Lemmas.KnotContact.SphereDisc.Tangent
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotCone

/-!
# Sheets of the projected lift

Near a point of the unit conormal lift of a knot a point of the lift is a smooth function of its
oriented line: it is the point of the knot next to a point of the line.  So it is for a union of
such lifts that are apart.
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

open Compactness

variable {K : SpaceKnot}

private theorem exists_implicit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {u : E × ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : HasDerivAt (fun s => f (u.1, s)) c u.2) : ∃ ψ : E → ℝ,
      (∀ᶠ q in 𝓝 u.1, ContDiffAt ℝ ∞ ψ q) ∧ ∀ᶠ v in 𝓝 u, f v = f u → ψ v.1 = v.2 := by
  have h1 := (hf.differentiable (by simp) u).hasFDerivAt
  have h2 : HasFDerivAt (fun s => f (u.1, s)) (fderiv ℝ f u ∘L .inr ℝ E ℝ) u.2 :=
    HasFDerivAt.comp (f := fun s => (u.1, s)) u.2 h1 (hasFDerivAt_prodMk_right u.1 u.2)
  have h3 (a : ℝ) : fderiv ℝ f u (0, a) = a * c := by
    simpa using (DFunLike.congr_fun (h.hasFDerivAt.unique h2) a).symm
  obtain ⟨Γ, h0, -, hΓ, -, hΓ'⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn isOpen_univ
    (mem_univ u) (contDiff_fst.prodMk hf).contDiffOn
    (A := (ContinuousLinearEquiv.refl ℝ E).skewProd (ContinuousLinearEquiv.unitsEquivAut ℝ
      (Units.mk0 c hc)) (fderiv ℝ f u ∘L .inl ℝ E ℝ)) (by
    refine (hasFDerivAt_fst.prodMk h1).congr_fderiv ?_
    ext v <;> simp [h3])
  refine ⟨fun q => (Γ.symm (q, f u)).2, ?_, ?_⟩
  · have h4 : (u.1, f u) ∈ Γ.target := hΓ u ▸ Γ.map_source h0
    filter_upwards [((continuous_id.prodMk continuous_const).continuousAt (x := u.1)).eventually
      (Γ.open_target.mem_nhds h4)] with q hq
    exact ((hΓ'.contDiffAt (Γ.open_target.mem_nhds hq)).comp q
      (contDiffAt_id.prodMk contDiffAt_const)).snd
  · filter_upwards [Γ.open_source.mem_nhds h0] with v hv h5
    rw [← h5, ← hΓ v, Γ.left_inv hv]

theorem sub_orientedLine (y : Phase) (a : ℝ) :
    y.1 - ((orientedLine y).1 + a • (orientedLine y).2) = (level y - a) • direction y := by
  show y.1 - (y.1 - level y • direction y + a • direction y) = _
  module

/-- **The level on a sheet** of the projected lift is a smooth function of the line. -/
theorem exists_sheetLevel {y₀ : Phase} (hy₀ : y₀ ∈ unitConormal K) : ∃ B : Phase → ℝ,
    (∀ᶠ l in 𝓝 (orientedLine y₀), ContDiffAt ℝ ∞ B l) ∧
      ∀ᶠ y in 𝓝[unitConormal K] y₀, B (orientedLine y) = level y := by
  obtain ⟨s₀, hs₀, hn₀, hd₀⟩ := id hy₀
  have h0 : y₀.2 ≠ 0 := norm_ne_zero_iff.1 (hn₀ ▸ one_ne_zero)
  have hK : ContDiff ℝ ∞ (K 0) := K.contDiff 0
  have hK' : ContDiff ℝ ∞ (deriv (K 0)) := (contDiff_infty_iff_deriv.1 hK).2
  let f : Phase × ℝ → ℝ := fun q =>
    ⟪K 0 q.2 - (q.1.1 + level y₀ • q.1.2), deriv (K 0) q.2⟫
  have hf : ContDiff ℝ ∞ f := by
    have h1 : ContDiff ℝ ∞ fun q : Phase × ℝ => q.1.1 := contDiff_fst.fst
    have h2 : ContDiff ℝ ∞ fun q : Phase × ℝ => q.1.2 := contDiff_fst.snd
    exact ((hK.comp contDiff_snd).sub (h1.add (h2.const_smul _))).inner ℝ (hK'.comp contDiff_snd)
  have hd : HasDerivAt (fun s => f (orientedLine y₀, s)) ⟪deriv (K 0) s₀, deriv (K 0) s₀⟫ s₀ := by
    have h1 := ((hK.differentiable (by simp) s₀).hasDerivAt.sub_const
      ((orientedLine y₀).1 + level y₀ • (orientedLine y₀).2)).inner ℝ
        (hK'.differentiable (by simp) s₀).hasDerivAt
    rw [hs₀, sub_orientedLine, sub_self, zero_smul, inner_zero_left, zero_add] at h1
    exact h1
  obtain ⟨ψ, hψ, hψ'⟩ := exists_implicit hf (u := (orientedLine y₀, s₀))
    (inner_self_ne_zero.2 (K.deriv_ne_zero 0 s₀)) hd
  obtain ⟨σ, U, hU, hU0, hσ, hσ0, -, hσK⟩ := exists_smooth_parameter K s₀
  rw [hs₀] at hU0 hσ0
  refine ⟨fun q => ⟪K 0 (ψ q), q.2⟫, hψ.mono fun q hq =>
    (hK.contDiffAt.comp q hq).inner ℝ contDiffAt_snd, ?_⟩
  have hfy {y : Phase} (hy : y ∈ unitConormal K) {s : ℝ} (hs : K 0 s = y.1) :
      f (orientedLine y, s) = 0 := by
    show ⟪K 0 s - _, _⟫ = 0
    rw [hs, sub_orientedLine, real_inner_smul_left, direction, real_inner_smul_left,
      Checks.ReebChordIndex.inner_deriv_eq_zero hy hs, mul_zero, mul_zero]
  have hc : Tendsto (fun y : Phase => (orientedLine y, σ y.1)) (𝓝[unitConormal K] y₀)
      (𝓝 (orientedLine y₀, s₀)) := by
    rw [← hσ0]
    exact ((contDiffAt_orientedLine h0).continuousAt.prodMk (ContinuousAt.comp (f := Prod.fst)
      (hσ.continuousOn.continuousAt (hU.mem_nhds hU0)) continuousAt_fst)).tendsto.mono_left
        nhdsWithin_le_nhds
  filter_upwards [hc.eventually hψ', self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((hU.preimage continuous_fst).mem_nhds hU0)] with y hy hyL hyU
  have h1 : K 0 (σ y.1) = y.1 := hσK _ hyU (hyL.imp fun s hs => hs.1)
  rw [hy ((hfy hyL h1).trans (hfy hy₀ hs₀).symm), h1]
  rfl

/-- Near each of its points the set `Λ` is in the unit conormal lift of a knot, and over the point
`B` is the frame of its cone. -/
def IsConormalFrame (B : Phase → (Fin 3 → ℝ) →L[ℝ] Phase) (Λ : Set Phase) : Prop :=
  ∀ y ∈ Λ, ∃ K : SpaceKnot, (∀ c > 0, B (scaleFibre c y) = coneFrame K (scaleFibre c y)) ∧
    ∀ᶠ y' in 𝓝[Λ] y, y' ∈ unitConormal K

theorem isConormalFrame_coneFrame (K : SpaceKnot) :
    IsConormalFrame (coneFrame K) (unitConormal K) :=
  fun _ _ => ⟨K, fun _ _ => rfl, self_mem_nhdsWithin⟩

theorem scaleFibre_mem_conormalCone {y : Phase} (hy : y ∈ unitConormal K) {c : ℝ} (hc : 0 < c) :
    scaleFibre c y ∈ conormalCone K := by
  obtain ⟨s, hs, hn, h0⟩ := hy
  refine ⟨smul_ne_zero hc.ne' (norm_ne_zero_iff.1 (by simp [hn])), s, hs, ?_⟩
  rw [scaleFibre, real_inner_smul_left, h0, mul_zero]

namespace IsConormalFrame

variable {B : Phase → (Fin 3 → ℝ) →L[ℝ] Phase} {Λ : Set Phase} {y₀ : Phase}
  (hΛ : IsConormalFrame B Λ) (hy₀ : y₀ ∈ Λ)

include hΛ hy₀

theorem norm_snd : ‖y₀.2‖ = 1 := by
  obtain ⟨K, -, hK⟩ := hΛ y₀ hy₀
  obtain ⟨-, -, h, -⟩ := hK.self_of_nhdsWithin hy₀
  exact h

/-- The level on a sheet of the projected set. -/
theorem exists_sheetLevel : ∃ B : Phase → ℝ,
    (∀ᶠ l in 𝓝 (orientedLine y₀), ContDiffAt ℝ ∞ B l) ∧
      ∀ᶠ y in 𝓝[Λ] y₀, B (orientedLine y) = level y := by
  obtain ⟨K, -, hK⟩ := hΛ y₀ hy₀
  obtain ⟨B, hB, hBl⟩ := KnotContact.exists_sheetLevel (hK.self_of_nhdsWithin hy₀)
  refine ⟨B, hB, ?_⟩
  filter_upwards [hK, mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.1 hBl)] with y hy hy'
  exact hy' hy

theorem sheetTangent_scaleFibre {c : ℝ} (hc : 0 < c) :
    sheetTangent B (scaleFibre c y₀) = sheetTangent B y₀ := by
  obtain ⟨K, hB, hK⟩ := hΛ y₀ hy₀
  have h1 : scaleFibre 1 y₀ = y₀ := Prod.ext rfl (one_smul ℝ _)
  have h2 := hB 1 one_pos
  have h3 := scaleFibre_mem_conormalCone (hK.self_of_nhdsWithin hy₀) one_pos
  rw [h1] at h2 h3
  rw [sheetTangent, sheetTangent, hB c hc, h2]
  exact KnotContact.sheetTangent_scaleFibre hc h3

end IsConormalFrame

end KnotContact

end
