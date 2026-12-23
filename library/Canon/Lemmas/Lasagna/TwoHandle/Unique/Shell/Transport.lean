/-
Sheets of moving strands under maps that act on the rays.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.SheetPieces
import Canon.Lemmas.Lasagna.SupportedIsotopy

/-!
# Sheets under changes of the radius

A map of `ℝ⁴` which acts on the rays over a set of radii by an increasing function carries the
pieces of sheets over these radii to those over the new radii, the paths and vectors of the disc
being read at the new radius.

## Main definitions and results

* `Lasagna.ActsOnRays F φ J`: the condition.
* `Lasagna.ActsOnRays.image_sheetPoints`, `image_sheetBases`, `image_sheetVectors`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The map `F` sends `r • p` to `φ r • p` for unit vectors `p` and `r` near `J`, and `φ` grows
on `J`. -/
structure ActsOnRays (F : E4 → E4) (φ : ℝ → ℝ) (J : Set ℝ) : Prop where
  /-- The map is differentiable. -/
  differentiable : Differentiable ℝ F
  /-- The function of the radius is smooth. -/
  contDiff : ContDiff ℝ ∞ φ
  /-- It increases. -/
  deriv_pos : ∀ r ∈ J, 0 < deriv φ r
  /-- Near the radii of `J` the map acts by it. -/
  eventually_apply : ∀ r ∈ J, ∀ᶠ s in 𝓝 r, ∀ p : E4, ‖p‖ = 1 → F (s • p) = φ s • p

/-- Scalings act on all rays. -/
theorem actsOnRays_smul {c : ℝ} (hc : 0 < c) (J : Set ℝ) :
    ActsOnRays (fun x => c • x) (fun r => c * r) J where
  differentiable := differentiable_id.const_smul c
  contDiff := contDiff_const.mul contDiff_id
  deriv_pos r _ := by simpa using hc
  eventually_apply _ _ := Eventually.of_forall fun s p _ => smul_smul c s p

variable {m : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : E4) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {T : Knot.Tube L} {γ V : Strand k → ℝ → ℂ} {F : E4 → E4}
  {φ : ℝ → ℝ} {J : Set ℝ}

/-- The sheets are carried along. -/
theorem ActsOnRays.apply_strandSheet (h : ActsOnRays F φ J) (γ : Strand k → ℝ → ℂ) (a : Strand k)
    {r : ℝ} (hr : r ∈ J) (θ : ℝ) :
    F (strandSheet T (fun a s => γ a (φ s)) a (r, θ)) = strandSheet T γ a (φ r, θ) :=
  (h.eventually_apply r hr).self_of_nhds _ (norm_tubeFun ..)

/-- The tangent vectors of the sheets are carried along. -/
theorem ActsOnRays.fderiv_strandSheet (h : ActsOnRays F φ J) (hγ : ∀ a, ContDiff ℝ ∞ (γ a))
    (a : Strand k) {r : ℝ} (hr : r ∈ J) (θ : ℝ) (u : ℝ × ℝ) :
    fderiv ℝ F (strandSheet T (fun a s => γ a (φ s)) a (r, θ))
        (fderiv ℝ (strandSheet T (fun a s => γ a (φ s)) a) (r, θ) u) =
      fderiv ℝ (strandSheet T γ a) (φ r, θ) (deriv φ r * u.1, u.2) := by
  have h1 : HasFDerivAt (F ∘ strandSheet T (fun a s => γ a (φ s)) a) _ (r, θ) :=
    (h.differentiable _).hasFDerivAt.comp (r, θ)
      ((contDiff_strandSheet T a ((hγ a).comp h.contDiff)).differentiable (by simp) _).hasFDerivAt
  have hin : HasFDerivAt (fun q : ℝ × ℝ => (φ q.1, q.2))
      (((ContinuousLinearMap.toSpanSingleton ℝ (deriv φ r)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (r, θ) :=
    (((h.contDiff.differentiable (by simp) r).hasDerivAt.hasFDerivAt).comp (r, θ)
      hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have h2 := (((contDiff_strandSheet T a (hγ a)).differentiable (by simp) _).hasFDerivAt).comp
    (r, θ) hin
  have he : (F ∘ strandSheet T (fun a s => γ a (φ s)) a) =ᶠ[𝓝 (r, θ)]
      (strandSheet T γ a ∘ fun q : ℝ × ℝ => (φ q.1, q.2)) :=
    (continuous_fst.continuousAt.eventually (h.eventually_apply r hr)).mono fun q hq =>
      hq _ (norm_tubeFun ..)
  have h3 := DFunLike.congr_fun ((h1.congr_of_eventuallyEq he.symm).unique h2) u
  simpa [mul_comm] using h3

/-- The fields are carried along. -/
theorem ActsOnRays.fderiv_strandSheetField (h : ActsOnRays F φ J) (a : Strand k) {r : ℝ}
    (hr : r ∈ J) (θ : ℝ) :
    fderiv ℝ F (strandSheet T (fun a s => γ a (φ s)) a (r, θ))
        (strandSheetField T (fun a s => γ a (φ s)) (fun a s => V a (φ s)) a (r, θ)) =
      strandSheetField T γ V a (φ r, θ) := by
  have hT := ((contDiff_tubeFun T a.1).differentiable (by simp)
    (a.direction * θ, γ a (φ r))).hasFDerivAt
  have h1 : HasFDerivAt (fun z => F (r • tubeFun T a.1 z)) _ (a.direction * θ, γ a (φ r)) :=
    (h.differentiable (r • tubeFun T a.1 (a.direction * θ, γ a (φ r)))).hasFDerivAt.comp
      (a.direction * θ, γ a (φ r)) (hT.const_smul r)
  simp only [(h.eventually_apply r hr).self_of_nhds _ (norm_tubeFun ..)] at h1
  exact DFunLike.congr_fun (h1.unique (hT.const_smul (φ r))) ((0 : ℝ), V a (φ r))

/-- **Points of sheets under a change of the radius.** -/
theorem ActsOnRays.image_sheetPoints (h : ActsOnRays F φ J) :
    F '' sheetPoints T (fun a s => γ a (φ s)) J = sheetPoints T γ (φ '' J) := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, r, θ, hr, rfl⟩, rfl⟩
    exact ⟨a, φ r, θ, mem_image_of_mem φ hr, h.apply_strandSheet γ a hr θ⟩
  · rintro ⟨a, _, θ, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, r, θ, hr, rfl⟩, h.apply_strandSheet γ a hr θ⟩

/-- **Positive bases of sheets under a change of the radius.** -/
theorem ActsOnRays.image_sheetBases (h : ActsOnRays F φ J) (hγ : ∀ a, ContDiff ℝ ∞ (γ a)) :
    Prod.map (tangentMap (𝓡 4) (𝓡 4) F) (tangentMap (𝓡 4) (𝓡 4) F) ''
        sheetBases T (fun a s => γ a (φ s)) J = sheetBases T γ (φ '' J) := by
  have key : ∀ (a : Strand k) r (θ : ℝ) (u : ℝ × ℝ), r ∈ J →
      tangentMap (𝓡 4) (𝓡 4) F ⟨strandSheet T (fun a s => γ a (φ s)) a (r, θ),
          fderiv ℝ (strandSheet T (fun a s => γ a (φ s)) a) (r, θ) u⟩ =
        ⟨strandSheet T γ a (φ r, θ),
          fderiv ℝ (strandSheet T γ a) (φ r, θ) (deriv φ r * u.1, u.2)⟩ := fun a r θ u hr => by
    rw [tangentMap_euclidean_apply]
    exact Bundle.TotalSpace.ext (h.apply_strandSheet γ a hr θ)
      (heq_of_eq (h.fderiv_strandSheet hγ a hr θ u))
  ext x
  constructor
  · rintro ⟨_, ⟨a, r, θ, u, v, hr, hd, rfl⟩, rfl⟩
    refine ⟨a, φ r, θ, (deriv φ r * u.1, u.2), (deriv φ r * v.1, v.2), mem_image_of_mem φ hr, ?_,
      Prod.ext (key a r θ u hr) (key a r θ v hr)⟩
    rw [show deriv φ r * u.1 * v.2 - u.2 * (deriv φ r * v.1) =
      deriv φ r * (u.1 * v.2 - u.2 * v.1) by ring]
    exact mul_pos (h.deriv_pos r hr) hd
  · rintro ⟨a, _, θ, u, v, ⟨r, hr, rfl⟩, hd, rfl⟩
    have hd0 := h.deriv_pos r hr
    refine ⟨_, ⟨a, r, θ, (u.1 / deriv φ r, u.2), (v.1 / deriv φ r, v.2), hr, ?_, rfl⟩, ?_⟩
    · rw [show u.1 / deriv φ r * v.2 - u.2 * (v.1 / deriv φ r) =
        (u.1 * v.2 - u.2 * v.1) / deriv φ r by ring]
      exact div_pos hd hd0
    · refine Prod.ext ((key a r θ _ hr).trans ?_) ((key a r θ _ hr).trans ?_) <;>
        simp only [mul_div_cancel₀ _ hd0.ne', Prod.mk.eta]

/-- **Fields of sheets under a change of the radius.** -/
theorem ActsOnRays.image_sheetVectors (h : ActsOnRays F φ J) :
    tangentMap (𝓡 4) (𝓡 4) F '' sheetVectors T (fun a s => γ a (φ s)) (fun a s => V a (φ s)) J =
      sheetVectors T γ V (φ '' J) := by
  have key : ∀ (a : Strand k) r (θ : ℝ), r ∈ J →
      tangentMap (𝓡 4) (𝓡 4) F ⟨strandSheet T (fun a s => γ a (φ s)) a (r, θ),
          strandSheetField T (fun a s => γ a (φ s)) (fun a s => V a (φ s)) a (r, θ)⟩ =
        ⟨strandSheet T γ a (φ r, θ), strandSheetField T γ V a (φ r, θ)⟩ := fun a r θ hr => by
    rw [tangentMap_euclidean_apply]
    exact Bundle.TotalSpace.ext (h.apply_strandSheet γ a hr θ)
      (heq_of_eq (h.fderiv_strandSheetField a hr θ))
  ext x
  constructor
  · rintro ⟨_, ⟨a, r, θ, hr, rfl⟩, rfl⟩
    exact ⟨a, φ r, θ, mem_image_of_mem φ hr, key a r θ hr⟩
  · rintro ⟨a, _, θ, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, r, θ, hr, rfl⟩, key a r θ hr⟩

end Lasagna

end
