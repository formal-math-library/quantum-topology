/-
Limits of flags and of classes of matrices through representing matrices.
-/
import Canon.Lemmas.FockGoncharov.DualFlag
import Canon.Lemmas.FockGoncharov.FlagMinor
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Limits of flags

A family of flags, or of classes in `PGL_m`, tends to a limit when it has representing matrices
that tend to a representing matrix of the limit.  Products, inverses, the action and duality pass
to such limits, and so do the vertex and edge functions where their value at the limit is not
zero.

## Main definitions and statements

* `GarsideBaxter.DonaldsonThomas.TendstoRep`: limits through representing matrices.
* `GarsideBaxter.DonaldsonThomas.TendstoRep.smul`, `TendstoRep.dual`: the action and duality.
* `GarsideBaxter.DonaldsonThomas.tendsto_vertexCoordinate`,
  `GarsideBaxter.DonaldsonThomas.tendsto_edgeCoordinate`: continuity of the two functions.
-/

open Matrix Filter Topology FockGoncharov HigherTeichmuller
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

variable {α X : Type*} {m : ℕ} {l : Filter α}

/-- The family `A` tends to `A₀` through representing matrices in `GL_m(ℝ)`, for the map `π` to
the classes. -/
def TendstoRep (π : GL (Fin m) ℝ → X) (l : Filter α) (A : α → X) (A₀ : X) : Prop :=
  ∃ (g : α → GL (Fin m) ℝ) (g₀ : GL (Fin m) ℝ), π g₀ = A₀ ∧ (∀ᶠ a in l, π (g a) = A a) ∧
    Tendsto (fun a => (g a : Matrix (Fin m) (Fin m) ℝ)) l (𝓝 (g₀ : Matrix (Fin m) (Fin m) ℝ))

variable {π : GL (Fin m) ℝ → X} {A A' : α → X} {A₀ : X}

/-- Matrices that tend to an invertible matrix give a limit of their classes. -/
theorem tendstoRep_of_tendsto {M : α → Matrix (Fin m) (Fin m) ℝ} (g₀ : GL (Fin m) ℝ)
    (h : Tendsto M l (𝓝 (g₀ : Matrix (Fin m) (Fin m) ℝ)))
    (hA : ∀ᶠ a in l, ∀ g : GL (Fin m) ℝ, (g : Matrix (Fin m) (Fin m) ℝ) = M a → π g = A a) :
    TendstoRep π l A (π g₀) := by
  classical
  let g : α → GL (Fin m) ℝ := fun a =>
    if hd : (M a).det ≠ 0 then GeneralLinearGroup.mkOfDetNeZero _ hd else g₀
  have hd : ∀ᶠ a in l, (M a).det ≠ 0 :=
    ((continuous_id.matrix_det.tendsto _).comp h).eventually_ne
      ((isUnit_iff_isUnit_det _).1 g₀.isUnit).ne_zero
  have hg : ∀ᶠ a in l, (g a : Matrix (Fin m) (Fin m) ℝ) = M a :=
    hd.mono fun a ha => by simp only [g, dif_pos ha]; rfl
  exact ⟨g, g₀, rfl, hg.mp (hA.mono fun a ha e => ha _ e), h.congr' (hg.mono fun a ha => ha.symm)⟩

/-- Only the germ of the family matters. -/
theorem TendstoRep.congr (h : TendstoRep π l A A₀) (hA : ∀ᶠ a in l, A a = A' a) :
    TendstoRep π l A' A₀ := by
  obtain ⟨g, g₀, h0, hg, ht⟩ := h
  exact ⟨g, g₀, h0, hg.mp (hA.mono fun a e e' => e'.trans e), ht⟩

/-- Constant families. -/
theorem tendstoRep_const (g₀ : GL (Fin m) ℝ) : TendstoRep π l (fun _ => π g₀) (π g₀) :=
  ⟨fun _ => g₀, g₀, rfl, Eventually.of_forall fun _ => rfl, tendsto_const_nhds⟩

/-- Inverses of matrices that tend to an invertible matrix. -/
theorem tendsto_units_inv {g : α → GL (Fin m) ℝ} {g₀ : GL (Fin m) ℝ}
    (h : Tendsto (fun a => (g a : Matrix (Fin m) (Fin m) ℝ)) l
      (𝓝 (g₀ : Matrix (Fin m) (Fin m) ℝ))) :
    Tendsto (fun a => ((g a)⁻¹ : GL (Fin m) ℝ).val) l (𝓝 (g₀⁻¹ : GL (Fin m) ℝ).val) := by
  have hc : ContinuousAt Ring.inverse (g₀ : Matrix (Fin m) (Fin m) ℝ).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((isUnit_iff_isUnit_det _).1 g₀.isUnit).ne_zero
  simpa only [Function.comp_def, coe_units_inv] using
    (continuousAt_matrix_inv _ hc).tendsto.comp h

/-- Limits of products in `PGL_m`. -/
theorem TendstoRep.mul {A B : α → PGL(m, ℝ)} {A₀ B₀ : PGL(m, ℝ)}
    (hA : TendstoRep ProjGenLinGroup.mk l A A₀) (hB : TendstoRep ProjGenLinGroup.mk l B B₀) :
    TendstoRep ProjGenLinGroup.mk l (fun a => A a * B a) (A₀ * B₀) := by
  obtain ⟨g, g₀, rfl, hg, hgt⟩ := hA
  obtain ⟨h, h₀, rfl, hh, hht⟩ := hB
  refine ⟨fun a => g a * h a, g₀ * h₀, map_mul _ _ _,
    hg.mp (hh.mono fun a e e' => by rw [map_mul, e', e]), ?_⟩
  simpa only [Units.val_mul] using hgt.mul hht

/-- Limits of inverses in `PGL_m`. -/
theorem TendstoRep.inv {A : α → PGL(m, ℝ)} {A₀ : PGL(m, ℝ)}
    (hA : TendstoRep ProjGenLinGroup.mk l A A₀) :
    TendstoRep ProjGenLinGroup.mk l (fun a => (A a)⁻¹) A₀⁻¹ := by
  obtain ⟨g, g₀, rfl, hg, hgt⟩ := hA
  exact ⟨fun a => (g a)⁻¹, g₀⁻¹, map_inv _ _, hg.mono fun a e => by rw [map_inv, e],
    tendsto_units_inv hgt⟩

/-- Limits of the action on flags. -/
theorem TendstoRep.smul {A : α → PGL(m, ℝ)} {A₀ : PGL(m, ℝ)} {Φ : α → Flag ℝ m}
    {Φ₀ : Flag ℝ m} (hA : TendstoRep ProjGenLinGroup.mk l A A₀)
    (hΦ : TendstoRep QuotientGroup.mk l Φ Φ₀) :
    TendstoRep QuotientGroup.mk l (fun a => A a • Φ a) (A₀ • Φ₀) := by
  obtain ⟨g, g₀, rfl, hg, hgt⟩ := hA
  obtain ⟨h, h₀, rfl, hh, hht⟩ := hΦ
  refine ⟨fun a => g a * h a, g₀ * h₀, rfl,
    hg.mp (hh.mono fun a e e' => by
      simp only [← e, ← e']
      rfl), ?_⟩
  simpa only [Units.val_mul] using hgt.mul hht

/-- Limits of dual flags. -/
theorem TendstoRep.dual {Φ Ψ : α → Flag ℝ m} {Φ₀ Ψ₀ : Flag ℝ m}
    (hΦ : TendstoRep QuotientGroup.mk l Φ Φ₀) (hd : ∀ᶠ a in l, IsDualFlag (Φ a) (Ψ a))
    (hd₀ : IsDualFlag Φ₀ Ψ₀) : TendstoRep QuotientGroup.mk l Ψ Ψ₀ := by
  obtain ⟨g, g₀, rfl, hg, hgt⟩ := hΦ
  refine ⟨fun a => contragredientGL (g a) * permGL Fin.revPerm,
    contragredientGL g₀ * permGL Fin.revPerm, (isDualFlag_contragredientGL g₀).unique hd₀,
    hg.mp (hd.mono fun a e e' => (isDualFlag_contragredientGL (g a)).unique (e' ▸ e)), ?_⟩
  simp only [Units.val_mul]
  exact ((continuous_id.matrix_transpose.tendsto _).comp (tendsto_units_inv hgt)).mul
    tendsto_const_nhds

/-- The minors of frames are continuous. -/
theorem tendsto_wedgeMinor {k : ℕ} {g : Fin k → α → GL (Fin m) ℝ} {g₀ : Fin k → GL (Fin m) ℝ}
    (h : ∀ i, Tendsto (fun a => (g i a : Matrix (Fin m) (Fin m) ℝ)) l
      (𝓝 (g₀ i : Matrix (Fin m) (Fin m) ℝ))) (n : Fin k → ℕ) :
    Tendsto (fun a => wedgeMinor (colFrames fun i => g i a) n) l
      (𝓝 (wedgeMinor (colFrames g₀) n)) := by
  unfold wedgeMinor
  split_ifs with hn
  · refine (continuous_id.matrix_det.tendsto _).comp (tendsto_pi_nhds.2 fun j => ?_)
    refine tendsto_pi_nhds.2 fun i => ?_
    exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (h _) _) _
  · exact tendsto_const_nhds

/-- **The vertex function is continuous** where it does not vanish. -/
theorem tendsto_vertexCoordinate {Φ : α → Fin 3 → Flag ℝ m} {Φ₀ : Fin 3 → Flag ℝ m}
    (h : ∀ i, TendstoRep QuotientGroup.mk l (fun a => Φ a i) (Φ₀ i)) {w : Fin 3 → ℕ}
    (h0 : vertexCoordinate Φ₀ w ≠ 0) :
    Tendsto (fun a => vertexCoordinate (Φ a) w) l (𝓝 (vertexCoordinate Φ₀ w)) := by
  choose g g₀ hg₀ hg ht using h
  obtain rfl : (fun i => (g₀ i : Flag ℝ m)) = Φ₀ := funext hg₀
  rw [vertexCoordinate_mk, vertexXRatio, ne_eq, div_eq_zero_iff, not_or] at h0
  rw [vertexCoordinate_mk]
  refine Tendsto.congr' (f₁ := fun a => vertexXRatio (colFrames fun i => g i a) w) ?_ ?_
  · filter_upwards [eventually_all.2 hg] with a ha
    rw [← vertexCoordinate_mk]
    exact congrArg (vertexCoordinate · w) (funext ha)
  · exact ((((tendsto_wedgeMinor ht _).mul (tendsto_wedgeMinor ht _)).mul
      (tendsto_wedgeMinor ht _)).div
      (((tendsto_wedgeMinor ht _).mul (tendsto_wedgeMinor ht _)).mul (tendsto_wedgeMinor ht _))
      h0.2)

/-- **The edge function is continuous** where it does not vanish. -/
theorem tendsto_edgeCoordinate {Φ : α → Fin 4 → Flag ℝ m} {Φ₀ : Fin 4 → Flag ℝ m}
    (h : ∀ i, TendstoRep QuotientGroup.mk l (fun a => Φ a i) (Φ₀ i)) {n : ℕ}
    (h0 : edgeCoordinate Φ₀ n ≠ 0) :
    Tendsto (fun a => edgeCoordinate (Φ a) n) l (𝓝 (edgeCoordinate Φ₀ n)) := by
  choose g g₀ hg₀ hg ht using h
  obtain rfl : (fun i => (g₀ i : Flag ℝ m)) = Φ₀ := funext hg₀
  rw [edgeCoordinate_mk, edgeXRatio, ne_eq, div_eq_zero_iff, not_or] at h0
  rw [edgeCoordinate_mk]
  refine Tendsto.congr' (f₁ := fun a => edgeXRatio (colFrames fun i => g i a) n (m - n)) ?_ ?_
  · filter_upwards [eventually_all.2 hg] with a ha
    rw [← edgeCoordinate_mk]
    exact congrArg (edgeCoordinate · n) (funext ha)
  · exact (((tendsto_wedgeMinor ht _).mul (tendsto_wedgeMinor ht _)).div
      ((tendsto_wedgeMinor ht _).mul (tendsto_wedgeMinor ht _)) h0.2)

end GarsideBaxter.DonaldsonThomas
