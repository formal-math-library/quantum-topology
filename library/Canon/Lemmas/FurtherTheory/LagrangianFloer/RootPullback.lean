/-
Square roots of canonical bundles pulled back along local biholomorphisms.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LineBundle
import Canon.Lemmas.FurtherTheory.SkeinFloer.VolumeRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Pullback of square roots of canonical bundles

A square root of the canonical bundle of a complex manifold pulls back along a local
biholomorphism.  So where two parametrisations of the manifold by a vector space overlap, the
Jacobian determinant of the transition has a continuous square root.

## Main definitions

* `FurtherTheory.LagrangianFloer.CanonicalRoot.comap`: the pullback of a square root.

## Main results

* `FurtherTheory.LagrangianFloer.CanonicalRoot.exists_sq_eq_det`
-/

open Bundle Topology Set Function FurtherTheory.SkeinFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {n : ℕ} {L L' : Type} [TopologicalSpace L] [ChartedSpace (Coord n) L]
  [IsManifold 𝓘(ℂ, Coord n) ω L] [TopologicalSpace L'] [ChartedSpace (Coord n) L']
  [IsManifold 𝓘(ℂ, Coord n) ω L']

namespace CanonicalRoot

/-- The pullback of a square root of the canonical bundle along a local biholomorphism. -/
def comap (S : CanonicalRoot n L) {φ : L' → L} (hφ : ContMDiff 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ω φ)
    (hφ' : ∀ x, Injective (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) φ x)) : CanonicalRoot n L' where
  fibre := S.pullback ⟨φ, hφ.continuous⟩
  square x s := (S.square (φ x) s).compContinuousLinearMap
    (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) φ x)
  square_smul x c s := by
    have h := S.square_smul (φ x) c s
    ext v
    exact congrArg (fun α : TangentSpace 𝓘(ℂ, Coord n) (φ x) [⋀^Fin n]→L[ℂ] ℂ =>
      α fun i => mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) φ x (v i)) h
  square_ne_zero x s hs h := by
    let e : Coord n ≃ₗ[ℂ] Coord n := LinearEquiv.ofInjectiveEndo
      (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) φ x).toLinearMap (hφ' x)
    refine alternating_basis_ne_zero (S.square_ne_zero (φ x) s hs) ((Pi.basisFun ℂ (Fin n)).map e) ?_
    exact congrArg (fun α : TangentSpace 𝓘(ℂ, Coord n) x [⋀^Fin n]→L[ℂ] ℂ =>
      α (Pi.basisFun ℂ (Fin n))) h
  continuous_square := by
    have hT : Continuous (tangentMap 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) φ) :=
      hφ.continuous_tangentMap (by simp)
    have hv : ∀ (x : L') (v : TangentBundle 𝓘(ℂ, Coord n) L'), v.proj = x →
        (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) φ x v.2 : Coord n) =
          (tangentMap 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) φ v).2 := by
      rintro x v rfl
      rfl
    have hl : Continuous fun p : TotalSpace ℂ (S.pullback ⟨φ, hφ.continuous⟩) =>
        (⟨φ p.proj, p.snd⟩ : TotalSpace ℂ S.fibre) := Pullback.continuous_lift ℂ S.fibre φ
    have h₁ : Continuous fun p : {p : TotalSpace ℂ (S.pullback ⟨φ, hφ.continuous⟩) ×
        (Fin n → TangentBundle 𝓘(ℂ, Coord n) L') // ∀ i, (p.2 i).proj = p.1.proj} =>
        (⟨(⟨φ p.1.1.proj, p.1.1.snd⟩, fun i => tangentMap 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) φ (p.1.2 i)),
          fun i => congrArg φ (p.2 i)⟩ : {p : TotalSpace ℂ S.fibre ×
            (Fin n → TangentBundle 𝓘(ℂ, Coord n) L) // ∀ i, (p.2 i).proj = p.1.proj}) :=
      ((hl.comp (continuous_fst.comp continuous_subtype_val)).prodMk (continuous_pi fun i =>
        hT.comp ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)))).subtype_mk _
    exact (S.continuous_square.comp h₁).congr fun p =>
      congrArg (S.square (φ p.1.1.proj) p.1.1.snd) (funext fun i => (hv _ _ (p.2 i)).symm)

/-- Over a vector space mapped to the manifold by a local biholomorphism a square root has a section
whose square is one on the coordinate directions. -/
theorem exists_section_comap (S : CanonicalRoot n L) {φ : Coord n → L}
    (hφ : ContMDiff 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ω φ)
    (hφ' : ∀ x, Injective (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) φ x)) :
    ∃ s : ∀ z, S.fibre (φ z), (Continuous fun z => TotalSpace.mk' ℂ (φ z) (s z)) ∧
      ∀ (z : Coord n) (v : Fin n → Coord n), S.square (φ z) (s z) (fun i =>
        mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) φ z (v i)) = (Matrix.of v).det := by
  obtain ⟨s, hs, h⟩ := exists_section_square_eq (isVolumeForm_coordVolume n) (S.comap hφ hφ')
  have hl : Continuous fun p : TotalSpace ℂ (S.pullback ⟨φ, hφ.continuous⟩) =>
      (⟨φ p.proj, p.snd⟩ : TotalSpace ℂ S.fibre) := Pullback.continuous_lift ℂ S.fibre φ
  exact ⟨s, hl.comp hs, fun z v =>
    congrArg (fun α : Coord n [⋀^Fin n]→L[ℂ] ℂ => α v) (h z)⟩

/-- **Transition determinants have square roots.**  Let two local biholomorphisms `φ₀` and `φ₁` from
the vector space to a manifold agree along `c₀` and `c₁`, the derivative of the first being that of
the second after `A`.  When the canonical bundle has a square root, so has the determinant of
`A`. -/
theorem exists_sq_eq_det {B : Type*} [TopologicalSpace B] (S : CanonicalRoot n L)
    {φ₀ φ₁ : Coord n → L} (h₀ : ContMDiff 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ω φ₀)
    (h₀' : ∀ z, Injective (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) φ₀ z))
    (h₁ : ContMDiff 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) ω φ₁)
    (h₁' : ∀ z, Injective (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) φ₁ z)) {c₀ c₁ : B → Coord n}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (h : ∀ b, φ₀ (c₀ b) = φ₁ (c₁ b))
    {A : B → Coord n → Coord n} (hA : ∀ b (v : Coord n),
      (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) φ₀ (c₀ b) v : Coord n) =
        mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) φ₁ (c₁ b) (A b v)) :
    ∃ g : B → ℂ, Continuous g ∧
      ∀ b, g b ^ 2 = (Matrix.of fun i => A b (Pi.single i 1)).det := by
  obtain ⟨s₀, hs₀, hq₀⟩ := S.exists_section_comap h₀ h₀'
  obtain ⟨s₁, hs₁, hq₁⟩ := S.exists_section_comap h₁ h₁'
  have hne : ∀ z, s₀ z ≠ 0 := fun z hz => by
    have := hq₀ z fun i => Pi.single i 1
    rw [det_coordVectors, hz, ← zero_smul ℂ (0 : S.fibre (φ₀ z)), S.square_smul] at this
    simp at this
  let u : ∀ b, S.fibre (φ₀ (c₀ b)) := fun b => (h b).symm ▸ s₁ (c₁ b)
  have hu : ∀ b, (⟨φ₀ (c₀ b), u b⟩ : TotalSpace ℂ S.fibre) = ⟨φ₁ (c₁ b), s₁ (c₁ b)⟩ := fun b => by
    have : ∀ x (e : x = φ₁ (c₁ b)), (⟨x, e.symm ▸ s₁ (c₁ b)⟩ : TotalSpace ℂ S.fibre) =
        ⟨φ₁ (c₁ b), s₁ (c₁ b)⟩ := by
      rintro _ rfl
      rfl
    exact this _ (h b)
  have hsq : ∀ b (w : Fin n → Coord n), S.square (φ₀ (c₀ b)) (u b) w =
      S.square (φ₁ (c₁ b)) (s₁ (c₁ b)) w := fun b w => by
    have : ∀ x (e : x = φ₁ (c₁ b)), S.square x (e.symm ▸ s₁ (c₁ b)) w =
        S.square (φ₁ (c₁ b)) (s₁ (c₁ b)) w := by
      rintro _ rfl
      rfl
    exact this _ (h b)
  refine ⟨fun b => lineRatio S.fibre (u b) (s₀ (c₀ b)), continuous_iff_continuousAt.2 fun b =>
    continuousAt_lineRatio ?_ (hs₀.comp hc₀).continuousAt (hne _), fun b => ?_⟩
  · refine ((hs₁.comp hc₁).congr fun b => ?_).continuousAt
    exact (hu b).symm
  · let w : Fin n → Coord n := fun i =>
      mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) φ₀ (c₀ b) (Pi.single i 1)
    have e : w = fun i => mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n) φ₁ (c₁ b) (A b (Pi.single i 1)) :=
      funext fun i => hA b _
    have h2 : S.square (φ₀ (c₀ b)) (u b) w =
        lineRatio S.fibre (u b) (s₀ (c₀ b)) ^ 2 * S.square (φ₀ (c₀ b)) (s₀ (c₀ b)) w := by
      have := S.square_smul _ (lineRatio S.fibre (u b) (s₀ (c₀ b))) (s₀ (c₀ b))
      rw [lineRatio_smul_self (u b) (hne (c₀ b))] at this
      exact congrArg (fun α : Coord n [⋀^Fin n]→L[ℂ] ℂ => α w) this
    rw [(hq₀ (c₀ b) fun i => Pi.single i 1).trans (det_coordVectors n), mul_one, hsq b, e] at h2
    exact h2.symm.trans (hq₁ (c₁ b) _)

end CanonicalRoot

end FurtherTheory.LagrangianFloer

end
