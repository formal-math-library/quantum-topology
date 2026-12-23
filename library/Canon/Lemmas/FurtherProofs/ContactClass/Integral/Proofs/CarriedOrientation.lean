/-
Images of systems of orientations under diffeomorphisms of symmetric products.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.BorderImages
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.CarriedSigns

/-!
# Images of systems of orientations

A diffeomorphism that respects the tori carries representatives of discs, and so systems of
orientations.  If two systems orient alike what a map carries, the first one and the image of the
second orient alike what the composite with the diffeomorphism carries.

## Main definitions and results

* `FurtherProofs.ContactClass.IsImageSystem`: one system is the image of another.
* `FurtherProofs.ContactClass.orientsImages_comp`: composites.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.ModuliTransport SingularInstanton FloerAnalysis
  FarFloer.Sutured
open Supplements.ContactIndependence

noncomputable section

namespace FurtherProofs.ContactClass

variable {d d' : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {X' : Type*} [TopologicalSpace X']
  [ChartedSpace (Fin d' → ℂ) X'] [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ X'] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace (Fin d' → ℂ) Y] [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ Y]
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X')}
  {𝒦 : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) Y)}
  {Tα Tβ : Set X} {Tα' Tβ' : Set X'} {Sα Sβ : Set Y} {F : X → X'}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X'}
  {K : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) Y} {o : CoherentOrientation 𝒥 Tα Tβ}
  {o' : CoherentOrientation 𝒥' Tα' Tβ'} {p : CoherentOrientation 𝒦 Sα Sβ}

/-- For the paths `J` and `K` the system `p` *is the image* of the system `o` under the
diffeomorphism `Φ`: a carried representative has the sign of the representative. -/
def IsImageSystem {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d' → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X)}
    {Tα Tβ : Set X} (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d' → ℂ), 𝓘(ℝ, Fin d' → ℂ)⟯ Y)
    (J : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X) (K : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) Y)
    (o : CoherentOrientation 𝒥 Tα Tβ) (p : CoherentOrientation 𝒦 Sα Sβ) : Prop :=
  ∀ (x y : ↥(Tα ∩ Tβ)) (x' y' : ↥(Sα ∩ Sβ)), Φ x = x' → Φ y = y' →
    ∀ (φ : WhitneyClass Tα Tβ (x : X) y) (φ' : WhitneyClass Sα Sβ (x' : Y) y')
      (r : StripRep d' X) (b : StripBorder d'), r.IsOver φ → (pushRep Φ r).IsOver φ' →
      b.IsFraming (r.operator J) (stripSections d') (stripTargets d') (stripForms d') →
        p.sign φ' K (pushRep Φ r) b = o.sign φ J r b

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ X']
  [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ Y] in
/-- The chain rule for a map followed by a diffeomorphism, at every point. -/
theorem mfderiv_symm_mfderiv_comp (Ψ : X' ≃ₘ^∞⟮𝓘(ℝ, Fin d' → ℂ), 𝓘(ℝ, Fin d' → ℂ)⟯ Y) (F : X → X')
    (m : X) (v : Fin d → ℂ) :
    mfderiv 𝓘(ℝ, Fin d' → ℂ) 𝓘(ℝ, Fin d' → ℂ) Ψ.symm (Ψ (F m))
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) (Ψ ∘ F) m v) =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) F m v := by
  have hF : Ψ.symm ∘ (Ψ ∘ F) = F := funext fun q => Ψ.symm_apply_apply _
  by_cases h : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) (Ψ ∘ F) m
  · have h1 := mfderiv_comp m (Ψ.symm.mdifferentiable (by simp) _) h
    rw [hF] at h1
    exact (congrArg (fun A => A v) h1).symm
  · have h' : ¬ MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) F m := fun h' =>
      h ((Ψ.mdifferentiable (by simp) _).comp m h')
    rw [mfderiv_zero_of_not_mdifferentiableAt h, mfderiv_zero_of_not_mdifferentiableAt h']
    exact map_zero _

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ X']
  [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ Y] in
/-- An image under a composite, carried back. -/
theorem isImageAt_pushRep_symm {Ψ : X' ≃ₘ^∞⟮𝓘(ℝ, Fin d' → ℂ), 𝓘(ℝ, Fin d' → ℂ)⟯ Y}
    {κ : Fin d ↪ Fin d'} {r : StripRep d X} {r' : StripRep d' Y} {q : ℝ × ℝ}
    (h : IsImageAt (Ψ ∘ F) κ r r' q) : IsImageAt F κ r (pushRep Ψ.symm r') q := by
  refine ⟨?_, fun v => ?_⟩
  · show Ψ.symm (r'.map q) = _
    rw [h.1]
    exact Ψ.symm_apply_apply _
  · show mfderiv 𝓘(ℝ, Fin d' → ℂ) 𝓘(ℝ, Fin d' → ℂ) Ψ.symm (r'.map q)
      (r'.frame q (FarFloer.ContactIndependence.extendCoord κ v)) = _
    rw [h.2, h.1]
    exact mfderiv_symm_mfderiv_comp Ψ F _ _

/-- **Composites**: the image of a system orients alike what the composite carries. -/
theorem orientsImages_comp (h : OrientsImages F J J' o o')
    {Ψ : X' ≃ₘ^∞⟮𝓘(ℝ, Fin d' → ℂ), 𝓘(ℝ, Fin d' → ℂ)⟯ Y} (hα : Ψ '' Tα' = Sα) (hβ : Ψ '' Tβ' = Sβ)
    (hΨ : Intertwines Ψ J' K) (hp : IsImageSystem Ψ J' K o' p) :
    OrientsImages (Ψ ∘ F) J K o p := by
  intro x y x' y' hx hy φ φ' κ r r' b hr hr' him hsp hb hb'
  have hx₀ : Ψ.symm x' = F x := by rw [← hx]; exact Ψ.symm_apply_apply _
  have hy₀ : Ψ.symm y' = F y := by rw [← hy]; exact Ψ.symm_apply_apply _
  have hmem : ∀ z : ↥(Sα ∩ Sβ), Ψ.symm z ∈ Tα' ∩ Tβ' := fun z =>
    ⟨(image_symm_eq hα).le (mem_image_of_mem _ z.2.1), (image_symm_eq hβ).le
      (mem_image_of_mem _ z.2.2)⟩
  have hr₀ := isOver_pushRep (Φ := Ψ.symm) (image_symm_eq hα) (image_symm_eq hβ) hx₀ hy₀ hr'
  have hop : (pushRep Ψ.symm r').operator J' = r'.operator K := operator_pushRep hΨ.symm r'
  let x₀ : ↥(Tα' ∩ Tβ') := ⟨F x, hx₀ ▸ hmem x'⟩
  let y₀ : ↥(Tα' ∩ Tβ') := ⟨F y, hy₀ ▸ hmem y'⟩
  have h1 := h x y x₀ y₀ rfl rfl φ _ κ r _ b hr hr₀
    ⟨fun t => ⟨isImageAt_pushRep_symm (him.1 t).1, isImageAt_pushRep_symm (him.1 t).2⟩,
      fun s hs σ => (him.2 s hs σ).mono fun _ => isImageAt_pushRep_symm⟩
    (hop ▸ hsp) hb (hop ▸ hb')
  have hback : pushRep Ψ (pushRep Ψ.symm r') = r' := pushRep_pushRep_symm r'
  have h2 := hp x₀ y₀ x' y' hx hy _ φ' (pushRep Ψ.symm r') _ hr₀ (hback.symm ▸ hr') (hop ▸ hb')
  rw [hback] at h2
  exact h2.trans h1

section Image

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] {𝒵 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z)} {Zα Zβ : Set Z}
  {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ Z} {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {q : CoherentOrientation 𝒵 Zα Zβ}

/-- The first system is the image of the second one under the inverse. -/
theorem IsImageSystem.symm (h : IsImageSystem Φ J K o q) (hJ : Intertwines Φ J K) :
    IsImageSystem Φ.symm K J q o := fun x y x' y' hx hy φ φ' r b hr hr' hb => by
  have hback : pushRep Φ (pushRep Φ.symm r) = r := pushRep_pushRep_symm r
  have hop : (pushRep Φ.symm r).operator J = r.operator K := operator_pushRep hJ.symm r
  have h1 := h x' y' x y (by rw [← hx]; exact Φ.apply_symm_apply _)
    (by rw [← hy]; exact Φ.apply_symm_apply _) φ' φ (pushRep Φ.symm r) b hr' (hback.symm ▸ hr)
    (hop ▸ hb)
  rw [hback] at h1
  exact h1.symm

/-- A system is the image of the one that is pulled back. -/
theorem isImageSystem_pullbackOrientation (hα : Φ '' Tα = Zα) (hβ : Φ '' Tβ = Zβ)
    {P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
    (hP : MapsTo P 𝒥 𝒵) (hPc : ContinuousOn P 𝒥) (hPi : ∀ J ∈ 𝒥, Intertwines Φ J (P J))
    (q : CoherentOrientation 𝒵 Zα Zβ) :
    IsImageSystem Φ J (P J) (pullbackOrientation hα hβ hP hPc hPi q) q :=
  fun x y x' y' hx hy φ φ' r b hr hr' _ => by
    obtain rfl : intersectionImage hα hβ x = x' := Subtype.ext hx
    obtain rfl : intersectionImage hα hβ y = y' := Subtype.ext hy
    obtain rfl : φ' = classImage hα hβ rfl rfl φ :=
      class_eq_of_map_eq (isOver_pushRep hα hβ rfl rfl hr) hr' fun _ _ => rfl
    rfl

end Image

end FurtherProofs.ContactClass

end
