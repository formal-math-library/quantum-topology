/-
Parts of cylinders with holes at other times.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CylinderMaps
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckLift
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SliceNeck

/-!
# Parts of cylinders with holes

A part of a cylinder with holes is mapped to another cylinder by an affine change of the time, if
the functions of the holes correspond to each other up to a square.

## Main results

* `FurtherProofs.PropertyP.IsStack.exists_timeMap`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module TopologicalSpace
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]} {a b : N → ℂ}
  {L L' : List (ℝ × (N → ℂ))}

/-- **A change of the time** maps a part of one cylinder to another one, if it carries the holes to
each other up to a square. -/
theorem IsStack.exists_timeMap (H : IsStack a b L) (H' : IsStack a b L')
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hv1 : ∀ y, v y * v y = -1) {c τ : ℝ} (hc : 0 < c)
    {V : Opens (ℝ × N)} (hV : ∀ p ∈ V, p ∈ (H.cylinder hf).part ∧ c * p.1 + τ ∈ Ioo (-1 : ℝ) 1)
    (hl : IsSquareTimes V (stackHole L) fun p => stackHole L' (c * p.1 + τ, p.2))
    {σ : (Fin 2 → ℤˣ) ≃* (Fin 2 → ℤˣ)} {O : Opens ((H.cylinder hf).piece.relabel σ)}
    (hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O) (hOV : ∀ x ∈ O, (H.cylinder hf).base x ∈ V) :
    ∃ m : ((H.cylinder hf).piece.relabel σ).restrict O hO → (H'.cylinder hf).piece.relabel σ,
      Piece.IsPart m ∧ Piece.CarriesField m (fun x : O => v ((H.cylinder hf).base x.1).2)
        (fun x => v ((H'.cylinder hf).base x).2) ∧
      ∀ x : O, (H'.cylinder hf).base (m x) =
        (c * ((H.cylinder hf).base x.1).1 + τ, ((H.cylinder hf).base x.1).2) := by
  let C := H.cylinder hf
  let C' := H'.cylinder hf
  let V' : Opens (ℝ × C) := V
  have hA : IsLabelling (𝓘(ℝ).prod (𝓡 3)) C.label V' :=
    ⟨fun i => (C.isLabelling.contMDiffOn i).mono fun p hp => (hV p hp).1,
      fun i p hp => C.isLabelling.ne_zero i p (hV p hp).1⟩
  let g : ℝ × C → ℝ × C' := fun p => (c * p.1 + τ, p.2)
  obtain ⟨r, hr, hr'⟩ := hl
  have hge : CarriesFrame (I := 𝓘(ℝ).prod (𝓡 3)) (J := 𝓘(ℝ).prod (𝓡 3)) g
      (cylinderFrame C.frame) (cylinderFrame C'.frame) := by
    refine CarriesFrame.cylinder (k := id) (s := fun _ => τ) ⟨fun _ => 1, fun i j =>
      contMDiff_const, fun _ => by simp, fun _ => rfl, fun i x => ?_⟩ contMDiff_id hf hc
        contMDiff_const
    rw [mfderiv_id]
    show (f i x : EuclideanSpace ℝ (Fin 3)) =
      ∑ j, (1 : Matrix (Fin 3) (Fin 3) ℝ) i j • (f j x : EuclideanSpace ℝ (Fin 3))
    simp [Matrix.one_apply]
  obtain ⟨P, hP, hP0, hP1, hPg⟩ := hge
  have hgs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) ∞ g :=
    ((contMDiff_const.mul contMDiff_fst).add contMDiff_const).prodMk contMDiff_snd
  have hg : MapsTo g V' C'.part := fun p hp => by
    refine ⟨⟨(hV p hp).2, trivial⟩, fun h => ?_⟩
    exact mul_ne_zero (pow_ne_zero 2 (hr' p hp).1) (hV p hp).1.2 ((hr' p hp).2.symm.trans h)
  have hgi : InjOn g V' := fun p _ p' _ h => by
    have h1 := congrArg Prod.snd h
    exact Prod.ext (mul_left_cancel₀ hc.ne' (add_right_cancel (congrArg Prod.fst h))) h1
  have hrl : ∀ i, ∀ p ∈ V', C'.label i (g p) =
      (![r, fun _ => 1] : Fin 2 → ℝ × N → ℂ) i p ^ 2 * C.label i p := by
    refine Fin.forall_fin_two.2 ⟨fun p hp => ?_, fun p _ => ?_⟩
    · exact (congrArg (a p.2 * ·) (hr' p hp).2).trans (mul_left_comm _ _ _)
    · show b p.2 = 1 ^ 2 * b p.2
      ring
  have key := IsLabelling.isPart_and_carriesField_map (hA := hA) (hA' := C'.isLabelling)
    (hE := HoledCylinder.finrank_cylinder) (hE' := HoledCylinder.finrank_cylinder)
    (he := isLocalFrameOn_cylinderFrame C.isLocalFrameOn)
    (he' := isLocalFrameOn_cylinderFrame C'.isLocalFrameOn) hg hrl hgs.contMDiffOn
    (Fin.forall_fin_two.2 ⟨hr, continuousOn_const⟩) hgi
    (P := P) (fun i j => (hP i j).contMDiffOn) (fun t p _ => hP0 _) (fun p _ => hP1 _)
    (fun i p _ => hPg i p) (q := fun p => v p.2.2)
    (hv.comp (contMDiff_snd.comp contMDiff_snd)).contMDiffOn (fun t p _ => hv1 _)
    (s := fun p => v p.2) (s' := fun p => v p.2) (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨i, hib, hi, hiv⟩ := C.isLabelling.exists_inclusion hA (fun p hp => (hV p hp).1)
    HoledCylinder.finrank_cylinder (isLocalFrameOn_cylinderFrame C.isLocalFrameOn) fun p => v p.2
  let O' : Opens C.piece := O
  have hO' : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O', g • x ∈ O' := fun g x hx => by
    have h1 : σ (σ.symm g) • x ∈ O' := hO (σ.symm g) x hx
    rwa [σ.apply_symm_apply] at h1
  obtain ⟨k, hk, hkp, hkv⟩ := hi.exists_inverse hiv O' hO' fun x hx => by
    obtain ⟨y, hy⟩ := (IsLabelling.range_base (hA := hA) (hE := HoledCylinder.finrank_cylinder)
      (he := isLocalFrameOn_cylinderFrame C.isLocalFrameOn)).symm.subset (hOV x hx)
    obtain ⟨g, hg⟩ := IsLabelling.base_eq_iff.1 ((hib y).trans hy)
    exact ⟨g • y, (hi.map_smul g y).trans hg⟩
  refine ⟨_, (key.1.comp hkp).relabel σ, (key.2.comp hkv key.1 hkp).relabel σ, fun x => ?_⟩
  refine (IsLabelling.base_map hg hrl (k x)).trans ?_
  have h1 := (hib (k x)).symm.trans (congrArg C.base (hk x))
  exact congrArg g h1

end FurtherProofs.PropertyP
