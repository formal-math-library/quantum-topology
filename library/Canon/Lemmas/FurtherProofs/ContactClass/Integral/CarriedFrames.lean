/-
Lemmas only: a system of orientations carried along a map of complex manifolds that keeps frames.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.SplitCoefficients
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.TriangularGauge

/-!
# Orientations carried along a map that keeps frames

Let a map of complex manifolds, from one dimension to the next, carry framed tori to framed tori
with the frames on all coordinates but the last, and append the angle of a crossing at each common
point.  A normalised system of signs in the larger dimension orients the larger manifold, and the
system that it induces in the smaller dimension the smaller one.  These two orient a representative
and its image at the border alike (Ozsváth and Szabó, *Holomorphic disks and topological invariants
for closed three-manifolds*, p.92).

## Main results

* `FurtherProofs.ContactClass.orientationSign_extendBorder`: the signs of an extended border.
* `FurtherProofs.ContactClass.orientsImages_of_frames`: the orientation is carried.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs FarFloer.ContactIndependence Supplements.ContactIndependence

noncomputable section

namespace FurtherProofs.ContactClass

/-- The segment between a block diagonal map and a triangular one with positive ratio of the lower
blocks is invertible. -/
theorem isUnit_segment {d n m : ℕ} {f e : FibreSplitting d n m}
    {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {u : (Fin n → ℂ) →L[ℝ] (Fin d → ℂ)}
    {c : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)} (hA : IsUnit A) (hc : IsUnit c) {t τ : ℝ} (ht : 0 < t)
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsUnit ((1 - τ) • triMap f e A 0 c + τ • triMap f e A u (t • c)) := by
  have hpos : 0 < 1 - τ + τ * t := by
    rcases eq_or_lt_of_le hτ.1 with h | h
    · simp [← h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hτ.2) (mul_pos h ht)
  have h : (1 - τ) • triMap f e A 0 c + τ • triMap f e A u (t • c) =
      triMap f e A (τ • u) ((1 - τ + τ * t) • c) := ContinuousLinearMap.ext fun z => by
    show (1 - τ) • (f.inl (A (e.fst z) + 0) + f.inr (c (e.snd z))) +
        τ • (f.inl (A (e.fst z) + u (e.snd z)) + f.inr (t • c (e.snd z))) =
      f.inl (A (e.fst z) + τ • u (e.snd z)) + f.inr ((1 - τ + τ * t) • c (e.snd z))
    simp only [map_add, map_smul, add_zero]
    module
  rw [h]
  exact isUnit_triMap f e _ _ _ hA (isUnit_real_smul hc hpos.ne')

variable {d : ℕ} {X Y : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace (Fin (d + 1) → ℂ) Y]
  [IsManifold 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Y] [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω Y]
  {Tα Tβ : Set X} {Tα' Tβ' : Set Y} {F : FramedTori (d := d) Tα Tβ}
  {F' : FramedTori (d := d + 1) Tα' Tβ'} {Φ : X → Y} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {φ' : WhitneyClass Tα' Tβ' (Φ x) (Φ y)} {r : StripRep d X} {r' : StripRep (d + 1) Y}
  {κ : Fin d ↪ Fin (d + 1)} {ϑ : ℝ}
  {sgn : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →
    (ℝ × ℝ → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)) → StripBorder (d + 1) → ℤ}
  {b : StripBorder d}

/-- **An extended border is oriented by the restricted system.** -/
theorem orientationSign_extendBorder (hd : 0 < d) (hϑ : IsGeneric fun _ : Fin 1 => ϑ)
    (hsgn : IsModelSigns sgn)
    (hI : IsTamedPath Tα Tβ (complexPath d X)) (hI' : IsTamedPath Tα' Tβ' (complexPath (d + 1) Y))
    (hF : F.ExtendsLocally) (hF' : F'.ExtendsLocally) (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    (hΦ : ∀ z ∈ Tα ∩ Tβ, ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Φ z)
    (hangle : ∀ z ∈ Tα ∩ Tβ, F'.angle (Φ z) = withAngle ϑ (F.angle z))
    (hα : ∀ z ∈ Tα, ∀ v, F'.frameα (Φ z) ((lastSplitting d).inl v) = (show Fin (d + 1) → ℂ from
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Φ z (F.frameα z v)))
    (hβ : ∀ z ∈ Tβ, ∀ v, F'.frameβ (Φ z) ((lastSplitting d).inl v) = (show Fin (d + 1) → ℂ from
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Φ z (F.frameβ z v)))
    (himg : IsBorderImage Φ κ r r')
    (hsplit : IsSplitOff κ (r.operator (complexPath d X)) (r'.operator (complexPath (d + 1) Y)))
    (hb : b.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hb' : (extendBorder κ b).IsFraming (r'.operator (complexPath (d + 1) Y))
      (stripSections (d + 1)) (stripTargets (d + 1)) (stripForms (d + 1))) :
    orientationSign sgn F' (Φ x) (Φ y) (complexPath (d + 1) Y) r' (extendBorder κ b) =
      orientationSign (angleSigns ϑ sgn) F x y (complexPath d X) r b := by
  obtain ⟨f, hf, hf'⟩ := exists_splitting κ
  set e := lastSplitting d with he
  obtain ⟨k, G, hG, -⟩ := exists_gauge hF hr
  obtain ⟨hA, hB⟩ := hasUniformDerivBounds_coefficients hr hI.1
  obtain ⟨hA', hB'⟩ := hasUniformDerivBounds_coefficients hr' hI'.1
  rw [operator_eq_fieldOperator, operator_eq_fieldOperator] at hsplit
  set c : ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) := fun s =>
    f.snd.comp ((lead r' (complexPath (d + 1) Y) (s, 0)).comp f.inr)
  set β : ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
    fun s => f.snd.comp ((r'.potential (s, 0)).comp f.inr)
  have hcoef : ∀ p ∈ strip, lead r' (complexPath (d + 1) Y) p =
        blockMap f (lead r (complexPath d X) p) (c p.1) ∧
      r'.potential p = blockMap f (r.potential p) (β p.1) := fun p hp =>
    coefficients_eq_blockMap hf hf' (hA.1 ()).continuousOn (hB.1 ()).continuousOn
      (hA'.1 ()).continuousOn (hB'.1 ()).continuousOn hsplit hp
  obtain ⟨Z, u, v, w, ρ, μ, hZs, hZ, hZr, hρ0, hμ0, hρl, hρr, hul, hur, hΓ⟩ :=
    exists_triangularGauge hd hF' hr hr' hG himg hf hΦ hangle hα hβ (c := c) (β := β)
      (fun p hp => (hcoef p hp).1) fun p hp => (hcoef p hp).2
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver hr
  obtain ⟨ha, hb₀⟩ := isGeneric_ends (F := F) hr k
  have hs := hsgn _ _ (isGeneric_withAngle hϑ ha) (isGeneric_withAngle hϑ hb₀)
  have hS : IsPotential (F.angle x) (shiftEnd k (F.angle y)) (gaugedPotential G r.potential) :=
    (hG.isPotential hr).congr (hG.gaugedPotential_eq hr)
  have hGu : ∀ p ∈ strip, IsUnit (G p) := fun p hp => hG.isUnit hp
  -- the block diagonal field
  set Γ : ℝ × ℝ → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ) := fun p =>
    triMap f e (G p) 0 (Z p.1) with hΓdef
  have hpot : EqOn (gaugedPotential Γ r'.potential)
      (anglePotential ϑ (gaugedPotential G r.potential)) strip := fun p hp => by
    rw [hΓdef, gaugedPotential_triMap f e hp hG.contDiffOn (hGu p hp) hZs (hZ p.1 hp.1).1
      (hcoef p hp).2, (hZ p.1 hp.1).2.2, Ring.inverse_mul_cancel_left _ _ (hZ p.1 hp.1).1]
    rfl
  have hborder : changeBorder Γ (fun p => Ring.inverse (Γ p)) (extendBorder κ b) =
      liftBorder e (changeBorder G (fun p => Ring.inverse (G p)) b) := by
    rw [← changeBorder_triMap f e G (fun p => Ring.inverse (G p)) (fun p => Z p.1)
      (fun p => Ring.inverse (Z p.1)), ← extendBorder_eq_liftBorder hf hf']
    exact changeBorder_congr hb'.1 hb'.2.1 (fun _ _ => rfl) fun p hp =>
      inverse_triMap f e _ _ (hGu p hp) (hZ p.1 hp.1).1
  have hΓs := isStructureGauge_complexPath hr' hΓ
  rw [orientationSign_eq_of_structureGauge hI' hr' hΓs hF' hsgn hb',
    orientationSign_eq_of_structureGauge hI hr (isStructureGauge_complexPath hr hG) hF
      (fun a b ha hb => isModelSign_angleSigns hϑ hsgn ha hb) hb]
  -- the segment to it
  have hends : ∀ ε : ℤˣ, ∃ (M : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (t : ℝ)
      (q : ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin d → ℂ)), (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (M s)) ∧ 0 < t ∧
        EndLimit G M ε ∧ EndLimit u q ε ∧ EndLimit ρ (fun _ => t) ε := fun ε => by
    obtain ⟨M, hM, hMl, -⟩ := hG.exists_limits hr ε
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact ⟨M, μ, w, hM, hμ0, hMl, hur, hρr⟩
    · exact ⟨M, 1, v, hM, one_pos, hMl, hul, hρl⟩
  choose M t q hMu ht hMl hql htl using hends
  have hZc : ∀ σ : ℤˣ, EndLimit (fun p : ℝ × ℝ => Z p.1) Z σ := fun σ => EndLimit.of_fst hZs σ
  have hsm : ContDiff ℝ ∞ fun a : ℝ × ((Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) => a.1 • a.2 :=
    contDiff_fst.smul contDiff_snd
  have hl : ∀ ε, EndLimit Γ (fun s => triMap f e (M ε s) 0 (Z s)) ε := fun ε =>
    ((hMl ε).prodMk ((EndLimit.const 0 ε).prodMk (hZc ε))).comp_contDiff (contDiff_triMap f e)
  have hl' : ∀ ε, EndLimit (fun p => triMap f e (G p) (u p) (ρ p • Z p.1))
      (fun s => triMap f e (M ε s) (q ε s) (t ε • Z s)) ε := fun ε =>
    ((hMl ε).prodMk ((hql ε).prodMk (((htl ε).prodMk (hZc ε)).comp_contDiff hsm))).comp_contDiff
      (contDiff_triMap f e)
  have hΓc : ContDiffOn ℝ ∞ Γ strip := contDiffOn_triMap f e hG.contDiffOn contDiffOn_const
    (hZs.comp contDiff_fst.contDiffOn fun p hp => hp.1)
  have hAΓ : ∀ p ∈ strip, lead r' (complexPath (d + 1) Y) p * Γ p = Γ p * Gauge.mulI (d + 1) :=
    fun p hp => by
    rw [(hcoef p hp).1, hΓdef, blockMap_eq_triMap, triMap_mul, ← blockMap_mulI e,
      blockMap_eq_triMap, triMap_mul,
      show lead r (complexPath d X) p * G p = G p * Gauge.mulI d from hG.frameStructure_mul hr hp,
      (hZ p.1 hp.1).2.1, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]
  have hΓr : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 →
      ∀ v ∈ realVectors (d + 1), Γ p v ∈ realVectors (d + 1) :=
    fun p hp hpe v hv => by
    obtain ⟨h1, h2⟩ := e.fst_snd_mem_realVectors hv
    have h3 := f.inl_mem_realVectors (hG.mem_realVectors hr hp hpe h1).1
    have h4 := f.inr_mem_realVectors (hZr p.1 hpe _ h2)
    intro j
    have h5 : Γ p v = f.inl (G p (e.fst v)) + f.inr (Z p.1 (e.snd v)) := by
      simp [hΓdef, triMap]
    rw [h5, Pi.add_apply, Complex.add_im, h3 j, h4 j, add_zero]
  have hS₁ := (hΓ.isPotential hr').congr (hΓ.gaugedPotential_eq hr')
  have hf₀ := hb'
  rw [operator_eq_fieldOperator] at hf₀
  rw [hangle x hxI, hangle y hyI, shiftEnd_withAngle hd] at hS₁ ⊢
  have key := sgn_eq_of_segment (isGeneric_withAngle hϑ ha) (isGeneric_withAngle hϑ hb₀) hs
    (hasBoundedDeriv_of_uniform hB') hΓc hΓ.contDiffOn hl hl' hAΓ
    (fun p hp => hΓ.frameStructure_mul hr' hp)
    (fun τ hτ p hp => isUnit_segment (hGu p hp) (hZ p.1 hp.1).1 (hρ0 p hp) hτ)
    (fun ε τ hτ s hs => isUnit_segment (hMu ε s hs) (hZ s hs).1 (ht ε) hτ)
    (fun p hp hpe v hv => ⟨hΓr p hp hpe v hv, (hΓ.mem_realVectors hr' hp hpe hv).1⟩)
    ((isPotential_angle hS).congr hpot) hS₁ hf₀
  rw [key, hborder]
  refine hs.congr (isGeneric_withAngle hϑ ha) (isGeneric_withAngle hϑ hb₀) (isPotential_angle hS)
    hpot (isModelFraming_liftBorder_angle hϑ ?_)
  unfold IsModelFraming
  rw [modelOperator_congr (hG.gaugedPotential_eq hr)]
  exact hG.isModelFraming hI hF hr hb

variable [T2Space X] [T2Space Y] {P : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {P' : Set (EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) Y)}

/-- **Orientations carried along frames.** A map that keeps the frames on all coordinates but the
last and appends the angle of a crossing carries the orientation of the restricted system of signs
to that of the system. -/
theorem orientsImages_of_frames (hd : 0 < d) (hϑ : IsGeneric fun _ : Fin 1 => ϑ)
    (hsys : IsSignSystem sgn)
    (hins : IsNormalised sgn) (hF : F.ExtendsLocally) (hF' : F'.ExtendsLocally)
    (hP : ∀ J ∈ P, IsTamedPath Tα Tβ J) (hP' : ∀ J ∈ P', IsTamedPath Tα' Tβ' J)
    (hi : (fun _ => complexStructure X) ∈ P) (hi' : (fun _ => complexStructure Y) ∈ P')
    (hΦ : ∀ z ∈ Tα ∩ Tβ, ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Φ z)
    (hangle : ∀ z ∈ Tα ∩ Tβ, F'.angle (Φ z) = withAngle ϑ (F.angle z))
    (hα : ∀ z ∈ Tα, ∀ v, F'.frameα (Φ z) ((lastSplitting d).inl v) = (show Fin (d + 1) → ℂ from
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Φ z (F.frameα z v)))
    (hβ : ∀ z ∈ Tβ, ∀ v, F'.frameβ (Φ z) ((lastSplitting d).inl v) = (show Fin (d + 1) → ℂ from
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Φ z (F.frameβ z v))) :
    OrientsImages Φ (fun _ => complexStructure X) (fun _ => complexStructure Y)
      (orientationOfSigns (isSignSystem_angleSigns hϑ hd hsys)
        (isNormalised_angleSigns hϑ hd hins) hF hP)
      (orientationOfSigns hsys hins hF' hP') := by
  rintro x y ⟨_, hx'⟩ ⟨_, hy'⟩ rfl rfl φ φ' κ r r' b hr hr' himg hsplit hb hb'
  exact orientationSign_extendBorder hd hϑ hsys.isModelSign (hP _ hi) (hP' _ hi') hF hF' hr hr' hΦ
    hangle hα hβ himg hsplit hb hb'

end FurtherProofs.ContactClass

end
