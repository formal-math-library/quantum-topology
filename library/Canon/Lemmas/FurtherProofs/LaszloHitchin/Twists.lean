/-
The operators in homogeneous coordinates and the twists.
-/
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Operator
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Twist

/-!
# Homogeneous coordinates and twists

The lifts of the twists by characters with values in the centre carry homogeneous coordinates of an
open set of the moduli space to such coordinates, and the operators to each other.

## Main results

* `LaszloHitchin.IsConeFrame.comp_twist`, `LaszloHitchin.coneOperator_comp_twist`
-/

noncomputable section

open Filter Topology Module FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

namespace LaszloHitchin

/-- The functions on the cone after a change of the points. -/
theorem IsHomogeneousOn.coneExtension_comp {P V F : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup F] [Module ℂ F] {O : Set P} {ζ : P → V} {k : ℕ} {s : P → F}
    (hs : IsHomogeneousOn O ζ k s) (e : P ≃ P) :
    coneExtension (e ⁻¹' O) (fun p => ζ (e p)) k (fun p => s (e p)) = coneExtension O ζ k s := by
  have hs' : IsHomogeneousOn (e ⁻¹' O) (fun p => ζ (e p)) k fun p => s (e p) :=
    fun p hp p' hp' => hs _ hp _ hp'
  funext z
  by_cases h : ∃ x : ℂ × P, x.1 ≠ 0 ∧ x.2 ∈ O ∧ z = x.1 • ζ x.2
  · obtain ⟨x, hx, hxO, rfl⟩ := h
    have h1 := hs'.coneExtension_apply hx (p := e.symm x.2) (by simpa using hxO)
    simp only [Equiv.apply_symm_apply] at h1
    rw [h1, hs.coneExtension_apply hx hxO]
  · have h' : ¬∃ x : ℂ × P, x.1 ≠ 0 ∧ x.2 ∈ e ⁻¹' O ∧ z = x.1 • ζ (e x.2) :=
      fun ⟨x, hx, hxO, hz⟩ => h ⟨(x.1, e x.2), hx, hxO, hz⟩
    rw [coneExtension, dif_neg h', coneExtension, dif_neg h]

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {χ : Fin g × Fin 2 → ZMod n}
  (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)) {T V : Type*} [NormedAddCommGroup T]
  [NormedSpace ℝ T] [NormedAddCommGroup V] [NormedSpace ℂ V] {ζ : IrrTotal Q → V} {k : ℕ}
  {p : IrrTotal Q}

/-- The covariant derivative of the composite of a section with a lift. -/
theorem vcov_comp_restrict
    (hζ : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, V) ζ (Ψ.restrict p))
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    vcov k (fun p => ζ (Ψ.restrict p)) p v = vcov k ζ (Ψ.restrict p)
      (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) Ψ.restrict p v) := by
  have hc : mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, V) (fun p => ζ (Ψ.restrict p)) p = _ :=
    mfderiv_comp p hζ (Ψ.contMDiff_restrict.mdifferentiableAt (by simp) (x := p))
  simp only [vcov, hc, ← show _ = Q.θ p v from Ψ.map_θ p v]
  rfl

variable {h₀ : SurfaceGroupExtension g →* SL(2, ℝ)} {hh₀ : IsTeichmullerPoint h₀}

/-- Composition with the lift of a twist keeps sections holomorphic. -/
theorem IsHolomorphicSection.comp_twist
    (hζ : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, V) ζ (Ψ.restrict p))
    (h : IsHolomorphicSection h₀ hh₀ k ζ (Ψ.restrict p)) :
    IsHolomorphicSection h₀ hh₀ k (fun p => ζ (Ψ.restrict p)) p := fun v w hvw => by
  rw [vcov_comp_restrict Ψ hζ, vcov_comp_restrict Ψ hζ, h _ _ (complexStructure_twist Ψ hh₀ hvw)]

variable {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {hh : ∀ y, IsTeichmullerPoint (h y)}
  {W : Set T} {O : Set (IrrTotal Q)} {Z : T → IrrTotal Q → V}

/-- Composition with the lift of a twist keeps families of sections. -/
theorem IsSectionFamily.comp_twist (hZ : IsSectionFamily h hh W O Z) (hW : IsOpen W)
    (hO : IsOpen O) :
    IsSectionFamily h hh W (Ψ.restrict ⁻¹' O) fun y p => Z y (Ψ.restrict p) where
  contMDiffOn := hZ.contMDiffOn.comp (f := fun x : T × IrrTotal Q => (x.1, Ψ.restrict x.2))
    (contMDiff_fst.prodMk (Ψ.contMDiff_restrict.comp contMDiff_snd)).contMDiffOn
    fun _ hx => hx
  smul_eq y hy p hp c p' hc := hZ.smul_eq y hy _ hp c _ (by
    rw [Ψ.restrict_apply, Ψ.restrict_apply, ← hc, Ψ.map_smul c])
  isHolomorphicSection y hy p hp := (hZ.isHolomorphicSection y hy _ hp).comp_twist Ψ
    ((ContMDiffAt.comp (g := fun x : T × IrrTotal Q => Z x.1 x.2) (f := fun p => (y, p)) _
      (hZ.contMDiffOn.contMDiffAt (prod_mem_nhds (hW.mem_nhds hy) (hO.mem_nhds hp)))
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp))

omit [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup V] [NormedSpace ℂ V] in
/-- Points below one point are carried to points below one point. -/
theorem projIrr_restrict_eq_iff {p' : IrrTotal Q} :
    Q.projIrr (Ψ.restrict p') = Q.projIrr (Ψ.restrict p) ↔ Q.projIrr p' = Q.projIrr p := by
  refine ⟨fun h => ?_, fun h => by rw [projIrr_twist, projIrr_twist, h]⟩
  obtain ⟨c, hc⟩ := (Q.proj_eq_iff _ _).1 (congrArg Subtype.val h)
  rw [Ψ.restrict_apply, Ψ.restrict_apply, ← Ψ.map_smul c] at hc
  exact Subtype.ext ((Q.proj_eq_iff _ _).2 ⟨c, Ψ.toHomeomorph.injective hc⟩)

/-- A vector is vertical if its image is. -/
theorem dproj_eq_zero_of_restrict {v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))}
    (hv : Q.dproj (Ψ.restrict p)
      (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) Ψ.restrict p v) = 0) :
    Q.dproj p v = 0 := by
  let A : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (moduliDim g n + 1)) :=
    mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) Ψ.restrict p
  let B : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (moduliDim g n + 1)) :=
    mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) Ψ.restrict.symm (Ψ.restrict p)
  have hBA : ∀ u, B (A u) = u := fun u => by
    have h := mfderiv_comp (I' := 𝓡 (moduliDim g n + 1)) p
      (Ψ.contMDiff_restrict_symm.mdifferentiableAt (by simp) (x := Ψ.restrict p))
      (Ψ.contMDiff_restrict.mdifferentiableAt (by simp) (x := p))
    rw [show Ψ.restrict.symm ∘ Ψ.restrict = id from funext Ψ.restrict.symm_apply_apply,
      mfderiv_id] at h
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (moduliDim g n + 1)) => L u) h).symm
  obtain ⟨e, he, hθ⟩ := exists_vertical Q p
  obtain ⟨D, -, hD⟩ := exists_dprojL Q p
  obtain ⟨D', -, hD'⟩ := exists_dprojL Q (Ψ.restrict p)
  obtain ⟨τ, hτ⟩ : ∃ τ : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℝ, ∀ v, Q.θ p v = τ v :=
    ⟨Q.θ p, fun _ => rfl⟩
  obtain ⟨τ', hτ'⟩ : ∃ τ : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℝ,
      ∀ v, Q.θ (Ψ.restrict p) v = τ v := ⟨Q.θ (Ψ.restrict p), fun _ => rfl⟩
  have hAe : D' (A e) = 0 := by
    have h := dproj_twist Ψ p e
    rw [he] at h
    exact (hD' _).symm.trans (h.trans (map_zero _))
  have hAτ : ∀ u, τ' (A u) = τ u := fun u => (hτ' _).symm.trans ((Ψ.map_θ p u).trans (hτ u))
  have hAv : D' (A v) = 0 := (hD' _).symm.trans hv
  have h1 : A v - τ v • A e = 0 := eq_zero_of_dproj_of_θ Q (p := Ψ.restrict p)
    (by rw [hD', map_sub, map_smul, hAe, hAv, smul_zero, sub_zero])
    ((hτ' _).trans (by rw [map_sub, map_smul, hAτ, hAτ, show τ e = 1 from (hτ e).symm.trans hθ,
      smul_eq_mul, mul_one, sub_self]))
  rw [← map_smul, ← map_sub] at h1
  have h2 : v = τ v • e := sub_eq_zero.1 (by rw [← hBA (v - τ v • e), h1, map_zero])
  rw [h2, hD, map_smul, ← hD, he, smul_zero]

/-- **Homogeneous coordinates composed with the lift of a twist** are homogeneous coordinates. -/
theorem IsConeFrame.comp_twist (hF : IsConeFrame h hh W O Z) :
    IsConeFrame h hh W (Ψ.restrict ⁻¹' O) fun y p => Z y (Ψ.restrict p) where
  toIsSectionFamily := hF.toIsSectionFamily.comp_twist Ψ hF.isOpen_left hF.isOpen_right
  isOpen_left := hF.isOpen_left
  isOpen_right := hF.isOpen_right.preimage Ψ.contMDiff_restrict.continuous
  mem_of_projIrr_eq p hp p' hp' :=
    hF.mem_of_projIrr_eq _ hp _ ((projIrr_restrict_eq_iff Ψ).2 hp')
  ne_zero y hy p hp := hF.ne_zero y hy _ hp
  projIrr_eq y hy p hp p' hp' a h :=
    (projIrr_restrict_eq_iff Ψ).1 (hF.projIrr_eq y hy _ hp _ hp' a h)
  dproj_eq_zero y hy p hp v a h := by
    rw [vcov_comp_restrict Ψ ((hF.contMDiffAt_right hy hp).mdifferentiableAt (by simp))] at h
    exact dproj_eq_zero_of_restrict Ψ (hF.dproj_eq_zero y hy _ hp _ a h)

/-- **The lifts of the twists carry the operators to each other.** -/
theorem IsConeFrame.coneOperator_comp_twist {ι : Type*} [Fintype ι] (hF : IsConeFrame h hh W O Z)
    (c : T → IrrTotal Q → (ι → V × V) × V) (e : T) {k : ℕ+} (l : ℕ) {y : T} (hy : y ∈ W)
    {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k) (p : IrrTotal Q) :
    coneOperator (Ψ.restrict ⁻¹' O) (fun y p => Z y (Ψ.restrict p))
      (fun y p => c y (Ψ.restrict p)) e k l y (s ∘ Ψ.restrict) p =
        coneOperator O Z c e k l y s (Ψ.restrict p) := by
  have h1 := (hF.isHomogeneousOn hy (isEquivariant_of_mem hs)).coneExtension_comp Ψ.restrict
  exact congrArg (fun φ => secondOrder (coneCoefficient Z c e k l y (Ψ.restrict p)) φ
    (Z y (Ψ.restrict p))) h1

end LaszloHitchin
